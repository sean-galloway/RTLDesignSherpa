# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway

"""
pumice_top (core + PeakRDL CSR) verified with config PROGRAMMED VIA THE CSR.

Config is written through the register cpuif (by the RDL offsets / regmap), not
ports — proving the generated pumice_csr drives the controller. Then an AXI
write->read burst is checked against the strict DFISlavePHY + golden MemoryModel.
"""

import os
import sys
import random

import cocotb
import pytest
from cocotb.clock import Clock
from cocotb.triggers import RisingEdge, ClockCycles

from cocotb_test.simulator import run
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist

from CocoTBFramework.components.dfi.dfi_base import DFIBase
from CocoTBFramework.components.dfi.dfi_signals import DFIVersion, MemoryType
from CocoTBFramework.components.dfi.dfi_slave_phy import DFISlavePHY
from CocoTBFramework.components.dfi.dram_state import (
    AddressMapping, DramStateModel, ViolationPolicy,
)
from CocoTBFramework.components.dfi.jedec_timings import builtin_timings
from CocoTBFramework.components.shared.memory_model import MemoryModel

# REG_LEVEL SELECTS THE DEPTH. This test grades on basic / medium / full, but
# the regression speaks GATE / FUNC / FULL, and the conftest stamp used to hand
# it `gate` and `func` -- neither of which is in the depth tables, so both fell
# to the `basic` default and a FUNC run was exactly as shallow as a GATE run.
# The `medium` tier was dead code that no run ever reached. This maps the
# regression's names onto the tables so the three levels are distinct.
_LEVEL = {"GATE": "gate", "BASIC": "gate",
          "FUNC": "func", "MEDIUM": "func",
          "FULL": "full"}.get(
    (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL")
     or "FUNC").upper(), "func")

_FILELIST = ("projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/"
             "dv/filelists/pumice_top_csr_tb_top.f")

# dv/ on sys.path so `tbclasses.*` resolves; import AFTER the insert.
_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.pumice_axi_bfm import PumiceAxiBfm      # noqa: E402

from tbclasses.pumice_top_csr_tb import board_clock_periods  # noqa: E402
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT  # noqa: E402  (not -Wno-MULTIDRIVEN)
_ACLK_NS, _DFI_NS = board_clock_periods()   # BOARD parity, not literals

NUM_BANKS, ROW_WIDTH, COL_WIDTH = 8, 14, 10
DFI_RATE, DRAM_BEAT = 2, 64
DW = DRAM_BEAT * DFI_RATE
SW = DW // 8
BL = 8
BL_WORDS = BL // DFI_RATE
BURST_INCR = 1

# RDL register offsets
CTRL, TIM_RCD, TIM_RFC, TIM_RRD, TIM_CLWR = 0x000, 0x010, 0x014, 0x018, 0x01C
REFRESH_TUNING, INIT0, INIT1, ADDR_MAP, TIM_RTP, DFI_PHASE, PHY_TIMING = \
    0x048, 0x058, 0x05C, 0x04C, 0x054, 0x060, 0x064


async def _csr_wr(dut, addr, val):
    dut.s_cpuif_req.value = 1
    dut.s_cpuif_req_is_wr.value = 1
    dut.s_cpuif_addr.value = addr
    dut.s_cpuif_wr_data.value = val
    dut.s_cpuif_wr_biten.value = 0xFFFFFFFF
    await RisingEdge(dut.aclk)
    for _ in range(20):
        if int(dut.s_cpuif_wr_ack.value):
            break
        await RisingEdge(dut.aclk)
    dut.s_cpuif_req.value = 0
    dut.s_cpuif_req_is_wr.value = 0
    await RisingEdge(dut.aclk)


async def _csr_rd(dut, addr):
    dut.s_cpuif_req.value = 1
    dut.s_cpuif_req_is_wr.value = 0
    dut.s_cpuif_addr.value = addr
    await RisingEdge(dut.aclk)
    val = 0
    for _ in range(20):
        if int(dut.s_cpuif_rd_ack.value):
            val = int(dut.s_cpuif_rd_data.value)
            break
        await RisingEdge(dut.aclk)
    dut.s_cpuif_req.value = 0
    await RisingEdge(dut.aclk)
    return val


async def _setup(dut):
    """Clocks, reset, config PROGRAMMED VIA THE CSR, the strict DFI slave.
    Returns the AXI BFM; init is NOT completed (see _complete_init)."""
    cocotb.start_soon(Clock(dut.aclk, _ACLK_NS, units="ns").start())
    cocotb.start_soon(Clock(dut.dfi_clk, _DFI_NS, units="ns").start())
    # idle
    dut.s_cpuif_req.value = 0; dut.s_cpuif_req_is_wr.value = 0
    dut.s_cpuif_addr.value = 0; dut.s_cpuif_wr_data.value = 0; dut.s_cpuif_wr_biten.value = 0
    # NO s_axi_* idle poking: the master BFMs own that whole port, bready and
    # rready included. A second driver on a BFM-owned signal is a conflict
    # (pumice TASK-023 (was PUMICE-014)). The cpuif above is a plain request/ack CSR port, not a
    # valid/ready interface, so it stays hand-driven.
    bfm = PumiceAxiBfm(dut, data_width=DW, bl_words=BL_WORDS)
    dut.aresetn.value = 0; dut.dfi_rstn.value = 0
    await ClockCycles(dut.aclk, 10)
    dut.aresetn.value = 1; dut.dfi_rstn.value = 1
    await ClockCycles(dut.aclk, 6)

    # ---- PROGRAM CONFIG VIA THE CSR (register writes, by RDL offset) ----
    def pk(*pairs):   # (value, lsb) -> packed word
        w = 0
        for v, lsb in pairs:
            w |= (v << lsb)
        return w
    await _csr_wr(dut, TIM_RCD,  pk((6, 0), (3, 8), (3, 16), (4, 24)))   # tRC,tRCD,tRP,tRAS
    await _csr_wr(dut, TIM_RFC,  pk((8, 0), (0x0400, 16)))               # tRFC, tREFI
    await _csr_wr(dut, TIM_RRD,  pk((2, 0), (6, 8), (2, 16), (1, 24)))   # tRRD,tFAW,tWTR,tCCD
    await _csr_wr(dut, TIM_CLWR, pk((3, 0), (2, 8), (3, 16)))            # CL,CWL,tWR
    await _csr_wr(dut, TIM_RTP,  pk((2, 0), (2, 8)))                     # tRTP,tRTW
    # rd_phase, wr_phase, gear_ratio = log2(DFI_RATE), bl. gear/bl became
    # runtime CSR fields (DFI_PHASE[8:7]/[12:9]) in the config-not-param
    # work; this hand-packed write predates them, and leaving them 0
    # programs a zero-beat burst — the read path then never returns data
    # (pumice BUG-005 (was PUMICE-002)'s zero-R-beats signature).
    await _csr_wr(dut, DFI_PHASE, pk((0, 0), (0, 4),
                                     (DFI_RATE.bit_length() - 1, 7), (BL, 9)))
    await _csr_wr(dut, PHY_TIMING, pk((1, 0), (2, 8), (0, 16), (1, 20))) # wrlat,rddata_en,memtype,refresh_burst
    await _csr_wr(dut, REFRESH_TUNING, pk((0, 2)))                        # page_policy_or=OPEN @ [3:2]
    await _csr_wr(dut, ADDR_MAP, pk((10, 0)))                             # bank_lsb=10=ROW_MAJOR
    await _csr_wr(dut, INIT0, 0)                                          # fast init
    await _csr_wr(dut, INIT1, 0)

    # read back one register to prove the CSR round-trips
    rb = await _csr_rd(dut, TIM_RCD)
    assert (rb & 0xFF) == 6 and ((rb >> 8) & 0xFF) == 3, f"CSR readback {rb:#010x} wrong"

    # ---- strict DFISlavePHY + golden memory ----
    mapping = AddressMapping(num_ranks=1, num_banks=NUM_BANKS,
                             num_rows=1 << ROW_WIDTH, num_cols=1 << COL_WIDTH,
                             mapping="row|bank|col")
    memory = MemoryModel(num_lines=NUM_BANKS * (1 << ROW_WIDTH) * (1 << COL_WIDTH),
                         bytes_per_line=DRAM_BEAT // 8, log=dut._log)
    base = DFIBase(dfi_version=DFIVersion.V2_1, memory_type=MemoryType.DDR2,
                   timings=builtin_timings("ddr2-650-mt47h64m16hr"),
                   mapping=mapping, beats_per_burst=BL)
    slave = DFISlavePHY(dut, dut.dfi_clk, base=base, memory=memory,
                        dfi_phase_bytes=DRAM_BEAT // 8)
    slave.dram = DramStateModel(timings=base.timings, num_banks=NUM_BANKS,
                                policy=ViolationPolicy(hard=frozenset()))

    dut.phy_dfi_init_complete.value = 0
    return bfm, slave


async def _complete_init(dut):
    """Answer the controller's dfi_init_start and wait for init_done."""
    async def _drive_init():
        for _ in range(3000):
            await RisingEdge(dut.dfi_clk)
            try:
                st = int(dut.phy_dfi_init_start.value)
            except Exception:
                st = 1
            if st:
                await ClockCycles(dut.dfi_clk, 4)
                dut.phy_dfi_init_complete.value = 1
                return
    cocotb.start_soon(_drive_init())

    for _ in range(800):
        await RisingEdge(dut.aclk)
        if int(dut.init_done_o.value):
            break
    assert int(dut.init_done_o.value) == 1, "init never completed (CSR-programmed config)"


@cocotb.test(timeout_time=30, timeout_unit="ms")
async def cocotb_test_pumice_top_csr(dut):
    bfm, _slave = await _setup(dut)
    await _complete_init(dut)

    rng = random.Random(int(os.environ.get("SEED", "1")))
    n = {"gate": 6, "basic": 6, "func": 16, "medium": 16, "full": 32}.get(os.environ.get("TEST_LEVEL", "basic").lower(), 6)
    seen, reqs = set(), []
    while len(reqs) < n:
        bank = rng.randint(0, NUM_BANKS - 1); row = rng.randint(0, 63); col = rng.randint(0, 63) * BL
        word = (row << (COL_WIDTH + 3)) | (bank << COL_WIDTH) | col
        addr = word << 3
        if addr in seen:
            continue
        seen.add(addr)
        reqs.append((addr, [rng.randrange(1 << DW) for _ in range(BL_WORDS)]))

    # Writes first (engine runner: AWs queue back-to-back), then read every
    # address back and check against what was written. The BFMs own the
    # handshakes, so the poll-for-bvalid and background _r_sink loops that
    # used to be here are gone with the hand driving.
    await bfm.write_many(reqs)
    for k, (addr, data) in enumerate(reqs):
        got = await bfm.read(addr, k & 0xF)
        assert got[:BL_WORDS] == data, (f"read {k} @ {addr:#x}: got "
            f"{[hex(x) for x in got[:BL_WORDS]]} != {[hex(x) for x in data]}")

    dut._log.info(f"PASS: config PROGRAMMED VIA CSR (regblock hwif) -> init done -> "
                  f"{n} AXI bursts written+read-back vs DFISlavePHY golden")


def _regmap():
    """The generated register map, by name (never a hardcoded offset)."""
    import importlib.util
    path = os.path.join(os.environ["REPO_ROOT"], "projects/components/mem-ctrl-ip/research-ip/"
                        "pumice-ddr2-lpddr2/regs/generated/pumice_csr_regmap.py")
    spec = importlib.util.spec_from_file_location("pumice_csr_regmap", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.top_block


async def _bank_counts(dut, rmap, d):
    """All 16 lanes of SCHED_BANK_CNT_<d>0..3, read by register / field name."""
    cnt = []
    for k in range(4):
        reg = rmap[f"SCHED_BANK_CNT_{d}{k}"]
        val = await _csr_rd(dut, int(reg["address"], 16))
        for lane in range(4):
            hi, lo = (int(x) for x in reg[f"b{lane}"]["offset"].split(":"))
            cnt.append((val >> lo) & ((1 << (hi - lo + 1)) - 1))
    return cnt


@cocotb.test(timeout_time=30, timeout_unit="ms")
async def cocotb_test_pumice_top_bank_cnt(dut):
    """pumice TASK-063: the per-bank CAM counts, SCHED_BANK_CNT_{RD,WR}0..3,
    read by register and field name, entries held from the AXI side (never
    by poking the DUT). Writes to bank 5 send their AWs while the W channel's
    BFM withholds the data: allocated writes with data pending, the case the
    count must include. While held the write lanes show exactly those writes
    on bank 5 and 0 elsewhere (lanes of banks >= NUM_BANKS too), stable over
    50 cycles. Reads cannot be held from AXI (the read CAM issues into the
    return ring whatever R does), so a stream of reads to bank 2 runs while
    the read lanes are sampled: bank 2's lane is non-zero at some sample and
    never above the CAM's entries, every other lane always 0. Released:
    everything drains, the data reads back, every lane returns to 0. On a
    build without HEAD_REC_STORE every lane reads 0 throughout. Fails on: a
    count on the wrong bank / lane / direction, a write counted only once its
    data lands, a count that never decrements, or lanes that leak on the
    default build."""
    # memory-controllers MC-043: the record store always builds the counts
    # (a record per AR / AW chunk; each request here is one record)
    store = os.environ.get("HEAD_REC_STORE", "1") == "1"
    bfm, _slave = await _setup(dut)
    await _complete_init(dut)
    rmap = _regmap()
    zero = [0] * 16
    assert await _bank_counts(dut, rmap, "WR") == zero, "write lanes not 0 after init"
    assert await _bank_counts(dut, rmap, "RD") == zero, "read lanes not 0 after init"

    rng = random.Random(int(os.environ.get("SEED", "1")))
    wbank, rbank = 5, 2
    n_w, n_r = 4, 40
    wreqs = [(((r << (COL_WIDTH + 3)) | (wbank << COL_WIDTH) | (8 * r)) << 3,
              [rng.randrange(1 << DW) for _ in range(BL_WORDS)]) for r in range(1, n_w + 1)]
    raddrs = [(((r % 7 + 1) << (COL_WIDTH + 3)) | (rbank << COL_WIDTH) | (8 * (r // 7))) << 3
              for r in range(n_r)]
    from CocoTBFramework.components.shared.flex_randomizer import FlexRandomizer
    bfm.wr.w_channel.randomizer = FlexRandomizer({"valid_delay": ([(3000, 3000)], [1])})
    wtask = cocotb.start_soon(bfm.write_many(wreqs))
    await ClockCycles(dut.aclk, 200)        # the AWs land; their data is withheld
    exp_w = [n_w if (b == wbank and store) else 0 for b in range(16)]
    got_w = await _bank_counts(dut, rmap, "WR")
    assert got_w == exp_w, f"write lanes {got_w} != {exp_w} (data withheld)"
    rtask = cocotb.start_soon(bfm.read_many(raddrs))
    rd_max = 0
    for _ in range(12):                     # sample the read lanes under the stream
        got_r = await _bank_counts(dut, rmap, "RD")
        assert all(c == 0 for b, c in enumerate(got_r) if b != rbank), \
            f"read lanes {got_r}: a count off bank {rbank}"
        assert got_r[rbank] <= 8, f"read lane {got_r[rbank]} above the CAM's 8 entries"
        rd_max = max(rd_max, got_r[rbank])
    assert await _bank_counts(dut, rmap, "WR") == exp_w, "write lanes moved while held"
    if store:
        assert rd_max > 0, "read lane of bank 2 never non-zero under a read stream"
    else:
        assert rd_max == 0, "read lane non-zero on a build without the store"
    await rtask
    exp_r = [0] * 16

    bfm.set_profile("backtoback")            # release (the pending delays run out)
    await wtask
    for a, data in wreqs:
        got = await bfm.read(a)
        assert got[:BL_WORDS] == data, f"read-back @ {a:#x} mismatch"
    await ClockCycles(dut.aclk, 50)
    assert await _bank_counts(dut, rmap, "WR") == zero, "write lanes not 0 after the drain"
    assert await _bank_counts(dut, rmap, "RD") == zero, "read lanes not 0 after the drain"
    dut._log.info("PASS: SCHED_BANK_CNT by name: wr bank %d = %d held, rd bank %d up to %d, "
                  "all 0 after the drain (store %s)", wbank, exp_w[wbank], rbank, rd_max,
                  "on" if store else "off")


def _fld(reg, name, val):
    hi, lo = (int(x) for x in reg[name]["offset"].split(":"))
    assert 0 <= val < (1 << (hi - lo + 1)), f"{name} = {val} does not fit [{hi}:{lo}]"
    return val << lo


@cocotb.test(timeout_time=30, timeout_unit="ms")
async def cocotb_test_pumice_top_rtw_floor(dut):
    """The tRTW floor (t_rddata_en + read-enable cycles - t_phy_wrlat) clamps
    at 0 and at 255: a write latency above the read window must leave the
    programmed tRTW in force, not wrap the floor to a value near 255."""
    await _setup(dut)
    rmap = _regmap()
    phy, rtw = rmap["PHY_TIMING"], rmap["TIMINGS_RTP_RTW"]
    rd_en_cyc = (BL + DFI_RATE - 1) // DFI_RATE
    cells = [  # (t_rddata_en, t_phy_wrlat, tRTW)
        (6, 1, 6), (6, 1, 20), (2, 20, 6), (0, 255, 9), (255, 0, 6), (2, 2 + rd_en_cyc, 5)]
    for rden, wrlat, trtw in cells:
        await _csr_wr(dut, int(phy["address"], 16),
                      _fld(phy, "t_rddata_en", rden) | _fld(phy, "t_phy_wrlat", wrlat))
        old = await _csr_rd(dut, int(rtw["address"], 16))
        hi, lo = (int(x) for x in rtw["tRTW"]["offset"].split(":"))
        mask = ((1 << (hi - lo + 1)) - 1) << lo
        await _csr_wr(dut, int(rtw["address"], 16), (old & ~mask) | _fld(rtw, "tRTW", trtw))
        for _ in range(4):
            await RisingEdge(dut.aclk)
        floor = min(255, max(0, rden + rd_en_cyc - wrlat))
        want = max(trtw, floor)
        got = int(dut.u_top.w_t_rtw_eff.value)
        assert got == want, (f"t_rddata_en {rden}, t_phy_wrlat {wrlat}, tRTW {trtw}: "
                             f"effective tRTW {got}, expected {want} (floor {floor})")
    dut._log.info(f"PASS: tRTW floor clamps over {len(cells)} cells")


# SCHED_KNOBS field -> pumice_core port (the mc_sched_knobs_t packing).
_KNOB_PORTS = {
    "close_on_drain": "close_on_drain_i",
    "fr_prepick_ap_last": "fr_prepick_ap_last_i",
    "fr_ap_next_row_early": "fr_ap_next_row_early_i",
    "fr_ap_guard_same_row": "fr_ap_guard_same_row_i",
    "fr_pre_early": "fr_pre_early_i",
    "fr_ap_on_conflict": "fr_ap_on_conflict_i",
    "fr_ap_drain_open": "fr_ap_drain_open_i",
    "fr_anre_lane": "fr_anre_lane_i",
    "fr_ref_early": "fr_ref_early_i",
    "fr_pre_hold_hit": "fr_pre_hold_hit_i",
    "fr_rd_prio": "fr_rd_prio_i",
    "pp_open_drain_arm": "pp_open_drain_arm_i",
    "bank_ap_drain_armed": "bank_ap_drain_armed_i",
    "bank_ap_sibling_hold": "bank_ap_sibling_hold_i",
    "bank_row_fire_stale": "bank_row_fire_stale_i",
    "bank_dir_owns_rows": "bank_dir_owns_rows_i",
    "bank_dir_hold_idle": "bank_dir_hold_idle_i",
}
_FR_DIR_PORTS = {"wr_starve": "fr_wr_starve_i", "wr_burst": "fr_wr_burst_i", "dir_idle": "fr_dir_idle_i"}
_DIR_RP_PORTS = {"wr_starve": "sched_wr_starve_i", "wr_burst": "sched_wr_burst_i"}


def _live_fields(reg):
    """{field: (lsb, width, reset)} of a regmap register, less the reserved fields."""
    out = {}
    for name, node in reg.items():
        if isinstance(node, dict) and node.get("type") == "field" and not name.startswith("RSVD"):
            hi, _, lo = str(node["offset"]).partition(":")
            lo = int(lo or hi)
            out[name] = (lo, int(hi) - lo + 1, int(str(node["default"]), 0))
    return out


@cocotb.test(timeout_time=30, timeout_unit="ms")
async def cocotb_test_pumice_top_sched_block(dut):
    """memory-controllers MC-063: SCHED_POLICY.dir_mode, SCHED_DIR_RP,
    SCHED_KNOBS and SCHED_FR_DIR are pumice registers. By name: every field
    resets to the value at pumice_core's port, a write reads back and arrives
    at the port, mc_scheduler_plane's knob latch takes the new values at a
    quiescent point, and traffic runs on the re-programmed direction knobs."""
    bfm, _slave = await _setup(dut)
    rmap = _regmap()
    core = dut.u_top.u_core
    latch = core.u_sched_plane.g_knob_latch
    regs = {n: (int(rmap[n]["address"], 16), _live_fields(rmap[n]))
            for n in ("SCHED_POLICY", "SCHED_DIR_RP", "SCHED_KNOBS", "SCHED_FR_DIR")}
    ports = {"SCHED_DIR_RP": _DIR_RP_PORTS, "SCHED_KNOBS": _KNOB_PORTS, "SCHED_FR_DIR": _FR_DIR_PORTS,
             "SCHED_POLICY": {"dir_mode": "sched_rd_prio_en_i"}}
    for n in ("SCHED_KNOBS", "SCHED_FR_DIR", "SCHED_DIR_RP"):
        assert set(ports[n]) == set(regs[n][1]), f"{n}: the regmap's fields {sorted(regs[n][1])} moved"

    def at_ports(n):
        return {f: int(getattr(core, p).value) for f, p in ports[n].items()}

    # reset: the register, the port and the latch all hold the build's value
    for n, (addr, fields) in regs.items():
        word = await _csr_rd(dut, addr)
        for f, p in ports[n].items():
            lo, w, rst = fields[f]
            assert (word >> lo) & ((1 << w) - 1) == rst, f"{n}.{f} reads {word:#x} at reset, regmap says {rst}"
            assert int(getattr(core, p).value) == rst, f"{n}.{f}: pumice_core {p} is not the reset {rst}"
    knobs_rst = int(core.w_knobs.value)
    rp_rst = (int(latch.r_rp_en.value), int(latch.r_rp_starve.value), int(latch.r_rp_burst.value))
    assert int(latch.r_knobs.value) == knobs_rst, "the knob latch does not reset to the registers' resets"
    assert rp_rst == (regs["SCHED_POLICY"][1]["dir_mode"][2], regs["SCHED_DIR_RP"][1]["wr_starve"][2],
                      regs["SCHED_DIR_RP"][1]["wr_burst"][2]), f"read-priority latch resets to {rp_rst}"

    # write every field to a new value: 1-bit fields inverted, the others below
    new = {"SCHED_DIR_RP": {"wr_starve": 77, "wr_burst": 9},
           "SCHED_FR_DIR": {"wr_starve": 300, "wr_burst": 40, "dir_idle": 7},
           "SCHED_KNOBS": {f: (5 if w > 1 else rst ^ 1) for f, (lo, w, rst) in regs["SCHED_KNOBS"][1].items()},
           "SCHED_POLICY": {"dir_mode": regs["SCHED_POLICY"][1]["dir_mode"][2] ^ 1}}
    quiet_before = int(latch.r_quiet.value)
    for n, (addr, fields) in regs.items():
        word = await _csr_rd(dut, addr)
        for f, v in new[n].items():
            lo, w, _ = fields[f]
            word = (word & ~(((1 << w) - 1) << lo)) | (v << lo)
        await _csr_wr(dut, addr, word)
        assert await _csr_rd(dut, addr) == word, f"{n} did not read back {word:#x}"
        assert at_ports(n) == new[n], f"{n}: pumice_core ports {at_ports(n)}, written {new[n]}"
    other = {f: v for f, v in regs["SCHED_POLICY"][1].items() if f != "dir_mode"}
    word = await _csr_rd(dut, regs["SCHED_POLICY"][0])
    for f, (lo, w, rst) in other.items():
        assert (word >> lo) & ((1 << w) - 1) == rst, f"the dir_mode write disturbed SCHED_POLICY.{f}"

    # the plane takes them at a quiescent point (512 idle controller cycles)
    knobs_new = int(core.w_knobs.value)
    assert knobs_new != knobs_rst, "the SCHED_KNOBS / SCHED_FR_DIR writes did not move knobs_i"
    for _ in range(700):
        if int(latch.r_knobs.value) == knobs_new:
            break
        await RisingEdge(dut.aclk)
    rp_new = (int(latch.r_rp_en.value), int(latch.r_rp_starve.value), int(latch.r_rp_burst.value))
    assert int(latch.r_knobs.value) == knobs_new, "the knob latch never took the written knobs"
    assert rp_new == (new["SCHED_POLICY"]["dir_mode"], 77, 9), f"read-priority latch holds {rp_new}"
    dut._log.info("knob latch: r_quiet %d at the first write, knobs %#x -> %#x, read priority %s -> %s",
                  quiet_before, knobs_rst, knobs_new, rp_rst, rp_new)

    # traffic on the re-programmed direction knobs: the 1-bit policy knobs go
    # back to their resets (the shipping combination), the bounds stay written
    addr, fields = regs["SCHED_KNOBS"]
    word = await _csr_rd(dut, addr)
    for f, (lo, w, rst) in fields.items():
        if w == 1:
            word = (word & ~(1 << lo)) | (rst << lo)
    await _csr_wr(dut, addr, word)
    await _complete_init(dut)
    rng = random.Random(int(os.environ.get("SEED", "1")))
    reqs = []
    for k in range(8):
        w_addr = (((k + 1) << (COL_WIDTH + 3)) | ((k % NUM_BANKS) << COL_WIDTH) | (k * BL)) << 3
        reqs.append((w_addr, [rng.randrange(1 << DW) for _ in range(BL_WORDS)]))
    await bfm.write_many(reqs)
    for k, (w_addr, data) in enumerate(reqs):
        got = await bfm.read(w_addr, k & 0xF)
        assert got[:BL_WORDS] == data, f"read {k} @ {w_addr:#x} != written, on the re-programmed knobs"
    dut._log.info("PASS: SCHED_POLICY.dir_mode / SCHED_DIR_RP / SCHED_KNOBS / SCHED_FR_DIR by name: "
                  "reset, write, read back, pumice_core ports, knob latch, 8 bursts read back")


def test_pumice_top_sched_block(request):
    """memory-controllers MC-063: the shared scheduler register block on pumice."""
    _run_csr(request, "cocotb_test_pumice_top_sched_block", {}, "")


def test_pumice_top_rtw_floor(request):
    _run_csr(request, "cocotb_test_pumice_top_rtw_floor", {}, "")


# memory-controllers MC-043: the store-off cell (HEAD_REC_STORE 0) retired with
# the per-entry store; pumice_core refuses it at elaboration
@pytest.mark.parametrize("store", [1])
def test_pumice_top_bank_cnt(request, store):
    """pumice TASK-063: SCHED_BANK_CNT_* by name on the record store."""
    _run_csr(request, "cocotb_test_pumice_top_bank_cnt", {"HEAD_REC_STORE": str(store)},
             f"_store{store}")


def test_pumice_top_csr(request):
    _run_csr(request, "cocotb_test_pumice_top_csr", {}, "")


def _run_csr(request, testcase, params_over, sfx):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_top_csr_tb_top"
    test_name = testcase + sfx
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=_FILELIST)
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True); os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": str(NUM_BANKS), "ROW_WIDTH": str(ROW_WIDTH),
              "COL_WIDTH": str(COL_WIDTH), "DFI_RATE": str(DFI_RATE),
              "DRAM_BEAT_WIDTH": str(DRAM_BEAT), "DRAM_BL": str(BL),
              "NUM_ENTRIES": "8", "N_SRAM_SLOTS": "8", **params_over}
    extra_env = {"DUT": dut_name, "LOG_PATH": os.path.join(log_dir, f"{test_name}.log"),
                 "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml"),
                 "SEED": os.environ.get('SEED', str(random.randint(0, 100000))),
                 "TEST_LEVEL": _LEVEL}
    extra_env.update(params)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase=testcase,
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", FIELD_COMBO_VLT],
        waves=False, keep_files=True, timescale="1ns/1ps")
