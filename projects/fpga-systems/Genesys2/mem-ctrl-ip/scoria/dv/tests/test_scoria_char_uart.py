# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""scoria on the Genesys 2: the board gate (scoria TASK-010).

gabbro's board gate (gabbro/dv/tests/test_gabbro_char_uart.py), adapted: the
same host program -- gabbro/host/gabbro_char.py `smoke()`, imported unmodified,
with the controller device on scoria's regmap (host/scoria_g2.py) -- drives the
FULL scoria_char_harness through a cocotb UART: the real uart_axil_bridge,
config bridge, harness_csr, char engines, the scoria DDR3 controller (the
common-ip plane stack, FR-FCFS on the CAM store) and the board-side DFI
alignment stages. The PHY is the
framework DFISlavePHY + MemoryModel, configured with the LiteDRAM k7ddrphy's
DFI contract at the 100 MHz board point (host/gabbro_device.py has the
derivation; CL 6 / CWL 5 and the latencies are the same at 80 MHz):

  read : data anchored to the READ command, valid = rddata_en + 8 (the PHY's
         read_latency), free-running -- a controller whose rddata_en is not in
         the command's cycle captures the wrong word.
  write: data SAMPLED off the wire at WRITE command + 1 (write_latency),
         whatever wrdata_en says; and wrdata_en must be high IN the command's
         cycle (the PHY derives DQ/DQS output enable from it) -- checked here
         on every WRITE on the PHY-side bus. The one-cycle data offset is
         scoria's own (scoria_csr PHY_TIMING.t_phy_wrdata = 1, DFI 3.1
         tphy_wrdata); the data check is what proves it lands on the cycle the
         PHY samples.
  ODT:   scoria drives it (PHY_TIMING.odt_static, reset 1). Low on every
         phase of every MRS / ZQCL the init sequence sends, high on every
         phase of every READ / WRITE (all of which follow init) -- checked
         here on the PHY-side bus.

Pass: init completes, the alignment and the MR decode read back, the engines
write then read N bursts, CRC matches, zero beats mismatched, zero misplaced
data enables, zero ODT faults. Config replicates the board build (100 MHz, AXI
256, the CSR reset init timings); only the UART divisor and the transfer count
shrink.

Mutations (each must be KILLED by the check named, or the gate is not
checking what it claims): t_phy_wrdata 0 (data), t_rddata_en 1 (data),
t_phy_wrlat 1 (data), odt_static 0 (the ODT check).

Pattern B: cocotb_test_* function, pytest wrapper launches it.
"""

import dataclasses
import os
import random
import sys

import cocotb
import pytest
from cocotb._bridge import bridge
from cocotb.triggers import ReadOnly, RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT
from TBClasses.harness.harness import UartSimHarness

from CocoTBFramework.components.dfi.dfi_base import DFIBase
from CocoTBFramework.components.dfi.dfi_signals import DFIVersion, MemoryType
from CocoTBFramework.components.dfi.dfi_slave_phy import DFISlavePHY
from CocoTBFramework.components.dfi.dfi_timing import (
    READ_REF_COMMAND, WRITE_REF_COMMAND, DFITimingProfile)
from CocoTBFramework.components.dfi.dram_state import (
    AddressMapping, DramStateModel, ViolationPolicy)
from CocoTBFramework.components.dfi.jedec_timings import timings_from_params
from CocoTBFramework.components.shared.memory_model import MemoryModel

_REPO = os.environ["REPO_ROOT"]
_AREA = os.path.join(_REPO, "projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria")
_GABBRO = os.path.join(_REPO, "projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro")
for _p in (os.path.join(_AREA, "host"), os.path.join(_GABBRO, "host"),
           os.path.join(_REPO, "projects/fpga-systems/bin")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from gabbro_char import result_dict, smoke                     # noqa: E402
from scoria_g2 import ScoriaCharDriver                         # noqa: E402
from gabbro_device import PhyAlignment, k7ddrphy_alignment     # noqa: E402
from ddr3_char import AXI_BURST_INCR                            # noqa: E402

# ---- the board build (scoria_char_harness, the gabbro board point) ----
CLK_HZ = 100_000_000
MC_NS = 10.0
CK_NS = 2.5
CLKS_PER_BIT = int(os.environ.get("TEST_CLKS_PER_BIT", "4"))   # sim UART only
AXI_DATA_WIDTH = 256   # = the DFI word: scoria_top_geared bypasses its converters
ROW_W, COL_W, NUM_BANKS = 15, 10, 8
DFI_RATE, DRAM_BL = 4, 8
DRAM_BEAT_BYTES, DRAM_DEVICE_BYTES = 8, 4

PHY = k7ddrphy_alignment(CLK_HZ)   # CL 6 / CWL 5, read_latency 8, write_latency 1

# scoria's two controller-side PHY knobs at the k7ddrphy board point
# (scoria_csr PHY_TIMING, gabbro's fields): the write-data offset IS the PHY's write_latency,
# and static ODT is on.
BOARD_KNOBS = {"t_phy_wrdata": PHY.phy_write_latency, "odt_static": 1}

SCORIA_NUM_ENTRIES = 16   # scoria_pkg SCORIA_G2_NUM_ENTRIES (the board CAM depth)

_CELLS = {
    # name: (txns, burst_len, start_addr)
    "smoke": (16, 4, 0x0000_0000),
    "rows":  (64, 8, 0x0123_4000),   # crosses rows and banks
    # MUTATIONS: the gate must FAIL each of these, or it is not checking the
    # alignment it claims to. Same traffic as smoke, one knob off.
    "mut_wrdata0": (16, 4, 0x0000_0000),   # PHY_TIMING.t_phy_wrdata = 0
    "mut_rden1":   (16, 4, 0x0000_0000),   # PHY_TIMING.t_rddata_en = 1
    "mut_wrlat1":  (16, 4, 0x0000_0000),   # PHY_TIMING.t_phy_wrlat = 1
    "mut_odt0":    (16, 4, 0x0000_0000),   # PHY_TIMING.odt_static = 0
    # scoria TASK-013: the per-bank CAM counts read back BY NAME
    # (SCHED_BANK_CNT_WR* / RD*). txns / burst / addr unused (see _bank_cnt).
    "bank_cnt":    (64, 1, 0x0000_0000),
}
# Per-cell overrides, passed explicitly (host alignment / scoria PHY knobs).
_ALIGN_OVERRIDES = {"mut_rden1": {"t_rddata_en": 1},
                    "mut_wrlat1": {"t_phy_wrlat": 1}}
_KNOB_OVERRIDES = {"mut_wrdata0": {"t_phy_wrdata": 0},
                   "mut_odt0": {"odt_static": 0}}
# Which check must kill each mutant: "data" = the engines' CRC / per-beat
# compare, "odt" = the PHY-bus ODT check.
_MUT_KILLED_BY = {"mut_wrdata0": "data", "mut_rden1": "data",
                  "mut_wrlat1": "data", "mut_odt0": "odt"}


class GateCharDriver(ScoriaCharDriver):
    """ScoriaCharDriver that also programs scoria's PHY_TIMING.t_phy_wrdata /
    .odt_static right after the host's alignment (smoke() soft-resets the
    controller first, so they must follow it), with the values passed in.
    The host's PhyAlignment predates the two fields; once it carries them
    this write repeats the host's for the board point and still overrides
    for a mutant."""

    def __init__(self, *, knobs, **kw):
        super().__init__(**kw)
        self.knobs = dict(knobs)
        self.knob_readback = {}

    def program_alignment(self, a: PhyAlignment):
        rb = super().program_alignment(a)
        self.ctrl._wr("PHY_TIMING", **self.knobs)
        self.knob_readback = {k: self.ctrl.regs.field("PHY_TIMING", k)
                              for k in self.knobs}
        if self.knob_readback != self.knobs:
            raise RuntimeError(f"PHY_TIMING readback {self.knob_readback} != "
                               f"programmed {self.knobs}")
        return rb


def _k7ddrphy_bfm(dut, log):
    mapping = AddressMapping(num_ranks=1, num_banks=NUM_BANKS,
                             num_rows=1 << ROW_W, num_cols=1 << COL_W,
                             mapping="row|bank|col")
    memory = MemoryModel(num_lines=NUM_BANKS * (1 << ROW_W) * (1 << COL_W),
                         bytes_per_line=DRAM_DEVICE_BYTES, log=log)
    base = DFIBase(
        dfi_version=DFIVersion.V3_1, memory_type=MemoryType.DDR3,
        timings=timings_from_params(
            tCK_ns=CK_NS, tRCD_ns=13.75, tRP_ns=13.75, tRAS_min_ns=35.0,
            tRC_ns=48.75, tWR_ns=15.0, tWTR_ns=12.5, tRTP_ns=12.5,
            tRRD_ns=12.5, tFAW_ns=50.0, tREFI_ns=7800.0, tRFC_ns=260.0,
            CL=PHY.cl, CWL=PHY.cwl, BL=DRAM_BL),
        mapping=mapping, beats_per_burst=DRAM_BL)
    profile = DFITimingProfile(
        name="k7ddrphy",
        read_ref=READ_REF_COMMAND, read_latency=PHY.phy_read_latency,
        read_en_gated=False, read_free_running=True,
        read_valid_latency=PHY.phy_read_latency,
        write_ref=WRITE_REF_COMMAND, write_latency=PHY.phy_write_latency)
    slave = DFISlavePHY(dut, dut.aclk, base=base, memory=memory,
                        dfi_phase_bytes=DRAM_BEAT_BYTES, timing=profile, log=log)
    # Count the state model's JEDEC findings rather than abort on them: it
    # ticks in CK on whole controller cycles, not the unit the controller is
    # spaced in (gabbro DV does the wire audit). Data is the verdict here.
    slave.dram = DramStateModel(timings=base.timings, num_banks=NUM_BANKS,
                                policy=ViolationPolicy(hard=frozenset()))
    return slave, memory


async def _enable_contract(dut, stats):
    """Every WRITE / READ on the PHY-side bus must carry its data enable in
    the same DFI cycle (the k7ddrphy's contract: see gabbro_device.py), and
    ODT: high on every phase of a READ / WRITE's cycle (static ODT, init is
    done), low on every phase of the init sequence's MRS / ZQCL cycles (those
    before the first READ / WRITE)."""
    odt_all = (1 << DFI_RATE) - 1
    while True:
        await RisingEdge(dut.aclk)
        await ReadOnly()
        try:
            cs, ras = int(dut.phy_dfi_cs_n.value), int(dut.phy_dfi_ras_n.value)
            cas, we = int(dut.phy_dfi_cas_n.value), int(dut.phy_dfi_we_n.value)
            wen, ren = int(dut.phy_dfi_wrdata_en.value), int(dut.phy_dfi_rddata_en.value)
            odt = int(dut.phy_dfi_odt.value)
        except ValueError:
            continue
        for p in range(DFI_RATE):
            if (cs >> p) & 1:
                continue
            r, c, w = (ras >> p) & 1, (cas >> p) & 1, (we >> p) & 1
            in_init = stats["wr_cmds"] + stats["rd_cmds"] == 0
            if (r, c, w) == (0, 0, 0):           # MRS
                stats["mrs_cmds"] += 1
                stats["odt_high_at_init_cmd"] += int(in_init and odt != 0)
                continue
            if (r, c, w) == (1, 1, 0):           # ZQCL (init) / ZQCS
                stats["zq_cmds"] += 1
                stats["odt_high_at_init_cmd"] += int(in_init and odt != 0)
                continue
            if r == 0 or c == 1:
                continue
            stats["odt_low_at_rw"] += int(odt != odt_all)
            if w == 0:                           # WRITE
                stats["wr_cmds"] += 1
                stats["wr_phases"].add(p)
                stats["wr_en_misplaced"] += int(wen == 0)
            else:                                # READ
                stats["rd_cmds"] += 1
                stats["rd_phases"].add(p)
                stats["rd_en_misplaced"] += int(ren == 0)


# bank_cnt: the bank each engine fills. ADDR_MAP resets to ROW_MAJOR
# (bank_lsb = COL_WIDTH): byte address = {row, bank[2:0], col[9:0], byte[1:0]}
# on the 32-bit DQ, so a 4 KB-aligned base names the bank and 64 one-beat
# bursts (2 KB) stay inside one row of it.
_CNT_WR_BANK, _CNT_RD_BANK = 5, 2


def _bank_lanes(ctrl, d):
    """The eight per-bank lanes of SCHED_BANK_CNT_<d>0..1, then the lanes of
    <d>2..3 (banks 8..15, absent on an 8-bank build), by register and field
    NAME through the generated regmap."""
    lanes = []
    for r in range(4):
        reg = f"SCHED_BANK_CNT_{d}{r}"
        word = ctrl.regs.read(reg)
        lanes += [ctrl.regs.field(reg, f"b{k}", word=word) for k in range(4)]
    return lanes[:8], lanes[8:]


def _bank_cnt(drv, align, log):
    """Stall demand with a QUIESCING init restart (BANK_PICK fires no demand
    while init_done is low with CTRL.restart_quiesce_en set), start a write
    engine on one bank and a read engine on another, and read the counts back
    by name while nothing can issue: exactly the two known lanes are non-zero
    and stable across two reads. Then let init finish, wait for both engines,
    and the counts read 0 everywhere."""
    out = {}
    drv.check_build_id()
    drv.soft_reset()
    drv.ctrl.check_identity()
    drv.wait_init()
    drv.program_alignment(align)
    drv.sync_gen_config()
    beat = drv.axi_beat_bytes()
    out["idle_before"] = _bank_lanes(drv.ctrl, "WR"), _bank_lanes(drv.ctrl, "RD")
    # One CTRL word carries both fields: the core samples restart_quiesce_en
    # on the restart edge, so the pulse must not write it back to 0 (a bare
    # field write of init_force_restart zero-fills the rest of the register).
    drv.ctrl._wr("CTRL", restart_quiesce_en=1)
    drv.ctrl._wr("CTRL", restart_quiesce_en=1, init_force_restart=1)
    drv.ctrl._wr("CTRL", restart_quiesce_en=1, init_force_restart=0)
    for _ in range(50):
        if not drv.ctrl.init_done():
            break
    else:
        raise RuntimeError("init_done never dropped after the quiescing restart")
    common = dict(burst_len=1, txn_count=64, stride_0=beat, lfsr_seed=0x1234,
                  axi_size=beat.bit_length() - 1, axi_burst=AXI_BURST_INCR, gen=0)
    drv.program_wr_engine(start_addr=_CNT_WR_BANK << 12, **common)
    drv.program_rd_engine(start_addr=_CNT_RD_BANK << 12, **common)
    drv.go(wr_mask=0x1, rd_mask=0x1)
    out["stalled"] = [(_bank_lanes(drv.ctrl, "WR"), _bank_lanes(drv.ctrl, "RD"))
                      for _ in range(2)]
    out["init_done_while_stalled"] = drv.ctrl.init_done()
    drv.wait_init()
    drv.wait_gen("wr")
    drv.wait_gen("rd")
    out["idle_after"] = _bank_lanes(drv.ctrl, "WR"), _bank_lanes(drv.ctrl, "RD")
    log(f"[bank_cnt] {out}")
    return out


@cocotb.test(timeout_time=400, timeout_unit="ms")
async def cocotb_test_scoria_char_uart(dut):
    cell = os.environ["TEST_CELL"]
    txns, blen, addr = _CELLS[cell]
    seed = int(os.environ.get("SEED", "1"))
    h = UartSimHarness(dut, clk_period_ns=MC_NS, clks_per_bit=CLKS_PER_BIT,
                       idle_inputs={"phy_dfi_init_complete": 0,
                                    "phy_dfi_ctrlupd_ack": 0,
                                    "phy_dfi_phyupd_req": 0,
                                    "phy_dfi_phyupd_type": 0})
    chan = await h.start()
    slave, _mem = _k7ddrphy_bfm(dut, dut._log)
    stats = {"wr_cmds": 0, "rd_cmds": 0, "wr_en_misplaced": 0,
             "rd_en_misplaced": 0, "wr_phases": set(), "rd_phases": set(),
             "mrs_cmds": 0, "zq_cmds": 0, "odt_high_at_init_cmd": 0,
             "odt_low_at_rw": 0}
    cocotb.start_soon(_enable_contract(dut, stats))
    knobs = {**BOARD_KNOBS, **_KNOB_OVERRIDES.get(cell, {})}
    drv = GateCharDriver(bridge=h.make_bridge(), board=None, knobs=knobs)
    mutant = cell.startswith("mut_")
    align = dataclasses.replace(PHY, **_ALIGN_OVERRIDES.get(cell, {}))

    if cell == "bank_cnt":
        o = await bridge(lambda: _bank_cnt(drv, align, dut._log.info))()
        fails = []
        zero8 = [0] * 8
        for tag in ("idle_before", "idle_after"):
            (wl, wh), (rl, rh) = o[tag]
            if wl + wh + rl + rh != [0] * 32:
                fails.append(f"{tag}: counts not all 0: wr {wl}+{wh} rd {rl}+{rh}")
        if o["init_done_while_stalled"]:
            fails.append("init completed before the stalled reads: the counts "
                         "were not read while demand was held")
        (wl, wh), (rl, rh) = o["stalled"][0]
        if o["stalled"][0] != o["stalled"][1]:
            fails.append(f"counts moved while demand was held: {o['stalled']}")
        for d, lanes, hi, bank in (("WR", wl, wh, _CNT_WR_BANK), ("RD", rl, rh, _CNT_RD_BANK)):
            if hi != zero8:
                fails.append(f"{d}: lanes of banks 8..15 (not built) read {hi}")
            if not 1 <= lanes[bank] <= SCORIA_NUM_ENTRIES:
                fails.append(f"{d}: bank {bank} lane {lanes[bank]}, want 1..{SCORIA_NUM_ENTRIES}")
            if sum(lanes) != lanes[bank]:
                fails.append(f"{d}: entries outside bank {bank}: {lanes}")
        dut._log.info(f"BANK_CNT: stalled wr {wl} rd {rl}")
        assert not fails, "\n  ".join(fails)
        return

    def prog():
        try:
            return smoke(drv, txns=txns, burst_len=blen, seed=0x5EED0000 ^ seed,
                         start_addr=addr, alignment=align, log=dut._log.info)
        except TimeoutError as e:      # a mutant may also wedge an engine
            if not mutant:
                raise
            dut._log.info(f"MUTANT {cell}: timed out ({e})")
            return None

    r = await bridge(prog)()
    if mutant:
        if _MUT_KILLED_BY[cell] == "odt":
            killed = stats["odt_low_at_rw"] > 0
        else:
            killed = r is None or (not r.passed and (r.beats_mismatched > 0 or not r.crc[2]))
        dut._log.info(f"MUTANT {cell}: {'KILLED' if killed else 'SURVIVED'} "
                      f"by {_MUT_KILLED_BY[cell]}; PHY bus {stats}; "
                      f"{result_dict(r) if r is not None else 'timeout'}")
        assert killed, f"mutation {cell} was not detected: {stats} {result_dict(r) if r else ''}"
        # memory-controllers ISSUE-011: a mutant that corrupts the data must
        # also break the read CRC. Before the fix the reader hashed its own
        # expected stream, so all three data mutants reported a CRC "match"
        # with 30..64 of 64 beats wrong; this pins the CRC to the read data.
        if (_MUT_KILLED_BY[cell] == "data" and r is not None
                and r.beats_mismatched > 0 and r.crc[3]):
            assert not r.crc[2], (
                f"mutation {cell}: {r.beats_mismatched} beats mismatched but the "
                f"read CRC still matches (exp 0x{r.crc[0]:08X} act "
                f"0x{r.crc[1]:08X}) -- the CRC is blind to the read data")
        return
    res = result_dict(r)
    dut._log.info(f"SMOKE {cell}: {res}")
    dut._log.info(f"PHY bus: {stats}; MRS {[(c, b, hex(a)) for c, b, a in slave.mrs_log]}")

    fails = []
    if not r.passed:
        fails.append(f"smoke failed: {res}")
    want_align = {"rd_phase": PHY.rd_phase, "wr_phase": PHY.wr_phase,
                  "t_phy_wrlat": PHY.t_phy_wrlat, "t_rddata_en": PHY.t_rddata_en,
                  "cmd_delay": PHY.cmd_delay, "rddata_delay": PHY.rddata_delay}
    if {k: r.alignment.get(k) for k in want_align} != want_align:
        fails.append(f"alignment readback {r.alignment}")
    if drv.knob_readback != BOARD_KNOBS:
        fails.append(f"PHY_TIMING knob readback {drv.knob_readback} != {BOARD_KNOBS}")
    if len(slave.mrs_log) < 4:
        fails.append(f"only {len(slave.mrs_log)} MRS on the wire")
    nbursts = txns * blen * (AXI_DATA_WIDTH // 8) // (DRAM_BEAT_BYTES * DFI_RATE)
    if stats["wr_cmds"] < nbursts or stats["rd_cmds"] < nbursts:
        fails.append(f"expected >= {nbursts} WR and RD on the PHY bus: {stats}")
    if stats["wr_en_misplaced"] or stats["rd_en_misplaced"]:
        fails.append(f"data enable not in the command cycle: {stats}")
    if stats["mrs_cmds"] < 4 or stats["zq_cmds"] < 1:
        fails.append(f"init MRS / ZQCL not seen on the PHY bus: {stats}")
    if stats["odt_high_at_init_cmd"] or stats["odt_low_at_rw"]:
        fails.append(f"ODT wrong (high at an init command / low at a READ or "
                     f"WRITE): {stats}")
    if stats["wr_phases"] != {PHY.wr_phase} or stats["rd_phases"] != {PHY.rd_phase}:
        fails.append(f"commands on phases wr {stats['wr_phases']} rd "
                     f"{stats['rd_phases']}, want {PHY.wr_phase} / {PHY.rd_phase}")
    tx = chan.tx_bytes()
    if not tx.startswith((b"R ", b"W ")) or tx.count(b"\n") < 20:
        fails.append(f"UART stream does not look like the host protocol: {tx[:16]!r}")
    assert not fails, "\n  ".join(fails)


_GATE = ["smoke"]
_FUNC = _GATE + ["rows", "bank_cnt", "mut_wrdata0", "mut_rden1", "mut_wrlat1", "mut_odt0"]
_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
_PARAMS = {"GATE": _GATE, "FUNC": _FUNC, "FULL": _FUNC}.get(_LEVEL, _FUNC)


@pytest.mark.parametrize("cell", _PARAMS)
def test_scoria_char_uart(request, cell):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "scoria_char_uart_tb_top"
    test_name = f"test_scoria_char_uart_{cell}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/"
                       "dv/filelists/scoria_char_uart_tb_top.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_scoria_char_uart",
        sim_build=sim_build, simulator="verilator",
        parameters={"CLKS_PER_BIT": str(CLKS_PER_BIT), "CLK_HZ": str(CLK_HZ),
                    "AXI_DATA_WIDTH": str(AXI_DATA_WIDTH)},
        extra_env={"DUT": dut_name, "TEST_CELL": cell, "TEST_LEVEL": _LEVEL,
                   "COCOTB_LOG_LEVEL": "INFO",
                   "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", FIELD_COMBO_VLT,
                      "-Wno-UNUSED", "-Wno-UNDRIVEN", "-Wno-CASEINCOMPLETE",
                      "-Wno-SELRANGE", "-Wno-DECLFILENAME", "-Wno-UNUSEDSIGNAL",
                      "-Wno-VARHIDDEN", "-Wno-CASEOVERLAP", "-Wno-MODDUP",
                      "-Wno-PINMISSING"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True, timescale="1ns/1ps")
