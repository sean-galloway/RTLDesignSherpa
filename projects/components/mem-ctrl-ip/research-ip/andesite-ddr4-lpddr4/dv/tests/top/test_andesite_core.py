# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""andesite_core: AXI in, DFI 4.0 out, data through the whole datapath.

The four-test suite carried from `test_scoria_core.py`:
  init_then_write_read_roundtrip
  write_lands_where_the_dram_thinks_it_lives
  read_returns_preloaded_data
  several_banks_round_trip
  tinit3_is_twice_t_init_wait
      memory-controllers BUG-032: INIT_TIMING0.t_init_wait = 200, so tINIT3
      (RESET# high to CKE high) is 400 MC cycles, more than an 8-bit field
      holds. CKE must rise no earlier than 400 cycles after RESET#, and within
      the DFI plane's CKE crossing of it.
  odt_static_follows_init_done
      memory-controllers BUG-031, diorite_core's static ODT: dfi_odt_o is low
      on every rank until init_done, high from init_done (within the
      dfi_clk synchronizer) while odt_static_i is 1, through every cycle of a
      write's dfi_wrdata_en; odt_static_i 0 takes it low on every rank,
      through a write too, and 1 brings it back.

Run at the andesite DDR4 design point -- row 14 / col 10 / 16 flat banks {BG, BA} / BL8 /
DFI_RATE 2 -- because the framework's MemoryModel is sparse enough to take it.
"""

import os
import random
import sys

import cocotb
import pytest
from cocotb.triggers import RisingEdge
from cocotb_test.simulator import run

from CocoTBFramework.components.dfi.dfi_packet import DRAMCommand
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.andesite_core_tb import (  # noqa: E402
    AndesiteCoreTB, ddr4_bank_probe, ddr4_init_image_errors,
    ddr4_init_mrs_errors, odt_over_writes, watch_power_up_pins,
)
from tbclasses.andesite_dram_configs import dram_config  # noqa: E402

# 16 flat banks {BG, BA} = 4 bank groups x 4 banks: the only geometry
# andesite_core builds (g_bad_geo; memory-controllers BUG-026)
ROW_WIDTH, COL_WIDTH, NUM_BANKS, NUM_BG = 14, 10, 16, 4
DRAM_BEAT_WIDTH = int(os.environ.get("ANDESITE_DRAM_BEAT_WIDTH", "64"))
DRAM_DEVICE_WIDTH = int(os.environ.get("ANDESITE_DRAM_DEVICE_WIDTH", "64"))
_SPACING, _PROG, _META = dram_config()
DFI_RATE, DRAM_BL = _META['dfi_rate'], _META['dram_bl']   # 1:4, the HAS design point

BEAT_BYTES = (DRAM_BEAT_WIDTH * DFI_RATE) // 8
# tinit3_is_twice_t_init_wait: t_init_wait 200 -> tINIT3 400 (> 255, the
# 8-bit INIT_TIMING1.t_rp_wait the sequencer took before BUG-032)
TINIT3_T_INIT_WAIT = 200
# CKE reaches the pins through mc_dfi_4p0_plane's command crossing, RESET#
# straight from the sequencer: the slack the RESET#-to-CKE spacing may carry
# above tINIT3 (the sequencer's own +1 and the crossing)
CKE_PATH_SLACK = 16
# tzqinit_holds_on_the_wire: JESD79-4 tZQinit, 1024 CK
TZQINIT_MC = 1024 // DFI_RATE
_TB_KW = {"tinit3_is_twice_t_init_wait": {"t_init_wait": TINIT3_T_INIT_WAIT},
          "tzqinit_holds_on_the_wire": {"t_zqinit_wait": TZQINIT_MC}}
_INIT_CYCLES = {"tinit3_is_twice_t_init_wait": 4000}
# ODT reaches the pins through a 3-flop dfi_clk synchronizer (diorite_core's
# g_odt_sync): the cycles a change of init_done / odt_static_i may take
ODT_SYNC_SLACK = 8


def _pattern(seed, nbytes=BEAT_BYTES):
    rng = random.Random(seed)
    return int.from_bytes(bytes(rng.randrange(256) for _ in range(nbytes)),
                          "little")


@cocotb.test(timeout_time=200, timeout_unit="ms")
async def cocotb_test_andesite_core(dut):
    tt = os.environ.get("TEST_TYPE", "init_then_write_read_roundtrip")
    tb = AndesiteCoreTB(dut, row_width=ROW_WIDTH, col_width=COL_WIDTH,
                        num_banks=NUM_BANKS, num_bg=NUM_BG,
                        dram_beat_width=DRAM_BEAT_WIDTH,
                        dram_device_width=DRAM_DEVICE_WIDTH,
                        **_TB_KW.get(tt, {}))
    await tb.start()
    init_cycles = _INIT_CYCLES.get(tt, 600)
    pins = cocotb.start_soon(watch_power_up_pins(dut, dut.aclk,
                                                 max_cycles=init_cycles + 200))
    fails = []

    def chk(c, m):
        if not c:
            fails.append(m); tb.log.error(m)

    early, first_seen = None, {}

    async def watch_first():
        # both commands through one observer: its sampling delay cancels
        cycle = 0
        while "ACT" not in first_seen:
            await RisingEdge(dut.dfi_clk)
            cycle += 1
            for name in ("ZQCL", "ACT"):
                if (name not in first_seen
                        and tb.dfi_slave.cmd_counts.get(DRAMCommand[name], 0)):
                    first_seen[name] = cycle

    if tt == "tzqinit_holds_on_the_wire":
        # queued before init_done, so the first ACT goes out at once
        cocotb.start_soon(watch_first())
        early = cocotb.start_soon(tb.axi_wr.single_write(0x0001_0000, _pattern(5)))
    ok = await tb.complete_init(max_cycles=init_cycles)
    chk(ok, "init never completed, so nothing below it can be measured")
    if not ok:
        assert not fails, "\n  ".join(fails)
    # Every cell: the init MRS stream as a DDR4 device decodes it. The mode
    # register is {BG0, BA1, BA0} with BG1 = 0, so a geometry whose bank
    # group is not the flat bank's upper two bits lands the images on the
    # wrong registers (memory-controllers BUG-026).
    # init_done rises at the controller's issue time; with this bench's short
    # init waits (t_mod 4, t_zqinit 4) the last MRS can still be in the
    # command release line (CMD_DELAY) and the DFI plane. Give the wire a
    # bounded 64 cycles to show the seven, then judge whatever is there.
    for _ in range(64):
        if len(getattr(tb.dfi_slave, "mrs_wire", [])) >= 7:
            break
        await RisingEdge(dut.aclk)
    mrs_wire = getattr(tb.dfi_slave, "mrs_wire", [])
    for e in ddr4_init_mrs_errors(mrs_wire):
        chk(False, e)
    # ... and the VALUES it carries: each register's image, MR0 with DLL
    # reset, MR5 with the data mask on (the controller pads with zero-strobe
    # beats: BUG-027) and no DBI (not implemented: BUG-028).
    for e in ddr4_init_image_errors(mrs_wire, tb.mr):
        chk(False, e)

    if tt == "init_then_write_read_roundtrip":
        addr = 0x0001_0000
        data = _pattern(1)
        await tb.axi_wr.single_write(addr, data)
        got = await tb.axi_rd.single_read(addr)
        chk(got == data,
            f"round trip at 0x{addr:X}: wrote 0x{data:032X}, read "
            f"0x{got:032X}.")
        acts, cols = tb.stat('stat_act_o'), tb.stat('stat_page_hit_o')
        tb.log.info(f"counters after one round trip: ACT={acts} "
                    f"columns={cols} PRE={tb.stat('stat_pre_o')} "
                    f"REF={tb.stat('stat_ref_o')}")
        chk(acts >= 1,
            f"stat_act is {acts}: the DRAM was never activated")
        chk(cols >= 2,
            f"stat_page_hit is {cols}, expected at least 2 column commands")

    elif tt == "write_lands_where_the_dram_thinks_it_lives":
        for i, addr in enumerate((0x0000_0000, 0x0000_1000, 0x0000_8000,
                                  0x0002_4000, 0x0010_0010)):
            addr &= ~(BEAT_BYTES - 1)
            data = _pattern(100 + i)
            await tb.axi_wr.single_write(addr, data)
            for _ in range(40):
                await RisingEdge(dut.aclk)
            want = data.to_bytes(BEAT_BYTES, "little")
            got = tb.peek_memory(addr, BEAT_BYTES)
            rank, bank, row, col = tb.decode(addr)
            chk(got == want,
                f"0x{addr:08X} should decode to bank {bank} row 0x{row:X} col "
                f"0x{col:X} and hold {want.hex()}; the DRAM model holds "
                f"{got.hex()} there.")

    elif tt == "bank_group_and_bank_address_do_not_alias":
        # Two addresses that differ only in the bank-group bits, two that
        # differ only in the bank-address bits: all four hold their own data,
        # and each sits where a DDR4 device keeps it, by the BG / BA pins
        # (memory-controllers BUG-026: at 8 banks with a separate BG field the
        # record intakes dropped the bank group and the BG pair aliased).
        async def _settle():
            for _ in range(80):
                await RisingEdge(dut.aclk)
        for e in await ddr4_bank_probe(
                tb.axi_wr.single_write, tb.axi_rd.single_read, tb.peek_device,
                _settle, col_width=COL_WIDTH,
                device_bytes=DRAM_DEVICE_WIDTH // 8, beat_bytes=BEAT_BYTES):
            chk(False, e)

    elif tt == "read_returns_preloaded_data":
        addr = 0x0004_0000
        want = _pattern(7).to_bytes(BEAT_BYTES, "little")
        tb.preload_memory(addr, want)
        got = await tb.axi_rd.single_read(addr)
        chk(got.to_bytes(BEAT_BYTES, "little") == want,
            f"preloaded {want.hex()} at 0x{addr:X} and AXI read back "
            f"{got.to_bytes(BEAT_BYTES, 'little').hex()}")

    elif tt == "several_banks_round_trip":
        page = (1 << COL_WIDTH) * BEAT_BYTES // DFI_RATE
        wrote = {}
        for b in range(NUM_BANKS):
            addr = (b << COL_WIDTH) * (DRAM_BEAT_WIDTH // 8)
            addr &= ~(BEAT_BYTES - 1)
            wrote[addr] = _pattern(200 + b)
            await tb.axi_wr.single_write(addr, wrote[addr])
        for addr, data in wrote.items():
            got = await tb.axi_rd.single_read(addr)
            _, bank, row, col = tb.decode(addr)
            chk(got == data,
                f"bank {bank} (0x{addr:08X}): wrote 0x{data:032X}, read "
                f"0x{got:032X}")
        tb.log.info(f"crossed {len(wrote)} banks, page {page} B")
    elif tt == "multi_burst_records_land_and_read_back":
        # One AR / AW is ONE record in the store, however many DRAM bursts it
        # spans (mc_store_cam): the slot stays live until its last burst
        # issues. Every case here is a shape the single-beat cases above
        # cannot reach -- several bursts in a record, a start and an end that
        # are not on a DRAM-burst boundary (the plane pads the burst, and the
        # padding must not write), and a record that crosses a page and is
        # split into chunks. Checked two ways: the DRAM model holds exactly
        # the written beats with the background untouched around them, and an
        # AXI read of the whole window returns the same bytes.
        burst_beats = max(1, DRAM_BL // DFI_RATE)      # AXI beats per DRAM burst
        page_bytes = (1 << COL_WIDTH) * (DRAM_DEVICE_WIDTH // 8)
        base = 4 * page_bytes
        cases = [                       # (first beat, beats)
            (0, 4 * burst_beats),                       # four whole bursts
            (4 * burst_beats + 1, burst_beats + 2),     # ragged start and end
            (7 * burst_beats + 1, 2),                   # inside one burst
            (8 * burst_beats + burst_beats - 1, 2),     # across a burst boundary
        ]
        # ... and one that runs off the end of the page into the next one
        page_beats = page_bytes // BEAT_BYTES
        cases.append((page_beats - burst_beats - 1, 2 * burst_beats + 2))
        win_beats = page_beats + 2 * burst_beats
        rng = random.Random(4242)
        bg = bytes(rng.randrange(256) for _ in range(win_beats * BEAT_BYTES))
        tb.preload_memory(base, bg)
        want = bytearray(bg)
        for i, (first, beats) in enumerate(cases):
            data = [_pattern(300 + 16 * i + k) for k in range(beats)]
            await tb.axi_wr.write_transaction(base + first * BEAT_BYTES, data,
                                              burst_len=beats, id=i)
            for k, d in enumerate(data):
                o = (first + k) * BEAT_BYTES
                want[o:o + BEAT_BYTES] = d.to_bytes(BEAT_BYTES, "little")
        for _ in range(200):
            await RisingEdge(dut.aclk)
        got = tb.peek_memory(base, len(want))
        bad = [o // BEAT_BYTES for o in range(0, len(want), BEAT_BYTES)
               if got[o:o + BEAT_BYTES] != bytes(want[o:o + BEAT_BYTES])]
        chk(not bad,
            f"DRAM model differs from the written image at beats {bad[:16]}"
            f"{' ...' if len(bad) > 16 else ''} of the window at 0x{base:X} "
            f"(cases, first beat / beats: {cases})")
        # read the window back in bursts that do not line up with the writes
        rd_len = 3 * burst_beats + 1
        beat = 0
        while beat < win_beats:
            n = min(rd_len, win_beats - beat)
            rdata = await tb.axi_rd.read_transaction(base + beat * BEAT_BYTES,
                                                     burst_len=n, id=beat & 0xF)
            chk(len(rdata) == n, f"read of {n} beats at beat {beat} returned "
                                 f"{len(rdata)}")
            for k, d in enumerate(rdata):
                o = (beat + k) * BEAT_BYTES
                w = int.from_bytes(want[o:o + BEAT_BYTES], "little")
                chk(d == w, f"beat {beat + k} of the window: read 0x{d:032X}, "
                            f"expected 0x{w:032X}")
            beat += n

    elif tt == "concurrent_ids_across_banks":
        # Records of several AXI ids in flight at once, in both directions:
        # more writes than the store has slots (NUM_ENTRIES), then all the
        # reads at once. The read return is a FIFO in issue order, so R
        # interleaves ids; each id's own bursts must come back in its AR
        # order, which the per-transaction data compare pins.
        burst_beats = max(1, DRAM_BL // DFI_RATE)
        page_bytes = (1 << COL_WIDTH) * (DRAM_DEVICE_WIDTH // 8)
        rng = random.Random(777)
        txns = []
        for j in range(24):
            bank = j % NUM_BANKS
            beats = rng.choice((1, 2, burst_beats, burst_beats + 1,
                                3 * burst_beats))
            first = (j // NUM_BANKS) * 4 * burst_beats + rng.randrange(burst_beats)
            addr = bank * page_bytes + first * BEAT_BYTES
            data = [rng.getrandbits(8 * BEAT_BYTES) for _ in range(beats)]
            txns.append((addr, data, j % 8))
        wrs = [cocotb.start_soon(tb.axi_wr.write_transaction(
                   a, d, burst_len=len(d), id=i)) for a, d, i in txns]
        for t in wrs:
            await t
        rds = [cocotb.start_soon(tb.axi_rd.read_transaction(
                   a, burst_len=len(d), id=i)) for a, d, i in txns]
        for (a, d, i), t in zip(txns, rds):
            got = await t
            chk(list(got) == d,
                f"id {i} at 0x{a:08X} ({len(d)} beats): read "
                f"{[hex(x) for x in got]}, wrote {[hex(x) for x in d]}")
        acts = tb.stat('stat_act_o')
        chk(acts >= NUM_BANKS,
            f"stat_act is {acts} after traffic on all {NUM_BANKS} banks")
    elif tt == "tzqinit_holds_on_the_wire":
        # memory-controllers BUG-040: the ZQCL spends the release delay in the
        # scheduler, the first ACT does not
        for _ in range(200):
            await RisingEdge(dut.dfi_clk)
            if "ACT" in first_seen:
                break
        chk({"ZQCL", "ACT"} <= set(first_seen),
            f"saw only {first_seen} on the wire: nothing was tested")
        gap = first_seen.get("ACT", 0) - first_seen.get("ZQCL", 0)
        tb.log.info(f"ZQINIT CHECK: first ACT {gap} cycles after the ZQCL on the "
                    f"wire, tZQinit {TZQINIT_MC}")
        chk(gap >= TZQINIT_MC,
            f"first ACT {gap} cycles after the ZQCL on the wire, tZQinit is {TZQINIT_MC}")
        await early
    elif tt == "tinit3_is_twice_t_init_wait":
        ev = await pins
        tinit3 = 2 * TINIT3_T_INIT_WAIT
        rr, cr = ev.get("reset_n_rise"), ev.get("cke_rise")
        chk(ev["reset_n_initial"] == 0 and ev["cke_initial"] == 0,
            f"RESET#/CKE must start low, saw {ev['reset_n_initial']}/"
            f"{ev['cke_initial']}")
        chk(rr is not None and cr is not None,
            f"RESET# rise {rr}, CKE rise {cr}: one of them never rose")
        if rr is not None and cr is not None:
            gap = cr - rr
            tb.log.info(f"RESET# rose at {rr}, CKE at {cr}: {gap} MC cycles, "
                        f"tINIT3 = 2 x t_init_wait = {tinit3}")
            chk(tinit3 <= gap <= tinit3 + CKE_PATH_SLACK,
                f"RESET# high to CKE high is {gap} MC cycles; t_init_wait "
                f"{TINIT3_T_INIT_WAIT} programs tINIT3 = {tinit3} (BUG-032), so "
                f"the gap must be in [{tinit3}, {tinit3 + CKE_PATH_SLACK}]")
    elif tt == "odt_static_follows_init_done":
        ev = await pins
        nr = len(dut.phy_dfi_odt)
        dr, orr = ev.get("init_done_rise"), ev.get("odt_rise")
        chk(ev["odt_before_init_done"] == 0,
            f"DFI ODT was high on {ev['odt_before_init_done']} cycles before "
            f"init_done: it must stay low through power-up and the init MRS")
        chk(dr is not None and orr is not None and dr <= orr <= dr + ODT_SYNC_SLACK,
            f"init_done rose at {dr}, DFI ODT at {orr}: with odt_static 1 ODT "
            f"must rise within {ODT_SYNC_SLACK} cycles of init_done (BUG-031)")
        addr = 0x0002_0000

        async def wr(a, seed):
            await tb.axi_wr.single_write(a, _pattern(seed))
        on = await odt_over_writes(dut, dut.dfi_clk, lambda: wr(addr, 11), want=1)
        tb.log.info(f"odt_static 1: {on}")
        chk(on["wrdata_en"] > 0, "the write never raised dfi_wrdata_en")
        chk(on["odt_wrong_any"] == 0,
            f"odt_static 1 after init: DFI ODT was not high on all {nr} rank(s) "
            f"on {on['odt_wrong_any']} cycles, {on['odt_wrong']} of the "
            f"{on['wrdata_en']} write-data cycles among them")
        dut.odt_static_i.value = 0
        for _ in range(ODT_SYNC_SLACK):
            await RisingEdge(dut.dfi_clk)
        off = await odt_over_writes(dut, dut.dfi_clk, lambda: wr(addr + 0x40, 12),
                                    want=0)
        tb.log.info(f"odt_static 0: {off}")
        chk(off["wrdata_en"] > 0, "the write never raised dfi_wrdata_en")
        chk(off["odt_wrong_any"] == 0,
            f"odt_static 0: DFI ODT was high on {off['odt_wrong_any']} cycles, "
            f"{off['odt_wrong']} of the {off['wrdata_en']} write-data cycles")
        dut.odt_static_i.value = 1
        for _ in range(ODT_SYNC_SLACK):
            await RisingEdge(dut.dfi_clk)
        chk(int(dut.phy_dfi_odt.value) == (1 << nr) - 1,
            f"odt_static back to 1: DFI ODT reads {int(dut.phy_dfi_odt.value):b}")
        got = await tb.axi_rd.single_read(addr)
        chk(got == _pattern(11), f"read back 0x{got:X} at 0x{addr:X}, wrote "
                                 f"0x{_pattern(11):X}")
    else:
        raise ValueError(f"Unknown TEST_TYPE: {tt}")

    for _ in range(20):
        await RisingEdge(dut.aclk)
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails)


_GATE = ["init_then_write_read_roundtrip",
         "write_lands_where_the_dram_thinks_it_lives"]
_FUNC = _GATE + ["bank_group_and_bank_address_do_not_alias",
                 "read_returns_preloaded_data", "several_banks_round_trip",
                 "multi_burst_records_land_and_read_back",
                 "concurrent_ids_across_banks",
                 "tinit3_is_twice_t_init_wait",
                 "odt_static_follows_init_done",
                 "tzqinit_holds_on_the_wire"]
_TEST_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL")
               or "FUNC").upper()
_PARAMS = {"GATE": _GATE, "FUNC": _FUNC, "FULL": _FUNC}.get(_TEST_LEVEL, _FUNC)


@pytest.mark.parametrize("test_type", _PARAMS)
def test_andesite_core(request, test_type):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "andesite_core_tb"
    test_name = f"test_andesite_core_{test_type}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/"
                       "dv/filelists/andesite_core_tb.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True); os.makedirs(log_dir, exist_ok=True)
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_andesite_core",
        sim_build=sim_build, simulator="verilator",
        parameters={"ROW_WIDTH": str(ROW_WIDTH), "COL_WIDTH": str(COL_WIDTH),
                    "NUM_BANKS": str(NUM_BANKS), "NUM_BG": "4",
                    "ADDR_WIDTH": "18",
                    "DRAM_BEAT_WIDTH": str(DRAM_BEAT_WIDTH),
                    "DRAM_DEVICE_WIDTH": str(DRAM_DEVICE_WIDTH),
                    "DFI_RATE": str(DFI_RATE), "DRAM_BL": str(DRAM_BL),
                    # the scheduler-side JEDEC scoreboard audits the issued
                    # stream and $fatal's on a violation (REFab into an open
                    # row, tRFC, the two DQ turnarounds -- the windows the
                    # core passes down). The spacing, not the CSR value.
                    "CMD_HISTORY_EN": "1",
                    "HIST_T_RFC_CORE": str(_SPACING['tRFC']),
                    "HIST_T_RTW_CORE": str(_SPACING['tRTW']),
                    "HIST_T_WTR_CORE": str(_SPACING['tWTR'])},
        extra_env={"DUT": dut_name, "TEST_TYPE": test_type,
                   "TEST_LEVEL": _TEST_LEVEL, "COCOTB_LOG_LEVEL": "INFO",
                   "SEED": os.environ.get('SEED', str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE":
                       os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--assert",
                      "--public-flat-rw"],
        keep_files=True, timescale="1ns/1ps")
