# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""gabbro_top_geared with GABBRO_PERF_CNT = 1: the PERF_* counters
(mc_perf_counters) against what the testbench measures on its own.

Board point: host AXI 256 (no width converter), DFI_CDC_EN 0, the row lane on
(SCHED_POLICY.dual_issue, row_phase 0 beside rd 2 / wr 3). The reference is
common-ip/dv/tbclasses/mc_perf_model.PerfProbe: commands decoded from the DFI
pins, AR / R handshakes at the core's port, the snap pulse as it reaches the
core.

Every window edge is a snap taken on a quiet controller: the probe waits until
the DFI pins have been idle for QUIET cycles (pulsing refi_reload_i, the test
port, so a refresh cannot land on the edge), snaps, and the check then asserts
no command fell within 48 cycles of the snap. So the pins and the scheduler's
command stream agree on which window a command belongs to.

  built     PERF_INFO.built reads 1
  serial    static open page; reads issued ONE AT A TIME over a few rows of
            each bank, so hits, empties and conflicts all occur. Every counter
            == the probe's window; the row outcome == the probe's row model
            (the first command that acts for each read, from the pins).
  mixed     hybrid page policy (the reset), refresh on, WRITES IN FLIGHT
            (so the command release delay is live): the core TB's
            write / mixed / read-back traffic, eight ids outstanding, then a
            storm of 64 four-beat read bursts on 16 ids (AR back-pressure,
            first R before RLAST). Every counter == the probe's window;
            hit / empty / conflict == the probe's row model replayed from the
            scheduler's pick stream (itself checked against the DFI pins). Every
            counter == the probe's window (commands, AR stall, occupancy sum
            and max, latency sum and count); hit + empty + conflict == RD.
  idle      a snap right after the last: every counter reads 0 except cycles
            (the snap-to-snap distance), so the snap cleared the live counters.

Pattern B: cocotb_test_* functions, pytest wrappers launch them.
"""

import json
import os
import random
import sys

import cocotb
import pytest
from cocotb.triggers import RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)
_COMMON_TB = os.path.abspath(os.path.join(_DV_DIR, "../../../common-ip/dv/tbclasses"))
if _COMMON_TB not in sys.path:
    sys.path.insert(0, _COMMON_TB)

from tbclasses.gabbro_top_tb import GabbroTopTB  # noqa: E402
from mc_perf_model import PerfProbe, read_perf  # noqa: E402
from mc_age_perf_model import AGE_KEYS, AGE_REGS, AgePerfProbe, read_age_perf  # noqa: E402

ROW_WIDTH, COL_WIDTH, NUM_BANKS = 15, 10, 8
DFI_RATE, DRAM_BL = 4, 8
DRAM_BEAT_WIDTH, DRAM_DEVICE_WIDTH = 64, 32
HOST = 256
QUIET = 300            # idle DFI cycles before a snap (page timeouts drain)
_KNOBS = {"dual_issue": 1, "rd_phase": 2, "wr_phase": 3, "row_phase": 0}
_COUNTERS = ("cycles", "cmd_rd", "cmd_rda", "cmd_wr", "cmd_wra", "cmd_act",
             "cmd_pre", "ar_stall", "rdq_occ_sum", "rdq_occ_max",
             "rd_lat_sum", "rd_lat_cnt")


async def _quiet_snap(tb, csr, probe, chk, what):
    """Wait for QUIET idle DFI cycles (re-arming the refresh interval while
    waiting), snap, and return the snap cycle."""
    d = tb.dut
    for _ in range(40):
        d.refi_reload_i.value = 1
        await RisingEdge(d.aclk)
        d.refi_reload_i.value = 0
        n0, t0 = len(probe.wire), probe.cycle
        while probe.cycle - t0 < QUIET and len(probe.wire) == n0:
            await RisingEdge(d.aclk)
        if len(probe.wire) == n0:
            break
    else:
        chk(False, f"{what}: the DFI pins never went quiet for {QUIET} cycles")
    nsnap = len(probe.snaps)
    await csr.write("PERF_CTRL", snap=1)
    for _ in range(4):
        await RisingEdge(d.aclk)
    chk(len(probe.snaps) == nsnap + 1,
        f"{what}: PERF_CTRL.snap reached the core {len(probe.snaps) - nsnap} times")
    return probe.snaps[-1]


def _compare(chk, log, what, got, exp, keys):
    for k in keys:
        chk(got[k] == exp[k], f"{what}: PERF {k} = {got[k]}, testbench measured {exp[k]}")
    log.info(f"PERF {what}: " + ", ".join(f"{k} {got[k]}/{exp[k]}" for k in keys))


@cocotb.test(timeout_time=120, timeout_unit="sec")
async def cocotb_test_gabbro_top_perf(dut):
    seed = int(os.environ.get("SEED", "1"))
    tb = GabbroTopTB(dut, host_width=HOST, row_width=ROW_WIDTH, col_width=COL_WIDTH,
                     num_banks=NUM_BANKS, dram_beat_width=DRAM_BEAT_WIDTH,
                     dram_device_width=DRAM_DEVICE_WIDTH, dfi_rate=DFI_RATE,
                     dram_bl=DRAM_BL, overrides=dict(_KNOBS))
    fails = []

    def chk(c, m):
        if not c:
            fails.append(m)
            tb.log.error(m)

    tb.log.info(f"perf cell seed {seed}")
    await tb.start()
    csr = tb.attach_csr()
    rfails, nregs, nbits = await csr.check_reset_values()
    tb.log.info(f"RESET CHECK: {nregs} registers, {nbits} bits, {len(rfails)} mismatches")
    for m in rfails:
        chk(False, m)
    mr = {i: csr.field_default(f"MR{i}", "VAL") for i in range(4)}
    await tb.program_csrs(mr)
    assert await tb.complete_init(), "init never completed"

    core = dut.u_top.u_core
    probe = PerfProbe(dut.aclk, core, dut.dfi_clk,
                      {"cs_n": dut.phy_dfi_cs_n, "ras_n": dut.phy_dfi_ras_n,
                       "cas_n": dut.phy_dfi_cas_n, "we_n": dut.phy_dfi_we_n,
                       "bank": dut.phy_dfi_bank, "address": dut.phy_dfi_address},
                      dfi_rate=DFI_RATE, row_width=ROW_WIDTH, num_banks=NUM_BANKS)
    probe.watch_pick(core.u_sched_plane,
                      {"valid": core.g_fifo_store.u_fifo_store.u_store.w_ar_fire,
                       "bank": core.g_fifo_store.u_fifo_store.u_store.w_ars_bank,
                       "row": core.g_fifo_store.u_fifo_store.u_store.w_ars_row})
    if os.environ.get("PERF_DEBUG"):    # diagnostics only, never a reference
        probe.watch_rtl_classes(core.g_perf.u_perf)
    probe.start()

    chk(await csr.read_field("PERF_INFO", "built") == 1, "PERF_INFO.built reads 0")
    # the pool-age and queue-depth counters (mc_age_perf_counters; granite
    # MC-058, ported 2026-12-26) ride the same snap; their reference is the
    # store-side probe run through the block's contract
    for reg in AGE_REGS.values():
        chk(await csr.read(reg) == 0, f"{reg} reads nonzero at reset")
    age = AgePerfProbe(dut.aclk, core.g_fifo_store.u_fifo_store.u_store, core.perf_snap_i,
                       core.perf_qd_wr_thresh_i, core.perf_qd_rd_thresh_i)

    async def age_window(what, got):
        """PERF_AGE_* / PERF_QDEPTH_* against the probe's shadow of the same snap."""
        agot = await read_age_perf(csr)
        _compare(chk, tb.log, f"{what} age", agot, age.model.shadow, AGE_KEYS)
        cols = got["cmd_rd"] + got["cmd_wr"]
        chk(agot["ret"] == cols, f"{what}: {agot['ret']} retirements for {cols} RD + WR columns")
        return agot
    rng = random.Random(seed)

    # ---- serial: static open page, one read at a time --------------------
    await csr.write("PAGE_POLICY_CFG", policy_mode=1)
    s0 = await _quiet_snap(tb, csr, probe, chk, "serial start")
    await read_perf(csr)                         # the pre-window: discard
    rows = {b: rng.sample(range(1 << ROW_WIDTH), 3) for b in range(NUM_BANKS)}
    beat_cols = (HOST // 8) // (DRAM_DEVICE_WIDTH // 8)
    reads = []
    for i in range(96):
        b = rng.randrange(4) if i % 3 else rng.randrange(NUM_BANKS)
        row = rng.choice(rows[b])
        col = rng.randrange(0, 1 << COL_WIDTH, beat_cols)
        addr = ((((row << 3) | b) << COL_WIDTH) | col) * (DRAM_DEVICE_WIDTH // 8)
        n_ar = len(probe.ar)
        dut.refi_reload_i.value = 1          # no refresh inside a serial read
        await RisingEdge(dut.aclk)
        dut.refi_reload_i.value = 0
        await tb._read(i % 8, addr)
        chk(len(probe.ar) == n_ar + 1, f"serial read {i}: {len(probe.ar) - n_ar} ARs")
        reads.append((probe.ar[n_ar][0], b, row))
    s1 = await _quiet_snap(tb, csr, probe, chk, "serial end")
    got = await read_perf(csr)
    exp = probe.expected(s0, s1)
    cls = probe.row_classes(reads, s0, s1)
    _compare(chk, tb.log, "serial", got, exp, _COUNTERS)
    agot = await age_window("serial", got)
    chk(agot["ret"] > 0 and agot["cyc_any0"] > 0, f"serial: the age counters never moved {agot}")
    _compare(chk, tb.log, "serial rows", got, cls,
             ("row_hit", "row_empty", "row_conflict"))
    chk(cls["unclassified"] == 0, f"serial: {cls['unclassified']} reads the row model "
                                  f"could not classify")
    chk(all(cls[k] > 0 for k in ("row_hit", "row_empty", "row_conflict")),
        f"serial: not every row outcome occurred {cls}")
    chk(got["cmd_rd"] == len(reads), f"serial: {got['cmd_rd']} RD for {len(reads)} reads")

    # ---- mixed: hybrid paging, refresh on, eight ids outstanding ---------
    await csr.write("PAGE_POLICY_CFG", policy_mode=4)
    s1 = await _quiet_snap(tb, csr, probe, chk, "mixed start")
    await read_perf(csr)
    tfails, st = await tb.run_traffic(160, seed)
    fails.extend(tfails)
    # then a read storm: 64 four-beat bursts on 16 ids at once, more than the
    # return ring's tickets, so AR back-pressures and first R != last R
    storm_addrs = tb.make_addresses(rng, 64)
    storm = [cocotb.start_soon(tb.axi_rd.read_transaction(
                 a & ~0x7F, burst_len=4, id=j % 16))
             for j, a in enumerate(storm_addrs)]
    for t in storm:
        await t
    s2 = await _quiet_snap(tb, csr, probe, chk, "mixed end")
    got = await read_perf(csr)
    exp = probe.expected(s1, s2)
    _compare(chk, tb.log, "mixed", got, exp, _COUNTERS)
    await age_window("mixed", got)
    rows_sum = got["row_hit"] + got["row_empty"] + got["row_conflict"]
    chk(rows_sum == got["cmd_rd"],
        f"mixed: hit + empty + conflict = {rows_sum}, RD = {got['cmd_rd']}")
    # writes in flight: the release delay holds commands CMD_DELAY cycles past
    # their pick, so the row outcome must be the PICK's (memory-controllers
    # MC-042 review HIGH-1). The model replays the pick stream, which is tied
    # to the pins first.
    for m in probe.check_pick_vs_pins(s1, s2):
        chk(False, f"mixed: {m}")
    _compare(chk, tb.log, "mixed rows", got, probe.row_classes_pick(s1, s2),
             ("row_hit", "row_empty", "row_conflict"))
    if os.environ.get("PERF_DEBUG"):
        for d in probe.class_diff(s1, s2):
            tb.log.info(f"PERF_DEBUG {d}")
    chk(st["mismatch"] == 0, f"mixed traffic: {st['mismatch']} data mismatches")
    chk(got["ar_stall"] > 0 and got["rdq_occ_max"] > 1
        and got["rd_lat_sum"] < got["rdq_occ_sum"],
        f"mixed: no back-pressure, no concurrency or no multi-beat bursts "
        f"to measure: {got}")
    tb.log.info(f"PERF mixed rows: hit {got['row_hit']} empty {got['row_empty']} "
                f"conflict {got['row_conflict']}; traffic {st}")

    # ---- idle: a second snap with nothing between -------------------------
    for _ in range(50):
        await RisingEdge(dut.aclk)
    await csr.write("PERF_CTRL", snap=1)
    for _ in range(4):
        await RisingEdge(dut.aclk)
    s3 = probe.snaps[-1]
    got = await read_perf(csr)
    chk(got["cycles"] == s3 - s2, f"idle: cycles {got['cycles']}, snaps {s3 - s2} apart")
    nonzero = {k: v for k, v in got.items() if k != "cycles" and v}
    chk(not nonzero, f"idle: counters not cleared by the snap: {nonzero}")
    anz = {k: v for k, v in (await read_age_perf(csr)).items() if v}
    chk(not anz, f"idle: age counters not cleared by the snap: {anz}")
    chk(age.max_pops == 1, f"{age.max_pops} bank queues popped in one cycle: a retirement "
                           f"is one column (the age strobe is one bit)")
    for s in (s0, s1, s2, s3):
        near = probe.quiet_around(s)
        chk(not near, f"command within 48 cycles of the snap at {s}: {near[:3]}")
    tb.log.info(f"PERF idle: cycles {got['cycles']}, every other counter 0; snaps "
                f"{probe.snaps}")
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails[:16])


_PARAMS = ["perf"]


@pytest.mark.parametrize("test_type", _PARAMS)
def test_gabbro_top_perf(request, test_type):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "gabbro_top_geared_tb"
    test_name = f"test_gabbro_top_perf_{test_type}"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/components/mem-ctrl-ip/perf-efficient-ip/"
                       "gabbro-ddr3-lpddr3/dv/filelists/gabbro_top_geared_tb.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    level = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL") or "FUNC").upper()
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_gabbro_top_perf",
        sim_build=sim_build, simulator="verilator",
        parameters={"HOST_AXI_DATA_WIDTH": str(HOST),
                    "ROW_WIDTH": str(ROW_WIDTH), "COL_WIDTH": str(COL_WIDTH),
                    "NUM_BANKS": str(NUM_BANKS),
                    "DRAM_BEAT_WIDTH": str(DRAM_BEAT_WIDTH),
                    "DRAM_DEVICE_WIDTH": str(DRAM_DEVICE_WIDTH),
                    "DFI_RATE": str(DFI_RATE), "DRAM_BL": str(DRAM_BL),
                    "DFI_CDC_EN": "0", "GABBRO_PERF_CNT": "1",
                    "FIXED_TIMINGS": os.environ.get("GABBRO_FIXED_TIMINGS", "0")},
        extra_env={"DUT": dut_name, "TEST_TYPE": test_type, "TEST_LEVEL": level,
                   "COCOTB_LOG_LEVEL": "INFO",
                   "GABBRO_KNOBS": json.dumps(_KNOBS),
                   "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE":
                       os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--assert",
                      "--public-flat-rw", FIELD_COMBO_VLT],
        keep_files=True, timescale="1ns/1ps")
