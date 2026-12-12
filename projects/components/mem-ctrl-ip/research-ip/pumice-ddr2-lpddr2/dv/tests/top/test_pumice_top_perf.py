# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""pumice_top with PUMICE_PERF_CNT = 1: the PERF_* counters
(mc_perf_counters) against what the testbench measures on its own.

The CSR bench of test_pumice_top_csr (pumice_top_csr_tb_top, PumiceTopCsrTB:
config by name, the framework DFISlavePHY on the board's clock pair, dfi_clk
twice aclk). Geometry: DRAM beat 64, BL8, DFI rate 2, so a four-beat 128-bit
host burst is one DRAM read. The reference is common-ip/dv/tbclasses/
mc_perf_model.PerfProbe: commands decoded from the DFI pins (sampled at every
dfi_clk edge), AR / R at the core's port, the snap pulse at the core. Every
window edge is a snap on a quiet controller; pumice_top ties its refresh
reload off, so tREFI runs at its maximum (65535) and the check asserts no
command fell near a snap. R interleaves across ids on pumice (RD_PER_ID, the
default): the block's per-id first-beat tracking is what the storm checks.

  built   PERF_INFO.built reads 1
  serial  static open page (PAGE_POLICY_CFG.policy_mode 1), one-burst reads
          ONE AT A TIME over three rows of each of four banks: every counter
          == the probe's window; hit / empty / conflict == the probe's row
          model from the pins
  storm   the reset page policy: 96 four-beat reads on 16 ids at
          once: every counter == the probe's window (AR back-pressure, first R
          per id); hit + empty + conflict == RD
  mixed   64 writes in flight beside 64 reads, so the command release delay
          is live: every counter == the probe's window; hit / empty / conflict
          == the probe's row model replayed from the scheduler's pick stream
          (itself checked against the DFI pins)
  idle    a second snap right after: every counter 0 but cycles

memory-controllers MC-043 (package 5): pumice is on the record store, so the
perf_frfcfs cell (the per-entry FR-FCFS core, SCHED_CORE 0, row-outcome
counters built out) retired with that core. On records the row outcome is
classified per read COLUMN (one DRAM burst): a record's first burst takes the
empty / conflict / hit of its row command, and its later bursts are hits (the
counters' per-slot "classified" bit clears at each column). Every read here is
one DRAM burst, one record, so the model below is unchanged except for the
insert-to-record lag (1: the record store's head records are exact).

Pattern B: cocotb_test_* function, pytest wrapper launches it.
"""

import os
import random
import sys

import cocotb
import pytest
from cocotb.triggers import ClockCycles, RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_HERE = os.path.dirname(os.path.abspath(__file__))
_DV_DIR = os.path.abspath(os.path.join(_HERE, "../.."))
_COMMON_TB = os.path.abspath(os.path.join(_HERE, "..", "..", "..", "..", "..",
                                          "common-ip", "dv", "tbclasses"))
for _p in (_DV_DIR, _COMMON_TB):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from tbclasses.pumice_top_csr_tb import PumiceTopCsrTB  # noqa: E402
from mc_perf_model import CpuifCsr, PerfProbe, read_perf  # noqa: E402

_FILELIST = ("projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/"
             "dv/filelists/pumice_top_csr_tb_top.f")
_REGMAP = os.path.abspath(os.path.join(_HERE, "..", "..", "..", "regs", "generated",
                                       "pumice_csr_regmap.py"))
NUM_BANKS, ROW_WIDTH, COL_WIDTH = 8, 14, 10
DFI_RATE, DRAM_BEAT, BL = 2, 64, 8
BEATS = BL // DFI_RATE                 # host beats per DRAM burst
QUIET = 300
_COUNTERS = ("cycles", "cmd_rd", "cmd_rda", "cmd_wr", "cmd_wra", "cmd_act",
             "cmd_pre", "ar_stall", "rdq_occ_sum", "rdq_occ_max",
             "rd_lat_sum", "rd_lat_cnt")


def _addr(bank, row, col):
    return ((((row << 3) | bank) << COL_WIDTH) | col) * (DRAM_BEAT // 8)


async def _quiet_snap(dut, csr, probe, chk, what):
    for _ in range(40):
        n0, t0 = len(probe.wire), probe.cycle
        while probe.cycle - t0 < QUIET and len(probe.wire) == n0:
            await RisingEdge(dut.aclk)
        if len(probe.wire) == n0:
            break
    else:
        chk(False, f"{what}: the DFI pins never went quiet for {QUIET} cycles")
    n = len(probe.snaps)
    await csr.write("PERF_CTRL", snap=1)
    await ClockCycles(dut.aclk, 4)
    chk(len(probe.snaps) == n + 1, f"{what}: snap reached the core "
                                   f"{len(probe.snaps) - n} times")
    return probe.snaps[-1]


def _compare(chk, log, what, got, exp, keys):
    for k in keys:
        chk(got[k] == exp[k], f"{what}: PERF {k} = {got[k]}, testbench measured {exp[k]}")
    log.info(f"PERF {what}: " + ", ".join(f"{k} {got[k]}/{exp[k]}" for k in keys))


@cocotb.test(timeout_time=300, timeout_unit="ms")
async def cocotb_test_pumice_top_perf(dut):
    seed = int(os.environ.get("SEED", "1"))
    # both seeds, so a failure replays exactly: SEED drives the stimulus
    # (rng below), RANDOM_SEED cocotb's own random module (the BFM timing)
    dut._log.info(f"SEEDS: SEED={seed} RANDOM_SEED={os.environ.get('RANDOM_SEED', '?')} "
                  f"(replay: SEED={seed} RANDOM_SEED={os.environ.get('RANDOM_SEED', '?')} "
                  f"pytest test_pumice_top_perf.py)")
    rows_built = os.environ.get("TEST_CELL", "perf") == "perf"   # BANK_PICK
    rng = random.Random(seed)
    fails = []

    def chk(c, m):
        if not c:
            fails.append(m)
            dut._log.error(m)

    tb = PumiceTopCsrTB(dut, dram_beat_width=DRAM_BEAT, dfi_rate=DFI_RATE, dram_bl=BL,
                        num_banks=NUM_BANKS, row_width=ROW_WIDTH, col_width=COL_WIDTH)
    await tb.reset()
    tb.init_dfi_slave()
    wr, rd = tb.init_axi_masters()
    # tREFI at its maximum: pumice_top has no refresh-reload port, so a long
    # interval is what keeps a refresh off the snap edges (quiet_around checks)
    await tb.program_defaults(t_refi=0xFFFF)
    await tb.wait_for_init_done()
    csr = CpuifCsr(dut, dut.aclk, _REGMAP)
    chk(await csr.read_field("PERF_INFO", "built") == 1, "PERF_INFO.built reads 0")

    probe = PerfProbe(dut.aclk, dut.u_top.u_core, dut.dfi_clk,
                      {"cs_n": dut.phy_dfi_cs_n, "ras_n": dut.phy_dfi_ras_n,
                       "cas_n": dut.phy_dfi_cas_n, "we_n": dut.phy_dfi_we_n,
                       "bank": dut.phy_dfi_bank, "address": dut.phy_dfi_address},
                      dfi_rate=DFI_RATE, row_width=ROW_WIDTH, num_banks=NUM_BANKS)
    core = dut.u_top.u_core
    rcam = core.u_rec_plane.u_rd_cam                   # the read record CAM's insert
    # slot identity (MC-043 r12): the insert's slot and the read issue's slot,
    # so a read column retires the record that issued, not the oldest of the
    # open row (the row-hit lane may pass a gated head)
    probe.watch_pick(core.u_sched_plane,
                      {"valid": rcam.ins_valid_i,
                       "ready": rcam.ins_ready_o,
                       "bank": rcam.w_in_bank,
                       "row": rcam.w_in_row,
                       "slot": rcam.w_free_slot,
                       "iss_valid": core.w_rd_issue_v,
                       "iss_ready": core.w_rd_issue_rdy,
                       "iss_slot": core.w_rd_issue_slot})
    if os.environ.get("PERF_DEBUG"):
        probe.watch_rtl_classes(dut.u_top.u_core.g_perf.u_perf)
    probe.start(same_clock=False)

    # ---- serial: static open page, one DRAM read at a time ----------------
    await csr.write("PAGE_POLICY_CFG", policy_mode=1)
    s0 = await _quiet_snap(dut, csr, probe, chk, "serial start")
    await read_perf(csr)
    rows = {b: rng.sample(range(1 << ROW_WIDTH), 3) for b in range(NUM_BANKS)}
    reads = []
    for i in range(96):
        b = rng.randrange(4)
        row = rng.choice(rows[b])
        col = rng.randrange(0, 1 << COL_WIDTH, BL)
        n_ar = len(probe.ar)
        await rd.read_transaction(_addr(b, row, col), burst_len=BEATS, id=i & 0xF)
        chk(len(probe.ar) == n_ar + 1, f"serial read {i}: {len(probe.ar) - n_ar} ARs")
        reads.append((probe.ar[n_ar][0], b, row))
    s1 = await _quiet_snap(dut, csr, probe, chk, "serial end")
    got = await read_perf(csr)
    exp = probe.expected(s0, s1)
    cls = probe.row_classes(reads, s0, s1)
    if not rows_built:              # the per-entry core: row counters built out
        cls = {"row_hit": 0, "row_empty": 0, "row_conflict": 0, "unclassified": 0,
               "_real": cls}
    _compare(chk, dut._log, "serial", got, exp, _COUNTERS)
    _compare(chk, dut._log, "serial rows", got, cls,
             ("row_hit", "row_empty", "row_conflict"))
    chk(cls["unclassified"] == 0, f"serial: {cls['unclassified']} reads unclassified")
    chk(not rows_built or all(cls[k] > 0 for k in ("row_hit", "row_empty", "row_conflict")),
        f"serial: not every row outcome occurred {cls}")
    chk(got["cmd_rd"] == len(reads), f"serial: {got['cmd_rd']} RD for {len(reads)} reads")

    # ---- storm: reset paging, refresh on, 96 bursts on 16 ids --------------
    await csr.write("PAGE_POLICY_CFG")          # every field at its reset
    s1 = await _quiet_snap(dut, csr, probe, chk, "storm start")
    await read_perf(csr)
    storm = [cocotb.start_soon(rd.read_transaction(
        _addr(rng.randrange(NUM_BANKS), rng.choice(rows[rng.randrange(NUM_BANKS)]),
              rng.randrange(0, 1 << COL_WIDTH, BL)), burst_len=BEATS, id=j % 16))
        for j in range(96)]
    for t in storm:
        await t
    s2 = await _quiet_snap(dut, csr, probe, chk, "storm end")
    got = await read_perf(csr)
    exp = probe.expected(s1, s2)
    _compare(chk, dut._log, "storm", got, exp, _COUNTERS)
    rsum = got["row_hit"] + got["row_empty"] + got["row_conflict"]
    chk(rsum == (got["cmd_rd"] if rows_built else 0), f"storm: hit + empty + conflict {rsum} != RD {got['cmd_rd']}")
    chk(got["ar_stall"] > 0 and got["rd_lat_sum"] < got["rdq_occ_sum"],
        f"storm: no AR back-pressure or no multi-beat bursts to measure: {got}")
    dut._log.info(f"PERF storm rows: hit {got['row_hit']} empty {got['row_empty']} "
                  f"conflict {got['row_conflict']}")

    # ---- mixed: writes in flight beside reads (the release delay live) ------
    s2 = await _quiet_snap(dut, csr, probe, chk, "mixed start")
    await read_perf(csr)

    def _rand_addr():
        return _addr(rng.randrange(NUM_BANKS), rng.choice(rows[rng.randrange(NUM_BANKS)]),
                     rng.randrange(0, 1 << COL_WIDTH, BL))
    beat_bits = DRAM_BEAT * DFI_RATE
    mixed = [cocotb.start_soon(wr.write_transaction(
                 _rand_addr(), [rng.getrandbits(beat_bits) for _ in range(BEATS)],
                 burst_len=BEATS, id=j % 8)) for j in range(64)]
    mixed += [cocotb.start_soon(rd.read_transaction(_rand_addr(), burst_len=BEATS,
                                                    id=8 + j % 8)) for j in range(64)]
    for t in mixed:
        await t
    s3m = await _quiet_snap(dut, csr, probe, chk, "mixed end")
    got = await read_perf(csr)
    exp = probe.expected(s2, s3m)
    _compare(chk, dut._log, "mixed", got, exp, _COUNTERS)
    for m in probe.check_pick_vs_pins(s2, s3m):
        chk(False, f"mixed: {m}")
    # lag 1: the record store's EXACT head records show an insert the next
    # cycle (mc_perf_model; lag 2 was the lagged pooled CAM store)
    want = (probe.row_classes_pick(s2, s3m, lag=1) if rows_built
            else {"row_hit": 0, "row_empty": 0, "row_conflict": 0})
    _compare(chk, dut._log, "mixed rows", got, want, ("row_hit", "row_empty", "row_conflict"))
    chk(not probe.slot_miss, f"mixed: read issues the row model never saw inserted "
                             f"{probe.slot_miss[:4]}")
    if os.environ.get("PERF_DEBUG"):
        for d in probe.class_diff(s2, s3m):
            dut._log.info(f"PERF_DEBUG {d}")
    chk(got["cmd_wr"] > 0 and got["cmd_rd"] > 0, f"mixed: no traffic in both directions {got}")
    s2 = s3m

    # ---- idle: a second snap with nothing between --------------------------
    await ClockCycles(dut.aclk, 50)
    await csr.write("PERF_CTRL", snap=1)
    await ClockCycles(dut.aclk, 4)
    s3 = probe.snaps[-1]
    got = await read_perf(csr)
    chk(got["cycles"] == s3 - s2, f"idle: cycles {got['cycles']}, snaps {s3 - s2} apart")
    nz = {k: v for k, v in got.items() if k != "cycles" and v}
    chk(not nz, f"idle: counters not cleared by the snap: {nz}")
    for s in (s0, s1, s2, s3):
        near = probe.quiet_around(s)
        chk(not near, f"command within 48 cycles of the snap at {s}: {near[:3]}")
    dut._log.info(f"PERF idle: cycles {got['cycles']}; snaps {probe.snaps}")
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails[:16])


# perf: the record store (BANK_PICK, exact head records); perf_frfcfs retired
# with the per-entry core (MC-043)
_CELLS = {"perf": {}}


@pytest.mark.parametrize("cell", list(_CELLS))
def test_pumice_top_perf(request, cell):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_top_csr_tb_top"
    test_name = f"test_pumice_top_perf_{cell}"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root,
                                                          filelist_path=_FILELIST)
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    seed = os.environ.get("SEED", str(random.randint(0, 99999)))
    # cocotb seeds its random module (the BFMs' timing) from RANDOM_SEED, or
    # from the clock when unset: pin it to SEED unless given, so the printed
    # pair replays the run
    random_seed = os.environ.get("RANDOM_SEED", seed)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": str(NUM_BANKS), "ROW_WIDTH": str(ROW_WIDTH),
              "COL_WIDTH": str(COL_WIDTH), "DFI_RATE": str(DFI_RATE),
              "DRAM_BEAT_WIDTH": str(DRAM_BEAT), "DRAM_BL": str(BL),
              "NUM_ENTRIES": "8", "N_SRAM_SLOTS": "8", "PUMICE_PERF_CNT": "1",
              **_CELLS[cell]}
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_pumice_top_perf",
        sim_build=sim_build, simulator="verilator", parameters=params,
        extra_env={"DUT": dut_name, "COCOTB_LOG_LEVEL": "INFO", "TEST_CELL": cell,
                   "SEED": seed, "RANDOM_SEED": random_seed,
                   "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--public-flat-rw", FIELD_COMBO_VLT],
        waves=False, keep_files=True, timescale="1ns/1ps")
