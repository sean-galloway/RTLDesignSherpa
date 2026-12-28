# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""granite_top_geared with GRANITE_PERF_CNT = 1: the PERF_* counters
(mc_perf_counters) against what the testbench measures on its own.

A7 geometry as test_granite_top_geared (AXI 64, DRAM beat 32, DFI rate 2,
BL4 on x16: one 64-bit beat is one DRAM burst), one clock (DFI_CDC_EN 0, the
same-clock build). Reads only: a DFI responder answers every rddata_en window
with zero data after a fixed gap, so the controller's behaviour, not a data
model, is what is measured. The reference is common-ip/dv/tbclasses/
mc_perf_model.PerfProbe: commands decoded from the DFI pins, AR / R at the
core's port, the snap pulse as it reaches the core. Every window edge is a
snap taken on a quiet controller (refi_reload_i re-arms refresh while the
probe waits), so the pins and the scheduler's stream agree on the window.

  built   PERF_INFO.built reads 1; the reset readback of every PERF_*
          register is 0
  serial  static open page (PAGE_POLICY_CFG.policy_mode 1), eight-beat reads
          ONE AT A TIME over three rows of each of four banks: every counter
          == the probe's window, and hit / empty / conflict == the probe's
          row model (the first command that acts for each DRAM read, from the
          pins; an AR is eight DRAM reads of one row)
  storm   the hybrid page policy (the reset), refresh on: 96 eight-beat reads
          on 16 ids at once, more than the ring holds, so AR back-pressures:
          every counter == the probe's window; hit + empty + conflict == RD
  mixed   64 eight-beat writes in flight beside 64 eight-beat reads, so the
          command release delay is live: every counter == the probe's window;
          hit / empty / conflict == the probe's row model replayed from the
          scheduler's pick stream (itself checked against the DFI pins)
  idle    a second snap right after: every counter 0 but cycles

The pool-age counters (mc_age_perf_counters, the PERF_AGE_* registers;
memory-controllers MC-058) ride the same snap. Their reference is
common-ip/dv/tbclasses/mc_age_perf_model.AgePerfProbe: the store's pops and
its heads' age-0 flags sampled every cycle and run through the block's
contract. In every window all nine == the probe, and retirements == RD + WR
columns. serial has one bank queue busy at a time, so it is the orderly case:
no cycle with two heads at age 0.

Pattern B: cocotb_test_* function, pytest wrapper launches it.
"""

import os
import random
import sys

import cocotb
import pytest
from cocotb.clock import Clock
from cocotb.triggers import RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_HERE = os.path.dirname(os.path.abspath(__file__))
_PUMICE_DV = os.path.abspath(os.path.join(_HERE, "..", "..", "..", "..", "..",
                                          "research-ip", "pumice-ddr2-lpddr2", "dv"))
_COMMON_TB = os.path.abspath(os.path.join(_HERE, "..", "..", "..", "..", "..",
                                          "common-ip", "dv", "tbclasses"))
for _p in (_PUMICE_DV, _COMMON_TB):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from tbclasses.pumice_axi_bfm import PumiceAxiBfm  # noqa: E402
from mc_perf_model import CpuifCsr, PerfProbe, PERF_REGS, read_perf  # noqa: E402
from mc_age_perf_model import AGE_KEYS, AGE_REGS, AgePerfProbe, read_age_perf  # noqa: E402

_FILELIST = ("projects/components/mem-ctrl-ip/perf-efficient-ip/granite-ddr2-lpddr2/"
             "rtl/filelists/top/granite_top_geared.f")
_REGMAP = os.path.abspath(os.path.join(_HERE, "..", "..", "..", "regs", "generated",
                                       "granite_csr_regmap.py"))
CLK_NS = 10
DFI_RATE, DRAM_BEAT, BL, DRAM_DEV = 2, 32, 4, 16
DW = DRAM_BEAT * DFI_RATE              # 64: one beat = one BL4 x16 burst
ROW_WIDTH, COL_WIDTH, NUM_BANKS = 14, 10, 8
BL_WORDS = 8                           # host beats per burst
QUIET = 300
_COUNTERS = ("cycles", "cmd_rd", "cmd_rda", "cmd_wr", "cmd_wra", "cmd_act",
             "cmd_pre", "ar_stall", "rdq_occ_sum", "rdq_occ_max",
             "rd_lat_sum", "rd_lat_cnt")


async def _dfi_responder(dut):
    """Init handshake, then every rddata_en window answered with one
    all-phase rddata_valid word of zeros two cycles later (BURST_WORDS 1)."""
    pend, prev = [], 0
    while True:
        await RisingEdge(dut.dfi_clk)
        if int(dut.dfi_init_start_o.value):
            dut.dfi_init_complete_i.value = 1
        en = int(dut.dfi_rddata_en_o.value) != 0
        if en and not prev:
            pend.append(3)
        prev = en
        pend = [p - 1 for p in pend]
        if pend and pend[0] == 0:
            pend.pop(0)
            dut.dfi_rddata_i.value = 0
            dut.dfi_rddata_valid_i.value = (1 << DFI_RATE) - 1
        else:
            dut.dfi_rddata_valid_i.value = 0


def _addr(bank, row, col):
    word = (((row << 3) | bank) << COL_WIDTH) | col
    return word * (DRAM_DEV // 8)


async def _quiet_snap(dut, csr, probe, chk, what):
    for _ in range(40):
        dut.refi_reload_i.value = 1
        await RisingEdge(dut.aclk)
        dut.refi_reload_i.value = 0
        n0, t0 = len(probe.wire), probe.cycle
        while probe.cycle - t0 < QUIET and len(probe.wire) == n0:
            await RisingEdge(dut.aclk)
        if len(probe.wire) == n0:
            break
    else:
        chk(False, f"{what}: the DFI pins never went quiet for {QUIET} cycles")
    n = len(probe.snaps)
    await csr.write("PERF_CTRL", snap=1)
    for _ in range(4):
        await RisingEdge(dut.aclk)
    chk(len(probe.snaps) == n + 1, f"{what}: snap reached the core "
                                   f"{len(probe.snaps) - n} times")
    return probe.snaps[-1]


def _compare(chk, log, what, got, exp, keys):
    for k in keys:
        chk(got[k] == exp[k], f"{what}: PERF {k} = {got[k]}, testbench measured {exp[k]}")
    log.info(f"PERF {what}: " + ", ".join(f"{k} {got[k]}/{exp[k]}" for k in keys))


@cocotb.test(timeout_time=200, timeout_unit="ms")
async def cocotb_test_granite_top_perf(dut):
    seed = int(os.environ.get("SEED", "1"))
    rng = random.Random(seed)
    fails = []

    def chk(c, m):
        if not c:
            fails.append(m)
            dut._log.error(m)

    cocotb.start_soon(Clock(dut.aclk, CLK_NS, unit="ns").start())
    cocotb.start_soon(Clock(dut.dfi_clk, CLK_NS, unit="ns").start())
    for s in ("s_cpuif_req", "refi_reload_i", "s_cpuif_req_is_wr", "s_cpuif_addr",
              "s_cpuif_wr_data", "s_cpuif_wr_biten", "dfi_rddata_i",
              "dfi_rddata_valid_i", "dfi_init_complete_i", "aresetn", "dfi_rstn"):
        getattr(dut, s).value = 0
    for _ in range(10):
        await RisingEdge(dut.aclk)
    dut.aresetn.value = 1
    dut.dfi_rstn.value = 1
    for _ in range(6):
        await RisingEdge(dut.aclk)

    csr = CpuifCsr(dut, dut.aclk, _REGMAP)
    for key, (lo, hi) in PERF_REGS.items():
        for reg in (lo, hi) if hi else (lo,):
            chk(await csr.read(reg) == 0, f"{reg} reads nonzero at reset")
    for reg in AGE_REGS.values():
        chk(await csr.read(reg) == 0, f"{reg} reads nonzero at reset")
    chk(await csr.read_field("PERF_INFO", "built") == 1, "PERF_INFO.built reads 0")

    cocotb.start_soon(_dfi_responder(dut))
    probe = PerfProbe(dut.aclk, dut.u_core, dut.dfi_clk,
                      {"cs_n": dut.dfi_cs_n_o, "ras_n": dut.dfi_ras_n_o,
                       "cas_n": dut.dfi_cas_n_o, "we_n": dut.dfi_we_n_o,
                       "bank": dut.dfi_bank_o, "address": dut.dfi_address_o},
                      dfi_rate=DFI_RATE, row_width=ROW_WIDTH, num_banks=NUM_BANKS)
    probe.watch_pick(dut.u_core.u_sched_plane,
                      {"valid": dut.u_core.g_fifo_store.u_fifo_store.u_store.w_ar_fire,
                       "bank": dut.u_core.g_fifo_store.u_fifo_store.u_store.w_ars_bank,
                       "row": dut.u_core.g_fifo_store.u_fifo_store.u_store.w_ars_row})
    if os.environ.get("PERF_DEBUG"):    # diagnostics only, never a reference
        probe.watch_rtl_classes(dut.u_core.g_perf.u_perf)
    probe.start()
    age = AgePerfProbe(dut.aclk, dut.u_core.g_fifo_store.u_fifo_store.u_store, dut.u_core.perf_snap_i,
                       dut.u_core.perf_qd_wr_thresh_i, dut.u_core.perf_qd_rd_thresh_i)

    async def age_window(what, got):
        """PERF_AGE_* against the probe's shadow of the same snap."""
        agot = await read_age_perf(csr)
        _compare(chk, dut._log, f"{what} age", agot, age.model.shadow, AGE_KEYS)
        cols = got["cmd_rd"] + got["cmd_wr"]
        chk(agot["ret"] == cols, f"{what}: {agot['ret']} retirements for {cols} RD + WR columns")
        return agot
    await csr.write("CTRL", soft_reset=1)
    for _ in range(4000):
        await RisingEdge(dut.aclk)
        if await csr.read_field("STATUS", "init_done"):
            break
    assert await csr.read_field("STATUS", "init_done"), "init never completed"
    bfm = PumiceAxiBfm(dut, data_width=DW, bl_words=BL_WORDS)

    # ---- serial: static open page, one eight-beat read at a time -----------
    await csr.write("PAGE_POLICY_CFG", policy_mode=1)
    s0 = await _quiet_snap(dut, csr, probe, chk, "serial start")
    await read_perf(csr)
    rows = {b: rng.sample(range(1 << ROW_WIDTH), 3) for b in range(NUM_BANKS)}
    cols_per_burst = BL_WORDS * (DW // DRAM_DEV)
    reads = []
    for i in range(64):
        b = rng.randrange(4)
        row = rng.choice(rows[b])
        col = rng.randrange(0, 1 << COL_WIDTH, cols_per_burst)
        n_ar = len(probe.ar)
        dut.refi_reload_i.value = 1
        await RisingEdge(dut.aclk)
        dut.refi_reload_i.value = 0
        await bfm.read(_addr(b, row, col), rid=i & 0xF)
        chk(len(probe.ar) == n_ar + 1, f"serial read {i}: {len(probe.ar) - n_ar} ARs")
        reads.append((probe.ar[n_ar][0], b, row, BL_WORDS))
    s1 = await _quiet_snap(dut, csr, probe, chk, "serial end")
    got = await read_perf(csr)
    exp = probe.expected(s0, s1)
    cls = probe.row_classes(reads, s0, s1)
    _compare(chk, dut._log, "serial", got, exp, _COUNTERS)
    _compare(chk, dut._log, "serial rows", got, cls,
             ("row_hit", "row_empty", "row_conflict"))
    chk(cls["unclassified"] == 0, f"serial: {cls['unclassified']} DRAM reads unclassified")
    chk(all(cls[k] > 0 for k in ("row_hit", "row_empty", "row_conflict")),
        f"serial: not every row outcome occurred {cls}")
    chk(got["cmd_rd"] == 64 * BL_WORDS, f"serial: {got['cmd_rd']} RD for 64 x {BL_WORDS}")
    agot = await age_window("serial", got)
    chk(agot["ret"] > 0 and agot["cyc_any0"] > 0, f"serial: the age counters never moved {agot}")
    chk(agot["cyc_multi0"] == 0 and agot["heads0_max"] == 1 and agot["ret_tie"] == 0,
        f"serial: one bank queue at a time, yet two heads at age 0 {agot}")

    # ---- storm: hybrid paging, refresh on, 96 bursts on 16 ids -------------
    await csr.write("PAGE_POLICY_CFG", policy_mode=4)
    s1 = await _quiet_snap(dut, csr, probe, chk, "storm start")
    await read_perf(csr)
    addrs = [_addr(rng.randrange(NUM_BANKS), rng.choice(rows[rng.randrange(NUM_BANKS)]),
                   rng.randrange(0, 1 << COL_WIDTH, cols_per_burst)) for _ in range(96)]
    await bfm.read_many(addrs)
    s2 = await _quiet_snap(dut, csr, probe, chk, "storm end")
    got = await read_perf(csr)
    exp = probe.expected(s1, s2)
    _compare(chk, dut._log, "storm", got, exp, _COUNTERS)
    rsum = got["row_hit"] + got["row_empty"] + got["row_conflict"]
    chk(rsum == got["cmd_rd"], f"storm: hit + empty + conflict {rsum} != RD {got['cmd_rd']}")
    chk(got["ar_stall"] > 0 and got["rd_lat_sum"] < got["rdq_occ_sum"],
        f"storm: no AR back-pressure or no multi-beat bursts to measure: {got}")
    dut._log.info(f"PERF storm rows: hit {got['row_hit']} empty {got['row_empty']} "
                  f"conflict {got['row_conflict']}")
    await age_window("storm", got)

    # ---- mixed: writes in flight beside reads (the release delay live) ------
    s2 = await _quiet_snap(dut, csr, probe, chk, "mixed start")
    await read_perf(csr)
    waddrs = [_addr(rng.randrange(NUM_BANKS), rng.choice(rows[rng.randrange(NUM_BANKS)]),
                    rng.randrange(0, 1 << COL_WIDTH, cols_per_burst)) for _ in range(64)]
    raddrs = [_addr(rng.randrange(NUM_BANKS), rng.choice(rows[rng.randrange(NUM_BANKS)]),
                    rng.randrange(0, 1 << COL_WIDTH, cols_per_burst)) for _ in range(64)]
    wt = cocotb.start_soon(bfm.write_many([(a, [rng.getrandbits(DW) for _ in range(BL_WORDS)])
                                           for a in waddrs]))
    await bfm.read_many(raddrs)
    await wt
    s3m = await _quiet_snap(dut, csr, probe, chk, "mixed end")
    got = await read_perf(csr)
    exp = probe.expected(s2, s3m)
    _compare(chk, dut._log, "mixed", got, exp, _COUNTERS)
    for m in probe.check_pick_vs_pins(s2, s3m):
        chk(False, f"mixed: {m}")
    _compare(chk, dut._log, "mixed rows", got, probe.row_classes_pick(s2, s3m),
             ("row_hit", "row_empty", "row_conflict"))
    if os.environ.get("PERF_DEBUG"):
        for d in probe.class_diff(s2, s3m):
            dut._log.info(f"PERF_DEBUG {d}")
    chk(got["cmd_wr"] > 0 and got["cmd_rd"] > 0, f"mixed: no traffic in both directions {got}")
    await age_window("mixed", got)
    s2 = s3m

    # ---- idle: a second snap with nothing between --------------------------
    for _ in range(50):
        await RisingEdge(dut.aclk)
    await csr.write("PERF_CTRL", snap=1)
    for _ in range(4):
        await RisingEdge(dut.aclk)
    s3 = probe.snaps[-1]
    got = await read_perf(csr)
    chk(got["cycles"] == s3 - s2, f"idle: cycles {got['cycles']}, snaps {s3 - s2} apart")
    nz = {k: v for k, v in got.items() if k != "cycles" and v}
    chk(not nz, f"idle: counters not cleared by the snap: {nz}")
    anz = {k: v for k, v in (await read_age_perf(csr)).items() if v}
    chk(not anz, f"idle: age counters not cleared by the snap: {anz}")
    chk(age.max_pops == 1, f"{age.max_pops} bank queues popped in one cycle: a retirement "
                           f"is one column (the age strobe is one bit)")
    for s in (s0, s1, s2, s3):
        near = probe.quiet_around(s)
        chk(not near, f"command within 48 cycles of the snap at {s}: {near[:3]}")
    dut._log.info(f"PERF idle: cycles {got['cycles']}; snaps {probe.snaps}")
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails[:16])


@pytest.mark.parametrize("cell", ["perf"])
def test_granite_top_perf(request, cell):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "granite_top_geared"
    test_name = f"test_granite_top_perf_{cell}"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root,
                                                          filelist_path=_FILELIST)
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "HOST_AXI_DATA_WIDTH": str(DW),
              "NUM_RANKS": "1", "NUM_BANKS": str(NUM_BANKS), "ROW_WIDTH": str(ROW_WIDTH),
              "COL_WIDTH": str(COL_WIDTH), "DFI_RATE": str(DFI_RATE),
              "DRAM_BEAT_WIDTH": str(DRAM_BEAT), "DRAM_DEVICE_WIDTH": str(DRAM_DEV),
              "DRAM_BL": str(BL), "DFI_CDC_EN": "0", "RD_RET_DEPTH": "32",
              "CSR_ADDR_W": "12", "GRANITE_PERF_CNT": "1"}
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_granite_top_perf",
        sim_build=sim_build, simulator="verilator", parameters=params,
        extra_env={"DUT": dut_name, "COCOTB_LOG_LEVEL": "INFO",
                   "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--assert", "--public-flat-rw",
                      FIELD_COMBO_VLT],
        keep_files=True, timescale="1ns/1ps")
