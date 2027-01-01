# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""gabbro_core: AXI in, DDR3 DFI out, checked by the framework's DFI slave.

Four cells, each of which must CHECK something and say how many events it saw
(a checker that saw zero events is a failure):

  init     MR2, MR3, MR1, MR0, then ZQCL, in that order, from the DFI slave's
           mrs_log + command trace; RESET# then CKE rise in order before the
           first MRS; init_done after tDLLK/tZQinit; mode_regs == the CSR values.
  data     random write / mixed / read-back traffic across all banks and rows at
           the Genesys2 geometry (8 banks, row 15, col 10, DFI_RATE 4, 64 b per
           phase, 256 b AXI): every byte compared, placement checked in the DRAM
           model, 0 wire JEDEC violations.
  refresh  tREFI short enough for many REFs during traffic; REF count on the
           wire, against the refresh counter, 0 tRFC violations.
  zq       zq_en with a short interval: ZQCS on the wire, 0 tZQCS and 0
           ZQ_bank_open violations (regression for the BANK_PICK tZQCS block).
  timing_ceiling
           memory-controllers ISSUE-010: tRCD / tRP / tRAS above the
           per-bank timers' 5-bit range (31) and tRFC above the old 8-bit
           recovery counter (255), with refreshes during traffic. The wire
           audit checks the PROGRAMMED windows: 0 tRCD / tRP / tRAS / tRFC
           violations, data intact. On the saturating RTL every one of those
           windows went out at the ceiling (31 / 255) and the audit failed.

The DFI_CDC_EN=0 variant of `data` is the board's single-clock build.

The DUAL_ISSUE row lane (gabbro TASK-001) -- the core is built with it (the
SKU) in every cell; the cells below turn it on at runtime:

  lane        rd/wr_phase 0, row_phase 1: every row command on phase 1, the
              lane's ACT / PRE beside a column in one DFI word
  lane_board  the k7ddrphy phases (rd 2, wr 3, row 0) on the single clock
  lane_clash  the lane enabled with row_phase == wr_phase: the core's gate must
              keep it off (an ACT AND-merged onto a WR decodes as MRS)

Every traffic cell also replays the wire through CkAudit (gabbro_core_tb), the
DRAM's view in CK: tRRD / tFAW across banks, ACT to an open bank (the lane
aimed at a bank with a CAS in flight), the per-bank windows incl. the
auto-precharge close, columns to closed banks, REF / MRS / ZQ with a row open.
A lane cell must also SEE the lane: words carrying a row command beside a
column, counted on the wire.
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

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.gabbro_core_tb import (  # noqa: E402
    MRS_ORDER, DDR3_DLL_RESET, GabbroCoreTB,
)

ROW_WIDTH, COL_WIDTH, NUM_BANKS = 15, 10, 8
DFI_RATE, DRAM_BL = 4, 8
DRAM_BEAT_WIDTH, DRAM_DEVICE_WIDTH = 64, 32

# init_done is raised from the controller's issue time of the ZQCL, and the
# command then crosses CMD_DELAY (5 + 2*BURST_WORDS = 7) plus the DFI plane
# before it reaches the wire, so init_done leads wire-ZQCL + tZQinit by that
# latency (observed 8). The window the DRAM sees is policed by the wire audit
# (tZQCL) in the traffic cells, which is the check that matters.
_PIPE_SLACK = 16

# Per-cell knobs, handed to the runner explicitly (extra_env), not patched in.
_CELLS = {
    "init":    {"n": 0,   "cdc": 1, "knobs": {}},
    "data":    {"n": 96,  "cdc": 1, "knobs": {}},
    "data_1clk": {"n": 96, "cdc": 0, "knobs": {}},
    "refresh": {"n": 96,  "cdc": 1, "knobs": {"t_refi": 100}},
    "zq":      {"n": 96,  "cdc": 1, "knobs": {"zq_en": 1, "zq_interval": 150}},
    # ISSUE-010: every bank window above BANK_TW 5's 31, tRFC above 255 (the
    # out-of-range guard serialises the controller; a short run is enough)
    "timing_ceiling": {"n": 48, "cdc": 1,
                       "knobs": {"T_RCD": 40, "T_RP": 36, "T_RAS": 48,
                                 "T_RFC": 300, "t_refi": 1200}},
    "lane":    {"n": 160, "cdc": 1,
                "knobs": {"dual_issue": 1, "rd_phase": 0, "wr_phase": 0, "row_phase": 1}},
    "lane_board": {"n": 160, "cdc": 0,
                   "knobs": {"dual_issue": 1, "rd_phase": 2, "wr_phase": 3, "row_phase": 0}},
    "lane_clash": {"n": 96, "cdc": 1,
                   "knobs": {"dual_issue": 1, "rd_phase": 2, "wr_phase": 3, "row_phase": 3}},
}

#: lane cells whose lane must ride (vs lane_clash, where the gate must hold it)
_LANE_RIDES = ("lane", "lane_board")


def _cell_kind(tt):
    return "data" if tt in ("data_1clk", "lane", "lane_board", "lane_clash") else tt


@cocotb.test(timeout_time=60, timeout_unit="sec")
async def cocotb_test_gabbro_core(dut):
    tt = os.environ["TEST_TYPE"]
    kind = _cell_kind(tt)
    knobs = json.loads(os.environ.get("GABBRO_KNOBS", "{}"))
    n = int(os.environ.get("GABBRO_N", "0"))
    seed = int(os.environ.get("SEED", "1"))
    tb = GabbroCoreTB(dut, row_width=ROW_WIDTH, col_width=COL_WIDTH,
                      num_banks=NUM_BANKS, dram_beat_width=DRAM_BEAT_WIDTH,
                      dram_device_width=DRAM_DEVICE_WIDTH, dfi_rate=DFI_RATE,
                      dram_bl=DRAM_BL, overrides=knobs)
    fails = []

    def chk(c, m):
        if not c:
            fails.append(m)
            tb.log.error(m)

    tb.log.info(f"cell {tt} seed {seed} n {n}")
    await tb.start()
    tb.start_wire_trace()       # every phase, for CkAudit and the lane count
    ok = await tb.complete_init()
    chk(ok, "init_done never rose; nothing below it can be measured")
    assert ok, "init never completed"
    slave, ev = tb.dfi_slave, tb.pin_events

    # ---- the init checks run in EVERY cell: the sequence is the foundation ----
    mrs = slave.mrs_log
    tb.log.info(f"mrs_log {[(c, b, hex(a)) for c, b, a in mrs]} "
                f"pins {ev}")
    chk(len(mrs) == 4, f"expected exactly 4 MRS at init, saw {len(mrs)}")
    chk([b for _, b, _ in mrs] == list(MRS_ORDER),
        f"MRS order {[b for _, b, _ in mrs]} != {list(MRS_ORDER)} "
        f"(JESD79-3F: MR2, MR3, MR1, MR0)")
    want = {0: tb.mr[0] | DDR3_DLL_RESET, 1: tb.mr[1], 2: tb.mr[2], 3: tb.mr[3]}
    for b, a in want.items():
        chk(slave.mode_regs.get(b) == a,
            f"mode_regs[{b}] = {slave.mode_regs.get(b)!r}, driven 0x{a:X}")
    c0 = ev.get("counts_at_init_done", {})
    zqcl = int(slave.cmd_counts.get(_cmd("ZQCL"), 0))
    chk(zqcl >= 1, "no ZQCL decoded on the wire")
    chk(slave._last_zq is not None and (kind != "init" or (
        slave._last_zq[1] == _cmd("ZQCL") and mrs
        and slave._last_zq[0] > mrs[-1][0])),
        f"ZQCL must follow MR0; last ZQ command {slave._last_zq}, "
        f"last MRS cycle {mrs[-1][0] if mrs else None}")
    chk(ev.get("reset_n_initial") == 0 and ev.get("cke_initial") == 0,
        f"RESET#/CKE must start low, saw {ev.get('reset_n_initial')}/"
        f"{ev.get('cke_initial')}")
    rr, cr = ev.get("reset_n_rise"), ev.get("cke_rise")
    chk(rr is not None and cr is not None and rr < cr < mrs[0][0],
        f"need RESET# rise < CKE rise < first MRS, got {rr} {cr} "
        f"{mrs[0][0] if mrs else None}")
    chk(int(dut.phy_dfi_cke.value) & 1 and int(dut.phy_dfi_reset_n.value),
        "RESET#/CKE not high after init")
    idone = ev.get("init_done")
    if kind == "init":
        chk(idone is not None and slave._last_zq is not None
            and idone - slave._last_zq[0] >= tb.jedec["tZQCL"] - _PIPE_SLACK,
            f"init_done {idone} came only "
            f"{(idone or 0) - (slave._last_zq or (0,))[0]} cycles after the "
            f"ZQCL on the wire; tZQinit/tDLLK is {tb.jedec['tZQCL']} "
            f"(allowing {_PIPE_SLACK} for the command path)")
        chk(not any(c0.get(_cmd(k), 0) for k in ("ACT", "RD", "WR", "PRE", "REF")),
            f"data-path commands before init_done: {c0}")
        chk(tb.sig("cl_o") == 6 and tb.sig("cwl_o") == 5,
            f"mode-register shadow decodes CL {tb.sig('cl_o')} CWL "
            f"{tb.sig('cwl_o')}, programmed CL 6 CWL 5")
        # the wire must stay quiet for a while after init: idle = no commands
        for _ in range(200):
            await RisingEdge(dut.aclk)
        cnt = tb.counts()
        chk(cnt["ACT"] + cnt["RD"] + cnt["WR"] == 0,
            f"idle controller issued data commands: {cnt}")
        tb.log.info(f"INIT CHECK: {len(mrs)} MRS, ZQCL {zqcl}, reset_n rise "
                    f"{rr}, cke rise {cr}, first MRS {mrs[0][0]}, ZQCL cycle "
                    f"{slave._last_zq[0]}, init_done {idone}")
    else:
        t0 = slave.dram.cycle
        fl, st = await tb.run_traffic(n, seed)
        fails.extend(fl)
        cycles = slave.dram.cycle - t0
        cnt = tb.counts()
        viol = slave.jedec_violations
        rules = sorted({v["rule"] for v in viol})
        tb.log.info(f"TRAFFIC {st}, {cycles} cycles, commands {cnt}, "
                    f"jedec_checks {slave.jedec_checks}, violations "
                    f"{len(viol)} {rules}, writes_committed "
                    f"{slave.writes_committed} reads_served {slave.reads_served}")
        chk(st["mismatch"] == 0 and st["bad_placement"] == 0,
            f"data: {st['mismatch']} mismatches, {st['bad_placement']} "
            f"misplaced of {st['addresses']} addresses")
        chk(st["reads"] >= n and st["writes"] >= n,
            f"traffic did not run: {st}")
        chk(cnt["ACT"] > 0 and cnt["RD"] + cnt["RDA"] > 0
            and cnt["WR"] + cnt["WRA"] > 0, f"no ACT/RD/WR on the wire: {cnt}")
        chk(slave.jedec_checks >= cnt["ACT"] + cnt["RD"] + cnt["WR"],
            f"audit saw {slave.jedec_checks} commands, wire carried {cnt}")
        chk(not viol, f"{len(viol)} JEDEC violations {rules}; first "
                      f"{viol[:3]}")
        banks_hit = len(tb._banks_seen) if hasattr(tb, "_banks_seen") else None

        if kind == "refresh":
            refs = cnt["REF"]
            expect = cycles // tb.knobs["t_refi"]
            tb.log.info(f"REFRESH CHECK: {refs} REF on the wire over {cycles} "
                        f"cycles at tREFI {tb.knobs['t_refi']} (>= {expect // 2} "
                        f"expected); counter {tb.sig('obs_ref_grants_total_o')}; "
                        f"tRFC violations {len(tb.violations('tRFC'))}")
            chk(refs >= max(4, expect // 2),
                f"only {refs} REF in {cycles} cycles at tREFI "
                f"{tb.knobs['t_refi']}")
            chk(abs(tb.sig("obs_ref_grants_total_o") - refs) <= 1,
                f"refresh counter {tb.sig('obs_ref_grants_total_o')} vs {refs} "
                f"REF on the wire")
            chk(not tb.violations("tRFC"), "tRFC violations")
        if kind == "zq":
            zqcs = cnt["ZQCS"]
            expect = cycles // (tb.knobs["zq_interval"] + tb.t_zqcs + 50)
            tb.log.info(f"ZQ CHECK: {zqcs} ZQCS on the wire over {cycles} "
                        f"cycles at interval {tb.knobs['zq_interval']}; "
                        f"zq_total {tb.sig('zq_total_o')}; tZQCS violations "
                        f"{len(tb.violations('tZQCS'))}, ZQ_bank_open "
                        f"{len(tb.violations('ZQ_bank_open'))}; ZQCL {cnt['ZQCL']}")
            chk(zqcs >= max(3, expect // 2), f"only {zqcs} ZQCS (>= {expect // 2})")
            chk(abs(tb.sig("zq_total_o") - zqcs) <= 1,
                f"zq_total {tb.sig('zq_total_o')} vs {zqcs} ZQCS on the wire")
            chk(cnt["ZQCL"] == 1, f"ZQCL count {cnt['ZQCL']}, expected only the init one")
            chk(not tb.violations("tZQCS"), "tZQCS violations")
            chk(not tb.violations("ZQ_bank_open"), "ZQ_bank_open violations")
        if kind == "data":
            chk(cnt["REF"] > 0, "no refresh during a data cell: tREFI never expired")
        if kind == "timing_ceiling":
            # the audit must have had something to check at the programmed
            # values: REFs with traffic after them, and every rule clean
            refs = cnt["REF"]
            tb.log.info(f"CEILING CHECK: T_* {tb.t} REF {refs}, violations by rule "
                        f"{ {r: len(tb.violations(r)) for r in ('tRCD', 'tRP', 'tRAS', 'tRFC')} }")
            chk(refs >= 1, f"only {refs} REF on the wire: tRFC {tb.t['T_RFC']} not exercised")
            for r in ("tRCD", "tRP", "tRAS", "tRFC"):
                chk(not tb.violations(r),
                    f"{len(tb.violations(r))} {r} violations at the programmed "
                    f"{r} (above the narrow timer's range): {tb.violations(r)[:2]}")

        # the DRAM's view in CK (every traffic cell, lane or not)
        aud = tb.ck_audit()
        arules = sorted({v["rule"] for v in aud.violations})
        tb.log.info(f"CK AUDIT: {aud.checked} commands, {len(aud.acts)} ACT, "
                    f"{len(aud.violations)} violations {arules}")
        chk(aud.checked >= cnt["ACT"] + cnt["RD"] + cnt["WR"] and len(aud.acts) > 0,
            f"CK audit saw {aud.checked} commands / {len(aud.acts)} ACT for wire {cnt}")
        chk(not aud.violations, f"{len(aud.violations)} CK-level JEDEC violations "
                                f"{arules}; first {aud.violations[:4]}")
        lane = tb.dual_words()
        tb.log.info(f"LANE: {lane} (two-command words: a row command beside a "
                    f"column) dual_issue {tb.knobs.get('dual_issue', 0)} row_phase "
                    f"{tb.knobs.get('row_phase', 0)}")
        if tt in _LANE_RIDES:
            chk(lane["words"] >= 8, f"the row lane rode only {lane['words']} words "
                                    f"({lane}); the cell did not exercise it")
            rp = tb.knobs["row_phase"]
            off = sorted({(p, name) for _c, p, name, _b, _a in tb.wire
                          if name not in ("RD", "WR") and p != rp})
            chk(not off, f"row commands off row_phase {rp}: {off[:6]}")
        elif tt == "lane_clash" or not tb.knobs.get("dual_issue"):
            chk(lane["words"] == 0, f"{lane['words']} two-command words with the "
                                    f"lane gated off ({tt}): {lane}")

    for _ in range(20):
        await RisingEdge(dut.aclk)
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails[:12])


def _cmd(name):
    from CocoTBFramework.components.dfi.dfi_packet import DRAMCommand
    return getattr(DRAMCommand, name)


_GATE = ["init", "data", "lane"]
_FUNC = _GATE + ["refresh", "zq", "data_1clk", "lane_board", "lane_clash",
         "timing_ceiling"]
_TEST_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL")
               or "FUNC").upper()
_PARAMS = {"GATE": _GATE, "FUNC": _FUNC, "FULL": _FUNC}.get(_TEST_LEVEL, _FUNC)


@pytest.mark.parametrize("test_type", _PARAMS)
def test_gabbro_core(request, test_type):
    if test_type == "timing_ceiling" and os.environ.get("GABBRO_FIXED_TIMINGS", "0") == "1":
        pytest.skip("programs the timing inputs, which FIXED_TIMINGS replaces")
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "gabbro_core_tb"          # the DV wrapper, not gabbro_core
    test_name = f"test_gabbro_core_{test_type}"
    cell = _CELLS[test_type]
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/components/mem-ctrl-ip/perf-efficient-ip/"
                       "gabbro-ddr3-lpddr3/dv/filelists/gabbro_core_tb.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_gabbro_core",
        sim_build=sim_build, simulator="verilator",
        parameters={"ROW_WIDTH": str(ROW_WIDTH), "COL_WIDTH": str(COL_WIDTH),
                    "NUM_BANKS": str(NUM_BANKS),
                    "DRAM_BEAT_WIDTH": str(DRAM_BEAT_WIDTH),
                    "DRAM_DEVICE_WIDTH": str(DRAM_DEVICE_WIDTH),
                    "DFI_RATE": str(DFI_RATE), "DRAM_BL": str(DRAM_BL),
                    "DFI_CDC_EN": str(cell["cdc"]),
                    "FIXED_TIMINGS": os.environ.get("GABBRO_FIXED_TIMINGS", "0")},
        extra_env={"DUT": dut_name, "TEST_TYPE": test_type,
                   "TEST_LEVEL": _TEST_LEVEL, "COCOTB_LOG_LEVEL": "INFO",
                   "GABBRO_KNOBS": json.dumps(cell["knobs"]),
                   "GABBRO_N": str(cell["n"]),
                   "SEED": os.environ.get("SEED",
                                          str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE":
                       os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--assert",
                      "--public-flat-rw"],
        keep_files=True, timescale="1ns/1ps")
