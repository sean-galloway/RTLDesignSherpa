# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""diorite_core: AXI in, DDR4 DFI 4.0 out, checked by the framework's DFI slave.

Each cell must CHECK something and say how many events it saw (a checker that
saw zero events is a failure):

  init     MR3, MR6, MR5, MR4, MR2, MR1, MR0, then ZQCL, in that order, from the
           DFI slave's mrs_log; mode_regs == the driven images (each MR on its
           flat {BG, BA}: MR4..MR6 carry BG0 = 1); RESET# then CKE rise in
           order before the first MRS; init_done held for tDLLK / tZQinit after
           the ZQCL; no data command before init_done or while idle.
  data     random write / mixed / read-back traffic across all 16 banks at the
           sim design point (row 15, col 10, DFI_RATE 4, 64 b per phase, 256 b
           AXI, x32 DQ, BL8): every byte compared, placement checked in the
           DRAM model, 0 wire JEDEC violations, dfi_bg == bank[3:2] on every
           command.
  data_1clk  the same with DFI_CDC_EN = 0 (one clock, no crossing).
  refresh  tREFI short enough for many REFs during traffic; REF count on the
           wire against the refresh counter; 0 tRFC violations.
  zq       zq_en with a short interval: ZQCS on the wire, 0 tZQCS / ZQ_bank_open
           violations, only the init ZQCL.
  ddr4_encoding
           init plus traffic with frequent refresh, then the raw pins
           re-decoded by the JESD79-4 command truth table (ACT_n low is
           ACTIVATE, nothing else), without the BFM, and held against what the
           controller meant: exactly the 7 init MRS in order, REF equal to the
           refresh counter, no reserved code, and the same per-command counts
           the DFI slave decoded. This cell was a strict xfail while
           mc_xddr4_dfi_cmd_formatter drove MRS and REF with ACT_n low (11
           commands a device decodes as ACTIVATE); memory-controllers BUG-024
           fixed the formatter and every cell now decodes by JESD79-4.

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

from tbclasses.diorite_core_tb import (  # noqa: E402
    MRS_ORDER, DioriteCoreTB, ddr4_bank_probe, ddr4_init_image_errors,
    ddr4_init_mrs_errors, ddr4_init_wire_image,
)

ROW_WIDTH, COL_WIDTH, NUM_BANKS = 15, 10, 16
DFI_RATE, DRAM_BL = 4, 8
DRAM_BEAT_WIDTH, DRAM_DEVICE_WIDTH = 64, 32

# init_done is raised from the controller's issue time of the ZQCL; the
# command then crosses CMD_DELAY (5 + 2 x BURST_WORDS = 7) plus the DFI plane
# before it reaches the wire, so init_done leads wire-ZQCL + tZQinit by that
# latency. The window the DRAM sees is policed by the wire audit (tZQCL).
_PIPE_SLACK = 16

# Per-cell knobs, handed to the runner explicitly (extra_env), not patched in.
_CELLS = {
    # requests queued before init_done: the first ACT goes out at once
    "queued_init": {"n": 0, "cdc": 1, "knobs": {}},
    "init":          {"n": 0,  "cdc": 1, "knobs": {}},
    "data":          {"n": 96, "cdc": 1, "knobs": {}},
    "data_1clk":     {"n": 96, "cdc": 0, "knobs": {}},
    "refresh":       {"n": 96, "cdc": 1, "knobs": {"t_refi": 200}},
    "zq":            {"n": 96, "cdc": 1, "knobs": {"zq_en": 1, "zq_interval": 300}},
    # pages held open: the ZQ request has to close the rows itself (ISSUE-038);
    # no refresh in the run: an all-bank refresh would close them for it
    "zq_open":       {"n": 96, "cdc": 1, "knobs": {"zq_en": 1, "zq_interval": 300,
                                                   "page_mode": 1, "t_refi": 60000}},
    "zq_hybrid":     {"n": 96, "cdc": 1, "knobs": {"zq_en": 1, "zq_interval": 300,
                                                   "page_mode": 4, "t_refi": 60000}},
    "ddr4_encoding": {"n": 32, "cdc": 1, "knobs": {"t_refi": 200}},
    "bank_groups":   {"n": 0,  "cdc": 1, "knobs": {}},
}


def _cell_kind(tt):
    return "data" if tt in ("data_1clk", "ddr4_encoding") else tt


def _cmd(name):
    from CocoTBFramework.components.dfi.dfi_packet import DRAMCommand
    return getattr(DRAMCommand, name)


@cocotb.test(timeout_time=120, timeout_unit="sec")
async def cocotb_test_diorite_core(dut):
    tt = os.environ["TEST_TYPE"]
    kind = _cell_kind(tt)
    knobs = json.loads(os.environ.get("DIORITE_KNOBS", "{}"))
    n = int(os.environ.get("DIORITE_N", "0"))
    seed = int(os.environ.get("SEED", "1"))
    tb = DioriteCoreTB(dut, row_width=ROW_WIDTH, col_width=COL_WIDTH,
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
    early = []
    if tt == "queued_init":
        early = [cocotb.start_soon(tb._write(j, a, j + 1)) for j, a in
                 enumerate(tb.make_addresses(random.Random(seed), 8))]
    ok = await tb.complete_init()
    chk(ok, "init_done never rose; nothing below it can be measured")
    assert ok, f"init never completed (init_err_o {tb.sig('init_err_o')})"
    slave, ev = tb.dfi_slave, tb.pin_events

    # ---- the init checks run in EVERY cell: the sequence is the foundation ----
    mrs = slave.mrs_log
    tb.log.info(f"mrs_log {[(c, b, hex(a)) for c, b, a in mrs]} pins {ev}")
    chk(len(mrs) == len(MRS_ORDER),
        f"expected exactly {len(MRS_ORDER)} MRS at init, saw {len(mrs)}")
    chk([b for _, b, _ in mrs] == list(MRS_ORDER),
        f"MRS order (flat bank) {[b for _, b, _ in mrs]} != {list(MRS_ORDER)}")
    # the values a device decodes ({BG0, BA1, BA0} selects the register):
    # each image, MR0 with DLL reset ORed in, MR5 with the data mask on and
    # the DBI bits forced to 0 (memory-controllers BUG-027 / 028 / 029)
    mrs_wire = getattr(slave, "mrs_wire", [])
    for e in ddr4_init_mrs_errors(mrs_wire) + ddr4_init_image_errors(mrs_wire, tb.mr):
        chk(False, e)
    for b, a in tb.mr.items():
        chk(slave.mode_regs.get(b) == ddr4_init_wire_image(b, a),
            f"mode_regs[{b}] = {slave.mode_regs.get(b)!r}, driven 0x{a:X}")
    chk(tb.sig("init_err_o") == 0, "init_err_o set on a DDR4 build")
    zqcl = int(slave.cmd_counts.get(_cmd("ZQCL"), 0))
    chk(zqcl >= 1, "no ZQCL decoded on the wire")
    chk(slave._last_zq is not None and mrs and (kind != "init" or (
        slave._last_zq[1] == _cmd("ZQCL") and slave._last_zq[0] > mrs[-1][0])),
        f"ZQCL must follow MR0; last ZQ {slave._last_zq}, "
        f"last MRS cycle {mrs[-1][0] if mrs else None}")
    chk(ev.get("reset_n_initial") == 0 and ev.get("cke_initial") == 0,
        f"RESET#/CKE must start low, saw {ev.get('reset_n_initial')}/"
        f"{ev.get('cke_initial')}")
    rr, cr = ev.get("reset_n_rise"), ev.get("cke_rise")
    chk(rr is not None and cr is not None and mrs and rr < cr < mrs[0][0],
        f"need RESET# rise < CKE rise < first MRS, got {rr} {cr} "
        f"{mrs[0][0] if mrs else None}")
    chk(int(dut.phy_dfi_cke.value) & 1 and int(dut.phy_dfi_reset_n.value),
        "RESET#/CKE not high after init")
    idone = ev.get("init_done")

    if tt == "queued_init":
        # memory-controllers BUG-040: init_done follows the ZQCL by tZQinit at
        # the sequencer, but the ZQCL reaches the wire a release delay later
        t_zq = slave._last_zq[0]
        for t in early:
            await t
        for _ in range(40):
            await RisingEdge(dut.aclk)
        acts = [w[0] for w in tb.wire if w[1] == 0]   # act_n low
        chk(acts, "no ACT on the wire: nothing was tested")
        gap, need = (acts[0] if acts else 0) - t_zq, tb.jedec["tZQCL"]
        tb.log.info(f"ZQINIT CHECK: first ACT {gap} cycles after the ZQCL on the "
                    f"wire, tZQinit {need}")
        chk(gap >= need, f"first ACT {gap} cycles after the ZQCL, tZQinit is {need}")
        chk(not slave.jedec_violations,
            f"JEDEC violations: {slave.jedec_violations[:3]}")
        assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails)
        return

    if tt == "bank_groups":
        # Two addresses that differ only in the bank-group bits, two that
        # differ only in the bank-address bits: all four hold their own data,
        # and each sits where a DDR4 device keeps it, by the BG / BA pins
        # (the alias andesite had, memory-controllers BUG-026).
        async def _wr(addr, data):
            await tb._write(0, addr, data)

        async def _rd(addr):
            return await tb._read(0, addr)

        async def _settle():
            for _ in range(80):
                await RisingEdge(dut.aclk)
        for e in await ddr4_bank_probe(
                _wr, _rd, tb.peek_device, _settle, col_width=COL_WIDTH,
                device_bytes=DRAM_DEVICE_WIDTH // 8,
                beat_bytes=tb.bytes_per_beat):
            chk(False, e)
        chk(not slave.jedec_violations,
            f"JEDEC violations in the bank probe: {slave.jedec_violations[:3]}")
        assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails)
        return

    if kind == "init":
        c0 = ev.get("counts_at_init_done", {})
        chk(idone is not None and slave._last_zq is not None
            and idone - slave._last_zq[0] >= tb.jedec["tZQCL"] - _PIPE_SLACK,
            f"init_done {idone} came only "
            f"{(idone or 0) - (slave._last_zq or (0,))[0]} cycles after the "
            f"ZQCL on the wire; tZQinit/tDLLK is {tb.jedec['tZQCL']} "
            f"(allowing {_PIPE_SLACK} for the command path)")
        chk(not any(c0.get(_cmd(k), 0) for k in ("ACT", "RD", "WR", "PRE", "REF")),
            f"data-path commands before init_done: {c0}")
        for _ in range(200):
            await RisingEdge(dut.aclk)
        cnt = tb.counts()
        chk(cnt["ACT"] + cnt["RD"] + cnt["WR"] == 0,
            f"idle controller issued data commands: {cnt}")
        tb.log.info(f"INIT CHECK: {len(mrs)} MRS, ZQCL {zqcl}, reset_n rise "
                    f"{rr}, cke rise {cr}, first MRS {mrs[0][0] if mrs else None}, "
                    f"ZQCL cycle {slave._last_zq[0] if slave._last_zq else None}, "
                    f"init_done {idone}")
    else:
        t0 = slave.dram.cycle
        fl, st = await tb.run_traffic(n, seed)
        fails.extend(fl)
        cycles = slave.dram.cycle - t0
        cnt = tb.counts()
        viol = slave.jedec_violations
        rules = sorted({v["rule"] for v in viol})
        enc = tb.jedec_encoding()
        tb.log.info(f"TRAFFIC {st}, {cycles} cycles, commands {cnt}, "
                    f"jedec_checks {slave.jedec_checks}, violations "
                    f"{len(viol)} {rules}, writes_committed "
                    f"{slave.writes_committed} reads_served {slave.reads_served}, "
                    f"wire {enc['commands']} commands, reserved codes "
                    f"{len(enc['illegal'])}, bg mismatches {enc['bg_mismatch']}, "
                    f"DRAM-model rule hits {tb.soft_counts()}, (CK units, soft: not a verdict), raw wire "
                    f"{enc['by_cmd']} (column commands carry A10 = AP)")
        chk(st["mismatch"] == 0 and st["bad_placement"] == 0,
            f"data: {st['mismatch']} mismatches, {st['bad_placement']} "
            f"misplaced of {st['addresses']} addresses")
        chk(st["reads"] >= n and st["writes"] >= n, f"traffic did not run: {st}")
        chk(st["banks"] == NUM_BANKS, f"traffic reached {st['banks']} of {NUM_BANKS} banks")
        chk(cnt["ACT"] > 0 and cnt["RD"] + cnt["RDA"] > 0
            and cnt["WR"] + cnt["WRA"] > 0, f"no ACT/RD/WR on the wire: {cnt}")
        chk(slave.jedec_checks >= cnt["ACT"] + cnt["RD"] + cnt["WR"],
            f"audit saw {slave.jedec_checks} commands, wire carried {cnt}")
        chk(not viol, f"{len(viol)} JEDEC violations {rules}; first {viol[:3]}")
        chk(enc["commands"] > 0 and enc["bg_mismatch"] == 0,
            f"dfi_bg != dfi_bank[3:2] on {enc['bg_mismatch']} of "
            f"{enc['commands']} commands")
        chk(enc["act_rows"] > 0 and not enc["act_row_mismatch"],
            f"{len(enc['act_row_mismatch'])} of {enc['act_rows']} ACTs carry a "
            f"row on RAS_n/CAS_n/WE_n (A16/A15/A14) that is not the row on "
            f"dfi_address; first (cycle, pin row, address row) "
            f"{enc['act_row_mismatch'][:3]}")
        chk(slave.act_rows_checked >= enc["act_rows"] > 0,
            f"slave checked {slave.act_rows_checked} ACT rows, wire carried "
            f"{enc['act_rows']}")
        chk(enc["act_row_a14"] == {0, 1},
            f"traffic must open rows with A14 = 0 and A14 = 1 to judge the "
            f"pin carriage, saw A14 in {sorted(enc['act_row_a14'])}")

        if tt == "refresh":
            refs = cnt["REF"]
            expect = cycles // tb.knobs["t_refi"]
            tb.log.info(f"REFRESH CHECK: {refs} REF over {cycles} cycles at "
                        f"tREFI {tb.knobs['t_refi']} (>= {expect // 2} expected); "
                        f"counter {tb.sig('obs_ref_grants_total_o')}")
            chk(refs >= max(4, expect // 2),
                f"only {refs} REF in {cycles} cycles at tREFI {tb.knobs['t_refi']}")
            chk(abs(tb.sig("obs_ref_grants_total_o") - refs) <= 1,
                f"refresh counter {tb.sig('obs_ref_grants_total_o')} vs {refs} "
                f"REF on the wire")
            chk(not tb.violations("tRFC"), "tRFC violations")
        if tt in ("zq", "zq_open", "zq_hybrid"):
            zqcs = cnt["ZQCS"]
            expect = cycles // (tb.knobs["zq_interval"] + tb.t_zqcs + 50)
            tb.log.info(f"ZQ CHECK: {zqcs} ZQCS over {cycles} cycles at interval "
                        f"{tb.knobs['zq_interval']}; zq_total {tb.sig('zq_total_o')}; "
                        f"ZQCL {cnt['ZQCL']}")
            chk(zqcs >= max(3, expect // 2), f"only {zqcs} ZQCS (>= {expect // 2})")
            chk(abs(tb.sig("zq_total_o") - zqcs) <= 1,
                f"zq_total {tb.sig('zq_total_o')} vs {zqcs} ZQCS on the wire")
            chk(cnt["ZQCL"] == 1, f"ZQCL count {cnt['ZQCL']}, expected only the init one")
            chk(not tb.violations("tZQCS"), "tZQCS violations")
            chk(not tb.violations("ZQ_bank_open"), "ZQ_bank_open violations")
        if tt == "ddr4_encoding":
            by = enc["by_cmd"]
            refs_meant = tb.sig("obs_ref_grants_total_o")
            tb.log.info(f"ENCODING CHECK: {enc['commands']} commands by "
                        f"JESD79-4 {by}, MRS banks {enc['mrs_banks']}, "
                        f"{len(enc['illegal'])} reserved codes; controller "
                        f"meant {len(MRS_ORDER)} MRS, {refs_meant} REF")
            chk(by.get("REF", 0) > 0 and by.get("MRS", 0) > 0
                and by.get("ACT", 0) > 0,
                f"the cell needs MRS, REF and ACT on the wire to judge them: {by}")
            chk(not enc["illegal"],
                f"{len(enc['illegal'])} reserved JESD79-4 codes on the wire; "
                f"first {enc['illegal'][:3]}")
            # what the controller meant, from sources that do not decode pins
            chk(enc["mrs_banks"] == list(MRS_ORDER),
                f"JESD79-4 decode sees MRS on banks {enc['mrs_banks']}, the "
                f"init sequence is {list(MRS_ORDER)}")
            chk(abs(refs_meant - by.get("REF", 0)) <= 1,
                f"JESD79-4 decode sees {by.get('REF', 0)} REF, the refresh "
                f"counter granted {refs_meant}")
            # a device and the DFI slave must agree on every command class
            # (the slave splits RD/RDA, WR/WRA, PRE/PREA, ZQCS/ZQCL on A10)
            pairs = {"ACT": ("ACT",), "MRS": ("MRS",), "REF": ("REF",),
                     "RD": ("RD", "RDA"), "WR": ("WR", "WRA"),
                     "PRE": ("PRE", "PREA"), "ZQ": ("ZQCS", "ZQCL")}
            for k, names in pairs.items():
                bfm = sum(cnt[x] for x in names)
                chk(abs(bfm - by.get(k, 0)) <= 1,
                    f"{k}: raw-pin JESD79-4 decode {by.get(k, 0)} vs the DFI "
                    f"slave's {bfm}")

    for _ in range(20):
        await RisingEdge(dut.aclk)
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails[:12])


_GATE = ["init", "data"]
_FUNC = _GATE + ["data_1clk", "refresh", "zq", "zq_open", "zq_hybrid",
                 "ddr4_encoding", "bank_groups",
                 "queued_init"]
_TEST_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL")
               or "FUNC").upper()
_PARAMS = {"GATE": _GATE, "FUNC": _FUNC, "FULL": _FUNC}.get(_TEST_LEVEL, _FUNC)


@pytest.mark.parametrize("test_type", _PARAMS)
def test_diorite_core(request, test_type):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "diorite_core_tb"          # the DV wrapper, not diorite_core
    test_name = f"test_diorite_core_{test_type}"
    cell = _CELLS[test_type]
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/components/mem-ctrl-ip/perf-efficient-ip/"
                       "diorite-ddr4-lpddr4/dv/filelists/diorite_core_tb.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_diorite_core",
        sim_build=sim_build, simulator="verilator",
        parameters={"ROW_WIDTH": str(ROW_WIDTH), "COL_WIDTH": str(COL_WIDTH),
                    "NUM_BANKS": str(NUM_BANKS),
                    "DRAM_BEAT_WIDTH": str(DRAM_BEAT_WIDTH),
                    "DRAM_DEVICE_WIDTH": str(DRAM_DEVICE_WIDTH),
                    "DFI_RATE": str(DFI_RATE), "DRAM_BL": str(DRAM_BL),
                    "DFI_CDC_EN": str(cell["cdc"]),
                    "FIXED_TIMINGS": os.environ.get("DIORITE_FIXED_TIMINGS", "0")},
        extra_env={"DUT": dut_name, "TEST_TYPE": test_type,
                   "TEST_LEVEL": _TEST_LEVEL, "COCOTB_LOG_LEVEL": "INFO",
                   "DIORITE_KNOBS": json.dumps(cell["knobs"]),
                   "DIORITE_N": str(cell["n"]),
                   "SEED": os.environ.get("SEED",
                                          str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE":
                       os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--assert",
                      "--public-flat-rw"],
        keep_files=True, timescale="1ns/1ps")
