# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""gabbro_top_geared: the CSR block, the AXI gearing and the reset synchronizers
around gabbro_core, checked by the framework's DFI slave.

What test_gabbro_core does not cover, and these cells do: every config input
of the core now comes from a PeakRDL register, programmed BY NAME through the
generated regmap; the host AXI is narrower than the 256-bit DFI word, so every
beat crosses axi4_dwidth_converter_wr/_rd and lands as a partial-strobe write.

Every cell, before anything else:

  reset    every register read back through the cpuif: software-writable bits
           (single pulses excepted), RSVD fields and the constant fields
           (ID, gear_ratio, wr_batch_max, memtype) == the RDL defaults; and
           the TIMINGS_* resets == gabbro_core's T_* defaults (the RDL says
           they are, and the JEDEC audit is built from the T_* parse).
  init     MR2, MR3, MR1, MR0, then ZQCL, on the wire, with each MRS value ==
           the CSR's MRx.VAL (MR0 | DLL reset); RESET# < CKE < first MRS;
           STATUS.init_done 0 before and 1 after; the mode-register shadow's
           decode read back through TIMINGS_CL_CWL_WR.CL / CWL / bl_dec and
           WRLVL_STATUS1.mr_wr == what the MR values encode.

The init cell uses the RESET MR values (the product's Genesys2 encodings); the
data cells program a different MR1 so a write is seen to reach the wire.

  data       host AXI 128 (half the DFI word), DFI_CDC_EN 1: write / mixed /
             read-back traffic, every byte compared, placement checked in the
             DRAM model, 0 wire JEDEC violations, REF on the wire ==
             REF_STATS_REF.VAL.
  data_h64   host AXI 64 (a quarter), DFI_CDC_EN 0 (the board's single clock).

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

from tbclasses.gabbro_core_tb import MRS_ORDER, DDR3_DLL_RESET  # noqa: E402
from tbclasses.gabbro_top_tb import GabbroTopTB, RESET_EQ_CORE_T  # noqa: E402

ROW_WIDTH, COL_WIDTH, NUM_BANKS = 15, 10, 8
DFI_RATE, DRAM_BL = 4, 8
DRAM_BEAT_WIDTH, DRAM_DEVICE_WIDTH = 64, 32

# init_done leads the wire ZQCL + tZQinit by the command path (test_gabbro_core).
_PIPE_SLACK = 16

# MR1 for the data cells: RTT_nom RZQ/6 (A6, A2) instead of the reset RZQ/4,
# so the wire value proves the write reached the init sequencer.
_MR1_ALT = 0x0044

_CELLS = {
    "init":     {"n": 0,  "host": 128, "cdc": 1, "mr1": None,     "knobs": {}},
    "data":     {"n": 96, "host": 128, "cdc": 1, "mr1": _MR1_ALT, "knobs": {}},
    "data_h64": {"n": 96, "host": 64,  "cdc": 0, "mr1": _MR1_ALT, "knobs": {}},
}


def _cmd(name):
    from CocoTBFramework.components.dfi.dfi_packet import DRAMCommand
    return getattr(DRAMCommand, name)


@cocotb.test(timeout_time=60, timeout_unit="sec")
async def cocotb_test_gabbro_top_geared(dut):
    tt = os.environ["TEST_TYPE"]
    cell = _CELLS[tt]
    knobs = json.loads(os.environ.get("GABBRO_KNOBS", "{}"))
    seed = int(os.environ.get("SEED", "1"))
    tb = GabbroTopTB(dut, host_width=cell["host"], row_width=ROW_WIDTH,
                     col_width=COL_WIDTH, num_banks=NUM_BANKS,
                     dram_beat_width=DRAM_BEAT_WIDTH,
                     dram_device_width=DRAM_DEVICE_WIDTH, dfi_rate=DFI_RATE,
                     dram_bl=DRAM_BL, overrides=knobs)
    fails = []

    def chk(c, m):
        if not c:
            fails.append(m)
            tb.log.error(m)

    tb.log.info(f"cell {tt} seed {seed} host {cell['host']}b cdc {cell['cdc']}")
    await tb.start()
    csr = tb.attach_csr()

    # ---- reset-value readback, before any write ----
    rfails, nregs, nbits = await csr.check_reset_values()
    tb.log.info(f"RESET CHECK: {nregs} registers, {nbits} bits compared, "
                f"{len(rfails)} mismatches")
    for m in rfails:
        chk(False, m)
    chk(nregs >= 50 and nbits > 500, f"reset check compared only {nregs} "
                                     f"registers / {nbits} bits")
    for (reg, fld), t_name in RESET_EQ_CORE_T.items():
        chk(csr.field_default(reg, fld) == tb.t[t_name],
            f"{reg}.{fld} resets to {csr.field_default(reg, fld)}, "
            f"gabbro_core {t_name} = {tb.t[t_name]}")
    chk(await csr.read_field("STATUS", "init_done") == 0,
        "STATUS.init_done set before the PHY reported init complete")

    # ---- program by name, then let init run ----
    mr = {i: csr.field_default(f"MR{i}", "VAL") for i in range(4)}
    if cell["mr1"] is not None:
        mr[1] = cell["mr1"]
    await tb.program_csrs(mr)
    ok = await tb.complete_init()
    chk(ok, "init_done never rose; nothing below it can be measured")
    assert ok, "init never completed"
    slave, ev = tb.dfi_slave, tb.pin_events

    # ---- init on the wire == the CSR values ----
    mrs = slave.mrs_log
    tb.log.info(f"mrs_log {[(c, b, hex(a)) for c, b, a in mrs]} pins {ev}")
    chk(len(mrs) == 4, f"expected exactly 4 MRS at init, saw {len(mrs)}")
    chk([b for _, b, _ in mrs] == list(MRS_ORDER),
        f"MRS order {[b for _, b, _ in mrs]} != {list(MRS_ORDER)} "
        f"(JESD79-3F: MR2, MR3, MR1, MR0)")
    csr_mr = {i: await csr.read_field(f"MR{i}", "VAL") for i in range(4)}
    chk(csr_mr == mr, f"MRx.VAL read back {csr_mr}, programmed {mr}")
    want = {0: csr_mr[0] | DDR3_DLL_RESET, 1: csr_mr[1], 2: csr_mr[2],
            3: csr_mr[3]}
    for b, a in want.items():
        got = slave.mode_regs.get(b)
        chk(got == a, f"MR{b} on the wire = {got!r}, CSR MR{b}.VAL "
                      f"(| DLL reset for MR0) = 0x{a:04X}")
    zqcl = int(slave.cmd_counts.get(_cmd("ZQCL"), 0))
    chk(zqcl == 1, f"ZQCL count {zqcl} at init, expected 1")
    chk(slave._last_zq is not None and mrs
        and slave._last_zq[0] > mrs[-1][0],
        f"ZQCL must follow MR0; last ZQ {slave._last_zq}")
    rr, cr = ev.get("reset_n_rise"), ev.get("cke_rise")
    chk(ev.get("reset_n_initial") == 0 and ev.get("cke_initial") == 0,
        "RESET#/CKE must start low")
    chk(rr is not None and cr is not None and mrs and rr < cr < mrs[0][0],
        f"need RESET# rise < CKE rise < first MRS, got {rr} {cr} "
        f"{mrs[0][0] if mrs else None}")
    idone = ev.get("init_done")
    chk(idone is not None and slave._last_zq is not None
        and idone - slave._last_zq[0] >= tb.jedec["tZQCL"] - _PIPE_SLACK,
        f"init_done {idone} too soon after the ZQCL {slave._last_zq}")
    chk(await csr.read_field("STATUS", "init_done") == 1,
        "STATUS.init_done does not read 1 after init")
    # the mode-register shadow's decode, through the CSR
    cl = await csr.read_field("TIMINGS_CL_CWL_WR", "CL")
    cwl = await csr.read_field("TIMINGS_CL_CWL_WR", "CWL")
    bl = await csr.read_field("TIMINGS_CL_CWL_WR", "bl_dec")
    wr = await csr.read_field("WRLVL_STATUS1", "mr_wr")
    wl_en = await csr.read_field("WRLVL_STATUS1", "wrlvl_en")
    exp_cl = 4 + ((csr_mr[0] >> 4) & 0x7) + (8 if csr_mr[0] & 0x4 else 0)
    exp_cwl = 5 + ((csr_mr[2] >> 3) & 0x7)
    exp_wr = {1: 5, 2: 6, 3: 7, 4: 8, 5: 10, 6: 12, 7: 14, 0: 16}[(csr_mr[0] >> 9) & 7]
    chk((cl, cwl, bl, wr, wl_en) == (exp_cl, exp_cwl, DRAM_BL, exp_wr, 0),
        f"MR decode via CSR CL {cl} CWL {cwl} BL {bl} WR {wr} wrlvl_en {wl_en}; "
        f"MR0/MR2 encode CL {exp_cl} CWL {exp_cwl} BL {DRAM_BL} WR {exp_wr}")
    tb.log.info(f"INIT CHECK: {len(mrs)} MRS {[hex(a) for _, _, a in mrs]}, "
                f"ZQCL {zqcl}, reset_n rise {rr}, cke rise {cr}, init_done "
                f"{idone}; CSR decode CL {cl} CWL {cwl} BL {bl} WR {wr}")

    if cell["n"] == 0:
        c0 = ev.get("counts_at_init_done", {})
        chk(not any(c0.get(_cmd(k), 0) for k in ("ACT", "RD", "WR", "PRE", "REF")),
            f"data-path commands before init_done: {c0}")
        for _ in range(200):
            await RisingEdge(dut.aclk)
        cnt = tb.counts()
        chk(cnt["ACT"] + cnt["RD"] + cnt["WR"] == 0,
            f"idle controller issued data commands: {cnt}")
    else:
        n = cell["n"]
        ref0 = await csr.read_field("REF_STATS_REF", "VAL")
        t0 = slave.dram.cycle
        fl, st = await tb.run_traffic(n, seed)
        fails.extend(fl)
        cycles = slave.dram.cycle - t0
        cnt = tb.counts()
        viol = slave.jedec_violations
        rules = sorted({v["rule"] for v in viol})
        ref_csr = await csr.read_field("REF_STATS_REF", "VAL")
        tb.log.info(f"TRAFFIC {st}, {cycles} cycles, commands {cnt}, "
                    f"jedec_checks {slave.jedec_checks}, violations "
                    f"{len(viol)} {rules}, REF_STATS_REF {ref0}->{ref_csr}, "
                    f"{getattr(tb, 'beats_per_word', 0)} host beats per DFI word")
        chk(st["mismatch"] == 0 and st["bad_placement"] == 0,
            f"data: {st['mismatch']} mismatches, {st['bad_placement']} "
            f"misplaced of {st['addresses']} addresses")
        chk(st["reads"] >= n and st["writes"] >= n, f"traffic did not run: {st}")
        ratio = getattr(tb, "beats_per_word", 0)
        chk(ratio == 256 // cell["host"],
            f"{ratio} host beats per DFI word in the address set, expected "
            f"{256 // cell['host']}: the partial-strobe path was not exercised")
        chk(cnt["ACT"] > 0 and cnt["RD"] + cnt["RDA"] > 0
            and cnt["WR"] + cnt["WRA"] > 0, f"no ACT/RD/WR on the wire: {cnt}")
        chk(slave.jedec_checks >= cnt["ACT"] + cnt["RD"] + cnt["WR"],
            f"audit saw {slave.jedec_checks} commands, wire carried {cnt}")
        chk(not viol, f"{len(viol)} JEDEC violations {rules}; first {viol[:3]}")
        chk(cnt["REF"] > 0, "no refresh during a data cell: tREFI never expired")
        chk(abs(ref_csr - cnt["REF"]) <= 1,
            f"REF_STATS_REF.VAL {ref_csr} vs {cnt['REF']} REF on the wire")

    tb.log.info(f"CSR accesses: {csr.accesses}")
    for _ in range(20):
        await RisingEdge(dut.aclk)
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails[:12])


_GATE = ["init", "data"]
_FUNC = _GATE + ["data_h64"]
_TEST_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL")
               or "FUNC").upper()
_PARAMS = {"GATE": _GATE, "FUNC": _FUNC, "FULL": _FUNC}.get(_TEST_LEVEL, _FUNC)


@pytest.mark.parametrize("test_type", _PARAMS)
def test_gabbro_top_geared(request, test_type):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "gabbro_top_geared_tb"     # the DV wrapper (phy_dfi_* aliases)
    test_name = f"test_gabbro_top_geared_{test_type}"
    cell = _CELLS[test_type]
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/components/mem-ctrl-ip/product-ip/"
                       "gabbro-ddr3-lpddr3/dv/filelists/gabbro_top_geared_tb.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_gabbro_top_geared",
        sim_build=sim_build, simulator="verilator",
        parameters={"HOST_AXI_DATA_WIDTH": str(cell["host"]),
                    "ROW_WIDTH": str(ROW_WIDTH), "COL_WIDTH": str(COL_WIDTH),
                    "NUM_BANKS": str(NUM_BANKS),
                    "DRAM_BEAT_WIDTH": str(DRAM_BEAT_WIDTH),
                    "DRAM_DEVICE_WIDTH": str(DRAM_DEVICE_WIDTH),
                    "DFI_RATE": str(DFI_RATE), "DRAM_BL": str(DRAM_BL),
                    "DFI_CDC_EN": str(cell["cdc"])},
        extra_env={"DUT": dut_name, "TEST_TYPE": test_type,
                   "TEST_LEVEL": _TEST_LEVEL, "COCOTB_LOG_LEVEL": "INFO",
                   "GABBRO_KNOBS": json.dumps(cell["knobs"]),
                   "SEED": os.environ.get("SEED",
                                          str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE":
                       os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--assert",
                      "--public-flat-rw", FIELD_COMBO_VLT],
        keep_files=True, timescale="1ns/1ps")
