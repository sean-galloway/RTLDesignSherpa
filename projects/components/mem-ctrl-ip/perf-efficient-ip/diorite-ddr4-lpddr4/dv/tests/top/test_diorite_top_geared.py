# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""diorite_top_geared: the CSR block, the AXI gearing and the reset synchronizers
around diorite_core, checked by the framework's DFI slave.

What test_diorite_core does not cover, and these cells do: every config input
of the core comes from a PeakRDL register, programmed BY NAME through the
generated regmap, and the host AXI can be narrower than the 256-bit DFI word,
so beats cross axi4_dwidth_converter_wr/_rd and land as partial-strobe writes.

Every cell, in this order (see diorite_top_tb for why the order is forced):
  reset    every register read back through the cpuif: software-writable bits
           (single pulses excepted), RSVD fields and the constant fields
           (ID, BUILD, wr_batch_max) == the RDL defaults; ID.module_id 0xD6,
           n_phases 4; DFI_PHASE.gear_ratio (read-only, the build's) reads
           log2(DFI_RATE) and ignores a write; the TIMINGS_* resets (with
           TIMINGS_BG_LS) == diorite_core's T_* defaults.
  init 1   from reset, on the RDL reset values (t_init 50000, so tINIT1 +
           tINIT3 = 150000 cycles): MR3, MR6, MR5, MR4, MR2, MR1, MR0, then
           ZQCL, with every MRS value == the RDL reset of MRx.VAL; RESET# <
           CKE < first MRS; STATUS.init_done 1, init_error 0.
  init 2   the scaled waits and a new MR set programmed by name, then
           CTRL.init_force_restart (at idle): 7 more MRS in the same order
           carrying the programmed values, a second ZQCL, init_done back to 1,
           CTRL.init_force_restart reads 0 (single pulse). In the init cell the
           MR set is chosen so the mode-register shadow's decode is
           information: MR_DECODE.rtt_nom / rtt_wr / rtt_park / rd_dbi_en /
           wr_dbi_en == what the programmed images encode (rd 1 / wr 0, not
           both alike), parity_enable 0.
  traffic  (data cells) write / mixed / read-back after init 2, every byte
           compared, placement checked in the DRAM model, 0 wire JEDEC
           violations against the CSR's timings, dfi_bg == bank[3:2].

  data       host AXI 128 (half the DFI word), DFI_CDC_EN 1
  data_h256  host AXI 256 == the DFI word (the converters' width-equal branch),
             DFI_CDC_EN 0 (one clock)
  zq         ZQ_CFG.zq_enable + ZQ_INTERVAL (150) by name: ZQCS on the wire
             (at least one: the rate is the core cell's check, see below),
             ZQ_STATUS.zqcs_total == the wire count, 0 tZQCS violations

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

from tbclasses.diorite_core_tb import (  # noqa: E402
    MRS_ORDER, ddr4_init_image_errors, ddr4_init_mrs_errors,
    ddr4_init_wire_image,
)
from tbclasses.diorite_top_tb import DioriteTopTB, RESET_EQ_CORE_T  # noqa: E402

ROW_WIDTH, COL_WIDTH, NUM_BANKS = 15, 10, 16
DFI_RATE, DRAM_BL = 4, 8
DRAM_BEAT_WIDTH, DRAM_DEVICE_WIDTH = 64, 32
_PIPE_SLACK = 16
# init 1 at the RDL resets: tINIT1 50000 + tINIT3 100000 + tCKE 54 + MRS + ZQ
_INIT1_MAX = 200_000

# init-cell MR set: the decode fields each take a value the reset does not.
#   MR1 RTT_NOM [10:8] = 1   MR2 RTT_WR [11:9] = 1
#   MR5 RTT_PARK [8:6] = 3, DM [10] = 1, parity [2:0] = 0, and BOTH DBI bits
#   SET (RD_DBI [12], WR_DBI [11]): DBI is not supported, so the init MRS must
#   carry them as 0, MR_DECODE must read 0 for both and the DFI plane's DBI
#   enables must be 0 (memory-controllers BUG-028).
_MR_DECODE_SET = {0: 0x0210, 1: 0x0101, 2: 0x0200, 3: 0x0000,
                  4: 0x0010, 5: 0x1CC0, 6: 0x0400}

_CELLS = {
    "init":      {"n": 0,  "host": 128, "cdc": 1, "knobs": {}},
    "data":      {"n": 96, "host": 128, "cdc": 1, "knobs": {}},
    "data_h256": {"n": 96, "host": 256, "cdc": 0, "knobs": {}},
    "zq":        {"n": 96, "host": 128, "cdc": 1,
                  "knobs": {"zq_en": 1, "zq_interval": 150}},
}


def _cmd(name):
    from CocoTBFramework.components.dfi.dfi_packet import DRAMCommand
    return getattr(DRAMCommand, name)


async def _wait_init_done(dut, level, max_cycles):
    for _ in range(max_cycles):
        await RisingEdge(dut.aclk)
        if int(dut.init_done_o.value) == level:
            return True
    return False


@cocotb.test(timeout_time=900, timeout_unit="sec")
async def cocotb_test_diorite_top_geared(dut):
    tt = os.environ["TEST_TYPE"]
    cell = _CELLS[tt]
    knobs = json.loads(os.environ.get("DIORITE_KNOBS", "{}"))
    n = int(os.environ.get("DIORITE_N", "0"))
    seed = int(os.environ.get("SEED", "1"))
    tb = DioriteTopTB(dut, host_width=cell["host"], row_width=ROW_WIDTH,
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
    slave = tb.dfi_slave

    # ---- reset-value readback, before any write ----
    rfails, nregs, nbits = await csr.check_reset_values()
    tb.log.info(f"RESET CHECK: {nregs} registers, {nbits} bits compared, "
                f"{len(rfails)} mismatches")
    for m in rfails:
        chk(False, m)
    chk(nregs >= 90 and nbits > 800,
        f"reset check compared only {nregs} registers / {nbits} bits")
    chk(await csr.read_field("ID", "module_id") == 0xD6, "ID.module_id != 0xD6")
    chk(await csr.read_field("ID", "n_phases") == DFI_RATE, "ID.n_phases != DFI_RATE")
    gear = DFI_RATE.bit_length() - 1
    got = await csr.read_field("DFI_PHASE", "gear_ratio")
    chk(got == gear, f"DFI_PHASE.gear_ratio reads {got}, log2(DFI_RATE) = {gear}")
    await csr._access(csr.addr("DFI_PHASE"), True, csr.default("DFI_PHASE") ^ (0x3 << 7))
    got = await csr.read_field("DFI_PHASE", "gear_ratio")
    chk(got == gear, f"DFI_PHASE.gear_ratio reads {got} after a write, want {gear}")
    await csr._access(csr.addr("DFI_PHASE"), True, csr.default("DFI_PHASE"))
    for (reg, fld), t_name in RESET_EQ_CORE_T.items():
        chk(csr.field_default(reg, fld) == tb.t[t_name],
            f"{reg}.{fld} resets to {csr.field_default(reg, fld)}, "
            f"diorite_core {t_name} = {tb.t[t_name]}")
    # FIXED_TIMINGS (memory-controllers MC-051): a write to a timing field is dropped
    # and the constant reads back; tREFI, and every field of a runtime build, takes it
    fixed = os.environ.get("DIORITE_FIXED_TIMINGS", "0") == "1"
    for reg, fld in RESET_EQ_CORE_T:
        was = csr.field_default(reg, fld)
        await csr.write(reg, **{fld: was ^ 1})
        got, want = await csr.read_field(reg, fld), was if fixed and fld != "tREFI" else was ^ 1
        chk(got == want, f"{reg}.{fld} reads {got} after writing {was ^ 1}, want {want} (FIXED_TIMINGS {int(fixed)})")
        await csr.write(reg, **{fld: was})

    # ---- init 1: from reset, on the RDL reset values ----
    reset_mr = {i: csr.field_default(f"MR{i}", "VAL") for i in range(7)}
    slave.set_init_complete(1)
    ok = await _wait_init_done(dut, 1, _INIT1_MAX)
    chk(ok, f"init 1 (RDL reset waits) did not finish in {_INIT1_MAX} cycles")
    assert ok, f"init 1 never completed (init_err_o {int(dut.init_err_o.value)})"
    for _ in range(4):
        await RisingEdge(dut.aclk)
    mrs1 = list(slave.mrs_log)
    ev = tb.pin_events
    tb.log.info(f"INIT 1: mrs {[(c, b, hex(a)) for c, b, a in mrs1]} pins "
                f"{ {k: v for k, v in ev.items() if k != 'counts_at_init_done'} }")
    chk([b for _, b, _ in mrs1] == list(MRS_ORDER),
        f"init 1 MRS order {[b for _, b, _ in mrs1]} != {list(MRS_ORDER)}")
    # the RDL reset images as a device decodes them: the register is {BG0,
    # BA1, BA0}; MR0 goes out with DLL reset, MR5 with the data mask ON (the
    # controller pads partial bursts with zero-strobe beats, BUG-027) and no
    # DBI. reset_mr is read from the generated regmap by name.
    for e in (ddr4_init_mrs_errors(slave.mrs_wire)
              + ddr4_init_image_errors(slave.mrs_wire, reset_mr)):
        chk(False, f"init 1 (RDL resets): {e}")
    for b, a in reset_mr.items():
        chk(slave.mode_regs.get(b) == ddr4_init_wire_image(b, a),
            f"init 1: MR{b} on the wire {slave.mode_regs.get(b)!r}, RDL reset 0x{a:04X}")
    zq1 = int(slave.cmd_counts.get(_cmd("ZQCL"), 0))
    chk(zq1 == 1, f"init 1: ZQCL count {zq1}, expected 1")
    rr, cr = ev.get("reset_n_rise"), ev.get("cke_rise")
    chk(ev.get("reset_n_initial") == 0 and ev.get("cke_initial") == 0,
        "RESET#/CKE must start low")
    chk(rr is not None and cr is not None and mrs1 and rr < cr < mrs1[0][0],
        f"need RESET# rise < CKE rise < first MRS, got {rr} {cr} "
        f"{mrs1[0][0] if mrs1 else None}")
    chk(await csr.read_field("STATUS", "init_done") == 1, "STATUS.init_done != 1 after init 1")
    chk(await csr.read_field("STATUS", "init_error") == 0, "STATUS.init_error set on DDR4")

    # ---- init 2: program by name, restart at idle ----
    mr2 = dict(_MR_DECODE_SET) if tt == "init" else dict(tb.mr)
    await tb.program_csrs(mr2)
    await tb.audit_from_csr()
    n_mrs = len(slave.mrs_log)
    await csr.write("CTRL", init_force_restart=1)
    fell = await _wait_init_done(dut, 0, 200)
    chk(fell, "init_done did not fall after CTRL.init_force_restart")
    ok = await _wait_init_done(dut, 1, 4000)
    chk(ok, "init 2 did not finish after the restart")
    assert ok, "init 2 never completed"
    for _ in range(4):
        await RisingEdge(dut.aclk)
    mrs2 = list(slave.mrs_log)[n_mrs:]
    tb.log.info(f"INIT 2: mrs {[(c, b, hex(a)) for c, b, a in mrs2]}")
    chk([b for _, b, _ in mrs2] == list(MRS_ORDER),
        f"init 2 MRS order {[b for _, b, _ in mrs2]} != {list(MRS_ORDER)}")
    got_wire = {b: a for _, b, a in mrs2}
    want_wire = {b: ddr4_init_wire_image(b, a) for b, a in mr2.items()}
    chk(got_wire == want_wire,
        f"init 2 MRS values {got_wire} != programmed {mr2} as sent {want_wire}")
    for e in ddr4_init_image_errors(slave.mrs_wire, mr2):
        chk(False, f"init 2 (programmed): {e}")
    csr_mr = {i: await csr.read_field(f"MR{i}", "VAL") for i in range(7)}
    chk(csr_mr == mr2, f"MRx.VAL read back {csr_mr}, programmed {mr2}")
    zq2 = int(slave.cmd_counts.get(_cmd("ZQCL"), 0))
    chk(zq2 == 2, f"ZQCL count {zq2} after the restart, expected 2")
    chk(await csr.read_field("CTRL", "init_force_restart") == 0,
        "CTRL.init_force_restart does not read 0 (single pulse)")
    chk(await csr.read_field("STATUS", "init_done") == 1, "STATUS.init_done != 1 after init 2")

    dec = {f: await csr.read_field("MR_DECODE", f) for f in
           ("rtt_nom", "rtt_wr", "rtt_park", "rd_dbi_en", "wr_dbi_en", "parity_enable")}
    # DBI is not supported: the two enables read 0 whatever MR5.VAL holds
    want = {"rtt_nom": (mr2[1] >> 8) & 7, "rtt_wr": (mr2[2] >> 9) & 7,
            "rtt_park": (mr2[5] >> 6) & 7, "rd_dbi_en": 0,
            "wr_dbi_en": 0, "parity_enable": 0}
    tb.log.info(f"MR_DECODE {dec}, from the images {want}")
    chk(dec == want, f"MR_DECODE {dec} != the programmed images' decode {want}")
    plane = dut.u_top.u_core.u_dfi_plane
    dbi_in = (int(plane.rd_dbi_en_i.value), int(plane.wr_dbi_en_i.value))
    chk(dbi_in == (0, 0),
        f"mc_dfi_4p0_plane (rd_dbi_en_i, wr_dbi_en_i) = {dbi_in} with MR5.VAL "
        f"0x{mr2[5]:04X}: DBI is not implemented, the enables must be 0")
    if tt == "init":
        chk(mr2[5] & 0x1800 == 0x1800,
            f"the init cell must program both MR5 DBI bits to judge them: 0x{mr2[5]:04X}")

    if n > 0:
        cnt0 = tb.counts()
        t0 = slave.dram.cycle
        fl, st = await tb.run_traffic(n, seed)
        cycles = slave.dram.cycle - t0
        fails.extend(fl)
        cnt = tb.counts()
        viol = slave.jedec_violations
        rules = sorted({v["rule"] for v in viol})
        enc = tb.jedec_encoding()
        tb.log.info(f"TRAFFIC {st}, commands {cnt}, jedec_checks "
                    f"{slave.jedec_checks}, violations {len(viol)} {rules}, "
                    f"audit {tb.jedec}, bg mismatches {enc['bg_mismatch']} of "
                    f"{enc['commands']}")
        chk(st["mismatch"] == 0 and st["bad_placement"] == 0,
            f"data: {st['mismatch']} mismatches, {st['bad_placement']} "
            f"misplaced of {st['addresses']} addresses")
        chk(st["reads"] >= n and st["writes"] >= n, f"traffic did not run: {st}")
        chk(st["banks"] == NUM_BANKS, f"traffic reached {st['banks']} of {NUM_BANKS} banks")
        chk(cnt["ACT"] > cnt0["ACT"] and cnt["RD"] > cnt0["RD"] and cnt["WR"] > cnt0["WR"],
            f"no ACT/RD/WR on the wire: {cnt}")
        chk(not viol, f"{len(viol)} JEDEC violations {rules}; first {viol[:3]}")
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
        chk(enc["commands"] > 0 and enc["bg_mismatch"] == 0,
            f"dfi_bg != dfi_bank[3:2] on {enc['bg_mismatch']} commands")
        if tt == "zq":
            zqcs = cnt["ZQCS"]
            total = await csr.read_field("ZQ_STATUS", "zqcs_total")
            # This cell checks the CSR path (zq_enable / ZQ_INTERVAL reach the
            # controller, ZQ_STATUS counts the wire), not the ZQ rate: at the
            # product's reset paging (hybrid, banks left open) a ZQCS asked for
            # on expiry is granted only when the banks drain, so the count per
            # window depends on the traffic's idle gaps (2 in 2553 cycles at
            # interval 150, SEED 7, 2026-12-29; reported against MC-066). The
            # rate is test_diorite_core[zq]'s check, at closed paging.
            tb.log.info(f"ZQ CHECK: {zqcs} ZQCS over {cycles} cycles at interval "
                        f"{tb.knobs['zq_interval']}, ZQ_STATUS.zqcs_total {total}")
            chk(zqcs >= 1, f"no ZQCS on the wire in {cycles} cycles with zq_enable set")
            chk(abs(total - zqcs) <= 1, f"zqcs_total {total} vs {zqcs} ZQCS on the wire")
            chk(not tb.violations("tZQCS"), "tZQCS violations")
            # where the ZQCS land: column commands within 32 cycles either side
            # (0 = granted in an idle gap between traffic phases)
            cols = [w[0] for w in tb.wire if w[1:5] in ((1, 1, 0, 0), (1, 1, 0, 1))]
            zqs = [w[0] for w in tb.wire if w[1:5] == (1, 1, 1, 0) and w[0] >= t0]
            tb.log.info("ZQ PLACEMENT: " + ", ".join(
                f"{z} ({sum(1 for c in cols if abs(c - z) <= 32)} cols near)" for z in zqs)
                + f"; traffic {t0}..{t0 + cycles}")

    for _ in range(20):
        await RisingEdge(dut.aclk)
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails[:12])


_GATE = ["init", "data"]
_FUNC = _GATE + ["data_h256", "zq"]
_TEST_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL")
               or "FUNC").upper()
_PARAMS = {"GATE": _GATE, "FUNC": _FUNC, "FULL": _FUNC}.get(_TEST_LEVEL, _FUNC)


@pytest.mark.parametrize("test_type", _PARAMS)
def test_diorite_top_geared(request, test_type):
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "diorite_top_geared_tb"
    test_name = f"test_diorite_top_geared_{test_type}"
    cell = _CELLS[test_type]
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/components/mem-ctrl-ip/perf-efficient-ip/"
                       "diorite-ddr4-lpddr4/dv/filelists/diorite_top_geared_tb.f"))
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_diorite_top_geared",
        sim_build=sim_build, simulator="verilator",
        parameters={"HOST_AXI_DATA_WIDTH": str(cell["host"]),
                    "ROW_WIDTH": str(ROW_WIDTH), "COL_WIDTH": str(COL_WIDTH),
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
                   "SEED": os.environ.get("SEED", str(random.randint(0, 99999))),
                   "COCOTB_RESULTS_FILE":
                       os.path.join(log_dir, f"results_{test_name}.xml")},
        compile_args=["+define+USE_ASYNC_RESET", "--assert", "--public-flat-rw",
                      FIELD_COMBO_VLT, "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC"],
        keep_files=True, timescale="1ns/1ps")
