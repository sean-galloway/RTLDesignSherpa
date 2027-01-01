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
           (ID, wr_batch_max, memtype) == the RDL defaults;
           DFI_PHASE.gear_ratio (read-only, driven by the build) reads
           log2(DFI_RATE) and ignores a write; the DFI_PHASE phase fields
           are 3 bits at [2:0] / [6:4] / [15:13] (the other maps' layout); and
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
  data_h256  host AXI 256 == the DFI word: the converters are bypassed (the
             top's width-equal generate branch), full-strobe beats.
  rtw_floor  PHY_TIMING.t_rddata_en 12 (the PHY returns data 2 cycles after
             dfi_rddata_en), so the top's tRTW floor (12 + 1 - 0 = 13) binds
             over TIMINGS_RTP_RTW.tRTW (8): the wire audit holds RD -> WR to 13,
             and the cell's own wire trace reports the minimum RD -> WR gap and
             how many turnarounds it measured.
  zq         ZQ_CFG.zq_enable + ZQ_INTERVAL programmed BY NAME: ZQCS on the
             wire, 0 tZQCS / ZQ_bank_open violations, ZQ_STATUS.zqcs_total ==
             the wire count.
  restart    CTRL.init_force_restart at runtime, with a NEW MR0 (the WR field
             moved), static open-page policy so every bank holds a row, and
             reads outstanding at the restart. On the wire: a PRE to every
             open bank before RESET# falls and nothing open or in flight in the
             device when it does (the TB applies the reset to the DFI model:
             banks closed, pending bursts dropped); no demand command accepted
             by the scheduler while init_done is low, nothing on the bus while
             RESET# / CKE is low; MR2, MR3, MR1, MR0 again with the new MR0
             (and its WR decode read back through WRLVL_STATUS1.mr_wr); every
             previously open bank's first command after init_done is an ACT;
             every byte intact, 0 JEDEC violations, no hang. restart_1clk is
             the same cell at DFI_CDC_EN 0 (the board's single clock).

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
    "init":      {"n": 0,  "host": 128, "cdc": 1, "mr1": None,     "knobs": {}},
    "data":      {"n": 96, "host": 128, "cdc": 1, "mr1": _MR1_ALT, "knobs": {}},
    "data_h64":  {"n": 96, "host": 64,  "cdc": 0, "mr1": _MR1_ALT, "knobs": {}},
    "data_h256": {"n": 96, "host": 256, "cdc": 1, "mr1": _MR1_ALT, "knobs": {}},
    "rtw_floor": {"n": 96, "host": 128, "cdc": 1, "mr1": _MR1_ALT,
                  "knobs": {"t_rddata_en": 12, "rd_strict_lat": 2}},
    "zq":        {"n": 96, "host": 128, "cdc": 1, "mr1": _MR1_ALT,
                  "knobs": {"zq_en": 1, "zq_interval": 150}},
    # page_mode 1 = PAGE_POLICY_CFG static_open: no auto-precharge, no timeout.
    # t_refi 8000: the cell needs every bank holding a row at the restart, and
    # at the reset tREFI (624) a scheduled refresh's PRE-all could land between
    # the last setup write and the restart (seed-dependent: the setup took
    # ~550 cycles after init_done ~440, the REF fell at wire cycle 1090 and
    # closed every bank, so "all banks open" and "open banks re-ACT first"
    # both failed; gabbro full regression 2026-12-08, SEED 37922). Refresh
    # under traffic is the refresh / data cells' job, not this one's.
    "restart":   {"n": -1, "host": 128, "cdc": 1, "mr1": _MR1_ALT,
                  "knobs": {"page_mode": 1, "t_refi": 8000}},
    # the same at the board's single clock (DFI_CDC_EN 0)
    "restart_1clk": {"n": -1, "host": 128, "cdc": 0, "mr1": _MR1_ALT,
                     "knobs": {"page_mode": 1, "t_refi": 8000}},
    # the row lane through the CSRs (gabbro TASK-001), at the board's point:
    # 256-bit host, single clock, k7ddrphy rd 2 / wr 3, row commands on 0,
    # SCHED_POLICY.dual_issue = 1, the product's paging resets
    "lane":      {"n": 128, "host": 256, "cdc": 0, "mr1": _MR1_ALT,
                  "knobs": {"dual_issue": 1, "rd_phase": 2, "wr_phase": 3,
                            "row_phase": 0}},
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
    # DFI_PHASE.gear_ratio: the build's gear, read-only (written, still reads it)
    gear = DFI_RATE.bit_length() - 1
    got = await csr.read_field("DFI_PHASE", "gear_ratio")
    chk(got == gear, f"DFI_PHASE.gear_ratio reads {got}, log2(DFI_RATE) = {gear}")
    await csr._access(csr.addr("DFI_PHASE"), True, csr.default("DFI_PHASE") ^ (0x3 << 7))
    got = await csr.read_field("DFI_PHASE", "gear_ratio")
    chk(got == gear, f"DFI_PHASE.gear_ratio reads {got} after a write, want {gear}")
    await csr._access(csr.addr("DFI_PHASE"), True, csr.default("DFI_PHASE"))
    chk([csr.field("DFI_PHASE", f) for f in ("rd_phase", "wr_phase", "row_phase")]
        == [(0, 3), (4, 3), (13, 3)], "DFI_PHASE phase fields are not 3 bits at 0 / 4 / 13")
    for reg in ("REF_STATS_POSTPONE", "REF_STATS_PULLIN"):
        chk(csr.field(reg, "VAL") == (0, 32), f"{reg}.VAL is not 32 bits")
    for (reg, fld), t_name in RESET_EQ_CORE_T.items():
        chk(csr.field_default(reg, fld) == tb.t[t_name],
            f"{reg}.{fld} resets to {csr.field_default(reg, fld)}, "
            f"gabbro_core {t_name} = {tb.t[t_name]}")
    # FIXED_TIMINGS (memory-controllers MC-051): a write to a timing field is dropped
    # and the constant reads back; tREFI, and every field of a runtime build, takes it
    fixed = os.environ.get("GABBRO_FIXED_TIMINGS", "0") == "1"
    for reg, fld in RESET_EQ_CORE_T:
        was = csr.field_default(reg, fld)
        await csr.write(reg, **{fld: was ^ 1})
        got, want = await csr.read_field(reg, fld), was if fixed and fld != "tREFI" else was ^ 1
        chk(got == want, f"{reg}.{fld} reads {got} after writing {was ^ 1}, want {want} (FIXED_TIMINGS {int(fixed)})")
        await csr.write(reg, **{fld: was})
    chk(await csr.read_field("STATUS", "init_done") == 0,
        "STATUS.init_done set before the PHY reported init complete")

    # ---- SCHED_POLICY.fast_rd_release / fast_rearm_span (MC-063): the two
    # fields reach gabbro_core's ports, at reset and after a write ----
    core = dut.u_top.u_core
    for want in ((1, 1), (0, 1), (1, 0), (0, 0), (1, 1)):
        if want != (1, 1) or await csr.read_field("SCHED_POLICY", "fast_rd_release") != 1:
            await csr.write("SCHED_POLICY", fast_rd_release=want[0], fast_rearm_span=want[1])
        await RisingEdge(dut.aclk)
        got_csr = (await csr.read_field("SCHED_POLICY", "fast_rd_release"),
                   await csr.read_field("SCHED_POLICY", "fast_rearm_span"))
        got_core = (int(core.fast_rd_en_i.value), int(core.fast_rearm_span_i.value))
        chk(got_csr == want, f"SCHED_POLICY fast_rd_release / fast_rearm_span read back {got_csr}, want {want}")
        chk(got_core == want, f"gabbro_core fast_rd_en_i / fast_rearm_span_i = {got_core}, CSR says {want}")
    chk(await csr.read_field("SCHED_POLICY", "dual_issue") == 1,
        "the SCHED_POLICY writes above disturbed dual_issue (reset 1)")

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

    if cell["n"] < 0:
        await _restart_cell(tb, csr, chk, mr, seed)
    elif cell["n"] == 0:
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
        tb.start_wire_trace()       # rtw_floor's gaps, CkAudit, the lane count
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
        if tt == "rtw_floor":
            gaps = _rd_wr_gaps(tb.wire)
            tb.log.info(f"RTW CHECK: floor {tb.trtw_floor} (t_rddata_en "
                        f"{tb.t_rddata_en}), CSR tRTW {tb.t['T_RTW']}, audit "
                        f"tRTW {tb.jedec['tRTW']}; {len(gaps)} RD->WR "
                        f"turnarounds, min gap {min(gaps) if gaps else None}")
            chk(tb.trtw_floor > tb.t["T_RTW"],
                f"the floor {tb.trtw_floor} does not bind over tRTW {tb.t['T_RTW']}")
            chk(len(gaps) >= 8, f"only {len(gaps)} RD -> WR turnarounds measured")
            chk(gaps and min(gaps) >= tb.trtw_floor,
                f"RD -> WR {min(gaps) if gaps else None} cycles on the wire, "
                f"floor {tb.trtw_floor}")
        # the DRAM's view in CK (gabbro_core_tb.CkAudit), every traffic cell
        aud = tb.ck_audit()
        arules = sorted({v["rule"] for v in aud.violations})
        lane = tb.dual_words()
        tb.log.info(f"CK AUDIT: {aud.checked} commands, {len(aud.acts)} ACT, "
                    f"{len(aud.violations)} violations {arules}; LANE {lane}")
        chk(not aud.violations, f"{len(aud.violations)} CK-level JEDEC violations "
                                f"{arules}; first {aud.violations[:4]}")
        if tt == "lane":
            got = (await csr.read_field("SCHED_POLICY", "dual_issue"),
                   await csr.read_field("DFI_PHASE", "row_phase"))
            chk(got == (1, 0), f"SCHED_POLICY.dual_issue / DFI_PHASE.row_phase read "
                               f"back {got}, programmed (1, 0)")
            chk(lane["words"] >= 8, f"the row lane rode only {lane['words']} words")
            off = sorted({(p, nm) for _c, p, nm, _b, _a in tb.wire
                          if nm not in ("RD", "WR") and p != 0})
            chk(not off, f"row commands off row_phase 0: {off[:6]}")
        else:
            # dual_issue resets to 1 (MC-063); the lane is inert while the
            # DFI_PHASE phases are equal, which they are at reset
            chk(lane["words"] == 0, f"{lane['words']} two-command words with "
                                    f"DFI_PHASE at reset (all phases equal): {lane}")
        if tt == "zq":
            zqcs = cnt["ZQCS"]
            total = await csr.read_field("ZQ_STATUS", "zqcs_total")
            zq_now = tb.counts()["ZQCS"]
            tb.log.info(f"ZQ CHECK: {zqcs} ZQCS on the wire in traffic, "
                        f"{zq_now} at the ZQ_STATUS read, zqcs_total {total}")
            chk(zqcs >= 3, f"only {zqcs} ZQCS on the wire")
            chk(abs(total - zq_now) <= 1,
                f"ZQ_STATUS.zqcs_total {total} vs {zq_now} ZQCS on the wire")
            chk(not tb.violations("tZQCS") and not tb.violations("ZQ_bank_open"),
                "ZQ violations on the wire")

    tb.log.info(f"CSR accesses: {csr.accesses}")
    for _ in range(20):
        await RisingEdge(dut.aclk)
    assert not fails, f"{len(fails)} check(s) failed:\n  " + "\n  ".join(fails[:12])


def _rd_wr_gaps(wire):
    """Cycles from each WR back to the latest RD before it, for every WR whose
    previous column was a RD (a bus turnaround)."""
    gaps, last_rd, last_col = [], None, None
    for cyc, _p, cmd, _b, _a10 in wire:
        if cmd in ("RD", "WR"):
            if cmd == "WR" and last_col == "RD":
                gaps.append(cyc - last_rd)
            if cmd == "RD":
                last_rd = cyc
            last_col = cmd
    return gaps


async def _safe(coro):
    """A transfer that may never complete on a broken design: the BFM raises
    its own timeout, which must become a recorded failure, not a crashed
    test (an un-awaited task's exception ends the cocotb test)."""
    try:
        return True, await coro
    except Exception as e:      # noqa: BLE001 -- reported by the caller
        return False, repr(e)


async def _restart_cell(tb, csr, chk, mr, seed):
    """CTRL.init_force_restart with rows open and reads outstanding."""
    dut, slave = tb.dut, tb.dfi_slave
    rng = random.Random(seed)
    tb.start_wire_trace()
    tb.start_restart_watch(dut.u_top.u_core)
    rec = tb.rst
    nb = tb.num_banks
    host = tb.bytes_per_beat
    ratio = (tb.dram_beat_bytes * tb.dfi_rate) // host
    word_cols = (tb.dram_beat_bytes * tb.dfi_rate) // tb.dram_device_bytes
    bank_bits = (nb - 1).bit_length()
    rows = {b: rng.randrange(1 << tb.row_width) for b in range(nb)}
    cols = {b: rng.sample(range(0, 1 << tb.col_width, word_cols), 8)
            for b in range(nb)}

    def beats(b, col):
        base = ((((rows[b] << bank_bits) | b) << tb.col_width) | col) \
            * tb.dram_device_bytes
        return [base + i * host for i in range(ratio)]

    # A: written before the restart (four DFI words per bank, one row each);
    # B: written by traffic that arrives while the re-init runs
    addr_a = [a for b in range(nb) for c in cols[b][:4] for a in beats(b, c)]
    addr_b = [a for b in range(nb) for c in cols[b][4:6] for a in beats(b, c)]
    rnd = lambda: int.from_bytes(rng.randbytes(host), "little")
    model = {}
    for i in range(0, len(addr_a), 8):
        grp = addr_a[i:i + 8]
        vals = [rnd() for _ in grp]
        await tb._batch([tb._write(j, a, v) for j, (a, v)
                         in enumerate(zip(grp, vals))], "write")
        model.update(zip(grp, vals))

    open_before = [i for i, b in enumerate(slave.dram.banks) if b.row is not None]
    chk(len(open_before) == nb,
        f"static open page: expected all {nb} banks open before the restart, "
        f"device model has {open_before}")

    # a NEW MR0: the write-recovery field moved (CL / BL untouched, so the
    # BFM's latencies still hold); its decode is read back after re-init
    wr_f = (mr[0] >> 9) & 7
    new_wr_f = 3 if wr_f != 3 else 4
    new_mr0 = (mr[0] & ~(7 << 9)) | (new_wr_f << 9)
    await csr.write("MR0", VAL=new_mr0)

    soft0 = tb.soft_counts()
    rd0 = tb.counts()["RD"] + tb.counts()["RDA"]
    rd_tasks = [cocotb.start_soon(_safe(tb._read(j % 8, a)))
                for j, a in enumerate(addr_a)]
    for _ in range(4000):
        await RisingEdge(dut.aclk)
        if tb.counts()["RD"] + tb.counts()["RDA"] >= rd0 + 4:
            break
    t_restart = slave.dram.cycle
    open_at_restart = [i for i, b in enumerate(slave.dram.banks)
                       if b.row is not None]
    rd_on_wire = tb.counts()["RD"] + tb.counts()["RDA"] - rd0
    tb.log.info(f"RESTART at wire cycle {t_restart}: {rd_on_wire} of "
                f"{len(addr_a)} reads on the wire, banks open {open_at_restart}")
    chk(rd_on_wire < len(addr_a), "every read finished before the restart; "
                                  "none was outstanding")
    await csr.write("CTRL", init_force_restart=1)
    vals_b = [rnd() for _ in addr_b]
    wr_tasks = [cocotb.start_soon(_safe(tb._write(8 + (j % 8), a, v)))
                for j, (a, v) in enumerate(zip(addr_b, vals_b))]

    for _ in range(40000):
        await RisingEdge(dut.aclk)
        if rec["init_done_rises"]:
            break
    chk(bool(rec["init_done_rises"]), "init_done never rose after the restart")

    # reads in flight across the restart, then the writes that arrived during
    # it (each settles: data, or the BFM's own timeout)
    got, hung = [], []
    for a, t in zip(addr_a, rd_tasks):
        ok, v = await t
        if ok:
            got.append((a, v))
        else:
            hung.append(a)
            if len(hung) == 1:
                tb.log.error(f"read 0x{a:08X} across the restart: {v}")
    chk(not hung, f"{len(hung)} of {len(addr_a)} reads across the restart "
                  f"never returned (hang), first 0x{hung[0] if hung else 0:08X}")
    for a, v in got:
        chk(v == model[a], f"read across the restart 0x{a:08X}: want "
                           f"0x{model[a]:032X} got 0x{v:032X}")
    for (a, v), t in zip(zip(addr_b, vals_b), wr_tasks):
        ok, e = await t
        if ok:
            model[a] = v
        else:
            chk(False, f"write 0x{a:08X} issued during re-init never "
                       f"completed: {e}")

    # ---- the restart, as the wire and the scheduler saw it ----
    falls = rec["reset_falls"]
    tb.log.info(f"RESTART RECORD: RESET# falls {falls}, CKE falls "
                f"{rec['cke_falls']}, init_done falls {rec['init_done_falls']} "
                f"rises {rec['init_done_rises']}, open at fall "
                f"{rec['open_at_fall']}, pending (rd, wr) at fall "
                f"{rec['pending_at_fall']}, cmds while RESET#/CKE low "
                f"{rec['low_cmds'][:4]}, demand while !init_done "
                f"{rec['dmd_while_init'][:4]}")
    chk(len(falls) == 1, f"RESET# fell {len(falls)} times after the first init")
    t_fall = falls[0] if falls else None
    if falls:
        chk(rec["open_at_fall"][0] == [],
            f"banks {rec['open_at_fall'][0]} still open in the device when "
            f"RESET# fell (cycle {t_fall}): no precharge before the reset")
        chk(rec["pending_at_fall"][0] == (0, 0),
            f"(reads, writes) still in flight in the device when RESET# fell "
            f"(cycle {t_fall}): {rec['pending_at_fall'][0]}")
        pre_banks = {b for c, _p, cmd, b, _a in tb.wire
                     if cmd == "PRE" and t_restart <= c < t_fall}
        chk(set(open_at_restart) <= pre_banks,
            f"banks open at the restart {open_at_restart}, precharged before "
            f"RESET# fell {sorted(pre_banks)}")
    chk(not rec["low_cmds"],
        f"{len(rec['low_cmds'])} command cycles on the bus while RESET# or CKE "
        f"was low, first at {rec['low_cmds'][:3]}")
    chk(not rec["dmd_while_init"],
        f"{len(rec['dmd_while_init'])} demand commands accepted while "
        f"init_done was low, first (cycle, op) {rec['dmd_while_init'][:3]}")
    if falls and rec["init_done_rises"]:
        t_rise = rec["init_done_rises"][0]
        dmd = [w for w in tb.wire if t_fall <= w[0] < t_rise
               and w[2] in ("ACT", "RD", "WR", "PRE", "REF")]
        chk(not dmd, f"{len(dmd)} ACT/RD/WR/PRE/REF on the wire between "
                     f"RESET# fall {t_fall} and init_done {t_rise}: {dmd[:3]}")
        mrs = [m for m in slave.mrs_log if m[0] >= t_fall]
        chk([b for _, b, _ in mrs] == list(MRS_ORDER),
            f"re-init MRS order {[b for _, b, _ in mrs]} != {list(MRS_ORDER)}")
        mr0_w = [a for _, b, a in mrs if b == 0]
        chk(mr0_w == [new_mr0 | DDR3_DLL_RESET],
            f"re-init MR0 on the wire {[hex(x) for x in mr0_w]}, expected "
            f"0x{new_mr0 | DDR3_DLL_RESET:04X} (the new MR0 | DLL reset)")
        zqcl = [w for w in tb.wire if t_fall <= w[0] < t_rise and w[2] == "ZQ"]
        chk(len(zqcl) == 1, f"{len(zqcl)} ZQCL in the re-init")
        # the first command to every previously open bank after init_done
        first = {}
        for c, _p, cmd, b, _a in tb.wire:
            if c >= t_rise and cmd in ("ACT", "RD", "WR", "PRE") and b not in first:
                first[b] = (c, cmd)
        bad = {b: v for b, v in first.items()
               if b in open_at_restart and v[1] != "ACT"}
        chk(len(set(open_at_restart) & set(first)) >= 4,
            f"only banks {sorted(first)} saw traffic after the re-init")
        chk(not bad, f"first command after re-init to a previously open bank "
                     f"is not an ACT: {bad}")
        soft = tb.soft_counts()
        for k in ("no_act_before_rd", "no_act_before_wr", "act_on_active_bank"):
            chk(soft.get(k, 0) == soft0.get(k, 0),
                f"DFI model {k}: {soft0.get(k, 0)} -> {soft.get(k, 0)}")
    exp_wr = {1: 5, 2: 6, 3: 7, 4: 8, 5: 10, 6: 12, 7: 14, 0: 16}[new_wr_f]
    mr_wr = await csr.read_field("WRLVL_STATUS1", "mr_wr")
    chk(mr_wr == exp_wr, f"WRLVL_STATUS1.mr_wr {mr_wr} after re-init, the new "
                         f"MR0 encodes {exp_wr}")
    chk(await csr.read_field("STATUS", "init_done") == 1,
        "STATUS.init_done not 1 after the re-init")

    # ---- every byte, after the restart ----
    every = list(model)
    mism, lost = 0, 0
    for i in range(0, len(every), 8):
        grp = every[i:i + 8]
        res = [await t for t in [cocotb.start_soon(_safe(tb._read(j, a)))
                                 for j, a in enumerate(grp)]]
        for a, (ok, v) in zip(grp, res):
            if not ok:
                lost += 1
            elif v != model[a]:
                mism += 1
                if mism <= 4:
                    chk(False, f"read-back 0x{a:08X}: want 0x{model[a]:032X} "
                               f"got 0x{v:032X}")
        if lost:
            break
    chk(lost == 0, f"read-back after the restart hung ({lost} reads lost)")
    chk(mism == 0, f"{mism} of {len(every)} host beats wrong after the restart")
    viol = slave.jedec_violations
    tb.log.info(f"RESTART CHECK: {len(every)} beats read back, {mism} wrong; "
                f"commands {tb.counts()}; jedec_checks {slave.jedec_checks}, "
                f"violations {len(viol)}; wire PREs to banks before RESET# "
                f"ok; new MR0 0x{new_mr0:04X} WR {exp_wr}")
    chk(not viol, f"{len(viol)} JEDEC violations; first {viol[:3]}")


_GATE = ["init", "data"]
_FUNC = _GATE + ["lane", "data_h64", "data_h256", "rtw_floor", "zq", "restart",
                 "restart_1clk"]
_TEST_LEVEL = (os.environ.get("REG_LEVEL") or os.environ.get("TEST_LEVEL")
               or "FUNC").upper()
_PARAMS = {"GATE": _GATE, "FUNC": _FUNC, "FULL": _FUNC}.get(_TEST_LEVEL, _FUNC)


@pytest.mark.parametrize("test_type", _PARAMS)
def test_gabbro_top_geared(request, test_type):
    if test_type == "rtw_floor" and os.environ.get("GABBRO_FIXED_TIMINGS", "0") == "1":
        pytest.skip("the tRTW floor applies to the register, which FIXED_TIMINGS replaces")
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "gabbro_top_geared_tb"     # the DV wrapper (phy_dfi_* aliases)
    test_name = f"test_gabbro_top_geared_{test_type}"
    cell = _CELLS[test_type]
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=("projects/components/mem-ctrl-ip/perf-efficient-ip/"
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
                    "DFI_CDC_EN": str(cell["cdc"]),
                    "FIXED_TIMINGS": os.environ.get("GABBRO_FIXED_TIMINGS", "0")},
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
