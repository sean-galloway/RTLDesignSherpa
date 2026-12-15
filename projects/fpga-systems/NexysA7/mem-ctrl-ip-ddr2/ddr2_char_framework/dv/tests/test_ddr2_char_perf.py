# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Board-free perf proxy for PUMICE (CAM storage plane + the selected pick core):
incremental / row_major / col_ilv / col_major at the BOARD clock and geometry.

Sibling of test_granite_char_perf.py, which measures granite_core (entry store).
Until 2026-10-21 there was NO board-timing perf proxy for pumice with its CAMs;
the 100 MHz plan's "pumice baseline" was in fact the granite harness. This test
closes that gap (mem-ctrl recovery plan, Phase 0).

Fidelity argument (same as the granite proxy):
  * The DUT is the real pumice controller RTL (ddr2_char_uart_tb_top ->
    ddr2_char_harness -> ddr2_char_macro -> pumice_top_geared) enforcing its
    programmed JEDEC timings, derived from the part's ns specs at 75 MHz exactly
    like the board flow (set_jedec_timings).
  * DFISlavePHY + DramStateModel: address-accurate, JEDEC-checked (soft).
  * Address streams come from pumice_char.strides_for + the board Geometry, so
    the families produce the DRAM patterns silicon measures.
  * Bandwidth is the board's own formula, (bytes_moved / cycles) * clk_mhz, from
    the on-chip per-engine first/last timer stamps.

What this test ADDS over the granite proxy:
  * The JEDEC floor beside every col_major number: rd gap floor =
    tRTP + tRP + tRCD, wr gap floor = tWR + tRP + tRCD (pumice's tWR port is
    WR cmd -> earliest PRE), so a bandwidth number is read against what the
    programmed timings allow, not against a remembered LiteDRAM figure.
  * AR->firstR mean latency (cycles) from the harness log2 histogram.
  * TEST_TIMING_OVERRIDES="tRTP=1,tRP=2": patch programmed timings AFTER the
    board derivation (like-for-like comparisons; the RTL is untouched).
  * TEST_NUM_GEN=n: n writer + n reader generators, one per bank (start
    addresses one bank stride apart) -- the multi-thread case.
  * PERF_CMD_TRACE=1: per-kind (ACT/RD/WR/PRE) fire-gap histograms from the
    scheduler plane's evt_* strobes, plus the dominant inter-row gap, which is
    the number to compare with the floor.

Knobs: TEST_TREFI (585 = board), TEST_TXN (256), TEST_GAP (0), TEST_BURST_LEN
(8), TEST_FAMILIES, TEST_NUM_GEN (1), TEST_TIMING_OVERRIDES (""), PERF_DUMP,
PERF_CMD_TRACE, PERF_PICK_TRACE (per-cycle pick-core rows, _START/_N),
PERF_ARB_TRACE (per-cycle FR-FCFS arbiter rows to <PERF_DUMP>.arb.txt, _START/_N),
TEST_ACCESS_PREF (SCHED_POLICY.access_pref, FR-FCFS core), TEST_DUAL (default 1, the
FPGA SKU since 2026-11-27: pumice's TASK-047 row lane built and run, SCHED_POLICY.dual_issue,
row_phase 1; 0 = built out, the control), TEST_WR_CAM_DEPTH
(the pool per direction, macro default 16 since MC-031, 8 before; MC-015; its own sim_build tag), TEST_SCHED_CORE
(1 = BANK_PICK on the head-record CAM store, the default since 2026-12-08; 0 = the per-entry FR-FCFS arbiter). TEST_FAMILIES may include `mixed` (perf_mixed_family.py:
bank-paired threads one row apart, reads and writes concurrent; needs TEST_NUM_GEN >= 2).
Geometry defaults to the BOARD: rate-2 / 32b beat / x16 / BL4
(TEST_DFI_RATE, TEST_DRAM_BEAT_BYTES, TEST_DRAM_DEVICE_BYTES, TEST_DRAM_BL).
Skipped at TEST_LEVEL=GATE (a multi-minute run is not a gate check).
"""

import json
import os
import sys

import pytest
import cocotb
from cocotb._bridge import bridge
from cocotb.triggers import ClockCycles, ReadOnly, RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from CocoTBFramework.components.dfi.dram_state import CkGrid, DramStateModel, ViolationPolicy
from CocoTBFramework.components.dfi.jedec_timings import timings_from_params

_REPO = os.environ["REPO_ROOT"]
_HOST = os.path.join(_REPO, "projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/"
                            "build-perf/host")
_TBC = os.path.join(_REPO, "projects/fpga-systems/rtl/mem_char_framework/dv/tbclasses")
for _p in (_HOST, _TBC):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from TBClasses.harness.harness import UartSimHarness      # noqa: E402
import ddr2_char as dc                                    # noqa: E402
import pumice_char as pc                                  # noqa: E402
import pumice_master as pm
import perf_mixed_family as pmf                                # noqa: E402
import perf_half_rot_family as phr                             # noqa: E402
import half_burst_family as hbf                                # noqa: E402  (build-perf/host, shared with the board)

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
# Only the named helpers: importing the uart test's test_* functions would make
# pytest collect them a second time from this module.
from test_ddr2_char_uart import (                         # noqa: E402
    _make_dfi_slave, CLKS_PER_BIT, ROW_W, COL_W, NUM_BANKS, DRAM_BL,
    DFI_RATE, DRAM_BEAT_BYTES, GEAR_RATIO, DRAM_DEVICE_BYTES,
)
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT  # noqa: E402  (not -Wno-MULTIDRIVEN)

# --- BOARD clock (75 MHz). The JEDEC ns->cycle derivation is clock-dependent,
# so parity with the board needs the 75 MHz period, quantized to the 8 ps grain.
FPGA_CLK_HZ = int(os.environ.get("TEST_FPGA_CLK_HZ", "75000000"))
_PS_GRAIN = 8
_CLK_PERIOD_PS = _PS_GRAIN * round(1e12 / FPGA_CLK_HZ / _PS_GRAIN)  # 13336 ps
CLK_PERIOD_NS = _CLK_PERIOD_PS / 1000.0                             # 13.336 ns
CLK_ACTUAL_HZ = round(1e12 / _CLK_PERIOD_PS)                        # 75_001_875
UART_BAUD = FPGA_CLK_HZ // CLKS_PER_BIT

_FILELIST = ("projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/"
             "ddr2_char_framework/dv/filelists/ddr2_char_uart_tb_top.f")

# Silicon perf gates (shared with the granite proxy; col_major's 369 is the
# JEDEC floor at the board-derived timings as they were, tRTP 2 / tRP 2 / tRCD 2;
# since 2026-10-31 the derivation gives tRTP 1 at rd_phase 0, so the floor is
# one cycle per read row higher and these gates are a cycle loose).
GATES = {"row_major": 570, "col_ilv": 354, "col_major": 369}

_FAMILIES = {
    "incremental": pc.FAM_INCREMENTAL,
    "row_major": pc.FAM_ROW_MAJOR,
    "col_ilv":   pc.FAM_COL_INTERLEAVE,
    "col_major": pc.FAM_COL_MAJOR,
}

# Instance path to the scheduler plane. Logged, not asserted: a hierarchy
# change disables the trace rather than failing the measurement.
_SCHED_PATH = ("u_dut", "u_dut", "u_ctrl", "u_core", "u_core", "u_sched_plane")


def _sched_plane(dut):
    node = dut
    for name in _SCHED_PATH:
        node = getattr(node, name)
    return node


async def _pick_probe(dut, start, n):
    """PERF_PICK_TRACE=1: log the BANK_PICK core's per-cycle state for cycles
    [start, start+n) of the run (PERF_PICK_TRACE_START / _N), on the SAME cycle
    counter as PERF_CMD_TRACE: effective winner, fire / gates, request bits,
    shadow, override, sink, direction and refresh state, and the row lane
    (DUAL_ISSUE: held row command, its fire / hold, its request masks, the
    bank ACT gate). A signal the build does not carry prints -1 rather than
    killing the row (the old probe read r_hold, retired with the lane rework,
    and logged nothing but errors). Rows also go to <PERF_DUMP>.pick.txt.
    Silent on the FRFCFS core."""
    try:
        sp = _sched_plane(dut)
        pk = sp.g_bank_pick.u_bank_pick
    except AttributeError as e:
        dut._log.info("PERF_PICK_TRACE: pick core absent (%r)", e)
        return

    def v(name, node=None):
        try:
            return int(getattr(node if node is not None else pk, name).value)
        except Exception:  # noqa: BLE001
            return -1

    dump = os.environ.get("PERF_DUMP", "")
    fh = open(dump + ".pick.txt", "w") if dump else None
    cyc = 0
    while True:
        await RisingEdge(dut.aclk)
        await ReadOnly()
        cyc += 1
        if start <= cyc < start + n:
            row = (
                "PK c%d win=(%d,%d,%d) ok=%d fire=%d colnow=%d spec=%d cls_ok=%d tmr_ok=%d hit=%d "
                "req=%04x reqok=%04x rcol=%04x rrow=%04x hint=%d(%d,%d) sh=%04x ovr=%d(%d) wcr=%d rdr=%d "
                "dir=%d batch=%d rotor=%d tccd=%d | lane2 v=%d p=%d fire=%d hold=%d act=%d ride=%d "
                "rowreq=%04x actreq=%04x | actrdy=%02x rdwrrdy=%02x prerdy=%02x | "
                "refreq=%d rfc=%d topre=%d"
            ) % (
                cyc, v("w_win_vld"), v("w_win_pair"), v("w_win_cls"), v("w_dmd_ok"), v("w_fire"),
                v("w_col_fire_now"), v("w_spec_vld"), v("w_class_ok"), v("w_timer_ok"), v("w_sel_hit"),
                v("r_req"), v("w_req_ok"), v("w_req_col"), v("w_req_row"), v("r_hint_vld"),
                v("r_hint_pair"), v("r_hint_cls"), v("r_shadow"), v("w_ovr_vld"), v("w_ovr_op"),
                v("wr_commit_ready_now_i"), v("rd_issue_ready_i"), v("r_dir"), v("r_dir_batch"),
                v("r_rotor"), v("r_tccd_fwd"),
                v("r2_vld"), v("r2_pair"), v("w2_fire"), v("w2_hold"), v("w2_act_fire"), v("w2_ride"),
                v("w2_row_req"), v("w2_act_req"),
                v("bank_act_ready_i"), v("bank_rdwr_ready_i"), v("bank_pre_ready_i"),
                v("refresh_req", sp), v("w_rfc_busy"), v("w_to_pre"))
            dut._log.info("%s", row)
            if fh:
                fh.write(row + "\n")
        if cyc >= start + n:
            if fh:
                fh.close()
            return


async def _arb_probe(dut, start, n):
    """PERF_ARB_TRACE=1: the FR-FCFS core's per-cycle state for cycles
    [start, start+n) (PERF_ARB_TRACE_START / _N), on the SAME cycle counter
    as PERF_CMD_TRACE so a row from the fire log can be looked up here.
    One row per cycle: output register (valid, op, bank) and whether it fires
    and why not; the pre-pick registers per class with their banks; the
    class the pick comb chose; the live ACT gate; the classify masks, the
    schedulable / pending write entries and the bank image the classify
    stage sees. Silent on the BANK_PICK core."""
    try:
        sp = _sched_plane(dut)
        ar = sp.g_arbiter.u_arbiter
    except AttributeError as e:
        dut._log.info("PERF_ARB_TRACE: arbiter absent (%r)", e)
        return

    def v(sig):
        try:
            return int(sig.value)
        except Exception:  # noqa: BLE001
            return -1

    # pytest -q swallows cocotb's stdout, so the rows ALSO go to a file beside
    # the PERF_DUMP json (<dump>.arb.txt); without a dump path, to the log only.
    dump = os.environ.get("PERF_DUMP", "")
    fh = open(dump + ".arb.txt", "w") if dump else None
    cyc = 0
    while True:
        await RisingEdge(dut.aclk)
        await ReadOnly()
        cyc += 1
        if start <= cyc < start + n:
            op = ("A" if v(ar.r_do_act) else "R" if v(ar.r_do_rd) else "W" if v(ar.r_do_wr)
                  else "P" if v(ar.r_do_pre) else "-")
            row = (
                "AR c%d out=%d%s b%d fire=%d safe=%d hold=%d rdy=%d cmdrdy=%d wcr=%d | "
                "pre: rc=%d wc=%d(b%d) ra=%d wa=%d(b%d r%d) rp=%d wp=%d cls=%d actg=%d | "
                "m: wcol=%04x wact=%04x ract=%04x wpre=%04x q1a_wact=%04x | "
                "wv=%04x wpend=%04x rv=%04x | rowact=%02x actrdy=%02x rdwrrdy=%02x prerdy=%02x "
                "actguard=%02x apclos=%02x preclos=%02x actpick=%02x prepick=%02x drainok=%02x wrdrain=%d"
                " | lane2: v=%d pre=%d b%d"
            ) % (
                cyc, v(ar.r_pick_valid), op, v(ar.r_bank), v(ar.w_fire_out), v(ar.w_out_safe),
                v(ar.w_out_hold), v(ar.w_out_ready), v(ar.cmd_ready_i), v(ar.wr_commit_ready_i),
                v(ar.rd_col_f), v(ar.wr_col_f), v(ar.wr_col_bank), v(ar.rd_act_f), v(ar.wr_act_f),
                v(ar.wr_act_bank), v(ar.wr_act_row), v(ar.rd_pre_f), v(ar.wr_pre_f),
                v(ar.w_pick_class), v(ar.w_act_gate_live),
                v(ar.wr_col_m), v(ar.wr_act_m), v(ar.rd_act_m), v(ar.wr_pre_m), v(ar.r_wr_act_q),
                v(ar.wr_sch_valid_i), v(ar.wr_sch_pend_i), v(ar.rd_sch_valid_i),
                v(ar.bank_row_active_i), v(ar.bank_act_ready_i), v(ar.bank_rdwr_ready_i),
                v(ar.bank_pre_ready_i), v(ar.w_act_guard), v(ar.r_ap_closing), v(ar.r_pre_closing),
                v(ar.w_act_pick), v(ar.w_pre_pick), v(ar.drain_close_ok_i), v(ar.r_wr_drain),
                # pumice TASK-047 row lane (constant 0 without DUAL_ISSUE)
                v(getattr(ar, "r2_valid", None)), v(getattr(ar, "r2_pre", None)),
                v(getattr(ar, "r2_bank", None)))
            dut._log.info("%s", row)
            if fh:
                fh.write(row + "\n")
        if cyc >= start + n:
            if fh:
                fh.close()
            return


async def _cmd_probe(dut, log):
    """PERF_CMD_TRACE=1: log every scheduler fire as (kind, cycle) from the
    scheduler plane's evt_* strobes (both pick cores drive them). Sampled in
    the ReadOnly phase so the combinational strobes are settled."""
    try:
        sp = _sched_plane(dut)
        s_act, s_rd, s_wr, s_pre = sp.evt_act, sp.evt_rd, sp.evt_wr, sp.evt_pre
    except AttributeError as e:
        dut._log.info("PERF_CMD_TRACE: scheduler plane probe absent (%r)", e)
        return
    # pumice TASK-047 row lane (DUAL_ISSUE builds): fires beside the main lane
    s_act2 = getattr(sp, "a2_act", None)
    s_pre2 = getattr(sp, "a2_pre", None)
    # main-lane bank and auto-precharge (pumice TASK-063: the raw trace
    # carries them, so two cores' command streams compare bank by bank);
    # -1 where the build does not expose them
    s_bank = getattr(sp, "evt_bank", None)
    s_ap = getattr(sp, "evt_ap", None)
    s_bank2 = getattr(sp, "a2_bank", None)

    def _v(h):
        try:
            return int(h.value) if h is not None else -1
        except Exception:
            return -1
    cyc = 0
    while True:
        await RisingEdge(dut.aclk)
        await ReadOnly()
        cyc += 1
        try:
            if int(s_rd.value):
                log.append(("RD", cyc, _v(s_bank), _v(s_ap)))
            elif int(s_wr.value):
                log.append(("WR", cyc, _v(s_bank), _v(s_ap)))
            elif int(s_act.value):
                log.append(("ACT", cyc, _v(s_bank), 0))
            elif int(s_pre.value):
                log.append(("PRE", cyc, _v(s_bank), 0))
            if s_act2 is not None and int(s_act2.value):
                log.append(("ACT", cyc, _v(s_bank2), 2))
            elif s_pre2 is not None and int(s_pre2.value):
                log.append(("PRE", cyc, _v(s_bank2), 2))
        except Exception:
            pass


def _gap_stats(log, kind):
    ts = [e[1] for e in log if e[0] == kind]
    if len(ts) < 2:
        return {"n": len(ts), "gaps": []}
    gaps = [b - a for a, b in zip(ts, ts[1:])]
    hist = {}
    for g in gaps:
        hist[g] = hist.get(g, 0) + 1
    # Dominant inter-row gap: the most frequent gap above 1 (1 = same-row
    # streaming). Refresh episodes show up as rare large gaps and do not win.
    inter = {g: n for g, n in hist.items() if g > 1}
    dominant = max(inter.items(), key=lambda kv: kv[1])[0] if inter else None
    return {"n": len(ts), "gaps": gaps[:64],
            "mean": round(sum(gaps) / len(gaps), 3),
            "inter_row_gap": dominant,
            "hist": dict(sorted(hist.items()))}


async def _mism_probe(dut, log, limit=4096):
    """MISM_PROBE=1: latch (beat, exp, act) for every mismatching read beat on
    the gen0 debug tap -- localizes read-stream corruption without touching
    RTL. beat = R-beat ordinal from stream start (same tap the granite proxy
    uses; the harness is shared)."""
    try:
        blk = dut.u_dut.u_dut
        sig_v, sig_m = blk.rd_dbg_valid, blk.rd_dbg_mismatch
        sig_e, sig_a = blk.rd_dbg_expected, blk.rd_dbg_actual
    except AttributeError as e:
        dut._log.info("MISM_PROBE: dbg tap absent (%r)", e)
        return
    beat = 0
    while True:
        await RisingEdge(dut.aclk)
        try:
            if int(sig_v.value):
                if int(sig_m.value) and len(log) < limit:
                    log.append({"beat": beat, "exp": hex(int(sig_e.value)),
                                "act": hex(int(sig_a.value))})
                beat += 1
        except Exception:
            pass


def _addr_hash32(addr, s0, s1, s2):
    """Mirror of f_addr_hash32 (axi4_master_wr_injector.sv / rd_crc_check.sv);
    same as bin/TBClasses/axi4/axi4_master_wr_injector_tb.py::addr_hash32."""
    m = 0xFFFFFFFF
    rotl = lambda x, k: ((x << k) | (x >> (32 - k))) & m
    x = (addr ^ s0) & m
    x = (x ^ rotl(x, 23)) & m
    x = (x ^ s1) & m
    x = (x ^ rotl(x, 21)) & m
    x = (x ^ rotl(x, 17)) & m
    x = (x ^ s2) & m
    x = (x ^ rotl(x, 7)) & m
    return x


def _hash_beat(addr, seed):
    s0, s1, s2 = seed, seed ^ 0x9E3779B9, seed ^ 0x85EBCA6B
    return _addr_hash32(addr, s0, s1, s2) | (_addr_hash32(addr + 4, s0, s1, s2) << 32)


async def _axi_r_probe(dut, log, seed, limit=600):
    """AXI_R_PROBE=1: at the controller's host AXI port record every AR
    (addr, len) and every R beat (data, last). Post-run, each R beat is
    matched against the hash of the address it SHOULD carry (AR order, beat
    order) and, on a mismatch, against the hash table of every address read
    -- so a wrong beat names the address whose data it actually holds."""
    try:
        c = dut.u_dut.u_dut.u_ctrl
        arv, arr, ara, arl = c.s_axi_arvalid, c.s_axi_arready, c.s_axi_araddr, c.s_axi_arlen
        rv, rr, rd, rl = c.s_axi_rvalid, c.s_axi_rready, c.s_axi_rdata, c.s_axi_rlast
    except AttributeError as e:
        dut._log.info("AXI_R_PROBE: port absent (%r)", e)
        return
    ars, rs = log["ar"], log["r"]
    while True:
        await RisingEdge(dut.aclk)
        await ReadOnly()
        try:
            if int(arv.value) and int(arr.value) and len(ars) < limit:
                ars.append((int(ara.value), int(arl.value)))
            if int(rv.value) and int(rr.value) and len(rs) < limit * 8:
                rs.append((int(rd.value), int(rl.value)))
        except Exception:
            pass


def _axi_r_report(log, seed, beat_bytes):
    ars, rs = log["ar"], log["r"]
    # expected beat address stream in AR order
    exp_addrs = []
    for a, ln in ars:
        exp_addrs.extend(a + beat_bytes * i for i in range(ln + 1))
    table = {_hash_beat(a, seed): a for a in exp_addrs}
    rows = []
    bad = 0
    for i, (data, last) in enumerate(rs[:len(exp_addrs)]):
        ea = exp_addrs[i]
        ok = (data & 0xFFFFFFFFFFFFFFFF) == _hash_beat(ea, seed)
        if not ok:
            bad += 1
            if len(rows) < 24:
                rows.append({"beat": i, "exp_addr": hex(ea),
                             "data_is_addr": hex(table[data]) if data in table else "unknown",
                             "last": last})
    return {"n_ar": len(ars), "n_r": len(rs), "n_exp_beats": len(exp_addrs),
            "bad": bad, "first_bad": rows}


async def _dfi_rd_trace(dut, log, limit=40):
    """DFI_RD_TRACE=1: cycle-stamped timeline of the read return path --
    RD commands on the DFI pins (per phase), the aligner's admit, enable,
    rddata_valid and capture strobes. First `limit` events of each kind, so
    the first read of a phase can be read off against the model's return."""
    try:
        cs, ras, cas, we = dut.phy_dfi_cs_n, dut.phy_dfi_ras_n, dut.phy_dfi_cas_n, dut.phy_dfi_we_n
        rdv, rde = dut.phy_dfi_rddata_valid, dut.phy_dfi_rddata_en
        al = dut.u_dut.u_dut.u_ctrl.u_core.u_core.u_dfi_plane.u_rd
        adm, en, cap, outst, cred = al.w_admit, al.w_en, al.w_cap_fire, al.r_outstanding, al.w_credit_avail
    except AttributeError as e:
        dut._log.info("DFI_RD_TRACE: probe absent (%r)", e)
        return
    rate = DFI_RATE
    cyc = 0
    counts = {}
    def put(kind, info=""):
        n = counts.get(kind, 0)
        if n < limit:
            log.append((cyc, kind, info))
        counts[kind] = n + 1
    while True:
        await RisingEdge(dut.aclk)
        await ReadOnly()
        cyc += 1
        try:
            c, r, ca, w = int(cs.value), int(ras.value), int(cas.value), int(we.value)
            for p in range(rate):
                if (c >> p) & 1:
                    continue
                key = ((r >> p) & 1, (ca >> p) & 1, (w >> p) & 1)
                if key == (1, 0, 1):
                    put("RD_pin", f"ph{p}")
                elif key == (1, 0, 0):
                    put("WR_pin", f"ph{p}")
                elif key == (0, 1, 1):
                    put("ACT_pin", f"ph{p}")
                elif key == (0, 1, 0):
                    put("PRE_pin", f"ph{p}")
            if int(adm.value):
                put("admit", f"outst={int(outst.value)}")
            if int(en.value):
                put("en", f"cred={int(cred.value)}")
            if int(rdv.value):
                put("valid", f"cred={int(cred.value)} outst={int(outst.value)}")
            if int(cap.value):
                put("capture")
        except Exception:
            pass


def _hist_mean_cycles(counts, total):
    """Mean of the harness log2 latency histogram (pumice_char semantics: bin b
    covers [2^b, 2^(b+1)), midpoint 1.5*2^b, bin 0 weight 1)."""
    if total <= 0:
        return 0.0
    acc = 0.0
    for b, cnt in enumerate(counts):
        acc += cnt * (1.0 if b == 0 else 1.5 * (1 << b))
    return acc / total


def _parse_overrides(spec):
    out = {}
    for item in [x.strip() for x in spec.split(",") if x.strip()]:
        k, v = item.split("=")
        out[k.strip()] = int(v.strip(), 0)
    return out


def _floors(timings, blen, bytes_per_col, clk_mhz):
    """JEDEC floors at the PROGRAMMED timings, in the board's bandwidth units.
    col_major: one AXI txn = `blen` columns to one row, then a same-bank row
    switch; the row period is (blen-1) same-row gaps of 1 plus the inter-row
    gap. row_major/incremental: one column per cycle."""
    row_bytes = blen * bytes_per_col
    rd_gap = timings["tRTP"] + timings["tRP"] + timings["tRCD"]
    wr_gap = timings["tWR"] + timings["tRP"] + timings["tRCD"]
    return {
        "col_major_rd_gap": rd_gap, "col_major_wr_gap": wr_gap,
        "col_major_rd_bw": round(row_bytes / (blen - 1 + rd_gap) * clk_mhz, 1),
        "col_major_wr_bw": round(row_bytes / (blen - 1 + wr_gap) * clk_mhz, 1),
        "stream_bw": round(bytes_per_col * clk_mhz, 1),
    }


# MT47H64M16HR part values (the vendored ddr2-650-mt47h64m16hr.csv), converted
# at the SIM's MC period rather than the CSV's 3.077 ns tCK. The uart suite's
# checker inherits the CSV conversion, so at 75 MHz it demands 2.2x the cycles
# JEDEC does (tRFC 42 cycles, tRAS 15, tWR 5) and reports thousands of phantom
# violations. One MC cycle = 2 CK at DFI_RATE=2, so a CK-quoted minimum (tWTR,
# tRTP, tCCD) is folded in with the same ceiling the host derivation uses.
_PART_NS = dict(tRCD_ns=15.0, tRP_ns=15.0, tRAS_min_ns=45.0, tRC_ns=60.0,
                tWR_ns=15.0, tWTR_ns=7.5, tRTP_ns=7.5, tRRD_ns=10.0,   # 2 KB-page tRRD (BUG-003)
                tFAW_ns=45.0, tREFI_ns=7800.0, tRFC_ns=127.5)


class _McAnchoredDram(DramStateModel):
    """DramStateModel whose write-recovery anchor is the controller's own
    WR -> PRE interval (pumice ISSUE-023).

    The stock model anchors tWR (and tWTR) at `WR + CWL + BL - 1`, with CWL
    and BL the SLAVE's data-path values, which this checker keeps on purpose
    (see _calibrated_checker). In MC cycles that put the last write beat ~7
    cycles after the command and demanded PRE at WR + 9, while the
    controller's `t_wr` field closes at WR + (WL + BL/2 + tWR)_CK in MC
    cycles (4 at 75 MHz): 256 phantom tWR, or tRP with close-on-drain, per
    col_major run. Once the host has programmed the timings, the proxy sets
    `wr_to_pre_cycles` to that field and the anchor becomes
    `WR + wr_to_pre_cycles - tWR_cycles`, so the model's `+ tWR_cycles`
    lands PRE exactly where the controller does; tWTR reads off the same
    (earlier, correct) last-beat point. Until it is set the stock anchor
    applies, which only matters before the first programmed timing.
    """
    wr_to_pre_cycles = None

    def on_write(self, bank_idx: int, phase: int = 0) -> None:
        super().on_write(bank_idx, phase=phase)
        if self.wr_to_pre_cycles is not None:
            self._bank(bank_idx).last_wr_data_cycle = (
                self.cycle + int(self.wr_to_pre_cycles) - int(self.timings.tWR_cycles))


def _calibrated_checker(dut, slave):
    """Replace the BFM's violation checker with one whose cycle unit is the
    MC clock the DUT and the harness actually run. Returns the model so the
    test can read soft_violation_counts() after the run.

    CL / CWL / BL are kept at the slave's ORIGINAL values on purpose: the
    DFISlavePHY times its read return and write capture off dram.timings.CL /
    CWL (MC cycles here), and the uart suite's controller alignment
    (t_rddata_en=4 against a CL=5 return) is tuned to them. Setting CL=3 in
    the first version of this helper returned the first read's data one
    cycle before the aligner's enable window; the aligner credit-blocked it,
    and the whole stream shifted one ticket (2026-10-21, 127/128 beats
    mismatched, read engine never done). Only the JEDEC windows are rescaled.

    The precharge-to-ACT window (tRP, after a PRE or an auto-precharge) is
    checked in CK on a grid built from the same part values at the CK period,
    the board MR0 (CL, WR) and the build BL: the host's phase-exact derivation
    (tRP_AP_RD = 1 at 75 MHz) places the ACT on the later phase of the first
    legal cycle, which a whole-cycle count reports as a tRP (pumice BUG-035).
    """
    base_t = slave.dram.timings
    t = timings_from_params(tCK_ns=CLK_PERIOD_NS, CL=int(base_t.CL),
                            CWL=int(base_t.CWL), BL=int(base_t.BL),
                            **_PART_NS)
    mr0 = int(pm.BOARD_MR0)
    grid = CkGrid.ddr2(ck_per_cycle=DFI_RATE, tck_ns=CLK_PERIOD_NS / DFI_RATE,
                       tRP_ns=_PART_NS["tRP_ns"], tRAS_ns=_PART_NS["tRAS_min_ns"],
                       tRTP_ns=_PART_NS["tRTP_ns"], tWR_ns=_PART_NS["tWR_ns"],
                       cl=(mr0 >> 4) & 0x7, bl=DRAM_BL,
                       wr_ck=((mr0 >> 9) & 0x7) + 1)
    model = _McAnchoredDram(timings=t, num_banks=NUM_BANKS,
                            policy=ViolationPolicy(hard=frozenset()),
                            log=dut._log, ck_grid=grid)
    slave.dram = model
    return model


# RTL snapshot paths for a stalled engine (logged, never asserted).
_SNAP = [
    # memory-controllers MC-043: pumice's AXI side is the record plane
    # (mc_axi4_rec_plane, u_rec_plane), replacing u_axi_plane + u_store_plane
    ("rec.wr_sch_valid", _SCHED_PATH[:-1] + ("u_rec_plane", "wr_sch_valid_o")),
    ("rec.rd_sch_valid", _SCHED_PATH[:-1] + ("u_rec_plane", "rd_sch_valid_o")),
    ("rec.wr_commit_ready", _SCHED_PATH[:-1] + ("u_rec_plane", "wr_commit_ready_o")),
    ("rec.wd_valid", _SCHED_PATH[:-1] + ("u_rec_plane", "w_wd_valid")),
    ("rec.wd_ready", _SCHED_PATH[:-1] + ("u_rec_plane", "w_wd_ready")),
    ("rec.busy", _SCHED_PATH[:-1] + ("u_rec_plane", "busy_o")),
    ("sched.refresh_req", _SCHED_PATH + ("refresh_req",)),
    ("sched.refresh_drain", _SCHED_PATH + ("refresh_drain",)),
    ("sched.a_cmd_valid", _SCHED_PATH + ("a_cmd_valid",)),
    ("sched.a_cmd_ready", _SCHED_PATH + ("a_cmd_ready",)),
    ("sched.cmd_fifo_rd_valid", _SCHED_PATH + ("w_cmd_rd_valid",)),
    ("sched.tok_cnt", _SCHED_PATH + ("r_tok_cnt",)),
    ("arb.r_pick_valid", _SCHED_PATH + ("g_arbiter", "u_arbiter", "r_pick_valid")),
    ("arb.r_do_act", _SCHED_PATH + ("g_arbiter", "u_arbiter", "r_do_act")),
    ("arb.r_do_wr", _SCHED_PATH + ("g_arbiter", "u_arbiter", "r_do_wr")),
    ("arb.r_do_pre", _SCHED_PATH + ("g_arbiter", "u_arbiter", "r_do_pre")),
    ("arb.r_bank", _SCHED_PATH + ("g_arbiter", "u_arbiter", "r_bank")),
    ("arb.w_out_safe", _SCHED_PATH + ("g_arbiter", "u_arbiter", "w_out_safe")),
    ("arb.w_out_hold", _SCHED_PATH + ("g_arbiter", "u_arbiter", "w_out_hold")),
    ("arb.bank_act_ready", _SCHED_PATH + ("g_arbiter", "u_arbiter", "bank_act_ready_i")),
    ("arb.bank_rdwr_ready", _SCHED_PATH + ("g_arbiter", "u_arbiter", "bank_rdwr_ready_i")),
    ("arb.bank_pre_ready", _SCHED_PATH + ("g_arbiter", "u_arbiter", "bank_pre_ready_i")),
    ("arb.bank_row_active", _SCHED_PATH + ("g_arbiter", "u_arbiter", "bank_row_active_i")),
    ("arb.r_ap_closing", _SCHED_PATH + ("g_arbiter", "u_arbiter", "r_ap_closing")),
    ("arb.w_rfc_busy", _SCHED_PATH + ("g_arbiter", "u_arbiter", "w_rfc_busy")),
    ("arb.r_guard0", _SCHED_PATH + ("g_arbiter", "u_arbiter", "r_guard0")),
    ("arb.r_guard1", _SCHED_PATH + ("g_arbiter", "u_arbiter", "r_guard1")),
    ("arb.wr_commit_ready", _SCHED_PATH + ("g_arbiter", "u_arbiter", "wr_commit_ready_i")),
    ("arb.cmd_ready", _SCHED_PATH + ("g_arbiter", "u_arbiter", "cmd_ready_i")),
    # refresh-episode internals (the 2026-10-21 col_major write deadlock)
    ("sched.refresh_kind", _SCHED_PATH + ("w_refresh_kind",)),
    ("sched.refresh_bank", _SCHED_PATH + ("w_refresh_bank",)),
    ("sched.refresh_grant", _SCHED_PATH + ("refresh_grant",)),
    ("arb.r_grant", _SCHED_PATH + ("g_arbiter", "u_arbiter", "r_grant")),
    ("arb.r_maint_grant", _SCHED_PATH + ("g_arbiter", "u_arbiter", "r_maint_grant")),
    ("arb.w_guarded", _SCHED_PATH + ("g_arbiter", "u_arbiter", "w_guarded")),
    ("arb.w_any_active", _SCHED_PATH + ("g_arbiter", "u_arbiter", "w_any_active")),
    ("arb.w_rfsh_pre_found", _SCHED_PATH + ("g_arbiter", "u_arbiter", "w_rfsh_pre_found")),
    ("arb.w_ref_safe", _SCHED_PATH + ("g_arbiter", "u_arbiter", "w_ref_safe")),
    ("arb.w_refpb_safe", _SCHED_PATH + ("g_arbiter", "u_arbiter", "w_refpb_safe")),
    ("arb.w_inflight_preact", _SCHED_PATH + ("g_arbiter", "u_arbiter", "w_inflight_preact")),
    ("arb.r_bank_row_active", _SCHED_PATH + ("g_arbiter", "u_arbiter", "r_bank_row_active")),
    ("arb.r_bank_pre_ready", _SCHED_PATH + ("g_arbiter", "u_arbiter", "r_bank_pre_ready")),
    ("arb.w_ref_col_block", _SCHED_PATH + ("g_arbiter", "u_arbiter", "w_ref_col_block")),
    ("arb.maint_busy", _SCHED_PATH + ("g_arbiter", "u_arbiter", "maint_busy_i")),
    ("arb.w_zq_busy", _SCHED_PATH + ("g_arbiter", "u_arbiter", "w_zq_busy")),
    ("arb.r_wr_drain", _SCHED_PATH + ("g_arbiter", "u_arbiter", "r_wr_drain")),
    # read return path (the 2026-10-21 col_major one-beat shift)
    # read return path: the record plane's return FIFO (mc_rec_rd_return,
    # issue order; ruling 2026-12-10): burst entries held, bursts owing DFI
    # beats, the block RAM's skid credit and the window's beat counter
    ("ret.r_occ", _SCHED_PATH[:-1] + ("u_rec_plane", "u_rd_ret", "r_occ")),
    ("ret.r_owe", _SCHED_PATH[:-1] + ("u_rec_plane", "u_rd_ret", "r_owe")),
    ("ret.r_cred", _SCHED_PATH[:-1] + ("u_rec_plane", "u_rd_ret", "r_cred")),
    ("ret.r_pend", _SCHED_PATH[:-1] + ("u_rec_plane", "u_rd_ret", "r_pend")),
    ("ret.r_beat", _SCHED_PATH[:-1] + ("u_rec_plane", "u_rd_ret", "r_beat")),
    ("aligner.r_outstanding", _SCHED_PATH[:-1] + ("u_dfi_plane", "u_rd", "r_outstanding")),
    ("aligner.r_credit", _SCHED_PATH[:-1] + ("u_dfi_plane", "u_rd", "r_credit")),
    ("aligner.r_rcnt", _SCHED_PATH[:-1] + ("u_dfi_plane", "u_rd", "r_rcnt")),
    ("aligner.dbg_captured", _SCHED_PATH[:-1] + ("u_dfi_plane", "u_rd", "dbg_captured")),
    ("aligner.dbg_blocked_pre", _SCHED_PATH[:-1] + ("u_dfi_plane", "u_rd", "dbg_blocked_pre")),
    ("aligner.dbg_first_blk_outst", _SCHED_PATH[:-1] + ("u_dfi_plane", "u_rd", "dbg_first_blk_outst")),
]


def _snapshot(dut):
    out = {}
    for name, path in _SNAP:
        node = dut
        try:
            for p in path:
                node = getattr(node, p)
            out[name] = hex(int(node.value))
        except Exception as e:  # noqa: BLE001 -- a missing probe is data
            out[name] = f"n/a ({type(e).__name__})"
    return out


async def _bringup(dut):
    """Identical to the pumice uart bringup but at the 75 MHz board period."""
    h = UartSimHarness(dut, clks_per_bit=CLKS_PER_BIT,
                       clk_period_ns=CLK_PERIOD_NS,
                       idle_inputs={"phy_dfi_init_complete": 0,
                                    "phy_dfi_ctrlupd_ack": 0,
                                    "phy_dfi_phyupd_req": 0,
                                    "phy_dfi_phyupd_type": 0})
    chan = await h.start()
    dfi_slave, memory = _make_dfi_slave(dut)
    _calibrated_checker(dut, dfi_slave)

    async def _assert_init_complete():
        await ClockCycles(dut.aclk, 20)
        dut.phy_dfi_init_complete.value = 1
    cocotb.start_soon(_assert_init_complete())

    drv = dc.DDR2CharDriver(bridge=h.make_bridge())
    return drv, chan, dfi_slave, memory


@cocotb.test(timeout_time=60000, timeout_unit="ms")
async def cocotb_test_pumice_perf(dut):
    drv, chan, _dfi, _mem = await _bringup(dut)

    t_refi = int(os.environ.get("TEST_TREFI", "585"), 0)
    txn = int(os.environ.get("TEST_TXN", "256"), 0)
    gap = int(os.environ.get("TEST_GAP", "0"), 0)
    blen = int(os.environ.get("TEST_BURST_LEN", "8"), 0)
    n_gen = int(os.environ.get("TEST_NUM_GEN", "1"), 0)
    overrides = _parse_overrides(os.environ.get("TEST_TIMING_OVERRIDES", ""))
    clk_mhz = CLK_ACTUAL_HZ / 1e6
    fam_names = [f.strip() for f in
                 os.environ.get("TEST_FAMILIES",
                                "incremental,row_major,col_ilv,col_major").split(",")]
    geom = pc.DEFAULT_GEOM
    dump_path = os.environ.get("PERF_DUMP", "")
    beat_bytes = 1 << dc.AXI_SIZE_8
    diag = {}
    # PERF_HOST_DIAG=1: record the stall attribution and page stats after EVERY
    # phase, not only a stalled one (the FR-FCFS plateau investigation,
    # 2026-10-22: a pattern-independent 307 / 354 from four threads up)
    always_diag = os.environ.get("PERF_HOST_DIAG", "0") == "1"

    def _host_diag(d):
        """What the CSRs say about a stalled engine: status bits, the
        scheduler's stall attribution, page stats. Absolute counters."""
        out = {}
        try:
            out["status"] = str(d.status())
            out["gen_done(wr,rd)"] = d.gen_done()
            out["gen_errors(wr_bresp,rd_any)"] = d.gen_errors()
        except Exception as e:  # noqa: BLE001
            out["status"] = f"n/a ({e!r})"
        st = pc._try_stalls(d)
        out["stalls"] = str(st) if st is not None else "n/a"
        ps = pc._try_page_stats(d)
        out["page_stats"] = str(ps) if ps is not None else "n/a"
        return out

    def measure_family(fam_key):
        if hbf.is_half_family(fam_key):
            # the four board patterns (TASK-060): TEST_HALF_BURSTS DRAM bursts per
            # thread (2 x that in host transactions), TEST_HALF_THREADS active threads
            return hbf.measure_dict(drv, dc, pm, pc, geom, fam=fam_key,
                                    n_bursts=int(os.environ.get("TEST_HALF_BURSTS", "32"), 0),
                                    n_gen=n_gen, burst_bytes=DRAM_BL * DRAM_DEVICE_BYTES,
                                    clk_mhz=clk_mhz, hist_mean=_hist_mean_cycles, diag=diag,
                                    host_diag=_host_diag, always_diag=always_diag,
                                    threads=os.environ.get("TEST_HALF_THREADS", "1"),
                                    seed_fields=lambda t: pmf.seed_fields(t, seed=pmf.PERF_SEED),
                                    reads=os.environ.get("TEST_HALF_ROT_READS", "1") == "1")
        if fam_key.startswith("half_rot"):
            return phr.measure(drv, dc, pm, pc, geom, d=phr.parse_distance(fam_key), n_gen=n_gen,
                               burst_bytes=DRAM_BL * DRAM_DEVICE_BYTES,
                               clk_mhz=clk_mhz, hist_mean=_hist_mean_cycles, diag=diag,
                               host_diag=_host_diag, always_diag=always_diag,
                               reads=os.environ.get("TEST_HALF_ROT_READS", "1") == "1",
                               threads=os.environ.get("TEST_HALF_ROT_THREADS"))
        if fam_key == "mixed":
            return pmf.measure(drv, dc, pm, geom, n_gen=n_gen, blen=blen, txn=txn, gap=gap,
                               clk_mhz=clk_mhz, hist_mean=_hist_mean_cycles, diag=diag,
                               host_diag=_host_diag, always_diag=always_diag)
        window = pmf.family_programs(fam_key, n_gen, geom, dc, blen=blen, txn=txn, gap=gap)
        if window is not None:
            fam, stride, wrap = fam_key, window[0]["stride_0"], window[0]["wrap_mask_0"]
        else:
            fam = _FAMILIES[fam_key]
            stride, wrap = pc.strides_for(pc.Scenario(name=fam, family=fam,
                                                      burst_len=blen, txn_count=txn),
                                          geom)
        bytes_moved = txn * blen * beat_bytes * n_gen
        def prog_for(g):
            if window is not None:
                return window[g]
            # Generators one bank stride apart: each thread owns a bank for the
            # page-friendly families and the threads bank-interleave on
            # col_major -- the multi-thread case the controller should win.
            return dict(start_addr=g * geom.bank_stride, burst_len=blen,
                        txn_count=txn, stride_0=stride, wrap_mask_0=wrap, gap=gap,
                        id_mode=dc.ID_MODE_FIXED, axi_size=dc.AXI_SIZE_8,
                        data_mode=True, gen=g, **pmf.seed_fields(g))

        mask = (1 << n_gen) - 1

        # write phase (meters/timer frozen around programming, window = stamps)
        drv.freeze_trace(True)
        for g in range(n_gen):
            drv.program_wr_engine(**prog_for(g))
        drv.clear_stats()
        drv.timer_clear()
        drv.freeze_trace(False)
        drv.start_wr(mask)
        wr_ok = pm.wait_engine(drv, "wr", timeout_s=120, ignore_error=True)
        if not wr_ok or always_diag:
            diag["wr_" + fam_key] = _host_diag(drv)
        drv.freeze_trace(True)
        tw = drv.timer()
        wr_cycles = max(int(tw.w_last) - int(tw.w_first), 0)
        wr_util = drv.perf_meters()["wr"].prod / max(wr_cycles, 1)
        wr_hist, wr_tot = drv.perf_hist_dump(dc.HIST_BUS_WR, dc.HIST_METRIC_0)

        # read phase
        for g in range(n_gen):
            drv.program_rd_engine(**prog_for(g))
        drv.clear_stats()
        drv.timer_clear()
        drv.freeze_trace(False)
        drv.start_rd(mask)
        rd_ok = pm.wait_engine(drv, "rd", timeout_s=120, ignore_error=True)
        if not rd_ok or always_diag:
            diag["rd_" + fam_key] = _host_diag(drv)
        drv.freeze_trace(True)
        tr = drv.timer()
        rd_cycles = max(int(tr.r_last) - int(tr.r_first), 0)
        rd_util = drv.perf_meters()["rd"].prod / max(rd_cycles, 1)
        rd_hist, rd_tot = drv.perf_hist_dump(dc.HIST_BUS_RD, dc.HIST_METRIC_0)
        rd_lx = drv.perf_hist_stats(dc.HIST_BUS_RD, dc.HIST_METRIC_0)

        # every launched reader, not reader 0 (memory-controllers ISSUE-013)
        ri = drv.read_integrity()
        mism = ri.mismatched
        return {
            "family": fam_key, "stride": stride, "wrap": wrap,
            "seed": pmf.PERF_SEED, "gen_seeds": [prog_for(g)["lfsr_seed"] for g in range(n_gen)],
            "txn": txn, "burst_len": blen, "num_gen": n_gen,
            "bytes_moved": bytes_moved,
            "wr_ok": bool(wr_ok), "rd_ok": bool(rd_ok), "mismatched": int(mism), "rd_clean": bool(ri.ok), "integrity_notes": ri.notes(),
            "wr_cycles": int(wr_cycles), "rd_cycles": int(rd_cycles),
            "wr_util": round(float(wr_util), 4), "rd_util": round(float(rd_util), 4),
            "wr_bw_mb_s": round(bytes_moved / wr_cycles * clk_mhz, 1) if wr_cycles else 0.0,
            "rd_bw_mb_s": round(bytes_moved / rd_cycles * clk_mhz, 1) if rd_cycles else 0.0,
            "wr_lat_cyc": round(_hist_mean_cycles(wr_hist, wr_tot), 1),
            "rd_lat_cyc": round(_hist_mean_cycles(rd_hist, rd_tot), 1),
            **dc.lat_fields("rd", rd_lx),
            "clk_mhz": round(clk_mhz, 4),
        }

    def prog():
        out = {"clk_mhz": round(clk_mhz, 4), "t_refi": t_refi, "num_gen": n_gen,
               "dut": "pumice", "families": {}}
        drv.soft_reset()
        if n_gen > 1:
            cfg = drv.sync_gen_config()
            assert n_gen <= drv.num_gen, \
                f"TEST_NUM_GEN={n_gen} but the harness has {drv.num_gen} ({cfg})"
        drv.set_dfi_cmd_delay(int(os.environ.get("TEST_CMD_DELAY", "0")))
        drv.set_controller_cfg(memtype=dc.MEMTYPE_DDR2,
                               t_phy_wrlat=int(os.environ.get("TEST_T_PHY_WRLAT", "0")),
                               t_rddata_en=int(os.environ.get("TEST_T_RDDATA_EN", "4")),
                               rd_in_order=True)
        page_pol = os.environ.get("TEST_PAGE_POLICY", "")
        if page_pol:
            drv.set_page_policy(int(page_pol, 0))
            out["page_policy"] = int(page_pol, 0)
        # TEST_PAGE_MODE: PAGE_POLICY_CFG.policy_mode (1 static_open, 2
        # static_close, 3 fixed_open); TEST_TR_INIT: PAGE_TIMEOUT_CFG.tr_init
        # (0 disables the idle-timeout close). TEST_PAGE_POLICY above writes the
        # LEGACY policy field only; these two reach the page-policy engine.
        page_mode = os.environ.get("TEST_PAGE_MODE", "")
        if page_mode:
            drv.set_page_mode(int(page_mode, 0))
            out["page_mode"] = int(page_mode, 0)
        tr_init = os.environ.get("TEST_TR_INIT", "")
        if tr_init:
            drv.set_page_timeout_cfg(tr_init=int(tr_init, 0))
            out["tr_init"] = int(tr_init, 0)
        # TEST_ADDR_SCHEME: the address map the board configs program
        # (ddr2_char SCHEME_*; bank_interleave = SCHEME_BANK_INTERLEAVE). Unset
        # = the build default. Same knob as the granite proxy (memory-
        # controllers MC-032: the bank_interleave col_major_bl16 cell).
        scheme = os.environ.get("TEST_ADDR_SCHEME", "")
        if scheme:
            drv.set_addr_map_scheme(int(scheme, 0))
            out["addr_scheme"] = int(scheme, 0)
        # TEST_ACCESS_PREF: SCHED_POLICY.access_pref (0 default, 1 column_first,
        # 2 row_first, 3 precharge_first). FR-FCFS core only; BANK_PICK ignores it.
        access_pref = os.environ.get("TEST_ACCESS_PREF", "")
        if access_pref:
            drv.set_sched_policy(access_pref=int(access_pref, 0))
            out["access_pref"] = int(access_pref, 0)
        # TEST_DUAL: the TASK-047 row lane (a DUAL_ISSUE build), row commands on
        # phase 1 beside columns on rd/wr_phase
        dual = os.environ.get("TEST_DUAL", "1") == "1"
        if dual:
            drv.set_sched_policy(dual_issue=True)
            out["dual_issue"] = 1
        drv.set_dfi_phase(rd_phase=int(os.environ.get("TEST_RD_PHASE", "0")),
                          wr_phase=int(os.environ.get("TEST_WR_PHASE", "0")),
                          gear_ratio=GEAR_RATIO, bl=DRAM_BL,
                          row_phase=(1 if dual else None))
        # Part-derived timings at the 75 MHz board clock (like the board), then
        # any like-for-like overrides on top. Both recorded.
        timings = drv.set_jedec_timings(
            float(FPGA_CLK_HZ), t_rddata_en=4, rddata_delay=0, t_phy_wrlat=0)
        if overrides:
            timings.update(drv.pumice.set_jedec_timings(overrides))
            out["timing_overrides"] = overrides
        # PERF_CSR="REG.field=value,...": controller CSR fields by name after
        # the configuration (pumice TASK-063: e.g. SCHED_DIR_ADAPT.en=0 runs
        # BANK_PICK's previous direction rule on the same netlist for an A/B)
        # One write per register with every field the list names: a register
        # write sets the fields it is not given to 0, so name them all.
        _csr = {}
        for kv in filter(None, os.environ.get("PERF_CSR", "").split(",")):
            reg_field, val = kv.split("=", 1)
            reg, field = reg_field.strip().split(".", 1)
            _csr.setdefault(reg, {})[field] = int(val, 0)
        for reg, fields in _csr.items():
            drv.pumice.write(reg, **fields)
            out.setdefault("csr_writes", []).append({reg: fields})
        out["timings"] = timings
        # The checker's write-recovery anchor follows the programmed field
        # (ISSUE-023); the model is the one _calibrated_checker installed.
        _dfi.dram.wr_to_pre_cycles = int(timings["tWR"])
        drv.set_refresh_interval(t_refi)
        # One DRAM column command moves DRAM_BL device words.
        out["floors"] = _floors(timings, blen, DRAM_BL * DRAM_DEVICE_BYTES, clk_mhz)
        # PERF_PROFILE=<name>: run a BOARD profile (pumice_char.RUN_PROFILES,
        # e.g. multigen / concurrent / windows) through the board host's own
        # run_profile, unmodified, at PERF_TXN_SCALE (the board runs 4000):
        # the multi-generator profiles have no family form here. CHAR_CONFIGS /
        # CHAR_FAMILIES narrow it exactly as on the board. Each record lands
        # in families["<config>/<scenario>"] with the board CSV's cycle fields
        # (memory-controllers MC-035, 2026-12-04).
        prof = os.environ.get("PERF_PROFILE", "")
        if prof:
            recs = pc.run_profile(drv, prof,
                                  txn_scale=int(os.environ.get("PERF_TXN_SCALE", "32"), 0),
                                  clk_mhz=clk_mhz, do_leveling=False, timeout_s=600.0)
            fam_names.clear()
            for rec in recs:
                key = f"{rec.config}/{rec.scenario.name}"
                fam_names.append(key)
                out["families"][key] = {
                    "family": rec.scenario.family, "burst_len": rec.scenario.burst_len,
                    "txn": rec.scenario.txn_count, "bytes_moved": int(rec.bytes_moved),
                    "wr_ok": bool(rec.ok), "rd_ok": bool(rec.ok),
                    "mismatched": int(rec.mismatched),
                    "wr_cycles": int(rec.wr_cycles), "rd_cycles": int(rec.rd_cycles),
                    "wr_util": 0.0, "rd_util": 0.0,
                    "wr_bw_mb_s": round(rec.wr_bw_mb_s, 1), "rd_bw_mb_s": round(rec.rd_bw_mb_s, 1),
                    "wr_lat_cyc": 0.0, "rd_lat_cyc": 0.0,
                    "rd_lat_max": (rec.rd_lat.max if rec.rd_lat is not None else 0),
                    "notes": list(rec.notes),
                }
            out["host_diag"] = diag
            return out
        for fam_key in fam_names:
            out["families"][fam_key] = measure_family(fam_key)
        out["host_diag"] = diag
        return out

    cmd_log = []
    tracing = os.environ.get("PERF_CMD_TRACE", "0") == "1"
    if tracing:
        cocotb.start_soon(_cmd_probe(dut, cmd_log))
    if os.environ.get("PERF_ARB_TRACE", "0") == "1":
        cocotb.start_soon(_arb_probe(dut, int(os.environ.get("PERF_ARB_TRACE_START", "400")),
                                     int(os.environ.get("PERF_ARB_TRACE_N", "120"))))
    if os.environ.get("PERF_PICK_TRACE", "0") == "1":
        cocotb.start_soon(_pick_probe(dut, int(os.environ.get("PERF_PICK_TRACE_START", "400")),
                                      int(os.environ.get("PERF_PICK_TRACE_N", "120"))))
    mism_log = []
    if os.environ.get("MISM_PROBE", "0") == "1":
        cocotb.start_soon(_mism_probe(dut, mism_log))
    axi_log = {"ar": [], "r": []}
    if os.environ.get("AXI_R_PROBE", "0") == "1":
        cocotb.start_soon(_axi_r_probe(dut, axi_log, pmf.PERF_SEED))
    dfi_log = []
    if os.environ.get("DFI_RD_TRACE", "0") == "1":
        cocotb.start_soon(_dfi_rd_trace(dut, dfi_log))

    r = await bridge(prog)()
    fams = r["families"]
    # The counts live on the ViolationPolicy (dram.policy), not the model --
    # MC-003 lost a whole session to the silently-empty dict this mistake
    # produces. Property or method, either way.
    _svc = getattr(_dfi.dram.policy, "soft_violation_counts", {})
    r["model_violations"] = dict(_svc() if callable(_svc) else _svc)
    # MEM_DUMP_ROWS=n: where did the col_major writes LAND? Dump the first 64 B
    # of bank 0 rows 0..n-1 from the BFM memory (device-word granular), and
    # list every bank-0 row that holds any nonzero data. Tells write-path
    # misplacement from read-path corruption without a waveform.
    n_rows = int(os.environ.get("MEM_DUMP_ROWS", "0"))
    if n_rows:
        import numpy as np
        mp = _dfi.mapping
        dump = {}
        for row in range(n_rows):
            flat = mp.tuple_to_flat(0, 0, row, 0)
            b = _mem.read(flat * DRAM_DEVICE_BYTES, 64)
            dump[f"bank0_row{row}"] = bytes(b).hex()
        # nonzero rows in bank 0: one page = num_cols device words
        ncols = mp.num_cols
        nz_rows = []
        for row in range(mp.num_rows):
            flat = mp.tuple_to_flat(0, 0, row, 0)
            a = flat * DRAM_DEVICE_BYTES
            if np.any(_mem.mem[a:a + ncols * DRAM_DEVICE_BYTES]):
                nz_rows.append(row)
                if len(nz_rows) >= 64:
                    break
        dump["bank0_nonzero_rows"] = nz_rows
        # and other banks, row 0..3, nonzero?
        for bk in range(1, NUM_BANKS):
            hit = [row for row in range(min(mp.num_rows, 64))
                   if np.any(_mem.mem[mp.tuple_to_flat(0, bk, row, 0) * DRAM_DEVICE_BYTES:
                                      mp.tuple_to_flat(0, bk, row, 0) * DRAM_DEVICE_BYTES
                                      + ncols * DRAM_DEVICE_BYTES])]
            if hit:
                dump[f"bank{bk}_nonzero_rows<64"] = hit
        r["mem_dump"] = dump
        dut._log.info("MEM_DUMP: %s", dump)
    if dfi_log:
        # Only the READ-side events after the first RD on the pins matter; the
        # write phase's ACT/WR/PRE are dropped from the printout.
        first_rd = next((c for c, k, _ in dfi_log if k == "RD_pin"), None)
        ev = sorted(e for e in dfi_log if first_rd is not None and e[0] >= first_rd - 2)
        r["dfi_rd_trace"] = ev[:120]
        dut._log.info("DFI_RD_TRACE (cycle, kind, info), first RD at %s: %s", first_rd, ev[:60])
    if axi_log["ar"]:
        # The probe sees the AR/R of every family in the run; with
        # TEST_FAMILIES=col_major and the write phase first, the AR stream is
        # the col_major read stream only (writes use AW/W).
        rep = _axi_r_report(axi_log, pmf.PERF_SEED, beat_bytes)
        r["axi_r_report"] = rep
        dut._log.info("AXI_R_PROBE: %s", rep)
    if mism_log:
        r["mismatches"] = mism_log
        dut._log.info("MISM_PROBE: %d bad beats; first 16: %s", len(mism_log), mism_log[:16])
    stalled = [k for k, f in fams.items() if not (f["wr_ok"] and f["rd_ok"])]
    if stalled:
        r["rtl_snapshot"] = _snapshot(dut)
        dut._log.info("STALLED %s -- host diag: %s", stalled, r["host_diag"])
        dut._log.info("STALLED %s -- RTL snapshot: %s", stalled, r["rtl_snapshot"])
    dut._log.info("DRAM model soft violations (MC-cycle calibrated): %s",
                  r["model_violations"])
    # The counter is the proxy's one JEDEC verdict. The write-recovery
    # phantoms (ISSUE-023) are gone with the anchor above, so a nonzero
    # count here is a real violation and the proxy says so.
    _viol = {k: v for k, v in r["model_violations"].items() if v}
    assert not _viol, f"DRAM model violations at the programmed timings: {_viol}"
    if dump_path:
        with open(dump_path, "w") as fh:
            json.dump(r, fh, indent=2)

    if tracing and cmd_log:
        gaps = {k: _gap_stats(cmd_log, k) for k in ("RD", "WR", "ACT", "PRE")}
        dut._log.info("cmd-gap stats: %s",
                      {k: {kk: vv for kk, vv in v.items() if kk != "gaps"}
                       for k, v in gaps.items()})
        if dump_path:
            with open(dump_path + ".gaps.json", "w") as fh:
                json.dump(gaps, fh, indent=2)
            # PERF_CMD_TRACE_RAW=n: the first n fires in order, (kind, cycle),
            # so a row switch can be read hop by hop instead of per kind.
            n_raw = int(os.environ.get("PERF_CMD_TRACE_RAW", "0"))
            if n_raw:
                with open(dump_path + ".raw.json", "w") as fh:
                    json.dump(cmd_log[:n_raw], fh)

    # PERF_DIR_FLIP_CHECK=1 (pumice TASK-063): over the busy window of a run
    # whose two directions stream at once, the bus turns at most once per 8
    # columns and neither direction's columns stop for longer than the
    # starvation bound plus a turnaround margin.
    if os.environ.get("PERF_DIR_FLIP_CHECK", "0") == "1":
        assert cmd_log, "PERF_DIR_FLIP_CHECK needs PERF_CMD_TRACE=1 and a run"
        # busy segments: split where the command stream goes quiet (> 3000
        # cycles between commands: cell boundaries, host reprogramming); check
        # every segment in which BOTH directions stream
        segs, cur = [], [cmd_log[0]]
        for e in cmd_log[1:]:
            if e[1] - cur[-1][1] > 3000:
                segs.append(cur); cur = []
            cur.append(e)
        segs.append(cur)
        bound = int(os.environ.get("PERF_DIR_STARVE_BOUND", "768"))
        res = []
        for sg in segs:
            cols = [e for e in sg if e[0] in ("RD", "WR")]
            if not any(e[0] == "RD" for e in cols) or not any(e[0] == "WR" for e in cols):
                continue
            flips = sum(1 for k in range(1, len(cols)) if cols[k][0] != cols[k - 1][0])
            last = {"RD": None, "WR": None}
            gap = {"RD": 0, "WR": 0}
            for e in cols:
                if last[e[0]] is not None:
                    gap[e[0]] = max(gap[e[0]], e[1] - last[e[0]])
                last[e[0]] = e[1]
            res.append({"flips": flips, "cols": len(cols), "gap_rd": gap["RD"], "gap_wr": gap["WR"]})
        dut._log.info("DIR_FLIP per mixed segment: %s", res)
        r["dir_flip"] = res
        if dump_path:
            with open(dump_path, "w") as fh:
                json.dump(r, fh, indent=2)
        assert res, "vacuity: no segment where both directions streamed"
        max_turns = int(os.environ.get("PERF_DIR_MAX_TURNS", "0"))
        for g in res:
            assert g["flips"] * 8 <= g["cols"], (
                f"the bus turned {g['flips']} times in {g['cols']} columns: more than once per 8")
            assert not max_turns or g["flips"] <= max_turns, (
                f"the bus turned {g['flips']} times, above the cell's bound {max_turns}")
            assert g["gap_rd"] <= bound and g["gap_wr"] <= bound, (
                f"a direction stopped for longer than {bound} cycles with the other streaming: {g}")
    dut._log.info("pumice perf proxy @ %.4f MHz tREFI=%d gens=%d timings=%s",
                  r["clk_mhz"], r["t_refi"], n_gen, r["timings"])
    dut._log.info("JEDEC floors at these timings: %s", r["floors"])
    hdr = (f"{'family':<10} {'mism':>5} {'wr_cyc':>7} {'wr_bw':>7} {'wr_util':>7}"
           f" {'wr_lat':>6} {'rd_cyc':>7} {'rd_bw':>7} {'rd_util':>7} {'rd_lat':>6}  gate")
    dut._log.info("%s", hdr)
    for fk in fam_names:
        f = fams[fk]
        gate = GATES.get(fk)
        dut._log.info("%-10s %5d %7d %7.1f %7.3f %6.1f %7d %7.1f %7.3f %6.1f  %s",
                      fk, f["mismatched"], f["wr_cycles"], f["wr_bw_mb_s"],
                      f["wr_util"], f["wr_lat_cyc"], f["rd_cycles"], f["rd_bw_mb_s"],
                      f["rd_util"], f["rd_lat_cyc"], (f">={gate}" if gate else "-"))

    # Integrity must hold for the perf number to be trustworthy.
    for fk in fam_names:
        f = fams[fk]
        assert f["wr_ok"], f"{fk}: write engine did not complete"
        assert f["rd_ok"], f"{fk}: read engine did not complete"
        assert f["mismatched"] == 0, (f"{fk}: {f['mismatched']} beats mismatched "
                                     f"{f.get('integrity_notes') or f.get('notes')}")
        # every launched reader clean: no data / rresp / stray flag (ISSUE-013)
        assert f.get("rd_clean", True), f"{fk}: read integrity {f.get('integrity_notes')}"
        assert f["rd_cycles"] > 0 and f["wr_cycles"] > 0, f"{fk}: no cycles counted"


# =============================================================================
# pytest wrapper
# =============================================================================
# memory-controllers BUG-006 (2026-11-29): the board's half_threads cell
# defaults/half_pair_thr4 -- four threads, 4000 bursts each (32,000 host
# transactions, the board's size) -- stopped the scheduler for good on the
# MC-028 bitstreams: a refresh came due while the row lane held a command,
# the lane can fire only beside a column and a pending refresh issues none,
# and the held command kept REF from ever being safe. The proxy stalls the
# same way without the fix (engines never done, 149 tREFI violations in the
# DRAM model) and finishes at 148 / 185 MB/s with it, against the pre-MC-028
# board's 155 / 186. Smaller runs (32, 512 bursts) never hit the window, so
# this is the board's size on purpose. FUNC / FULL, like the proxy itself.
_BUG006_ENV = {
    "TEST_FAMILIES": "half_pair", "TEST_NUM_GEN": "4",
    "TEST_HALF_THREADS": "4", "TEST_HALF_BURSTS": "4000",
}


def test_ddr2_char_perf_bug006_half_pair_thr4(request):
    _run_pumice_perf(request, _BUG006_ENV)


def test_ddr2_char_perf(request):
    _run_pumice_perf(request)


# pumice TASK-063: forced RD / WR pressure through the harness's own injectors
# -- one writer and one reader streaming at once on the same banks, every
# burst a different bank and the two on different rows (the concurrent
# col_major_interleaved cell that turned BANK_PICK's bus 97 times where
# FR-FCFS turned 10). Bounded flip rate and no starvation, on the FR-FCFS
# default and on the head-record store with the adaptive switch (lagged and
# exact records). The JEDEC model and the injectors' CRC check run as always.
_DIR_FLIP_CELL = {"PERF_PROFILE": "concurrent", "CHAR_CONFIGS": "defaults",
                  "CHAR_FAMILIES": "col_major_interleaved", "PERF_CMD_TRACE": "1",
                  "PERF_DIR_FLIP_CHECK": "1",
                  # FR-FCFS turns 10 per mixed segment here; BANK_PICK's
                  # column-pending rule turned 97 -- the bound sits between
                  "PERF_DIR_MAX_TURNS": "16"}


# memory-controllers MC-043: pumice is on the record store outright, so the
# three store cells (frfcfs / head_rec / head_rec_lag) collapse to one. The
# frfcfs cell's TEST_SCHED_CORE=0 never reached the build (the parameter read
# the environment, not the cell) and HEAD_REC_EXACT is unread on records:
# all three built the same netlist. SCHED_CORE != 1 is now an elaboration
# error in pumice_core.
def test_ddr2_char_perf_dir_flip(request):
    _run_pumice_perf(request, dict(_DIR_FLIP_CELL))


def _run_pumice_perf(request, over=None):
    """One proxy run. `over` is the caller's cell: knob -> value, merged over
    the environment into extra_env (the cocotb side reads every knob there),
    so a named cell is spelled out at its call site."""
    over = dict(over or {})
    if os.environ.get("TEST_LEVEL", "FUNC").upper() == "GATE":
        pytest.skip("perf proxy is a multi-minute run; FUNC/FULL only")
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "ddr2_char_uart_tb_top"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)
    # The macro's closure carries the FOUR-slot chargen_regs (the board builds
    # four injectors; MC-044). More than four per direction needs the
    # eight-slot block -- same module, same map -- so swap it in, and build it
    # in its own tree. char_engine_block refuses the mismatch if this is missed.
    n_gen_build = max(4, int(over.get("TEST_NUM_GEN", os.environ.get("TEST_NUM_GEN", "1")), 0))
    if n_gen_build > 4:
        g4 = "/generated/chargen_regs_g4/"
        n_swapped = sum(g4 in src for src in verilog_sources)
        assert n_swapped == 2, f"expected the 2 four-slot chargen_regs sources, found {n_swapped}"
        verilog_sources = [src.replace(g4, "/generated/chargen_regs/") for src in verilog_sources]

    tag = request.node.name.replace("[", "_").replace("]", "").replace("-", "_")
    if n_gen_build > 4:
        tag += f"_g{n_gen_build}"   # another netlist: the eight-slot regblock and more injectors
    if os.environ.get("TEST_DUAL", "1") != "1":
        tag += "_nodual"      # the lane built out: a different netlist, its own build tree
    if os.environ.get("TEST_WR_CAM_DEPTH"):
        tag += "_wc" + os.environ["TEST_WR_CAM_DEPTH"]   # another netlist: the write pool size
    if os.environ.get("TEST_N_SRAM_SLOTS"):
        tag += "_ns" + os.environ["TEST_N_SRAM_SLOTS"]   # another netlist: the record store's write-data slots (MC-043)
    if os.environ.get("TEST_RD_RET_DEPTH"):
        tag += "_rr" + os.environ["TEST_RD_RET_DEPTH"]   # another netlist: the return ring (64 = board, the TB default)
    for k, sfx in (("TEST_RD_PER_ID", "_pid"), ("TEST_RD_RET_BYPASS", "_byp"), ("TEST_RD_RET_FALLTHRU", "_ft"),
                   ("TEST_RD_RET_ORDER", "_ro")):
        if os.environ.get(k):
            tag += sfx + os.environ[k]                    # pumice TASK-063 round 6: return-path variants, each a netlist
    # pumice TASK-063: the head-record CAM store and its knobs, each its own netlist
    _ev = lambda k: over.get(k, os.environ.get(k))     # a named cell's knob wins
    for k, sfx in (("TEST_SCHED_CORE", "_sc"), ("TEST_HEAD_REC", "_hr"),
                   ("TEST_CAM_LOOKUP", "_lu"), ("TEST_BANK_CAM_DEPTH", "_bc"),
                   ("TEST_HEAD_REC_EXACT", "_ex")):
        if _ev(k):
            tag += sfx + _ev(k)
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)

    # BOARD geometry by default (CLAUDE.md trap #1: the uart suite's default is
    # a 64b beat with device == beat, which is NOT the board). The same values
    # ride extra_env so the cocotb-side import of test_ddr2_char_uart sizes the
    # BFM identically.
    dfi_rate = int(os.environ.get("TEST_DFI_RATE", "2"))
    beat_bytes = int(os.environ.get("TEST_DRAM_BEAT_BYTES", "4"))
    dev_bytes = int(os.environ.get("TEST_DRAM_DEVICE_BYTES", "2"))
    dram_bl = int(os.environ.get("TEST_DRAM_BL", "4"))

    extra_env = {
        "DUT": dut_name,
        "COCOTB_LOG_LEVEL": "INFO",
        "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
        "PERF_DUMP": os.environ.get(
            "PERF_DUMP", os.path.join(log_dir, f"perf_dump_{tag}.json")),
        "PERF_CMD_TRACE": os.environ.get("PERF_CMD_TRACE", "0"),
        "PERF_CMD_TRACE_RAW": os.environ.get("PERF_CMD_TRACE_RAW", "0"),
        "PERF_ARB_TRACE": os.environ.get("PERF_ARB_TRACE", "0"),
        "PERF_ARB_TRACE_START": os.environ.get("PERF_ARB_TRACE_START", "400"),
        "PERF_ARB_TRACE_N": os.environ.get("PERF_ARB_TRACE_N", "120"),
        "MISM_PROBE": os.environ.get("MISM_PROBE", "0"),
        "MEM_DUMP_ROWS": os.environ.get("MEM_DUMP_ROWS", "0"),
        "AXI_R_PROBE": os.environ.get("AXI_R_PROBE", "0"),
        "DFI_RD_TRACE": os.environ.get("DFI_RD_TRACE", "0"),
        "TEST_PAGE_POLICY": os.environ.get("TEST_PAGE_POLICY", ""),
        "TEST_PAGE_MODE": os.environ.get("TEST_PAGE_MODE", ""),
        "TEST_TR_INIT": os.environ.get("TEST_TR_INIT", ""),
        "TEST_ACCESS_PREF": os.environ.get("TEST_ACCESS_PREF", ""),
        "TEST_DUAL": os.environ.get("TEST_DUAL", "1"),
        "TEST_TREFI": os.environ.get("TEST_TREFI", "585"),
        "TEST_TXN": os.environ.get("TEST_TXN", "256"),
        "TEST_GAP": os.environ.get("TEST_GAP", "0"),
        "TEST_BURST_LEN": os.environ.get("TEST_BURST_LEN", "8"),
        "PERF_PROFILE": os.environ.get("PERF_PROFILE", ""),
        "PERF_TXN_SCALE": os.environ.get("PERF_TXN_SCALE", "32"),
        "CHAR_CONFIGS": os.environ.get("CHAR_CONFIGS", ""),
        "CHAR_FAMILIES": os.environ.get("CHAR_FAMILIES", ""),
        # the profile path's ControllerConfig re-programs the read-path pair
        # and the JEDEC derivation from these: pin them to the proxy's tuple
        "TEST_RDDATA_DELAY": os.environ.get("TEST_RDDATA_DELAY", "0"),
        "PUMICE_MC_CLK_HZ": os.environ.get("PUMICE_MC_CLK_HZ", str(FPGA_CLK_HZ)),
        "TEST_FAMILIES": os.environ.get("TEST_FAMILIES",
                                        "incremental,row_major,col_ilv,col_major"),
        "TEST_NUM_GEN": os.environ.get("TEST_NUM_GEN", "1"),
        "PERF_HOST_DIAG": os.environ.get("PERF_HOST_DIAG", "0"),
        # DFISlavePHY's decoded-command trace (bank / row per command), for
        # row-hit forensics on a pick core; rides extra_env like the others
        "DFI_CMD_TRACE": os.environ.get("DFI_CMD_TRACE", "0"),
        "TEST_TIMING_OVERRIDES": os.environ.get("TEST_TIMING_OVERRIDES", ""),
        "PERF_CSR": os.environ.get("PERF_CSR", ""),
        "TEST_CMD_DELAY": os.environ.get("TEST_CMD_DELAY", "0"),
        "TEST_T_PHY_WRLAT": os.environ.get("TEST_T_PHY_WRLAT", "0"),
        "TEST_T_RDDATA_EN": os.environ.get("TEST_T_RDDATA_EN", "4"),
        "TEST_RD_PHASE": os.environ.get("TEST_RD_PHASE", "0"),
        "TEST_WR_PHASE": os.environ.get("TEST_WR_PHASE", "0"),
        "TEST_FPGA_CLK_HZ": str(FPGA_CLK_HZ),
        "TEST_DFI_RATE": str(dfi_rate),
        "TEST_DRAM_BL": str(dram_bl),
        "TEST_DRAM_BEAT_BYTES": str(beat_bytes),
        "TEST_DRAM_DEVICE_BYTES": str(dev_bytes),
        "TEST_STRICT_WRITE_TIMING": os.environ.get("TEST_STRICT_WRITE_TIMING", "0"),
        "TEST_WRITE_LATENCY": os.environ.get("TEST_WRITE_LATENCY", "0"),
        "TEST_STRICT_READ_TIMING": os.environ.get("TEST_STRICT_READ_TIMING", "0"),
        "TEST_READ_LATENCY": os.environ.get("TEST_READ_LATENCY", "8"),
    }
    params = {"FPGA_CLK_HZ": str(FPGA_CLK_HZ),
              # pumice pick core: 1 = BANK_PICK, the only value since the record
              # store (memory-controllers MC-043; 0, the per-entry FR-FCFS arbiter,
              # is an elaboration error in pumice_core now). Kept as a knob so a
              # cell that asks for a retired core fails at build, not silently.
              "SCHED_CORE": _ev("TEST_SCHED_CORE") or "1",   # a named cell's knob wins (it did not before MC-043)
              # TEST_CLOSE_ON_DRAIN=0/1 overrides pumice's close-on-drain (TASK-044 A/B); unset = the RTL default
              **({"CLOSE_ON_DRAIN": os.environ["TEST_CLOSE_ON_DRAIN"]} if os.environ.get("TEST_CLOSE_ON_DRAIN") else {}),
              # Explicit, not inherited (memory-controllers MC-028): with only the
              # "0" case passed, a stale 0 default on ddr2_char_uart_tb_top built
              # the lane out of every "lane on" run from 2026-11-27 to 11-28.
              "DUAL_ISSUE": "1" if os.environ.get("TEST_DUAL", "1") == "1" else "0",
              # pumice TASK-063: TEST_HEAD_REC=0/1 the head-record CAM store (BANK_PICK
              # forced; default: follows SCHED_CORE), TEST_CAM_LOOKUP its lookup mask,
              # TEST_BANK_CAM_DEPTH the per-bank CAM store, TEST_HEAD_REC_EXACT the
              # exact records (default 0, lagged); unset = the RTL defaults
              **({"HEAD_REC_STORE": _ev("TEST_HEAD_REC")} if _ev("TEST_HEAD_REC") else {}),
              **({"CAM_LOOKUP": _ev("TEST_CAM_LOOKUP")} if _ev("TEST_CAM_LOOKUP") else {}),
              **({"BANK_CAM_DEPTH": _ev("TEST_BANK_CAM_DEPTH")} if _ev("TEST_BANK_CAM_DEPTH") else {}),
              **({"HEAD_REC_EXACT": _ev("TEST_HEAD_REC_EXACT")} if _ev("TEST_HEAD_REC_EXACT") else {}),
              # TEST_WR_CAM_DEPTH: the pool (memory-controllers MC-015); unset = the macro default (16 since MC-031)
              **({"WR_CAM_DEPTH": os.environ["TEST_WR_CAM_DEPTH"]} if os.environ.get("TEST_WR_CAM_DEPTH") else {}),
              # TEST_RD_RET_DEPTH: the return ring; unset = the TB default, 64 = the board build
              **({"RD_RET_DEPTH": os.environ["TEST_RD_RET_DEPTH"]} if os.environ.get("TEST_RD_RET_DEPTH") else {}),
              # TEST_N_SRAM_SLOTS: the record store's write-data slots (MC-043 NQ5); unset = WR_CAM_DEPTH
              **({"N_SRAM_SLOTS": os.environ["TEST_N_SRAM_SLOTS"]} if os.environ.get("TEST_N_SRAM_SLOTS") else {}),
              **{p: os.environ[k] for k, p in (("TEST_RD_PER_ID", "RD_PER_ID"), ("TEST_RD_RET_BYPASS", "RD_RET_BYPASS"),
                                               ("TEST_RD_RET_FALLTHRU", "RD_RET_FALLTHRU"), ("TEST_RD_RET_ORDER", "RD_RET_ORDER"))
                 if os.environ.get(k)},
              # CHAR_RESEARCH_CFG=1: the research configuration (combiners, snarf, narrow pack, pick modes on); the FPGA SKU is the default
              **({"WR_MERGE_EN": "1", "RD_MERGE_EN": "1", "HAS_SNARF": "1", "NARROW_EN": "1", "RUNTIME_PICK_MODES": "1"}
                 if os.environ.get("CHAR_RESEARCH_CFG", "0") == "1" else {}),
              # injectors per direction: the macro default (4) unless the run
              # asks for more (eight per direction is the Micro Architect's load point)
              "NUM_GEN": str(n_gen_build),
              "UART_BAUD": str(UART_BAUD),
              "DFI_RATE": str(dfi_rate),
              "DRAM_BL": str(dram_bl),
              "DRAM_BEAT_WIDTH": str(beat_bytes * 8),
              "DRAM_DEVICE_WIDTH": str(dev_bytes * 8)}
    compile_args = [
        "+define+USE_ASYNC_RESET",
        # expose the scheduler plane's evt_* strobes to the cmd trace probe
        "--public-flat-rw",
        FIELD_COMBO_VLT, "-Wno-UNUSED", "-Wno-UNDRIVEN", "-Wno-WIDTH",
        "-Wno-CASEINCOMPLETE", "-Wno-SELRANGE", "-Wno-DECLFILENAME",
        "-Wno-UNUSEDSIGNAL", "-Wno-VARHIDDEN", "-Wno-IMPLICIT",
        "-Wno-CASEOVERLAP", "-Wno-MODDUP", "-Wno-PINMISSING",
    ]
    extra_env.update(over)
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_pumice_perf",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env,
        parameters=params, compile_args=compile_args,
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")
