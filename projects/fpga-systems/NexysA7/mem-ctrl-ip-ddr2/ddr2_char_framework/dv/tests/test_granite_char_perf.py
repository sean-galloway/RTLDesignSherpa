# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""MC-003 board-free perf proxy: incremental / row_major / col_ilv / col_major.

Measures the four access-pattern families the silicon perf gates use
(`row_major >= 570`, `col_ilv >= 354 held`, `col_major toward the 369 MB/s
floor`; incremental informational) entirely in simulation -- no physical
board -- on the GRANITE
whole-harness sim at the BOARD clock and geometry.

Fidelity argument (why this is a valid proxy, unlike test_ddr2_char_char.py):
  * The DUT is the real granite controller RTL enforcing its programmed JEDEC
    timings (tRCD/tRP/tCCD/tRFC/tFAW/tRRD/tREFI), derived from the part's ns
    specs at 75 MHz exactly like the board flow (set_jedec_timings).
  * The DFISlavePHY + DramStateModel is address-accurate and JEDEC-checked --
    the same model the MC-003 repro used, NOT the zero-page-timing pumice
    loopback (whose own docstring disclaims perf ordering).
  * The address streams come from pumice_char.strides_for + the board Geometry
    (row|bank|col, 2 KiB page, 16 KiB same-bank row stride), which matches
    granite's mc_addr_mapper field order -- so the families produce the SAME
    DRAM patterns silicon measures (page hits / same-bank row thrash / bank
    interleave).
  * Bandwidth is the board's own formula, (bytes_moved / cycles) * clk_mhz,
    with cycles from the on-chip per-engine first/last timer stamps and
    utilization from the axi_bus_meter CSRs -- the identical readback the
    board host (pumice_char._bw_mb_s / ddr2_char.timer) uses.

Differences from silicon, stated plainly: the PHY is a behavioural model
(zero board skew / leveling), so absolute MB/s can differ from the board; and
the clock is quantized to 13336 ps (75.0019 MHz). The family ORDERING and the
page-policy/bank-parallelism separation are the scheduler's real behaviour.

Requires granite_core `.BANK_FIFO(1'b1)` for the per-bank in-order core; with
it at the committed `1'b0` this measures the FRFCFS research core instead (a
valid control). Knobs: TEST_TREFI (default 585 = board), TEST_TXN (256),
TEST_GAP (0), TEST_BURST_LEN (8), TEST_FAMILIES, PERF_DUMP, PERF_AXI_TRACE (a
directory: the accepted AXI request stream per pass as Ramulator traces,
perf_axi_trace.py), TEST_PAGE_POLICY (1 = the board's open_page preset, 2 =
close_page: the flat policy with policy_mode 0 and tr_init 0, as pumice_char's
ControllerConfig writes them; unset = the RDL reset, the hybrid mode 4 with
tr_init 2, the board's `defaults`), TEST_DUAL (the pick
core's row lane, memory-controllers MC-014: built and run -- SCHED_POLICY.dual_issue
on, DFI_PHASE.row_phase 1 -- by default since 2026-11-16, the FPGA SKU; TEST_DUAL=0
builds it out and leaves both fields at reset; its own sim_build tag),
TEST_NUM_ENTRIES (the store pool per direction, the SKU 16 since 2026-11-16, 8
before; memory-controllers MC-015 found the write ceiling there), PERF_W_HOPS (a path: every valid/ready
hop of the write path sampled per cycle, handshake gaps and stall counts per
hop, PERF_W_HOPS_CYCLES deep -- the MC-015 probe), TEST_DIR_MODE / TEST_WR_STARVE / TEST_WR_BURST (the direction register's
mode, memory-controllers MC-024: unset = the reset, the symmetric register; 1 =
read priority at the SCHED_DIR_RP reset 512 / 128 unless the other two say),
TEST_DIR_BATCH_MAX (the
pick core's direction batch cap, board 255 = GRANITE_DIR_BATCH_MAX; its own
sim_build tag suffix, as TEST_NUM_ENTRIES now has), PERF_DIR_FLIPS (a path:
every direction flip of the pick core with its cause and the batch it ended,
the hold lengths per direction, PERF_DIR_FLIPS_CYCLES deep -- the MC-017
probe), TEST_REF_ALIGN (an offset: the harness reloads the tREFI countdown that
many cycles after every launch, memory-controllers MC-025; unset = off, no write).
"""

import dataclasses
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
import pumice_master as pm                                # noqa: E402
import perf_mixed_family as pmf                           # noqa: E402
import perf_half_rot_family as phr                        # noqa: E402
import perf_axi_trace as pat                              # noqa: E402
import half_burst_family as hbf                           # noqa: E402  (build-perf/host, shared with the board)

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test_granite_char_uart import (                      # noqa: E402,F401
    _make_dfi_slave, CLKS_PER_BIT, ROW_W, COL_W, NUM_BANKS, DRAM_BL,
    DFI_RATE, DRAM_BEAT_BYTES, GEAR_RATIO, DRAM_DEVICE_BYTES,
)
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT  # noqa: E402  (not -Wno-MULTIDRIVEN)

# --- BOARD clock (75 MHz). The granite uart suite runs 100 MHz; the board and
# its JEDEC ns->cycle derivation are 75 MHz, so parity needs the 75 MHz period.
FPGA_CLK_HZ = int(os.environ.get("TEST_FPGA_CLK_HZ", "75000000"))
_PS_GRAIN = 8
_CLK_PERIOD_PS = _PS_GRAIN * round(1e12 / FPGA_CLK_HZ / _PS_GRAIN)  # 13336 ps
CLK_PERIOD_NS = _CLK_PERIOD_PS / 1000.0                             # 13.336 ns
CLK_ACTUAL_HZ = round(1e12 / _CLK_PERIOD_PS)                        # 75_001_875
UART_BAUD = FPGA_CLK_HZ // CLKS_PER_BIT

_FILELIST = ("projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/"
             "ddr2_char_framework/dv/filelists/granite_char_uart_tb_top.f")

# Silicon perf gates (MC-003 enablement criteria).
GATES = {"row_major": 570, "col_ilv": 354, "col_major": 369}

_FAMILIES = {
    "incremental": pc.FAM_INCREMENTAL,
    "row_major": pc.FAM_ROW_MAJOR,
    "col_ilv":   pc.FAM_COL_INTERLEAVE,
    "col_major": pc.FAM_COL_MAJOR,
}


async def _cmd_probe(dut, log):
    """PERF_CMD_TRACE=1: log every scheduler command fire as (kind, cycle)
    from the scheduler plane's evt_* strobes (both pick cores drive them),
    plus the plane's pre-FIFO accept so maintenance commands (REF) count too.
    One command per MC cycle is all the plane can accept, so the fraction of
    cycles with a fire is the command slot's occupancy (memory-controllers
    MC-013: is the single slot what caps the bank-parallel miss families?).
    The DUAL_ISSUE row lane (MC-014, a2_act / a2_pre) is logged as ACT2 / PRE2
    in the same cycle as the main fire it rides beside; the slot statistic
    counts a cycle once (the word), the kind counts show the lane's share.
    Sampled in ReadOnly so the combinational strobes are settled."""
    try:
        sp = dut.u_dut.u_dut.u_ctrl.u_core.u_sched_plane
        s_act, s_rd, s_wr, s_pre = sp.evt_act, sp.evt_rd, sp.evt_wr, sp.evt_pre
        s_acc = sp.cmd_accept_o
    except AttributeError as e:
        dut._log.info("PERF_CMD_TRACE: scheduler plane probe absent (%r)", e)
        return
    s_act2 = getattr(sp, "a2_act", None)
    s_pre2 = getattr(sp, "a2_pre", None)
    cyc = 0
    while True:
        await RisingEdge(dut.aclk)
        await ReadOnly()
        cyc += 1
        try:
            if int(s_rd.value):
                log.append(("RD", cyc))
            elif int(s_wr.value):
                log.append(("WR", cyc))
            elif int(s_act.value):
                log.append(("ACT", cyc))
            elif int(s_pre.value):
                log.append(("PRE", cyc))
            elif int(s_acc.value):
                log.append(("OTHER", cyc))
            if s_act2 is not None and int(s_act2.value):
                log.append(("ACT2", cyc))
            elif s_pre2 is not None and int(s_pre2.value):
                log.append(("PRE2", cyc))
        except Exception:
            pass


def _slot_occupancy(log, bin_cycles=1024):
    """Command-slot occupancy from the fire log: fires per bin_cycles bin.
    Reports the kind counts, the busiest bin, the number of bins at or above
    90 % and the mean over the bins that saw any traffic. A busiest bin near
    1.0 says the plane issued a command in (nearly) every MC cycle there."""
    if not log:
        return {}
    kinds = {}
    bins = {}
    seen = set()
    for k, c in log:
        kinds[k] = kinds.get(k, 0) + 1
        if c in seen:          # a lane fire beside a main fire: one word, one slot
            continue
        seen.add(c)
        b = c // bin_cycles
        bins[b] = bins.get(b, 0) + 1
    occ = sorted((n / bin_cycles for n in bins.values()), reverse=True)
    busy = [o for o in occ if o >= 0.5]
    return {"kinds": kinds, "bin_cycles": bin_cycles, "n_bins_active": len(occ),
            "max_occ": round(occ[0], 4),
            "bins_ge_0p9": sum(1 for o in occ if o >= 0.9),
            "bins_ge_0p95": sum(1 for o in occ if o >= 0.95),
            "mean_occ_busy_bins": round(sum(busy) / len(busy), 4) if busy else 0.0,
            "top8": [round(o, 4) for o in occ[:8]]}


REF_ALIGN_LEAD = 64   # char_engine_block: an armed launch trails its GO by this many mc_clk cycles


async def _ref_align_probe(dut, events):
    """TEST_REF_ALIGN (memory-controllers MC-025, BUG-005): every generator
    launch and every tREFI reload pulse from the harness, by cycle, with the
    controller's countdown the cycle after each reload. Checked at the end of
    the test: each launch L has a reload at L - REF_ALIGN_LEAD + 1 (its GO) and
    one at L + offset + 1, every reload is one of those, and the counter holds
    tREFI - 1 after each (it expires at 0, so the period is tREFI; MC-023,
    2026-11-26)."""
    try:
        mac = dut.u_dut.u_dut
        eng = mac.u_engines
        rl = mac.w_refi_reload
        rc = mac.u_ctrl.u_core.u_sched_plane.g_refresh.u_refresh.r_refi_cnt
    except AttributeError as e:
        dut._log.info("TEST_REF_ALIGN: probe absent (%r)", e)
        return
    events.setdefault("launches", [])
    events.setdefault("reloads", [])
    cyc, pending = 0, None
    while True:
        await RisingEdge(dut.aclk)
        await ReadOnly()
        cyc += 1
        if pending is not None:
            events["reloads"].append((pending, int(rc.value)))   # the counter reads its reload one cycle on
            pending = None
        if int(rl.value):
            pending = cyc
        if int(eng.w_launch.value):
            events["launches"].append(cyc)


async def _dir_flips_probe(dut, path, n_cycles=400000):
    """PERF_DIR_FLIPS=<path>: the pick core's direction register for the whole
    run (memory-controllers MC-017). Every flip is logged with its cycle, the
    cause the pick recorded (0 = a column of the other direction fired, 1 =
    the held direction drained, 2 = the batch cap) and the column batch that
    ended; the summary gives the flips by cause, the batch-length histogram,
    the hold lengths (cycles between flips) per direction and the share of
    cycles each direction held the register. Written every 20 000 cycles so
    the file survives the test ending first; the flip log itself is kept (up to
    20 000 entries: [cycle, cause, batch, new direction])."""
    try:
        bp = dut.u_dut.u_dut.u_ctrl.u_core.u_sched_plane.g_bank_pick.u_bank_pick
    except AttributeError:
        return
    flips = []            # [cycle, cause, batch, new_dir]
    hold = {0: [], 1: []}  # cycles the register stayed in a direction, keyed by that direction
    occ = [0, 0]
    last_flip = None
    cyc = 0

    def dump():
        hist = {}
        for _, _, b, _ in flips:
            hist[b] = hist.get(b, 0) + 1
        by_cause = {c: sum(1 for f in flips if f[1] == c) for c in (0, 1, 2)}

        def stats(xs):
            if not xs:
                return {"n": 0}
            xs2 = sorted(xs)
            return {"n": len(xs2), "min": xs2[0], "p50": xs2[len(xs2) // 2], "max": xs2[-1],
                    "mean": round(sum(xs2) / len(xs2), 1)}
        out = {"cycles": cyc, "flips": len(flips), "by_cause": by_cause,
               "batch_hist": {str(k): v for k, v in sorted(hist.items())},
               "hold_rd": stats(hold[0]), "hold_wr": stats(hold[1]),
               "occ_rd": occ[0], "occ_wr": occ[1],
               "flips_log": flips[:20000]}
        with open(path, "w") as fh:
            json.dump(out, fh)

    while cyc < n_cycles:
        await RisingEdge(dut.aclk)
        await ReadOnly()
        cyc += 1
        try:
            d = int(bp.r_dir.value)
            occ[d] += 1
            if int(bp.r_dir_flip.value):
                cause = int(bp.r_dir_cause.value)
                batch = int(bp.r_dir_end_batch.value)
                if last_flip is not None:
                    hold[1 - d].append(cyc - last_flip)
                last_flip = cyc
                flips.append([cyc, cause, batch, d])
        except Exception:  # noqa: BLE001
            pass
        if cyc % 20000 == 0:
            dump()
    dump()


async def _pick_probe(dut, path, n_cycles=160, from_cycle=0, from_flip=0):
    """PERF_PICK_PROBE=<path>: the pick's direction state for n_cycles from the
    first cycle a direction batch reaches its cap (r_dir_batch >= the cap)
    while the other direction has a request -- where the cap should turn the
    bus round -- or, with PERF_PICK_PROBE_FROM=<cycle>, from that aclk cycle
    (a cycle the PERF_DIR_FLIPS log named; MC-017), or, with
    PERF_PICK_PROBE_FLIP=<n>, from six cycles before the n-th direction flip
    (1-based, counted from reset: the absolute cycle of a window moves between
    runs, the flip count does not)."""
    try:
        bp = dut.u_dut.u_dut.u_ctrl.u_core.u_sched_plane.g_bank_pick.u_bank_pick
    except AttributeError:
        return
    try:                                    # the store's occupancy beside the pick (ISSUE-004)
        st = dut.u_dut.u_dut.u_ctrl.u_core.g_fifo_store.u_fifo_store.u_store
        store = {"st_rq_cnt0": lambda: int(st.r_rq_cnt[0].value), "st_rq_cnt1": lambda: int(st.r_rq_cnt[1].value),
                 "st_wq_cnt0": lambda: int(st.r_wq_cnt[0].value), "st_wq_cnt1": lambda: int(st.r_wq_cnt[1].value),
                 "st_rd_valid": lambda: sum(int(st.r_rd_valid[i].value) for i in range(len(st.r_rd_valid))),
                 "st_wr_valid": lambda: sum(int(st.r_wr_valid[i].value) for i in range(len(st.r_wr_valid))),
                 "st_ar_push": lambda: int(st.ar_push_valid_i.value) & int(st.ar_push_ready_o.value),
                 "st_rt_alloc_rdy": lambda: int(st.rt_alloc_ready_i.value)}
    except AttributeError:
        store = {}
    names = ["r_dir", "r_dir_batch", "w_dir_batch_done", "w_rd_col_any", "w_wr_col_any",
             "w_rd_col_pend", "w_wr_col_pend", "w_oth_req_any", "w_xdir_ok", "r_last_was_row",
             "r_req", "w_req_ok", "w_req_col", "w_req_col_dir", "w_req_row_pref", "w_sel", "w_sel_src",
             "w_pick_vld", "w_pick_pair", "r_hint_vld", "r_hint_pair", "r_hint_cls",
             "w_hint_ok", "w_wr_sink_ok", "w_fire", "w_dmd_ok", "w_col_fire_now", "w_sel_is_wr",
             "r_dir_idle", "w_cur_queued", "r_win_vld", "r_win_pair", "r_win_cls", "w_hold_next",
             "w_spec_vld", "r_batch_done", "r_dir_flip",
             # the row lane (DUAL_ISSUE; absent = None)
             "r2_vld", "r2_pair", "r2_cls", "w2_ride", "w2_load", "w2_pick_pair", "w2_fire", "w2_hold",
             "w2_ok", "w2_class_ok", "w2_timer_ok", "w2_clash", "w2_col_cur", "w2_col_oth", "w2_any_col_ok",
             "w_dmd_fire", "w_class_ok", "w_timer_ok", "w_req_row", "r_self_stale", "w_dual",
             # the decode's registered class per pair and the bank state it reads (memory-controllers ISSUE-004)
             "r_cls", "r_is_col", "r_shadow", "bank_row_active_i", "bank_act_ready_i", "bank_pre_ready_i",
             "rd_issue_ready_i", "wr_commit_ready_now_i",
             # the refresh episode (memory-controllers MC-023 item 4: the REF is not in the DRAM trace)
             "refresh_req_i", "refresh_grant_o", "r_rfc_cnt", "w_ref_safe", "w_any_active", "w_all_act_ready",
             "r_actfire0", "w_rdret_gate", "bank_act_ready_i",
             "rd_head_i[0]", "rd_head_i[1]", "wr_head_i[0]", "wr_head_i[1]"]
    rows, started, cyc, flips, pre = [], False, 0, 0, []
    while len(rows) < n_cycles:
        await RisingEdge(dut.aclk)
        await ReadOnly()
        cyc += 1
        if from_cycle and cyc < from_cycle:
            continue
        if from_flip and not started:
            try:
                flip = int(bp.r_dir_flip.value)
            except Exception:  # noqa: BLE001
                flip = 0
            if flip:
                flips += 1
            if flips < from_flip:
                # a six-deep pre-buffer so the flip's cause is in the record
                pre.append(cyc)
                pre = pre[-6:]
                continue
        v = {"cycle": cyc}
        for nm in names:
            try:
                if nm.endswith("]"):            # an element of an unpacked array port
                    base, idx = nm[:-1].split("[")
                    v[nm] = int(getattr(bp, base)[int(idx)].value)
                else:
                    v[nm] = int(getattr(bp, nm).value)
            except Exception:  # noqa: BLE001
                v[nm] = None
        for nm, fn in store.items():
            try:
                v[nm] = fn()
            except Exception:  # noqa: BLE001
                v[nm] = None
        if not started:
            started = bool(from_cycle) or bool(from_flip) or (bool(v["w_dir_batch_done"]) and bool(v["w_oth_req_any"]))
            if started and from_flip:
                v["pre_cycles"] = pre
        if started:
            rows.append(v)
    with open(path, "w") as fh:
        json.dump(rows, fh)


async def _store_trace(dut, path, n_cycles=120):
    """PERF_STORE_TRACE=<path>: the FIFO store's write admission, merge, commit
    and drain strobes for n_cycles from the first write merge (granite
    TASK-006: where a merged one-id stream spends its cycles)."""
    try:
        st = dut.u_dut.u_dut.u_ctrl.u_core.g_fifo_store.u_fifo_store.u_store
    except AttributeError:
        return
    names = ["aw_push_valid_i", "aw_push_ready_o", "r_awh_vld", "w_aw_fire", "w_aw_merge",
             "w_mg_found", "w_mg_idclash", "w_mg_ok", "r_awh_dh", "w_wr_have_free",
             "wd_valid_i", "wd_ready_o", "w_fill_done", "wr_commit_valid_i",
             "w_wr_commit_fire", "w_fetch", "w_cm_fire", "w_done1", "w_d2q_pop", "r_fo_cnt"]
    rows, started = [], False
    while len(rows) < n_cycles:
        await RisingEdge(dut.aclk)
        await ReadOnly()
        v = {}
        for nm in names:
            try:
                v[nm] = int(getattr(st, nm).value)
            except Exception:  # noqa: BLE001
                v[nm] = None
        started = started or bool(v["w_aw_merge"])
        if started:
            rows.append(v)
    with open(path, "w") as fh:
        json.dump(rows, fh)


async def _w_hops_probe(dut, path, n_cycles=12000):
    """PERF_W_HOPS=<path>: every valid/ready hop of the write path, sampled per
    cycle from the first W handshake at the controller port (memory-controllers
    MC-015: which hop owns the one cycle per AXI write burst). Per hop: the
    handshake count, the histogram of gaps between handshakes, cycles with
    valid and no ready (the hop below stalls), cycles without valid (the hop
    above starves); plus a raw window of the first 48 cycles as one character
    per hop per cycle (H handshake, V valid-not-ready, R ready-not-valid, .)."""
    ctl = dut.u_dut.u_dut.u_ctrl
    spec = [("s_aw", "s_axi_awvalid", "s_axi_awready"), ("s_w", "s_axi_wvalid", "s_axi_wready"),
            ("na_aw", "u_core.u_axi_plane.g_narrow.u_narrow.m_awvalid", "u_core.u_axi_plane.g_narrow.u_narrow.m_awready"),
            ("na_w", "u_core.u_axi_plane.g_narrow.u_narrow.m_wvalid", "u_core.u_axi_plane.g_narrow.u_narrow.m_wready"),
            ("in_aw", "u_core.u_axi_plane.u_wr_intake.fub_awvalid", "u_core.u_axi_plane.u_wr_intake.fub_awready"),
            ("in_w", "u_core.u_axi_plane.u_wr_intake.fub_wvalid", "u_core.u_axi_plane.u_wr_intake.fub_wready"),
            ("awrec", "u_core.u_axi_plane.aw_rec_valid_o", "u_core.u_axi_plane.aw_rec_ready_i"),
            ("wdpad", "u_core.u_axi_plane.wd_valid_o", "u_core.u_axi_plane.wd_ready_i"),
            ("st_aw", "u_core.g_fifo_store.u_fifo_store.u_store.aw_push_valid_i", "u_core.g_fifo_store.u_fifo_store.u_store.aw_push_ready_o"),
            ("st_wd", "u_core.g_fifo_store.u_fifo_store.u_store.wd_valid_i", "u_core.g_fifo_store.u_fifo_store.u_store.wd_ready_o"),
            ("fill", "u_core.g_fifo_store.u_fifo_store.u_store.w_fill_done", None),
            ("evt_wr", "u_core.u_sched_plane.evt_wr", None)]

    def _res(dotted):
        h = ctl
        for part in dotted.split("."):
            h = getattr(h, part)
        return h
    hops, missing = [], []
    for name, v, r in spec:
        try:
            hops.append((name, _res(v), _res(r) if r else None))
        except AttributeError:
            missing.append(name)
    flag_spec = ["r_awh_vld", "r_awh_last", "w_mg_ok", "w_mg_found", "w_wr_have_free", "w_wr_cap_ok",
                 "w_bq_full", "w_fill_vld", "r_fo_cnt", "r_bq_cnt"]
    flags = []
    for nm in flag_spec:
        try:
            flags.append((nm, _res("u_core.g_fifo_store.u_fifo_store.u_store." + nm)))
        except AttributeError:
            missing.append(nm)
    stats = {n: dict(hs=0, gaps={}, v_not_r=0, no_v=0, last=None) for n, _, _ in hops}
    raw, cyc, started = [], 0, False
    while cyc < n_cycles:
        await RisingEdge(dut.aclk)
        await ReadOnly()
        row = ""
        for n, v, r in hops:
            vv = int(v.value)
            rr = 1 if r is None else int(r.value)
            hs = vv and rr
            if n == "s_w" and hs:
                started = True
            if started:
                st = stats[n]
                if hs:
                    st["hs"] += 1
                    if st["last"] is not None:
                        g = cyc - st["last"]
                        st["gaps"][g] = st["gaps"].get(g, 0) + 1
                    st["last"] = cyc
                elif vv:
                    st["v_not_r"] += 1
                else:
                    st["no_v"] += 1
            row += "H" if hs else "V" if vv else "R" if rr else "."
        if started:
            if len(raw) < 48:
                raw.append(row + "|" + ",".join(f"{nm}={int(sig.value)}" for nm, sig in flags))
            cyc += 1
    for st in stats.values():
        st.pop("last")
        st["gaps"] = {str(k): v for k, v in sorted(st["gaps"].items())}
    with open(path, "w") as fh:
        json.dump(dict(hops=[n for n, _, _ in hops], missing=missing, cycles=cyc, stats=stats, raw=raw), fh, indent=1)


async def _lat_probe(dut, path, max_cycles=400000):
    """PERF_LAT_PROBE=<path>: the cycle of every handshake at each read-path
    boundary, so one read's latency splits into stages (granite TASK-003,
    2026-10-31). Boundaries, in order: the geared top's AR, the core's AR,
    the AXI plane's push into the store, the scheduler's read issue to the
    return tracker, the DFI read enable out, the DFI read valid in, the
    return into the AXI plane, the core's R, the geared top's R. Written as
    {name: [cycles]} for the host to pair up."""
    try:
        top = dut.u_dut.u_dut.u_ctrl
        core = top.u_core
    except AttributeError:
        return
    hs = {
        "top_ar": (top.s_axi_arvalid, top.s_axi_arready),
        "core_ar": (core.s_axi_arvalid, core.s_axi_arready),
        "ar_push": (core.ar_push_valid, core.ar_push_ready),
        "rd_iss": (core.rd_iss_valid, core.rd_iss_ready),
        "cmd": (core.w_cmd_v, core.w_cmd_rdy),
        "ret": (core.w_ret_v, core.w_ret_rdy),
        "core_r": (core.s_axi_rvalid, core.s_axi_rready),
        "top_r": (top.s_axi_rvalid, top.s_axi_rready),
    }
    lvl = {"dfi_rden": core.dfi_rddata_en_o, "dfi_rdv": core.dfi_rddata_valid_i}
    try:                                    # inside the scheduler: any-bit levels, logged per cycle
        sp = core.u_sched_plane
        bp = sp.g_bank_pick.u_bank_pick
        inner = {"pick_req": bp.r_req, "pick_vld": bp.r_pick_vld, "pick_fire": bp.w_fire,
                 "sched_push": sp.a_cmd_valid}
    except AttributeError:
        inner = {}
    log = {k: [] for k in list(hs) + list(lvl) + ["dfi_rd_pin"]}
    nph = len(core.dfi_cas_n_o.value)
    last = {k: 0 for k in lvl}
    for cyc in range(max_cycles):
        await RisingEdge(dut.aclk)
        await ReadOnly()
        for k, (v, r) in hs.items():
            try:
                if int(v.value) and int(r.value):
                    log[k].append(cyc)
            except ValueError:
                pass
        for k, sig in lvl.items():
            try:
                x = 1 if int(sig.value) else 0
            except ValueError:
                x = 0
            if x and not last[k]:
                log[k].append(cyc)          # rising edge: one per read burst
            last[k] = x
        try:                                # RD on the pins: CS low, RAS high, CAS low, WE high
            cs, ras = int(core.dfi_cs_n_o.value), int(core.dfi_ras_n_o.value)
            cas, we = int(core.dfi_cas_n_o.value), int(core.dfi_we_n_o.value)
            for p in range(nph):
                if (cs >> p) & 1:
                    continue
                k = {(1, 0, 1): "dfi_rd_pin", (0, 1, 1): "dfi_act_pin",
                     (0, 1, 0): "dfi_pre_pin"}.get(((ras >> p) & 1, (cas >> p) & 1, (we >> p) & 1))
                if k:
                    log.setdefault(k, []).append(cyc)
        except ValueError:
            pass
        for k, sig in inner.items():
            try:
                if int(sig.value):
                    log.setdefault(k, []).append(cyc)
            except ValueError:
                pass
        if cyc % 5000 == 0:
            with open(path, "w") as fh:
                json.dump(log, fh)
    with open(path, "w") as fh:
        json.dump(log, fh)


async def _gate_trace(dut, path, max_fires=40):
    """PERF_GATE_TRACE=1: bounded ReadOnly window starting at the first RD
    fire, logging every scheduler gate each cycle until max_fires RD fires.
    Pinpoints WHICH gate forces the idle cycle after a column fire."""
    try:
        bs = dut.u_dut.u_dut.u_ctrl.u_core.u_sched_plane.g_bank_sched.u_bank_sched
    except AttributeError:
        dut._log.info("gate_trace: path absent (BANK_FIFO=0)")
        return
    hdr = ("cyc fire pick fsafe selop wop0 rop0 rdwREG0 rdwLIVE0 tccd "
           "rdfire0 wrfire0 bh0_v bh2_v skid_v")
    lines = [hdr]
    fires = 0
    started = False
    cyc = 0
    while fires < max_fires and cyc < 500000:
        await ReadOnly()
        try:
            fire = int(bs.w_fire.value)
            pick = int(bs.w_pick_vld.value)
            fsafe = int(bs.w_fsafe.value)
            selop = int(bs.w_sel_op.value)
            wop0 = int(bs.w_op[0].value)
            rop0 = int(bs.r_op[0].value)
            rdw_reg = int(bs.r_rdwr_rdy[0][0].value)
            rdw_live = int(bs.bank_rdwr_ready_i[0][0].value)
            tccd = int(bs.w_tccd_fwd_ok.value)
            rdf0 = int(bs.r_rdfire0.value)
            wrf0 = int(bs.r_wrfire0.value)
            bh0v = int(bs.rd_bh_valid_i.value)
            bh2v = int(bs.rd_bh2_valid_i.value)
            skidv = int(bs.r_rs[0].vld.value)
            if rdf0 and not started:
                started = True
            if started:
                lines.append(f"{cyc} {fire} {pick} {fsafe} {selop} {wop0} {rop0} "
                             f"{rdw_reg} {rdw_live} {tccd} {rdf0} {wrf0} "
                             f"{bh0v} {bh2v} {skidv}")
            if rdf0:
                fires += 1
        except Exception as e:
            if started:
                lines.append(f"{cyc} err {e!r}")
        await RisingEdge(dut.aclk)
        cyc += 1
    with open(path, "w") as fh:
        fh.write("\n".join(lines) + "\n")
    dut._log.info("gate_trace: %d RD fires, %d lines -> %s", fires, len(lines), path)


def _gap_stats(log, kind):
    ts = [c for k, c in log if k == kind]
    if len(ts) < 2:
        return {"n": len(ts), "gaps": []}
    gaps = [b - a for a, b in zip(ts, ts[1:])]
    hist = {}
    for g in gaps:
        hist[g] = hist.get(g, 0) + 1
    return {"n": len(ts), "gaps": gaps[:64],
            "mean": round(sum(gaps) / len(gaps), 3),
            "hist": dict(sorted(hist.items()))}


async def _mism_probe(dut, log):
    """MISM_PROBE=1: latch (beat, exp, act) for every mismatching read beat
    on the gen0 debug tap -- localizes corruption in the read stream without
    touching RTL. beat is the R-beat ordinal from stream start."""
    try:
        sig_v = dut.u_dut.u_dut.rd_dbg_valid
        sig_r = dut.u_dut.u_dut.rd_dbg_ready
        sig_m = dut.u_dut.u_dut.rd_dbg_mismatch
        sig_e = dut.u_dut.u_dut.rd_dbg_expected
        sig_a = dut.u_dut.u_dut.rd_dbg_actual
    except AttributeError:
        dut._log.info("MISM_PROBE: dbg tap absent")
        return
    beat = 0
    while True:
        await RisingEdge(dut.aclk)
        try:
            if int(sig_v.value):
                log.append({"beat": beat, "mism": int(sig_m.value),
                            "exp": int(sig_e.value),
                            "act": int(sig_a.value)})
                beat += 1
        except Exception:
            pass


async def _bringup(dut):
    """Identical to the granite uart bringup but at the 75 MHz board period."""
    h = UartSimHarness(dut, clks_per_bit=CLKS_PER_BIT,
                       clk_period_ns=CLK_PERIOD_NS,
                       idle_inputs={"phy_dfi_init_complete": 0,
                                    "phy_dfi_ctrlupd_ack": 0,
                                    "phy_dfi_phyupd_req": 0,
                                    "phy_dfi_phyupd_type": 0})
    chan = await h.start()
    dfi_slave, memory = _make_dfi_slave(dut)

    async def _assert_init_complete():
        await ClockCycles(dut.aclk, 20)
        dut.phy_dfi_init_complete.value = 1
    cocotb.start_soon(_assert_init_complete())

    drv = dc.DDR2CharDriver(bridge=h.make_bridge(), controller="granite")
    return drv, chan, dfi_slave, memory


# The stream families drive full-width AXI beats at the TB's host width: one
# beat = one DRAM burst on the 128-bit host of the DFI 1:4 build, as on the
# board. With the 8-byte size hard-wired (the 64-bit convention) every beat on
# a 128-bit bus was a narrow transfer, so each 16-byte line cost TWO back-to-
# back BL8 reads and the 1:4 proxy's "two valids per read" (TASK-003 item 6,
# 2026-10-29) was the host, not the PHY model.
# TEST_AXI_SIZE=<n> forces a beat size (3 = 8 bytes on the 128-bit host: the
# narrow-transfer repro, granite TASK-007).
_AXI_SIZE = int(os.environ.get("TEST_AXI_SIZE") or
                {4: dc.AXI_SIZE_4, 8: dc.AXI_SIZE_8, 16: dc.AXI_SIZE_16}[
                    int(os.environ.get("TEST_AXI_DATA_WIDTH", "64")) // 8])


@cocotb.test(timeout_time=60000, timeout_unit="ms")
async def cocotb_test_granite_perf(dut):
    drv, chan, _dfi, _mem = await _bringup(dut)

    t_refi = int(os.environ.get("TEST_TREFI", "585"), 0)
    txn = int(os.environ.get("TEST_TXN", "256"), 0)
    gap = int(os.environ.get("TEST_GAP", "0"), 0)
    blen = int(os.environ.get("TEST_BURST_LEN", "8"), 0)
    n_gen = int(os.environ.get("TEST_NUM_GEN", "1"), 0)
    clk_mhz = CLK_ACTUAL_HZ / 1e6
    fam_names = [f.strip() for f in
                 os.environ.get("TEST_FAMILIES",
                                "incremental,row_major,col_ilv,col_major").split(",")]
    geom = pc.DEFAULT_GEOM
    dump_path = os.environ.get("PERF_DUMP", "")

    diag = {}
    always_diag = os.environ.get("PERF_ALWAYS_DIAG", "0") == "1"

    # PERF_AXI_TRACE=<dir>: the request stream the controller's AXI port
    # accepted, per measured pass, as Ramulator TimedLoadStoreTrace files
    # (<dir>/<family>_wr.trace, _rd.trace; mixed in one <family>.trace) for
    # char_model.py run-trace (memory-controllers MC-013 item 5).
    axi_trace_dir = os.environ.get("PERF_AXI_TRACE", "")
    axi_exp = None
    if axi_trace_dir:
        os.makedirs(axi_trace_dir, exist_ok=True)
        ctl = dut.u_dut.u_dut.u_ctrl
        axi_exp = pat.AxiTraceExporter(
            dut.aclk,
            awvalid=ctl.s_axi_awvalid, awready=ctl.s_axi_awready, awaddr=ctl.s_axi_awaddr,
            awlen=ctl.s_axi_awlen, awsize=ctl.s_axi_awsize,
            arvalid=ctl.s_axi_arvalid, arready=ctl.s_axi_arready, araddr=ctl.s_axi_araddr,
            arlen=ctl.s_axi_arlen, arsize=ctl.s_axi_arsize)
        cocotb.start_soon(axi_exp.run())

    def _trace(name, on):
        if axi_exp is None:
            return
        if on:
            axi_exp.begin(os.path.join(axi_trace_dir, name + ".trace"))
        else:
            info = axi_exp.end()
            dut._log.info("axi trace %s: %d ST + %d LD beats, accept cycles %d..%d -> %s",
                          name, info.get("st_beats", 0), info.get("ld_beats", 0),
                          info.get("first_cycle", -1), info.get("last_cycle", -1), info.get("path"))

    def _store_probe():
        """Registered state of granite_core's storage backend (public-flat-rw):
        occupancy, fill order, drain queue, the ready terms -- where a write
        that never returned its B is sitting."""
        res = {}
        try:
            core = dut.u_dut.u_dut.u_ctrl.u_core
        except AttributeError as e:
            return {"n/a": repr(e)}
        st = None
        for path in ("g_fifo_store.u_fifo_store.u_store", "g_entry_store.u_entry_store"):
            h = core
            try:
                for part in path.split("."):
                    h = getattr(h, part)
                st = h
                res["backend"] = path
                break
            except AttributeError:
                continue
        if st is None:
            return {"n/a": "no store handle"}
        # The DFI command path's "WRITE sat at the head without its data"
        # counters (simulation-only). A committed write whose data is not
        # staged within the plane's fixed command delay breaks the
        # scheduler's timing contract: its tWR / auto-precharge / ACT spacing
        # is counted from the commit while the DRAM sees the WRITE later
        # (granite TASK-006, 2026-10-29: the board lost 83% of a merged pair
        # walk this way; the proxy's DRAM model anchors tWR at the commit and
        # cannot see it). Any non-zero count is a bug.
        try:
            cmd = core.u_dfi_plane.u_cmd
            res["wr_held_cnt"] = int(cmd.r_wr_held_cnt.value)
            res["wr_held_max"] = int(cmd.r_wr_held_max.value)
        except AttributeError as e:
            res["wr_held"] = f"n/a ({e!r})"

        def rd(name):
            try:
                h = getattr(st, name)
                try:
                    return [int(h[i].value) for i in range(len(h))]
                except TypeError:
                    return int(h.value)
            except Exception as e:  # noqa: BLE001
                return f"n/a ({type(e).__name__})"
        for name in ("r_wq_cnt", "r_rq_cnt", "r_fo_cnt", "r_fo", "r_dq_occ", "r_sk_cnt",
                     "r_credits", "r_if_valid", "r_wr_valid", "r_wr_fdone", "r_wr_bcnt",
                     "r_rd_valid", "aw_push_ready_o", "wd_ready_o", "ar_push_ready_o",
                     "wr_commit_ready_o", "wr_commit_ready_now_o", "rd_issue_ready_o",
                     "aw_push_valid_i", "wd_valid_i", "ar_push_valid_i", "wr_commit_valid_i",
                     "rd_issue_valid_i", "wr_cm_rd_valid_o", "wr_cm_rd_ready_i", "busy_o"):
            res[name] = rd(name)
        return res

    def _host_diag(d):
        """What the CSRs say about a stalled engine (the pumice proxy's shape):
        status bits, per-engine done / error, page stats, plus the store."""
        out_d = {}
        try:
            out_d["status"] = str(d.status())
            out_d["gen_done(wr,rd)"] = str(d.gen_done())
            out_d["gen_errors(wr_bresp,rd_any)"] = str(d.gen_errors())
        except Exception as e:  # noqa: BLE001
            out_d["status"] = f"n/a ({e!r})"
        try:
            ps = pc._try_page_stats(d)
            out_d["page_stats"] = str(ps) if ps is not None else "n/a"
        except Exception as e:  # noqa: BLE001
            out_d["page_stats"] = f"n/a ({e!r})"
        out_d["store"] = _store_probe()
        return out_d

    def measure_family(fam_key):
        if hbf.is_half_family(fam_key):
            # the four board half-burst patterns (pumice TASK-060, granite
            # TASK-006): TEST_HALF_BURSTS DRAM bursts per thread, TEST_HALF_THREADS
            # active threads; the write pass is where a merge happens
            return hbf.measure_dict(drv, dc, pm, pc, geom, fam=fam_key,
                                    n_bursts=int(os.environ.get("TEST_HALF_BURSTS", "32"), 0),
                                    n_gen=n_gen, burst_bytes=DRAM_BL * DRAM_DEVICE_BYTES,
                                    clk_mhz=clk_mhz, hist_mean=lambda h, t: 0.0, diag=diag,
                                    host_diag=_host_diag, always_diag=always_diag,
                                    threads=os.environ.get("TEST_HALF_THREADS", "1"),
                                    seed_fields=lambda t: pmf.seed_fields(t, seed=pmf.PERF_SEED),
                                    reads=os.environ.get("TEST_HALF_ROT_READS", "1") == "1")
        if fam_key.startswith("half_rot"):
            return phr.measure(drv, dc, pm, pc, geom, d=phr.parse_distance(fam_key), n_gen=n_gen,
                               burst_bytes=DRAM_BL * DRAM_DEVICE_BYTES,
                               clk_mhz=clk_mhz, hist_mean=lambda h, t: 0.0, diag=diag,
                               host_diag=_host_diag, always_diag=always_diag,
                               reads=os.environ.get("TEST_HALF_ROT_READS", "1") == "1",
                               threads=os.environ.get("TEST_HALF_ROT_THREADS"))
        if fam_key.startswith("mg_"):
            # The board's multigen / concurrent profiles through the SAME host
            # call (pc.measure_concurrent): one writer and TEST_MG_RD readers
            # (2 = multigen, 1 = concurrent) on the "mg_<family>" walk, under
            # the named host preset TEST_MG_CFG. cfg.apply runs inside and
            # reprograms the DFI alignment and the JEDEC timings, so the
            # preset takes THIS sim's alignment and clock (as programmed
            # above), never the board's defaults. Added for granite
            # TASK-003 (2026-11-01): a direction lock that held one bank's
            # read for the whole write stream (board 367 619 cycles) showed
            # here and in no other proxy family.
            n_rd = int(os.environ.get("TEST_MG_RD", "2"))
            sc = pc.Scenario(name=fam_key, family=_FAMILIES[fam_key[3:]], burst_len=blen, txn_count=txn)
            cfg = dataclasses.replace(
                pc.CONFIGS[os.environ.get("TEST_MG_CFG", "defaults")],
                mc_clk_hz=int(FPGA_CLK_HZ),
                t_phy_wrlat=int(os.environ.get("TEST_T_PHY_WRLAT", "0")),
                t_rddata_en=int(os.environ.get("TEST_T_RDDATA_EN", "4")),
                rddata_delay=int(os.environ.get("TEST_RDDATA_DELAY", "0")),
                cmd_delay=int(os.environ.get("TEST_CMD_DELAY", "0")))
            rec = pc.measure_concurrent(drv, sc, cfg=cfg, geom=geom, clk_mhz=clk_mhz, n_wr=1, n_rd=n_rd, timeout_s=600)
            per_gen = blen * (1 << _AXI_SIZE) * txn
            lat = rec.rd_lat
            return dict(mismatched=rec.mismatched, wr_cycles=rec.wr_cycles, rd_cycles=rec.rd_cycles,
                        wr_ok=not any("write engines" in n for n in rec.notes),
                        rd_ok=not any("read engines" in n for n in rec.notes),
                        wr_util=0.0, rd_util=0.0,
                        wr_bw_mb_s=round(per_gen / max(rec.wr_cycles, 1) * clk_mhz, 1),
                        rd_bw_mb_s=round(n_rd * per_gen / max(rec.rd_cycles, 1) * clk_mhz, 1),
                        rd_lat_mean=getattr(lat, "mean", None), rd_lat_max=getattr(lat, "max", None),
                        notes=list(rec.notes))
        if fam_key in pmf.CONC_FAMILIES:
            return pmf.measure_conc(fam_key, drv, dc, pm, geom, n_gen=n_gen, blen=blen, txn=txn,
                                    gap=gap, clk_mhz=clk_mhz, hist_mean=lambda h, t: 0.0,
                                    diag=diag, host_diag=_host_diag, always_diag=always_diag)
        if fam_key == "mixed":
            # no AR->R latency histogram on this proxy: report 0.0 for it.
            # The trace bracket skips the untimed pre-pass: only the timed
            # phase (both directions from one GO) is the mixed stream.
            return pmf.measure(drv, dc, pm, geom, n_gen=n_gen, blen=blen, txn=txn, gap=gap,
                               clk_mhz=clk_mhz, hist_mean=lambda h, t: 0.0, diag=diag,
                               host_diag=_host_diag, always_diag=always_diag,
                               phase_hook=lambda ph: _trace(fam_key, ph == "timed") if ph in ("timed", "done") else None)
        window = pmf.family_programs(fam_key, n_gen, geom, dc, blen=blen, txn=txn, gap=gap)
        if window is not None:
            fam, stride, wrap = fam_key, window[0]["stride_0"], window[0]["wrap_mask_0"]
        else:
            fam = _FAMILIES[fam_key]
            stride, wrap = pc.strides_for(pc.Scenario(name=fam, family=fam,
                                                      burst_len=blen, txn_count=txn),
                                          geom)
        beat_bytes = 1 << _AXI_SIZE
        bytes_moved = txn * blen * beat_bytes * n_gen
        def prog_for(g):
            if window is not None:
                return window[g]
            # Same placement as the pumice proxy: generators one bank stride
            # apart, so each thread owns a bank on the page-friendly families
            # and the threads bank-interleave on col_major.
            return dict(start_addr=g * geom.bank_stride, burst_len=blen,
                        txn_count=txn, stride_0=stride, wrap_mask_0=wrap, gap=gap,
                        id_mode=dc.ID_MODE_FIXED, axi_size=_AXI_SIZE,
                        # TEST_MAX_OUT=1: one burst in flight, the unloaded latency
                        max_outstanding=int(os.environ.get("TEST_MAX_OUT", "0"), 0),
                        data_mode=True, gen=g, **pmf.seed_fields(g))

        mask = (1 << n_gen) - 1

        # write phase (meters/timer frozen around programming, window = stamps)
        drv.freeze_trace(True)
        for g in range(n_gen):
            drv.program_wr_engine(**prog_for(g))
        drv.clear_stats()
        drv.timer_clear()
        drv.freeze_trace(False)
        _trace(fam_key + "_wr", True)
        drv.start_wr(mask)
        wr_ok = pm.wait_engine(drv, "wr", timeout_s=120, ignore_error=True)
        _trace(fam_key + "_wr", False)
        if not wr_ok or always_diag:
            diag["wr_" + fam_key] = _host_diag(drv)
        drv.freeze_trace(True)
        tw = drv.timer()
        wr_cycles = max(int(tw.w_last) - int(tw.w_first), 0)
        wr_util = drv.perf_meters()["wr"].prod / max(wr_cycles, 1)

        # read phase
        for g in range(n_gen):
            drv.program_rd_engine(**prog_for(g))
        drv.clear_stats()
        drv.timer_clear()
        drv.freeze_trace(False)
        _trace(fam_key + "_rd", True)
        drv.start_rd(mask)
        rd_ok = pm.wait_engine(drv, "rd", timeout_s=120, ignore_error=True)
        _trace(fam_key + "_rd", False)
        if not rd_ok or always_diag:
            diag["rd_" + fam_key] = _host_diag(drv)
        drv.freeze_trace(True)
        tr = drv.timer()
        rd_cycles = max(int(tr.r_last) - int(tr.r_first), 0)
        rd_util = drv.perf_meters()["rd"].prod / max(rd_cycles, 1)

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
            "clk_mhz": round(clk_mhz, 4),
        }

    def prog():
        out = {"clk_mhz": round(clk_mhz, 4), "t_refi": t_refi, "num_gen": n_gen,
               "dut": "granite", "families": {}}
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
            # the board's static presets (pumice_char ControllerConfig open_page / close_page) write the flat
            # policy AND policy_mode 0 with tr_init 0; until 2026-11-20 this knob wrote the flat field alone,
            # leaving policy_mode at its RDL reset 4 (the hybrid), so TEST_PAGE_POLICY=1 measured the hybrid,
            # not the board's open_page (memory-controllers ISSUE-006). TEST_PAGE_MODE / TEST_TR_INIT below
            # still override.
            drv.set_page_policy(int(page_pol, 0))
            drv.set_page_timeout_cfg(tr_init=0)
            drv.set_page_mode(0)
            out["page_policy"] = int(page_pol, 0)
        # TEST_ADDR_SCHEME: the board configs program the address map
        # (open_page = SCHEME_ROW_MAJOR, one bank per walk); without it the
        # proxy runs the build default and never sees a same-bank column
        # stream (granite TASK-006, 2026-10-29).
        # TEST_PAGE_MODE / TEST_TR_INIT: unset = the RDL power-on state
        # (policy_mode 4 hybrid since 2026-10-31, tr_init 2), which is what the board runs
        # untouched. Set them to measure another paging mode.
        tr_init = os.environ.get("TEST_TR_INIT", "")
        if tr_init:
            drv.set_page_timeout_cfg(tr_init=int(tr_init, 0))
            out["tr_init"] = int(tr_init, 0)
        page_mode = os.environ.get("TEST_PAGE_MODE", "")
        if page_mode:
            drv.set_page_mode(int(page_mode, 0))
            out["page_mode"] = int(page_mode, 0)
        scheme = os.environ.get("TEST_ADDR_SCHEME", "")
        if scheme:
            drv.set_addr_map_scheme(int(scheme, 0))
            out["addr_scheme"] = int(scheme, 0)
        # SCHED_POLICY.age_thresh: with the age-FIFO store (2026-10-25) a
        # non-zero value ENABLES the oldest-first request class (the magnitude
        # is not read); it needs TEST_HAS_AGE=1 or the field is inert.
        age_thr = os.environ.get("TEST_AGE_THRESH", "")
        if age_thr:
            drv.set_sched_policy(age_thresh=int(age_thr, 0))
            out["age_thresh"] = int(age_thr, 0)
        # TEST_DUAL: the pick core's row lane (a DUAL_ISSUE build; memory-
        # controllers MC-014): SCHED_POLICY.dual_issue on, every row command on
        # DFI_PHASE.row_phase 1 beside the columns on rd/wr_phase 0. Default 1
        # since 2026-11-16 (the FPGA SKU); TEST_DUAL=0 writes the enable off.
        dual = os.environ.get("TEST_DUAL", "1") == "1"
        drv.set_sched_policy(dual_issue=dual)
        out["dual_issue"] = int(dual)
        # TEST_DIR_MODE: the direction register's mode (memory-controllers MC-024). Unset = the RDL reset,
        # 0, the symmetric register; 1 = read priority, tuned by TEST_WR_STARVE / TEST_WR_BURST (unset = the
        # reset 512 / 128).
        dir_mode = os.environ.get("TEST_DIR_MODE", "")
        if dir_mode:
            ws, wb = os.environ.get("TEST_WR_STARVE", ""), os.environ.get("TEST_WR_BURST", "")
            drv.set_dir_mode(read_priority=int(dir_mode, 0) == 1,
                             wr_starve=int(ws, 0) if ws else None, wr_burst=int(wb, 0) if wb else None)
            out["dir_mode"] = int(dir_mode, 0)
            if ws:
                out["wr_starve"] = int(ws, 0)
            if wb:
                out["wr_burst"] = int(wb, 0)
        drv.set_dfi_phase(rd_phase=int(os.environ.get("TEST_RD_PHASE", "0")),
                          wr_phase=int(os.environ.get("TEST_WR_PHASE", "0")),
                          gear_ratio=GEAR_RATIO, bl=DRAM_BL,
                          row_phase=(1 if dual else None))
        # Real DDR2-650 timings derived at the 75 MHz board clock (like the board).
        # The derived tRTW follows the SAME alignment the controller was
        # configured with above (TEST_T_RDDATA_EN / TEST_RDDATA_DELAY /
        # TEST_T_PHY_WRLAT); a fixed 4/0/0 here with another tuple on the
        # controller is the pumice BUG-014 shape one layer up.
        # The phase-exact derivation (memory-controllers MC-020): the DFI phases the controller was just
        # programmed with replace the worst-phase margin on every hop. The default since 2026-11-22, as on
        # the board (ddr2_char.jedec_timings_for); TEST_PHASE_EXACT=0 is the margin the records before
        # that date ran under.
        out["timings"] = drv.set_jedec_timings(
            float(FPGA_CLK_HZ),
            t_rddata_en=int(os.environ.get("TEST_T_RDDATA_EN", "4")),
            rddata_delay=int(os.environ.get("TEST_RDDATA_DELAY", "0")),
            t_phy_wrlat=int(os.environ.get("TEST_T_PHY_WRLAT", "0")),
            rd_phase=int(os.environ.get("TEST_RD_PHASE", "0")),
            wr_phase=int(os.environ.get("TEST_WR_PHASE", "0")),
            row_phase=(1 if dual else 0),
            phase_exact=os.environ.get("TEST_PHASE_EXACT", "1") != "0")
        out["phase_exact"] = int(os.environ.get("TEST_PHASE_EXACT", "1") != "0")
        drv.set_refresh_interval(t_refi)
        # TEST_REF_ALIGN=<offset>: the harness reloads the controller's tREFI countdown that many
        # cycles after every launch (memory-controllers MC-025), so the refresh phase at GO is fixed.
        ref_align = os.environ.get("TEST_REF_ALIGN", "")
        if ref_align:
            drv.set_ref_align(int(ref_align, 0))
            out["ref_align"] = int(ref_align, 0)
        for fam_key in fam_names:
            out["families"][fam_key] = measure_family(fam_key)
        if diag:
            out["diag"] = diag
            dut._log.info("perf proxy diag: %s", json.dumps(diag, indent=1, default=str))
        # Contract check (granite TASK-006): a committed write's data must be
        # staged by the time its WRITE reaches the DFI head. A held WRITE is
        # a scheduler-timing lie the DRAM model cannot see (its tWR anchor is
        # the controller's own); the board loses the write. Hard failure.
        held = _store_probe()
        out["wr_held"] = {k: v for k, v in held.items() if "held" in k}
        if dump_path:
            with open(dump_path, "w") as fh:
                json.dump(out, fh, indent=2)
        if isinstance(held.get("wr_held_cnt"), int):
            assert held["wr_held_cnt"] == 0, \
                f"{held['wr_held_cnt']} cycles with a WRITE held at the DFI head for its data (max run {held.get('wr_held_max')}): a write was committed before its data was complete"
        return out

    # PERF_DRAM_TRACE=<path>: every command the DRAM model accepts, as
    # (model cycle, kind, bank, DFI phase) -- ACT / RD / WR / PRE / PREA / AP. Read off
    # the model's own hooks, so it is the command stream the DRAM saw; the phase
    # is the one the DFI slave decoded the command on (MC-020: CK = 2 * cycle + phase
    # is what a JEDEC check at CK resolution reads).
    dram_trace_path = os.environ.get("PERF_DRAM_TRACE", "")
    dram_trace = []
    if dram_trace_path:
        dm = _dfi.dram
        cur_phase = [0]
        _orig_handle = _dfi._handle_command
        def _handle_with_phase(cmd, phase_override=None):
            try:
                cur_phase[0] = int(phase_override) if phase_override is not None else int(_dfi._active_phase())
            except Exception:
                cur_phase[0] = 0
            return _orig_handle(cmd, phase_override=phase_override)
        _dfi._handle_command = _handle_with_phase
        def _hook(name, kind):
            orig = getattr(dm, name)
            def wrapped(bank_idx, *a, **k):
                pre_all = kind == "PRE" and k.get("all_banks", a[0] if a else False)
                dram_trace.append((dm.cycle, "PREA" if pre_all else kind, bank_idx, cur_phase[0]))
                return orig(bank_idx, *a, **k)
            setattr(dm, name, wrapped)
        for name, kind in (("on_activate", "ACT"), ("on_read", "RD"),
                           ("on_write", "WR"), ("on_precharge", "PRE"),
                           ("on_auto_precharge", "AP")):
            _hook(name, kind)

    cmd_log = []
    tracing = os.environ.get("PERF_CMD_TRACE", "0") == "1"
    mism_probe = os.environ.get("MISM_PROBE", "0") == "1"
    gate_path = os.environ.get("PERF_GATE_TRACE", "")
    if tracing:
        cocotb.start_soon(_cmd_probe(dut, cmd_log))
    mism_log = []
    if mism_probe:
        cocotb.start_soon(_mism_probe(dut, mism_log))
    if gate_path:
        cocotb.start_soon(_gate_trace(dut, gate_path))
    if os.environ.get("PERF_PICK_PROBE"):
        cocotb.start_soon(_pick_probe(dut, os.environ["PERF_PICK_PROBE"],
                                      int(os.environ.get("PERF_PICK_PROBE_CYCLES", "160")),
                                      int(os.environ.get("PERF_PICK_PROBE_FROM", "0")),
                                      int(os.environ.get("PERF_PICK_PROBE_FLIP", "0"))))
    if os.environ.get("PERF_LAT_PROBE"):
        cocotb.start_soon(_lat_probe(dut, os.environ["PERF_LAT_PROBE"]))
    if os.environ.get("PERF_STORE_TRACE"):
        cocotb.start_soon(_store_trace(dut, os.environ["PERF_STORE_TRACE"]))
    if os.environ.get("PERF_W_HOPS"):
        cocotb.start_soon(_w_hops_probe(dut, os.environ["PERF_W_HOPS"],
                                        int(os.environ.get("PERF_W_HOPS_CYCLES", "12000"))))
    ref_align_events = {}
    if os.environ.get("TEST_REF_ALIGN", ""):
        cocotb.start_soon(_ref_align_probe(dut, ref_align_events))
    if os.environ.get("PERF_DIR_FLIPS"):
        cocotb.start_soon(_dir_flips_probe(dut, os.environ["PERF_DIR_FLIPS"],
                                           int(os.environ.get("PERF_DIR_FLIPS_CYCLES", "400000"))))

    r = await bridge(prog)()
    if mism_log:
        mism_dump = os.environ.get("MISM_DUMP", "/tmp/mc003_mism.json")
        with open(mism_dump, "w") as fh:
            json.dump(mism_log, fh, indent=2)
        dut._log.info("mism probe: %d bad beats -> %s", len(mism_log), mism_dump)
    fams = r["families"]

    if tracing and cmd_log:
        gaps = {k: _gap_stats(cmd_log, k) for k in ("RD", "WR", "ACT", "PRE", "OTHER", "ACT2", "PRE2")}
        dut._log.info("cmd-gap stats: %s",
                      {k: {kk: vv for kk, vv in v.items() if kk != "gaps"}
                       for k, v in gaps.items()})
        gaps["slot"] = _slot_occupancy(cmd_log)
        dut._log.info("cmd-slot occupancy: %s", gaps["slot"])
        gp = os.environ.get("PERF_DUMP", "") + ".gaps.json"
        if gp:
            with open(gp, "w") as fh:
                json.dump(gaps, fh, indent=2)
    dut._log.info("perf proxy @ %.4f MHz tREFI=%d  timings=%s",
                  r["clk_mhz"], r["t_refi"], r["timings"])
    hdr = (f"{'family':<10} {'mism':>5} {'wr_cyc':>7} {'wr_bw':>7} {'wr_util':>7}"
           f" {'rd_cyc':>7} {'rd_bw':>7} {'rd_util':>7}  gate")
    dut._log.info("%s", hdr)
    for fk in fam_names:
        f = fams[fk]
        gate = GATES.get(fk)
        dut._log.info("%-10s %5d %7d %7.1f %7.3f %7d %7.1f %7.3f  %s",
                      fk, f["mismatched"], f["wr_cycles"], f["wr_bw_mb_s"],
                      f["wr_util"], f["rd_cycles"], f["rd_bw_mb_s"],
                      f["rd_util"], (f">={gate}" if gate else "-"))

    # TEST_REF_ALIGN: each launch L gets a reload at its GO (L - REF_ALIGN_LEAD + 1)
    # and one at L + offset + 1, and no other reload fires; the controller's
    # countdown holds the programmed tREFI - 1 the cycle after each (MC-025; the
    # counter expires at 0, so the period is tREFI -- MC-023, 2026-11-26). The GO
    # reload and the lead are BUG-005: together they keep any refresh the host's
    # GO timing could place out of the pass (2026-11-29).
    if os.environ.get("TEST_REF_ALIGN", ""):
        off = int(os.environ["TEST_REF_ALIGN"], 0)
        launches, reloads = ref_align_events.get("launches", []), ref_align_events.get("reloads", [])
        dut._log.info("TEST_REF_ALIGN %d: %d launches %s, %d reloads %s", off, len(launches),
                      launches[:4], len(reloads), reloads[:6])
        assert launches and reloads, "TEST_REF_ALIGN set but no launch or no reload pulse was seen"
        at = {c for c, _ in reloads}
        want = set()
        for L in launches:
            for c in (L - REF_ALIGN_LEAD + 1, L + off + 1):
                assert c in at, f"launch at {L}: no reload at {c} (reloads near it: {sorted(x for x in at if abs(x - L) <= off + REF_ALIGN_LEAD + 2)})"
                want.add(c)
        assert at == want, f"reloads no launch accounts for: {sorted(at - want)[:8]}"
        for c, cnt in reloads:
            assert cnt == t_refi - 1, f"tREFI countdown {cnt} after the reload at {c}, expected {t_refi - 1}"

    # Integrity must hold for the perf number to be trustworthy.
    for fk in fam_names:
        f = fams[fk]
        # A pre-pass that did not finish leaves the timed phase reprogramming
        # engines still writing: the record is not a measurement.
        assert f.get("prepass_ok", True), f"{fk}: read-region pre-pass did not complete"
        assert f["wr_ok"], f"{fk}: write engine did not complete"
        assert f["rd_ok"], f"{fk}: read engine did not complete"
        assert f["mismatched"] == 0, (f"{fk}: {f['mismatched']} beats mismatched "
                                     f"{f.get('integrity_notes') or f.get('notes')}")
        # every launched reader clean: no data / rresp / stray flag (ISSUE-013)
        assert f.get("rd_clean", True), f"{fk}: read integrity {f.get('integrity_notes')}"
        assert f["rd_cycles"] > 0 and f["wr_cycles"] > 0, f"{fk}: no cycles counted"
        # A concurrent run's worst read: the direction lock above held one
        # for 23 069 cycles at TEST_TXN=2000 (the cap-bounded, flip-fixed
        # scheduler: 174 col_major_interleaved, 1 476 incremental). Fails on
        # a starved direction, not on a slow one.
        if fk.startswith("mg_") and f.get("rd_lat_max") is not None:
            bound = 1024 if fk == "mg_col_ilv" else 4096
            assert f["rd_lat_max"] < bound, f"{fk}: worst read latency {f['rd_lat_max']} cycles (starved)"

    # Only the bank-STATE violations are checked: they carry no unit. The
    # model's timing checks (tRCD / tRP / tRFC ...) compare its own tick count
    # against the part's CK counts and read thousands of phantoms here.
    # Bank-state legality at the DRAM model. The model runs with every
    # violation demoted to SOFT (counted, not raised), so nothing failed on it
    # before; a column op to a closed bank or an ACT on an open one is a
    # controller bug whatever the data integrity says (pumice BUG-003 was
    # exactly that: one RD to a precharged bank under a short page timeout).
    if dram_trace_path:
        with open(dram_trace_path, "w") as fh:
            json.dump(dram_trace, fh)
    viol = _dfi.dram.policy.soft_violation_counts   # a property
    dut._log.info("DRAM model violations: %s", viol or "none")
    if dump_path:
        with open(dump_path + ".viol.json", "w") as fh:
            json.dump(viol, fh, indent=2)
    state_viol = {k: v for k, v in viol.items()
                  if k in ("no_act_before_rd", "no_act_before_wr",
                           "act_on_active_bank", "ref_with_open_row",
                           "ap_on_idle_bank")}
    assert not state_viol, f"bank-state violations at the DRAM: {state_viol}"


# =============================================================================
# pytest wrapper
# =============================================================================
def _run_granite_perf(request, over=None):
    """Build and run the perf proxy. `over` pins env knobs for a wrapper
    (the leveled multigen cells); everything else reads the caller's env."""
    over = over or {}

    def _g(key, default=None):
        return str(over[key]) if key in over else os.environ.get(key, default)

    clk_hz = int(_g("TEST_FPGA_CLK_HZ", str(FPGA_CLK_HZ)), 0)
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "granite_char_uart_tb_top"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)

    tag = request.node.name.replace("[", "_").replace("]", "").replace("-", "_")
    if _g("TEST_DUAL", "1") != "1":
        tag += "_laneoff"     # a different netlist (the lane built out): its own build tree
    if _g("TEST_NUM_ENTRIES", "16") != "16":
        tag += "_n" + _g("TEST_NUM_ENTRIES", "16")       # the pool is a netlist parameter (MC-015 rebuilt by hand)
    if _g("TEST_DIR_BATCH_MAX", "255") != "255":
        tag += "_b" + _g("TEST_DIR_BATCH_MAX", "255")    # the batch cap too (MC-017)
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)

    extra_env = {
        "DUT": dut_name,
        "TEST_DUAL": _g("TEST_DUAL", "1"),
        # the sim process derives its clock constants from this
        "TEST_FPGA_CLK_HZ": str(clk_hz),
        "COCOTB_LOG_LEVEL": "INFO",
        "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml"),
        "PERF_DUMP": _g(
            "PERF_DUMP", os.path.join(log_dir, f"perf_dump_{tag}.json")),
        # trace knobs must ride extra_env to reliably reach the sim process
        "PERF_CMD_TRACE": _g("PERF_CMD_TRACE", "0"),
        "PERF_GATE_TRACE": _g("PERF_GATE_TRACE", ""),
        "PERF_PICK_PROBE": _g("PERF_PICK_PROBE", ""),
        "PERF_PICK_PROBE_CYCLES": _g("PERF_PICK_PROBE_CYCLES", "160"),
        "PERF_PICK_PROBE_FROM": _g("PERF_PICK_PROBE_FROM", "0"),
        "PERF_PICK_PROBE_FLIP": _g("PERF_PICK_PROBE_FLIP", "0"),
        "PERF_LAT_PROBE": _g("PERF_LAT_PROBE", ""),
        "PERF_STORE_TRACE": _g("PERF_STORE_TRACE", ""),
        "PERF_W_HOPS": _g("PERF_W_HOPS", ""),
        "PERF_W_HOPS_CYCLES": _g("PERF_W_HOPS_CYCLES", "12000"),
        "PERF_DIR_FLIPS": _g("PERF_DIR_FLIPS", ""),
        "PERF_DIR_FLIPS_CYCLES": _g("PERF_DIR_FLIPS_CYCLES", "400000"),
        "TEST_MAX_OUT": _g("TEST_MAX_OUT", "0"),
        "PERF_DRAM_TRACE": _g("PERF_DRAM_TRACE", ""),
        "TEST_PAGE_MODE": _g("TEST_PAGE_MODE", ""),
        "TEST_TR_INIT": _g("TEST_TR_INIT", ""),
        "MISM_PROBE": _g("MISM_PROBE", "0"),
        "MISM_DUMP": _g("MISM_DUMP", ""),
        "DFI_CMD_TRACE": _g("DFI_CMD_TRACE", "0"),
        "TEST_PAGE_POLICY": _g("TEST_PAGE_POLICY", ""),
        "TEST_DIR_MODE": _g("TEST_DIR_MODE", ""),
        "TEST_WR_STARVE": _g("TEST_WR_STARVE", ""),
        "TEST_WR_BURST": _g("TEST_WR_BURST", ""),
        "TEST_ADDR_SCHEME": _g("TEST_ADDR_SCHEME", ""),
        "TEST_TREFI": _g("TEST_TREFI", "585"),
        "TEST_REF_ALIGN": _g("TEST_REF_ALIGN", ""),
        "TEST_TXN": _g("TEST_TXN", "256"),
        "TEST_GAP": _g("TEST_GAP", "0"),
        "TEST_BURST_LEN": _g("TEST_BURST_LEN", "8"),
        "TEST_FAMILIES": _g("TEST_FAMILIES", "incremental,row_major,col_ilv,col_major"),
        "TEST_MG_CFG": _g("TEST_MG_CFG", "defaults"),
        "TEST_MG_RD": _g("TEST_MG_RD", "2"),
        "TEST_NUM_GEN": _g("TEST_NUM_GEN", "1"),
        "TEST_CMD_DELAY": _g("TEST_CMD_DELAY", "0"),
        "TEST_T_PHY_WRLAT": _g("TEST_T_PHY_WRLAT", "0"),
        "TEST_T_RDDATA_EN": _g("TEST_T_RDDATA_EN", "4"),
        "TEST_RD_PHASE": _g("TEST_RD_PHASE", "0"),
        "TEST_WR_PHASE": _g("TEST_WR_PHASE", "0"),
        "TEST_DFI_RATE": str(DFI_RATE),
        "TEST_DRAM_BL": str(DRAM_BL),
        "TEST_DRAM_BEAT_BYTES": str(DRAM_BEAT_BYTES),
        "TEST_DRAM_DEVICE_BYTES": str(DRAM_DEVICE_BYTES),
        "TEST_STRICT_WRITE_TIMING": _g("TEST_STRICT_WRITE_TIMING", "0"),
        "TEST_WRITE_LATENCY": _g("TEST_WRITE_LATENCY", "0"),
        "TEST_STRICT_READ_TIMING": _g("TEST_STRICT_READ_TIMING", "0"),
        "TEST_READ_LATENCY": _g("TEST_READ_LATENCY", "8"),
    }
    params = {"FPGA_CLK_HZ": str(clk_hz),
              "UART_BAUD": str(clk_hz // CLKS_PER_BIT),
              "ROW_WIDTH": str(ROW_W),
              "DRAM_BEAT_WIDTH": str(DRAM_BEAT_BYTES * 8),
              # the FIFO-store combiner: OFF on the FPGA SKU (granite_char_macro, Micro Architect 2026-11-08), so off here;
              # until 2026-11-25 this defaulted to 1, the research build, and every proxy record ran with it on
              # (memory-controllers MC-023: defaults' mixed cell fast on 5 of 8 REF_ALIGN offsets with it, 2 without).
              # TEST_STORE_MERGE_EN=1 measures the research configuration and its wr_held contract check.
              "STORE_MERGE_EN": _g("TEST_STORE_MERGE_EN", "0"),
              "AXI_DATA_WIDTH": _g("TEST_AXI_DATA_WIDTH", "64"),
              "DRAM_DEVICE_WIDTH": str(DRAM_DEVICE_BYTES * 8),
              "DFI_RATE": str(DFI_RATE),
              "DRAM_BL": str(DRAM_BL),
              # at least the macro default; TEST_NUM_GEN=8 builds eight injectors
              "NUM_GEN": str(max(4, int(_g("TEST_NUM_GEN", "1"), 0))),
              # granite_core storage / timing knobs (report 5.10 items 1, 3, 5);
              # defaults are the board build = the FPGA SKU (FIFO store, 16 slots since
              # 2026-11-16, pool-deep bank queues, the row lane built)
              "NUM_ENTRIES": _g("TEST_NUM_ENTRIES", "16"),
              "STORE_BACKEND": _g("TEST_STORE_BACKEND", "1"),
              # the pick core's row lane (MC-014): built by default, TEST_DUAL=0 builds it out
              "DUAL_ISSUE": "1" if _g("TEST_DUAL", "1") == "1" else "0",
              # the direction register's column batch cap (MC-017; board 255)
              "DIR_BATCH_MAX": _g("TEST_DIR_BATCH_MAX", "255"),
              "BANK_FIFO_DEPTH": _g("TEST_BANK_FIFO_DEPTH", "0"),
              "HEAD2_EN": _g("TEST_HEAD2_EN", "1"),
              "DFI_CDC_EN": _g("TEST_DFI_CDC_EN", "0"),
              "HAS_SNARF": _g("TEST_HAS_SNARF", "0"),
              "INTAKE_FIFO_DEPTH": _g("TEST_INTAKE_FIFO_DEPTH", "0"),
              "AXI_SKID_DEPTH": _g("TEST_AXI_SKID_DEPTH", "2"),
              "SHARED_ADDR_MAP": _g("TEST_SHARED_ADDR_MAP", "0"),
              "HAS_PAGE_POLICY": _g("TEST_HAS_PAGE_POLICY", "1"),
              "BANK_TW": _g("TEST_BANK_TW", "5"),
              "BANK_CAP_MIXED": _g("TEST_BANK_CAP_MIXED", "6"),
              "HAS_AGE": _g("TEST_HAS_AGE", "1"),
              "PP_TIMEOUT_CLOSE": _g("TEST_PP_TIMEOUT_CLOSE", "1"),
              "DFI_CMD_FIFO_DEPTH": _g("TEST_DFI_CMD_FIFO_DEPTH", "4"),
              "DFI_WD_FIFO_DEPTH": _g("TEST_DFI_WD_FIFO_DEPTH", "16"),
              "DFI_RD_FIFO_DEPTH": _g("TEST_DFI_RD_FIFO_DEPTH", "4"),
              "FIXED_TIMINGS": _g("TEST_FIXED_TIMINGS", "0")}
    if params["FIXED_TIMINGS"] != "0":
        # the constants are what drv.set_jedec_timings() will derive for this alignment
        import granite_fixed_timings as gft
        params["FIXED_T"] = gft.pack(gft.ddr2_timings_mc_cycles(
            float(clk_hz), ck_per_mc=DFI_RATE, dram_bl=DRAM_BL, cl=(int(dc.DDR2CharDriver.BOARD_MR0) >> 4) & 7,
            t_rddata_en=int(_g("TEST_T_RDDATA_EN", "4")), rddata_delay=int(_g("TEST_RDDATA_DELAY", "0")),
            t_phy_wrlat=int(_g("TEST_T_PHY_WRLAT", "0")), rd_phase=int(_g("TEST_RD_PHASE", "0")),
            wr_phase=int(_g("TEST_WR_PHASE", "0")), row_phase=1 if _g("TEST_DUAL", "1") == "1" else 0,
            phase_exact=_g("TEST_PHASE_EXACT", "1") != "0"))
    compile_args = [
        "+define+USE_ASYNC_RESET",
        # expose internal scheduler signals to the gate/cmd trace probes
        "--public-flat-rw",
        FIELD_COMBO_VLT, "-Wno-UNUSED", "-Wno-UNDRIVEN", "-Wno-WIDTH",
        "-Wno-CASEINCOMPLETE", "-Wno-SELRANGE", "-Wno-DECLFILENAME",
        "-Wno-UNUSEDSIGNAL", "-Wno-VARHIDDEN", "-Wno-IMPLICIT",
        "-Wno-CASEOVERLAP", "-Wno-MODDUP", "-Wno-PINMISSING",
    ]
    run(python_search=[tests_dir], verilog_sources=verilog_sources,
        includes=includes, toplevel=dut_name, module=module,
        testcase="cocotb_test_granite_perf",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env,
        parameters=params, compile_args=compile_args,
        waves=bool(int(_g("WAVES", "0"))),
        plus_args=(["--trace"] if int(_g("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")


def test_granite_char_perf(request):
    _run_granite_perf(request)


# The board's multigen / concurrent host path (mg_<family>, one writer and
# TEST_MG_RD readers) at the board's 100 MHz, as a leveled regression: the
# direction lock of granite TASK-003 (2026-11-01) starved one bank's read for
# a whole write stream there and in no other proxy family. tREFI 772 is the
# phase the lock was traced at. Each cell asserts integrity and the starvation
# bound (cocotb side): a lock reads thousands of cycles, the fixed scheduler
# 175 on col_major_interleaved.
_MG_CELLS = {
    "gate": [("fixed_open_tr2", 2, "mg_col_ilv", 512)],
    "func": [("fixed_open_tr2", 2, "mg_col_ilv", 1024),
             ("defaults", 2, "mg_col_ilv", 1024),
             ("fixed_open_tr2", 1, "mg_col_ilv", 1024)],
    "full": [("fixed_open_tr2", 2, "mg_col_ilv,mg_incremental", 2000),
             ("defaults", 2, "mg_col_ilv,mg_incremental", 2000),
             ("open_page", 2, "mg_col_ilv,mg_incremental", 2000),
             ("fixed_open_tr2", 1, "mg_col_ilv,mg_incremental", 2000),
             ("defaults", 1, "mg_col_ilv,mg_incremental", 2000)],
}
_MG_LEVEL = os.environ.get("TEST_LEVEL", "gate").lower()


@pytest.mark.parametrize("cfg, n_rd, fams, txn", _MG_CELLS.get(_MG_LEVEL, _MG_CELLS["gate"]))
def test_granite_char_perf_mg(request, cfg, n_rd, fams, txn):
    _run_granite_perf(request, {
        "TEST_FPGA_CLK_HZ": 100_000_000, "TEST_T_PHY_WRLAT": 1, "TEST_TREFI": 772,
        "TEST_FAMILIES": fams, "TEST_MG_CFG": cfg, "TEST_MG_RD": n_rd, "TEST_TXN": txn,
    })
