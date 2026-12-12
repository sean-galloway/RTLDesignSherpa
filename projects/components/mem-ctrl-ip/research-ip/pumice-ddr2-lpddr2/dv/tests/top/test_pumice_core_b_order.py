# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway

"""
pumice BUG-034: same-id write B responses in AW order across banks.

AXI (A5.3) requires the B responses of ONE id to return in AW order.
pumice's write CAM (mc_wr_data_cam) once released a B when its write
COMMITTED, and the FR-FCFS pick commits across banks with no id term,
so a page hit to another bank could commit -- and answer -- ahead of an
older same-id row miss. The same shape as granite BUG-001
(test_granite_core.py::cocotb_test_granite_core_b_order), ported here.
"""

import os
import sys
import random

import pytest
import cocotb
from cocotb.clock import Clock
from cocotb.triggers import RisingEdge, with_timeout
from cocotb_test.simulator import run

from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.test_levels import level_env

_FILELIST = ("projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/"
             "rtl/filelists/top/pumice_core.f")

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)
_TESTS_DIR = os.path.dirname(os.path.abspath(__file__))
if _TESTS_DIR not in sys.path:
    sys.path.insert(0, _TESTS_DIR)

from tbclasses.pumice_axi_bfm import PumiceAxiBfm             # noqa: E402
from tbclasses.pumice_regmap import top_block as _REGMAP      # noqa: E402
from tbclasses.pumice_top_csr_tb import board_clock_periods   # noqa: E402
from test_pumice_core import _idle, _dfi_model                # noqa: E402

_ACLK_NS, _DFI_NS = board_clock_periods()

DFI_RATE, DRAM_BEAT = 2, 64
DW = DRAM_BEAT * DFI_RATE          # 128 (host AXI = DFI word)
BL = 8
BL_WORDS = BL // DFI_RATE          # 4 host beats = one DRAM burst

# bank_lsb 10 (ROW_MAJOR, the reset): bank = addr[15:13], row = addr >> 16
_BANK_A_BASE = 0x4000              # bank 2
_BANK_B_BASE = 0x6000              # bank 3
_ROW_STRIDE = 0x10000              # +1 row, same bank
_PHASE_TIMEOUT_US = 2000

# The core's scheduler / page ports, driven from the CSR RESETS by name
# (pumice_top wires each from the named field).
_CSR_PORTS = {
    "page_mode_i":          ("PAGE_POLICY_CFG", "policy_mode"),
    "page_tr_init_i":       ("PAGE_TIMEOUT_CFG", "tr_init"),
    "sched_order_mode_i":   ("SCHED_POLICY", "order_mode"),
    "sched_row_sel_i":      ("SCHED_POLICY", "row_sel"),
    "sched_col_sel_i":      ("SCHED_POLICY", "col_sel"),
    "sched_access_pref_i":  ("SCHED_POLICY", "access_pref"),
    "sched_prio_sub_i":     ("SCHED_POLICY", "prio_sub"),
    "sched_qos_en_i":       ("SCHED_POLICY", "qos_en"),
    "sched_age_thresh_i":   ("SCHED_POLICY", "age_thresh"),
    "sched_wr_high_wm_i":   ("SCHED_WR_WM", "wr_high_wm"),
    "sched_wr_batch_max_i": ("SCHED_WR_WM", "wr_batch_max"),
    "sched_wr_low_wm_i":    ("SCHED_WR_WM", "wr_low_wm"),
    "fast_rd_en_i":         ("SCHED_POLICY", "fast_rd_release"),
    # JEDEC timings at their resets (DDR2 in MC cycles): a row miss behind the
    # blockers then takes tWR + tRP + tRCD, long enough for another bank's
    # write to drain first. _idle's 1-2 cycle values turn a bank too fast to
    # invert the order (measured 1/12 different-id trials, 0 same-id).
    "t_rcd_i":              ("TIMINGS_RC_RCD_RP_RAS", "tRCD"),
    "t_rp_i":               ("TIMINGS_RC_RCD_RP_RAS", "tRP"),
    "t_ras_i":              ("TIMINGS_RC_RCD_RP_RAS", "tRAS"),
    "t_rc_i":               ("TIMINGS_RC_RCD_RP_RAS", "tRC"),
    "t_rp_ap_rd_i":         ("TIMINGS_RP_AP", "tRP_AP_RD"),
    "t_rp_ap_wr_i":         ("TIMINGS_RP_AP", "tRP_AP_WR"),
    "t_wr_i":               ("TIMINGS_CL_CWL_WR", "tWR"),
    "t_rtp_i":              ("TIMINGS_RTP_RTW", "tRTP"),
    "t_rtw_i":              ("TIMINGS_RTP_RTW", "tRTW"),
    "t_faw_i":              ("TIMINGS_RRD_FAW_WTR_CCD", "tFAW"),
    "t_rrd_i":              ("TIMINGS_RRD_FAW_WTR_CCD", "tRRD"),
    "t_wtr_i":              ("TIMINGS_RRD_FAW_WTR_CCD", "tWTR"),
    "t_ccd_i":              ("TIMINGS_RRD_FAW_WTR_CCD", "tCCD"),
}


def _csr_resets(dut):
    for port, (reg, field) in _CSR_PORTS.items():
        getattr(dut, port).value = int(_REGMAP[reg][field]["default"], 16)
    # the board SKU programs the row lane on (pumice TASK-047); the build has it
    dut.dual_issue_en_i.value = int(os.environ.get("DUAL_ISSUE_EN", "1"))


def _note(dut, fmt: str, *args) -> None:
    """Log a line and append it to LOG_PATH, so the trial table survives a
    passing run (the simulator's stdout is not kept)."""
    msg = fmt % args
    dut._log.info(msg)
    path = os.environ.get("LOG_PATH")
    if path:
        with open(path, "a") as fh:
            fh.write(msg + "\n")


async def _dfi_wr_burst_monitor(dut, cyc, bursts):
    """Passive: every BL_WORDS-word write burst on the DFI write bus, with the
    dfi_clk cycle its first word appeared. DRAM write order == this order."""
    cur, t0 = [], 0
    while True:
        await RisingEdge(dut.dfi_clk)
        if int(dut.dfi_wrdata_en_o.value) != 0:
            if not cur:
                t0 = cyc[0]
            cur.append(int(dut.dfi_wrdata_o.value))
            if len(cur) == BL_WORDS:
                bursts.append((t0, tuple(cur)))
                cur = []


@cocotb.test(timeout_time=40000, timeout_unit="us")
async def cocotb_test_pumice_core_b_order(dut):
    """Same-id write Bs leave in AW order, whatever order the writes drain.

        blockers (id 7): N writes to bank A, alternating rows (each a row miss)
        [opener  (id 6): one write to bank B row R  -- the W2_HIT variant]
        W1       (id X): bank A, another row, queued behind the blockers
        W2       (id X or Y): bank B (row R: a page hit behind the opener)

    Each trial runs twice:
      * DIFFERENT ids (X=3, Y=4): the vacuity guard. The DFI write-burst
        monitor must see W2 drain before W1 in at least one trial, or the
        scenario never inverts commit order and a same-id pass proves nothing.
        It also measures the B-to-DFI lead of a write (W1 and W2 have unique
        ids there).
      * SAME id (X=Y=3): the AXI rule. A B carries no address, but the FIRST
        id-3 B acknowledges W1. It may lead W1's DFI burst by at most the
        measured lead; a B released in commit order puts it a blocker run
        ahead when W2 drains first.

    Sweep: N in {1, 2, 4} x W2 page hit / miss x 2 reps; the pytest cells pace
    the AW channel backtoback / constrained."""
    if os.environ.get("LOG_PATH"):
        open(os.environ["LOG_PATH"], "w").close()
    cocotb.start_soon(Clock(dut.aclk, _ACLK_NS, units='ns').start())
    cocotb.start_soon(Clock(dut.dfi_clk, _DFI_NS, units='ns').start())
    _idle(dut)
    _csr_resets(dut)
    dut.aresetn.value = 0
    dut.dfi_rstn.value = 0
    for _ in range(10):
        await RisingEdge(dut.aclk)
    dut.aresetn.value = 1
    dut.dfi_rstn.value = 1
    for _ in range(6):
        await RisingEdge(dut.aclk)

    bfm = PumiceAxiBfm(dut, data_width=DW, bl_words=BL_WORDS)
    # W stays back to back: a write commits only once its data is in, so a
    # paced W channel fills W1 long before W2 (granite measured 0/12 inverted).
    aw_profile = os.environ.get("AW_PROFILE", "backtoback")
    bfm.set_profile("backtoback", channels=["w", "b"])
    bfm.set_profile(aw_profile, channels=["aw"])
    captured = []
    cocotb.start_soon(_dfi_model(dut, {"cap": captured}))

    cyc = [0]

    async def _count():
        while True:
            await RisingEdge(dut.dfi_clk)
            cyc[0] += 1
    cocotb.start_soon(_count())
    b_log = []                       # (dfi cycle, bid) in B-handshake order
    bfm.wr.b_channel.add_callback(
        lambda pkt: b_log.append((cyc[0], int(getattr(pkt, 'id', 0)))))
    bursts = []
    cocotb.start_soon(_dfi_wr_burst_monitor(dut, cyc, bursts))

    for _ in range(400):
        await RisingEdge(dut.aclk)
        if int(dut.init_done_o.value):
            break
    assert int(dut.init_done_o.value) == 1, "init never completed"
    for _ in range(20):
        await RisingEdge(dut.dfi_clk)

    rng = random.Random(int(os.environ.get("SEED", "1")))
    burst_bytes = BL_WORDS * (DW // 8)
    trial_cfgs = [(n, hit, rep) for rep in range(2) for n in (1, 2, 4) for hit in (0, 1)]
    vac_inv, vac_total = 0, 0
    same_inv = []
    lead_max = 0
    row_base = 1
    for t, (n_blk, w2_hit, rep) in enumerate(trial_cfgs):
        for phase in ("diff", "same"):
            id1, id2 = (3, 4) if phase == "diff" else (3, 3)
            rb = row_base
            row_base += n_blk + 3
            reqs, ids, names = [], [], []

            def add(addr, axid, name):
                reqs.append((addr, [rng.randrange(1 << DW) for _ in range(BL_WORDS)]))
                ids.append(axid)
                names.append(name)
            if w2_hit:
                add(_BANK_B_BASE + rb * _ROW_STRIDE, 6, "open_B")
            for k in range(n_blk):
                add(_BANK_A_BASE + (rb + 1 + (k % 2)) * _ROW_STRIDE, 7, f"blk{k}_A")
            add(_BANK_A_BASE + rb * _ROW_STRIDE, id1, "W1_A")
            add(_BANK_B_BASE + rb * _ROW_STRIDE + (burst_bytes if w2_hit else 0), id2, "W2_B")
            i_w1, i_w2 = len(reqs) - 2, len(reqs) - 1

            b_log.clear()
            bursts.clear()
            captured.clear()
            await with_timeout(bfm.write_many(reqs, axid_fn=lambda k: ids[k]),
                               _PHASE_TIMEOUT_US, "us")
            for _ in range(2000):
                await RisingEdge(dut.dfi_clk)
                if len(bursts) >= len(reqs):
                    break
            for _ in range(60):
                await RisingEdge(dut.dfi_clk)
            assert len(bursts) == len(reqs), \
                f"trial {t} {phase}: {len(bursts)} DFI write bursts for {len(reqs)} writes"
            by_data = {tuple(d): i for i, (_, d) in enumerate(reqs)}
            assert all(d in by_data for _, d in bursts), \
                f"trial {t} {phase}: a DFI write burst is not one of the host's writes"
            drain = [by_data[d] for _, d in bursts]
            t_dfi = {by_data[d]: tc for tc, d in bursts}
            assert sorted(drain) == list(range(len(reqs))), \
                f"trial {t} {phase}: DFI bursts are not the host's writes"
            assert len(b_log) == len(reqs), \
                f"trial {t} {phase}: {len(b_log)} Bs for {len(reqs)} writes"
            w2_first = drain.index(i_w2) < drain.index(i_w1)
            _note(
                dut, "BORDER trial %d N=%d w2_hit=%d rep=%d %s: AW %s | ids %s | drain %s | "
                "B (cyc,id) %s | DFI cyc W1=%d W2=%d", t, n_blk, w2_hit, rep, phase,
                names, ids, [names[i] for i in drain], b_log, t_dfi[i_w1], t_dfi[i_w2])
            if phase == "diff":
                vac_total += 1
                vac_inv += int(w2_first)
                # Bs leave in AW order whatever the drain did (the release queue
                # orders every id, not just same-id pairs)
                b_ids = [b for _, b in b_log]
                b_w2_first = b_ids.index(id2) < b_ids.index(id1)
                assert not b_w2_first, \
                    (f"trial {t}: B(id {id2}, W2) left before B(id {id1}, W1) although "
                     f"W1's AW came first (drain W2 first={w2_first})")
                t_b = {b: tc for tc, b in b_log}
                lead_max = max(lead_max, t_dfi[i_w1] - t_b[id1], t_dfi[i_w2] - t_b[id2])
            else:
                b3 = [tc for tc, b in b_log if b == 3]
                if b3 and b3[0] < t_dfi[i_w1] - lead_max - 2:
                    same_inv.append(
                        f"trial {t} (N={n_blk}, w2_hit={w2_hit}): AW W1(bank 2 row {rb}) then "
                        f"W2(bank 3 row {rb}), both id 3; drain W2 first={w2_first}; first id-3 B "
                        f"at dfi cyc {b3[0]}, W1 data on DFI at {t_dfi[i_w1]} (W2 at {t_dfi[i_w2]}), "
                        f"lead bound {lead_max}")
    _note(dut, "BORDER summary: drain inverted in %d/%d different-id trials; same-id B "
                  "ahead of its write in %d/%d trials (B-to-DFI lead bound %d)",
                  vac_inv, vac_total, len(same_inv), len(trial_cfgs), lead_max)
    assert vac_inv > 0, \
        (f"vacuity: no different-id trial of {vac_total} drained W2 before W1 -- the "
         f"scenario never inverts commit order, so a same-id pass would prove nothing")
    assert not same_inv, \
        ("pumice BUG-034: a same-id B left ahead of its own write in "
         f"{len(same_inv)}/{len(trial_cfgs)} trials:\n  " + "\n  ".join(same_inv))
    dut._log.info("PASS: same-id Bs in AW order on every trial; the drain inverted in %d/%d",
                  vac_inv, vac_total)


@cocotb.test(timeout_time=40000, timeout_unit="us")
async def cocotb_test_pumice_core_b_split(dut):
    """memory-controllers MC-043: ONE B per AW across a page split.

    On the record store an AW that crosses a page chunk becomes k records;
    the AW still owes exactly one B, released from the AW-order queue only
    after every one of its records drained (spec section 3, ruled Q11). Every
    AW here crosses a page chunk end (bank_lsb 7, 1 KB chunks: the next chunk is
    the next bank), some burst-unaligned at both ends, ids drawn from a small
    set so same-id pairs are common. Checks: exactly one B per AW, the B id
    sequence equals the AW id sequence (one B each, AW order), every B OKAY.
    Data across a split is test_pumice_top_unaligned's (an addressed DFI
    memory); this bench's DFI model replays captured writes and is no memory."""
    if os.environ.get("LOG_PATH"):
        open(os.environ["LOG_PATH"], "w").close()
    cocotb.start_soon(Clock(dut.aclk, _ACLK_NS, units='ns').start())
    cocotb.start_soon(Clock(dut.dfi_clk, _DFI_NS, units='ns').start())
    _idle(dut)
    _csr_resets(dut)
    # interleaved map, 1 KB chunks: the row-major page (8 KB at this geometry)
    # cannot be crossed by a legal AXI burst, a 1 KB chunk can
    dut.bank_lsb_i.value = 7
    dut.aresetn.value = 0
    dut.dfi_rstn.value = 0
    for _ in range(10):
        await RisingEdge(dut.aclk)
    dut.aresetn.value = 1
    dut.dfi_rstn.value = 1
    bfm = PumiceAxiBfm(dut, data_width=DW, bl_words=BL_WORDS)
    bfm.set_profile(os.environ.get("AW_PROFILE", "backtoback"), channels=["aw", "w", "b"])
    cocotb.start_soon(_dfi_model(dut, {"cap": []}))
    b_log = []
    bfm.wr.b_channel.add_callback(
        lambda pkt: b_log.append((int(getattr(pkt, 'id', 0)), int(getattr(pkt, 'resp', 0)))))
    for _ in range(400):
        await RisingEdge(dut.aclk)
        if int(dut.init_done_o.value):
            break
    assert int(dut.init_done_o.value) == 1, "init never completed"

    rng = random.Random(int(os.environ.get("SEED", "1")))
    bpb = DW // 8                         # bytes per AXI beat
    page = (1 << 7) * (DRAM_BEAT // 8)    # the chunk at bank_lsb 7 (1 KB): a split inside 4 KB
    n_aw = 24
    reqs, ids = [], []
    for k in range(n_aw):
        base = 0x40000 + k * 0x1000       # each AW in its own 4 KB window, crossing its first chunk end
        before = rng.randint(1, 3 * BL_WORDS)          # beats before the boundary
        after = rng.randint(1, 3 * BL_WORDS)           # beats after it
        start = base + page - before * bpb
        reqs.append((start, [rng.randrange(1 << DW) for _ in range(before + after)]))
        ids.append(rng.choice((1, 2, 3)))
    await with_timeout(bfm.write_many(reqs, axid_fn=lambda k: ids[k]), _PHASE_TIMEOUT_US, "us")
    for _ in range(200):
        await RisingEdge(dut.aclk)
    _note(dut, "BSPLIT: %d AWs (ids %s), %d Bs %s", n_aw, ids, len(b_log), b_log)
    assert len(b_log) == n_aw, f"{len(b_log)} Bs for {n_aw} page-crossing AWs (one each expected)"
    assert [b for b, _ in b_log] == ids, f"B ids {[b for b, _ in b_log]} != AW ids {ids} (one B per AW, AW order)"
    assert all(r == 0 for _, r in b_log), f"a B was not OKAY: {b_log}"
    _note(dut, "PASS: one B per page-crossing AW, AW order")


# store: pumice is on the record store outright since memory-controllers MC-043
# package 5. The cells that built the per-entry FR-FCFS arbiter on the pooled
# CAM store ("pooled"), the per-bank CAM store ("bank_cam") and the exact
# head-record store ("head_rec", now the only store) are retired for pumice;
# "default" is the record store, where BUG-034's same-id B order is the
# release queue of mc_rec_wr_cam (one B per AW, AW order, ruled Q11).
_STORE_PARAMS = {
    "default": {},
}


@pytest.mark.parametrize("store", list(_STORE_PARAMS))
@pytest.mark.parametrize("aw_profile", ["backtoback", "constrained"])
def test_pumice_core_b_order(request, aw_profile, store):
    """pumice BUG-034: same-id write Bs in AW order across banks (FUNC level)."""
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_core"
    test_name = f"cocotb_test_pumice_core_b_order_{aw_profile}_{store}"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=_FILELIST)
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    # the board build: pumice_core's own parameter defaults (16 entries a direction)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": "8", "ROW_WIDTH": "14", "COL_WIDTH": "10",
              "DFI_RATE": str(DFI_RATE), "DRAM_BEAT_WIDTH": str(DRAM_BEAT), "DRAM_BL": str(BL),
              **_STORE_PARAMS[store]}
    # WR_B_AW_ORDER=0 builds the old commit-order B (the RED reference for BUG-034)
    if os.environ.get("WR_B_AW_ORDER") is not None:
        params["WR_B_AW_ORDER"] = os.environ["WR_B_AW_ORDER"]
    extra_env = {"DUT": dut_name, "LOG_PATH": os.path.join(log_dir, f"{test_name}.log"),
                 "COCOTB_LOG_LEVEL": "INFO", "AW_PROFILE": aw_profile,
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml"),
                 **level_env("func")}
    extra_env.update(params)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_pumice_core_b_order",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--assert"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")


@pytest.mark.parametrize("aw_profile", ["backtoback", "constrained"])
def test_pumice_core_b_split(request, aw_profile):
    """memory-controllers MC-043: one B per AW across a page split (FUNC level)."""
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_core"
    test_name = f"cocotb_test_pumice_core_b_split_{aw_profile}"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=_FILELIST)
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": "8", "ROW_WIDTH": "14", "COL_WIDTH": "10",
              "DFI_RATE": str(DFI_RATE), "DRAM_BEAT_WIDTH": str(DRAM_BEAT), "DRAM_BL": str(BL)}
    extra_env = {"DUT": dut_name, "LOG_PATH": os.path.join(log_dir, f"{test_name}.log"),
                 "COCOTB_LOG_LEVEL": "INFO", "AW_PROFILE": aw_profile,
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml"),
                 **level_env("func")}
    extra_env.update(params)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_pumice_core_b_split",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--assert"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")
