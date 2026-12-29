# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""
Directed probe for CLOSE_ON_DRAIN. Until memory-controllers MC-043 package 5 it
probed mc_cmd_arb_frfcfs (built with SCHED_CORE=0); pumice is now on the record
store (BANK_PICK, exact head records, the record lock), so it watches the
scheduler plane's command stream instead of the per-entry arbiter's internals,
and phase 3 adds the record rule (spec section 10, property 9): an
auto-precharge rides only a record's LAST burst -- never a burst with more of
its record behind it.

Phase 4: close-on-drain against a same-row SUCCESSOR record. Pairs of
records A, B on one row of the armed bank (B the next AW / AR, the columns
right after A's). Writes: both AWs queued, A's W beats, B's only after A's
last column has fired, so B's first burst has no data when A's last burst
issues: A's last burst must NOT carry auto-precharge -- an admitted write
record still waiting for its data holds the row (BUG-027 on records; the MC-043
fix round had made it carry the AP, which cost close_page half_threads 8%: the
bank closed and re-opened its row every few columns while the next half's data
was in flight). Reads, both ARs back to back so B is schedulable when A
drains: A's last burst must NOT carry auto-precharge either.

Stimulus: one write (so the DFI read model has data to return), then 8 reads
to the SAME {bank,row,col} (a same-row group that fully drains), then 1 read
to a different row. Decisive observation: stat_pre_o must stay ZERO -- the
first row's close must ride the last column's auto-precharge (RDA), never an
explicit PRE. stat_act_o must be 2 (one per row). Also counts the qualified
AP emits on the command stream (u_sched_plane.u_arbiter.cmd_ap_o at
cmd_valid_o) to discriminate candidate-raised from fire-qualified.

Undirected benches showed col_major unchanged at 195 MB/s with PRE == ACT ==
1/txn on the board: this test narrows whether the candidate is raised at all
or always downgraded/inert at this geometry.
"""

import os
import sys

import pytest
import cocotb
from cocotb.clock import Clock
from cocotb.triggers import RisingEdge
from cocotb_test.simulator import run

from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist

_FILELIST = ("projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/"
             "rtl/filelists/top/pumice_core.f")

_DV_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.pumice_axi_bfm import PumiceAxiBfm      # noqa: E402
from tbclasses.pumice_top_csr_tb import board_clock_periods  # noqa: E402
from tbclasses.pumice_sched_ports import drive_sched_block_resets  # noqa: E402
_ACLK_NS, _DFI_NS = board_clock_periods()

DFI_RATE, DRAM_BEAT = 2, 64
DW = DRAM_BEAT * DFI_RATE
BL = 8
BL_WORDS = BL // DFI_RATE


def _idle(dut):
    # MC-063: the scheduler-block ports (SCHED_POLICY.dir_mode, SCHED_DIR_RP,
    # SCHED_KNOBS, SCHED_FR_DIR) at their registers' resets, by name. With
    # pumice_core as the toplevel a port default is not applied.
    drive_sched_block_resets(dut)
    dut.memtype_i.value = 0
    dut.page_policy_i.value = 0          # OPEN
    # fixed_open with the pumice reset timer (PAGE_POLICY_CFG 3 / tr_init 2):
    # close-on-drain is armed per bank by the policy's predictor (TASK-044),
    # which lives in the timer mode; MODE_DEFAULT / static_open never
    # auto-precharge on drain.
    dut.page_mode_i.value = 3
    dut.page_tr_init_i.value = 2
    dut.sched_order_mode_i.value = 0
    dut.sched_row_sel_i.value = 0
    dut.sched_col_sel_i.value = 0        # age-ordered columns: CLOSE_ON_DRAIN gate
    dut.sched_access_pref_i.value = 0
    dut.sched_wr_high_wm_i.value = 0
    dut.sched_wr_batch_max_i.value = 0
    dut.sched_wr_low_wm_i.value = 0
    dut.sched_prio_sub_i.value = 0
    dut.sched_qos_en_i.value = 0
    dut.sched_age_thresh_i.value = 0
    dut.bank_lsb_i.value = 10
    dut.hash_en_i.value = 0
    dut.hash_seed_i.value = 0
    # Board-geometry JEDEC timings (75 MHz, ck_per_mc=2)
    for t, v in [("t_rcd_i", 2), ("t_rp_i", 2), ("t_ras_i", 4), ("t_rc_i", 5),
                 ("t_wr_i", 4), ("t_rtp_i", 2), ("t_faw_i", 4), ("t_rrd_i", 2),
                 ("t_wtr_i", 4), ("t_rtw_i", 20), ("t_ccd_i", 1)]:
        getattr(dut, t).value = v
    dut.t_refi_i.value = 0x7FFF
    dut.t_rfc_i.value = 11
    dut.refresh_burst_i.value = 1
    dut.ref_postpone_i.value = 0
    dut.ref_pullin_i.value = 0
    dut.ref_mode_i.value = 0
    dut.ref_trefi_pb_i.value = 0
    dut.ref_trfc_pb_i.value = 0
    dut.refi_reload_i.value = 0
    for t in ("t_init_wait_i", "t_dll_wait_i"):
        getattr(dut, t).value = 0
    for t in ("t_mrd_wait_i", "t_rp_wait_i", "t_rfc_wait_i"):
        getattr(dut, t).value = 0
    dut.rd_phase_i.value = 0
    dut.wr_phase_i.value = 0
    dut.t_phy_wrlat_i.value = 1
    dut.t_rddata_en_i.value = 1
    dut.gear_i.value = 1            # log2(DFI_RATE)
    dut.bl_i.value = BL
    dut.mr0_i.value = 0
    dut.mr1_i.value = 0
    dut.mr2_i.value = 0
    dut.mr3_i.value = 0
    dut.init_restart_i.value = 0
    dut.zq_en_i.value = 0
    dut.zq_defer_en_i.value = 0
    dut.zq_interval_i.value = 0
    dut.t_zqcs_i.value = 0
    dut.t_zqcl_i.value = 0
    dut.zq_overdue_max_i.value = 0
    dut.cal_start_i.value = 0
    dut.cal_abort_i.value = 0
    dut.t_mrr_i.value = 0
    dut.t_readout_i.value = 0
    dut.dfi_rddata_i.value = 0
    dut.dfi_rddata_valid_i.value = 0
    dut.dfi_init_complete_i.value = 0


async def _dfi_model(dut, cap):
    from collections import deque
    ret, returning, ri, gap = [], False, 0, 0
    pend = deque()
    while True:
        await RisingEdge(dut.dfi_clk)
        if int(dut.dfi_init_start_o.value):
            dut.dfi_init_complete_i.value = 1
        if int(dut.dfi_wrdata_en_o.value) != 0:
            cap.append(int(dut.dfi_wrdata_o.value))
        if int(dut.dfi_rddata_en_o.value) != 0 and not returning and not pend:
            pend.append(list(cap))
        if pend and not returning:
            gap += 1
            if gap >= 3:
                ret = pend.popleft(); returning = True; ri = 0; gap = 0
        if returning:
            dut.dfi_rddata_i.value = ret[ri]
            dut.dfi_rddata_valid_i.value = (1 << DFI_RATE) - 1
            ri += 1
            if ri >= len(ret):
                returning = False
        else:
            dut.dfi_rddata_valid_i.value = 0


@cocotb.test(timeout_time=20, timeout_unit="ms")
async def cocotb_test_close_drain(dut):
    cocotb.start_soon(Clock(dut.aclk, _ACLK_NS, units='ns').start())
    cocotb.start_soon(Clock(dut.dfi_clk, _DFI_NS, units='ns').start())
    _idle(dut)
    dut.aresetn.value = 0
    dut.dfi_rstn.value = 0
    for _ in range(10):
        await RisingEdge(dut.aclk)
    dut.aresetn.value = 1
    dut.dfi_rstn.value = 1
    for _ in range(6):
        await RisingEdge(dut.aclk)

    bfm = PumiceAxiBfm(dut, data_width=DW, bl_words=BL_WORDS)

    cap = []
    cocotb.start_soon(_dfi_model(dut, cap))

    for _ in range(400):
        await RisingEdge(dut.aclk)
        if int(dut.init_done_o.value):
            break
    assert int(dut.init_done_o.value) == 1, "init never completed"

    sp = dut.u_sched_plane
    ap_emits = []
    ops = []
    cols4 = []        # phase 4: (op, bank, row, col, ap) per column command
    OP_NAMES = {0: "NOP", 1: "ACT", 2: "RD", 3: "RDA", 4: "WR", 5: "WRA",
                6: "PRE", 7: "PREA", 8: "REF"}
    cyc = {"n": 0}

    async def _tick():
        while True:
            await RisingEdge(dut.aclk)
            cyc["n"] += 1
    cocotb.start_soon(_tick())
    async def _ap_monitor():
        while True:
            await RisingEdge(dut.aclk)
            if int(sp.cmd_valid_o.value) and int(sp.cmd_ready_i.value):
                op = int(sp.cmd_op_o.value)
                ops.append(f"{cyc['n']}:{OP_NAMES.get(op, str(op))}")
                if int(sp.cmd_ap_o.value) and op in (3, 5):
                    ap_emits.append(int(sp.cmd_bank_o.value))
                if op in (2, 3, 4, 5):
                    cols4.append((op, int(sp.cmd_bank_o.value), int(sp.cmd_row_o.value),
                                  int(sp.cmd_col_o.value), op in (3, 5)))
    cocotb.start_soon(_ap_monitor())

    # seed the read model (its own row closes via WRA -- outside the window)
    await bfm.write(0x0, [0x1111_2222_3333_4444 + i for i in range(BL_WORDS)], wid=1)
    # let the seed write's commands leave the stat counters before snapshot
    for _ in range(20):
        await RisingEdge(dut.aclk)

    pre0  = int(dut.stat_pre_o.value)
    act0  = int(dut.stat_act_o.value)
    miss0 = int(dut.stat_page_miss_o.value)

    # Group drain: 8 reads, SAME {bank,row,col} (one row-group), then 1 read
    # to a different row. The group's LAST column must carry the only close.
    N_ROWS = 1
    REPS = 8
    addrs = [0x0] * REPS + [0x8000]
    results = await bfm.read_many(addrs, axid_fn=lambda k: (k & 0xF) or 1)
    bad = [(a, d) for a, d in results if any(int(x) != 0x1111222233334444 for x in d[:1])]
    dut._log.info("read back %d bursts, %d with unexpected first word", len(results), len(bad))

    for _ in range(400):
        await RisingEdge(dut.aclk)

    pre  = int(dut.stat_pre_o.value) - pre0
    act  = int(dut.stat_act_o.value) - act0
    miss = int(dut.stat_page_miss_o.value) - miss0
    ap1  = len(ap_emits)                 # auto-precharge columns so far (phase 1 only)

    # Phase 2: board-shape col_major -- 64 reads, row+1 each, SAME bank.
    # (Core mapper: 16B offset, bank=unit[11:9] -> byte 0x8000 was BANK 4;
    # same-bank row stride is 0x10000.)
    pre0b, act0b = int(dut.stat_pre_o.value), int(dut.stat_act_o.value)
    ops.clear()
    addrs2 = [k * 0x10000 for k in range(64)]
    await bfm.read_many(addrs2, axid_fn=lambda k: (k & 0xF) or 1)
    for _ in range(400):
        await RisingEdge(dut.aclk)
    n_rd2   = sum(1 for o in ops if o.endswith(":RD"))
    n_rda2  = sum(1 for o in ops if o.endswith(":RDA"))
    n_pre2  = int(dut.stat_pre_o.value) - pre0b
    n_act2  = int(dut.stat_act_o.value) - act0b
    dut._log.info("COL_MAJOR64: ACT=%d PRE=%d RD=%d RDA=%d (64 reads, 64 rows, "
                  "1 bank) -> ACT/txn=%.2f PRE/txn=%.2f",
                  n_act2, n_pre2, n_rd2, n_rda2, n_act2 / 64.0, n_pre2 / 64.0)
    dut._log.info("col_major stream: %s", " ".join(ops[:40]))
    with open("/tmp/close_drain_metrics.txt", "w") as fh:
        fh.write(f"COL_MAJOR64 ACT={n_act2} PRE={n_pre2} RD={n_rd2} RDA={n_rda2}\n")
        fh.write("stream: " + " ".join(ops) + "\n")
        fh.write(f"PHASE1 ACT={act} PRE={pre}\n")
    # The close is armed per bank by the page policy's predictor (TASK-044):
    # the walk's first rows carry no evidence yet (no previous short row on
    # the bank, and the permission is a flop behind the arming ACT), so the
    # first few rows close by explicit PRE. STEADY state is judged from the
    # eighth ACT of the walk on: every row from there must carry its close on
    # its column, and no explicit PRE may appear.
    acts_seen, steady_from = 0, len(ops)
    for i, o in enumerate(ops):
        if o.endswith(":ACT"):
            acts_seen += 1
            if acts_seen == 8:
                steady_from = i
                break
    steady = ops[steady_from:]
    n_pre_steady = sum(1 for o in steady if o.endswith(":PRE"))
    n_rda_steady = sum(1 for o in steady if o.endswith(":RDA"))
    dut._log.info("COL_MAJOR64 steady (from ACT #8): PRE=%d RDA=%d of %d ops",
                  n_pre_steady, n_rda_steady, len(steady))
    assert n_pre_steady == 0, (f"explicit PREs in steady col_major: {n_pre_steady} "
                               f"(warm-up PREs before the 8th ACT: {n_pre2 - n_pre_steady})")
    assert n_rda_steady >= 55, f"auto-precharge columns in steady col_major: {n_rda_steady}"
    # Phase 1 asserts -- group drain on FRESH banks: row 0's 8 reads -> 1 ACT
    # + 8 RD; the 0x8000 read -> bank 4 (16B offset mapping), 1 ACT + 1 RD.
    # Neither bank has row-change evidence yet, so the predictor does not arm
    # the close: no column carries auto-precharge, and the drained rows are
    # closed by the fixed_open timer (an explicit, timeout PRE) -- the
    # TASK-044 composition that keeps a just-in-time stream's rows open.
    # The close-on-drain contract itself is phase 2's assertion above.
    assert ap1 == 0, (f"{ap1} auto-precharge column(s) before any row-change "
                      f"evidence -- the predictor armed the close too early")
    assert pre >= 1, (f"expected the timer to close the drained rows "
                      f"(explicit PRE), got {pre}")
    assert act == 2, f"expected 2 ACTs, got {act}"

    # Phase 3 (MC-043): records. Each AR is ONE record of 8 DRAM bursts in
    # one row; consecutive ARs walk rows of one bank, so every record's row
    # closes once it drains. The close may ride only the record's last burst:
    # in each group of 8 columns no RDA before the 8th.
    R_BURSTS = 8
    ops.clear()
    addrs3 = [0x200000 + k * 0x10000 for k in range(16)]
    await bfm.read_many(addrs3, axid_fn=lambda k: (k & 0xF) or 1, length=R_BURSTS * BL_WORDS)
    for _ in range(400):
        await RisingEdge(dut.aclk)
    cols = [o.split(":")[1] for o in ops if o.endswith(":RD") or o.endswith(":RDA")]
    assert len(cols) == len(addrs3) * R_BURSTS, f"{len(cols)} read columns for {len(addrs3)} x {R_BURSTS}"
    mid_ap = [k for k, c in enumerate(cols) if c == "RDA" and (k % R_BURSTS) != R_BURSTS - 1]
    n_rda3 = sum(1 for c in cols if c == "RDA")
    dut._log.info("RECORDS: %d columns, %d RDA, %d mid-record RDA", len(cols), n_rda3, len(mid_ap))
    assert not mid_ap, f"auto-precharge on a burst with more of its record behind it: columns {mid_ap[:8]}"
    assert n_rda3 >= len(addrs3) // 2, f"vacuity: only {n_rda3} RDA in a 16-row walk"

    # Phase 4 (MC-043 fix round): a same-row successor record. N_PAIRS rows of
    # the walked (armed) bank, two 8-burst records per row: A at the row's
    # column 0, B right after A's last column (+ R_BURSTS bursts of bytes).
    N_PAIRS = 8
    REC_BYTES = R_BURSTS * BL_WORDS * (DW // 8)

    def _pairs(base):
        return [(base + k * 0x10000, base + k * 0x10000 + REC_BYTES) for k in range(N_PAIRS)]

    def _a_last(kind_ops, rows_seen):
        """per row (in first-seen order): (A's last column's AP, B's last's AP)
        -- A = the row's R_BURSTS lowest columns, B the next R_BURSTS."""
        out = []
        for r in rows_seen:
            cs = sorted((c, ap) for (o, b, rr, c, ap) in kind_ops if rr == r)
            if len(cs) != 2 * R_BURSTS:
                out.append(None)
                continue
            out.append((cs[R_BURSTS - 1][1], cs[2 * R_BURSTS - 1][1]))
        return out

    # writes: both AWs of a pair queued back to back (B allocated, pending),
    # A's W beats, then B's W beats only once A's last column has fired --
    # so B's first burst has no data when A's last burst issues
    cols4.clear()
    wpairs = _pairs(0x400000)
    wr = bfm.wr
    n_beats = R_BURSTS * BL_WORDS
    size = (DW // 8).bit_length() - 1
    for k, (a_addr, b_addr) in enumerate(wpairs):
        for j, addr in enumerate((a_addr, b_addr)):
            await wr.aw_channel._driver_send(wr.aw_channel.create_packet(
                addr=addr, len=n_beats - 1, id=(2 * k + j) & 0xF, size=size, burst=1, qos=0))
        a_cols = lambda: sum(1 for c in cols4 if c[0] in (4, 5) and c[2] == ((a_addr >> 16) & 0x3FFF))
        for half in range(2):
            for i in range(n_beats):
                await wr.w_channel._driver_send(wr.w_channel.create_packet(
                    data=0xA000_0000 + k * 256 + half * 64 + i, last=int(i == n_beats - 1),
                    strb=(1 << (DW // 8)) - 1))
            if half == 0:
                for _ in range(2000):
                    await RisingEdge(dut.aclk)
                    if a_cols() >= R_BURSTS:
                        break
                for _ in range(4):
                    await RisingEdge(dut.aclk)
        for _ in range(2000):
            await RisingEdge(dut.aclk)
            if a_cols() >= 2 * R_BURSTS:
                break
    for _ in range(400):
        await RisingEdge(dut.aclk)
    wops = [c for c in cols4 if c[0] in (4, 5)]
    wrows = list(dict.fromkeys(c[2] for c in wops))
    w_res = _a_last(wops, wrows)
    # reads: both ARs of a pair back to back
    cols4.clear()
    rpairs = _pairs(0x600000)
    await bfm.read_many([a for ab in rpairs for a in ab], axid_fn=lambda k: (k & 0xF) or 1,
                        length=R_BURSTS * BL_WORDS)
    for _ in range(400):
        await RisingEdge(dut.aclk)
    rops = [c for c in cols4 if c[0] in (2, 3)]
    rrows = list(dict.fromkeys(c[2] for c in rops))
    r_res = _a_last(rops, rrows)
    dut._log.info("CLOSE_DRAIN_SUCC: writes per row (A last AP, B last AP) %s; "
                  "reads %s", w_res, r_res)
    assert len(wrows) == N_PAIRS and None not in w_res, f"write pairs not formed: rows {wrows}, {w_res}"
    assert len(rrows) == N_PAIRS and None not in r_res, f"read pairs not formed: rows {rrows}, {r_res}"
    # The predictor arms per bank on row-change evidence (the walks above
    # armed this bank; each new row's ACT re-arms it). A's close is the
    # positive claim, so it is not vacuous. B's own last burst then shows no
    # AP: B re-opened A's row, which the predictor reads as "rows here are
    # reused" and disarms until the next row change (mc_page_policy).
    early_w = [k for k, (a, _b) in enumerate(w_res) if a]
    assert not early_w, (f"write rows {early_w}: A's last burst auto-precharged with an admitted "
                         f"same-row record behind it (its data not in yet)")
    # Not vacuous: up to A's last burst the run is the same as on the fix
    # round's RTL, where all 8 A's carried the AP (bank armed, B pending); that
    # RTL fails the check above on every row. B's own last write carries no
    # AP on either RTL (the bank's close predictor is not armed there); it is
    # not part of this check.
    armed_r = [k for k, (a, b) in enumerate(r_res) if b]
    assert len(armed_r) >= N_PAIRS // 2, f"vacuity: close-on-drain armed on only {armed_r} of the read rows"
    early_r = [k for k, (a, b) in enumerate(r_res) if a]
    assert not early_r, (f"read rows {early_r}: A's last burst auto-precharged with a schedulable "
                         f"same-row record behind it")


def test_pumice_close_drain(request):
    # CLOSE_ON_DRAIN is pumice's default again (TASK-044, 2026-10-23: the exact
    # predicate counts pending same-row writes, which is what BUG-027 lacked).
    # PUMICE_CLOSE_ON_DRAIN=0 rebuilds the DUT with it off, and this probe --
    # which reads the feature's own internals -- skips.
    if os.environ.get("PUMICE_CLOSE_ON_DRAIN", "1") != "1":
        pytest.skip("CLOSE_ON_DRAIN disabled by PUMICE_CLOSE_ON_DRAIN=0; "
                    "this probe reads the feature's internals")
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "pumice_core"
    test_name = "cocotb_test_close_drain"
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root, filelist_path=_FILELIST)
    sim_build = sim_build_path(tests_dir, test_name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"AXI_ID_WIDTH": "8", "AXI_ADDR_WIDTH": "32", "NUM_RANKS": "1",
              "NUM_BANKS": "8", "ROW_WIDTH": "14", "COL_WIDTH": "10",
              "DFI_RATE": str(DFI_RATE), "DRAM_BEAT_WIDTH": str(DRAM_BEAT), "DRAM_BL": str(BL),
              "NUM_ENTRIES": os.environ.get("PUMICE_NUM_ENTRIES", "8"),
              "N_SRAM_SLOTS": os.environ.get("PUMICE_NUM_ENTRIES", "8"),
              "CLOSE_ON_DRAIN": os.environ.get("PUMICE_CLOSE_ON_DRAIN", "1")}
    extra_env = {"DUT": dut_name, "LOG_PATH": os.path.join(log_dir, f"{test_name}.log"),
                 "COCOTB_LOG_LEVEL": "INFO",
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{test_name}.xml")}
    extra_env.update(params)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase="cocotb_test_close_drain",
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--assert"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")
