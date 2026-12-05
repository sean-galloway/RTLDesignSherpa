// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal wrapper for pumice_cmd_arbiter COMPOSED WITH global_timers.
//
// WHY THIS EXISTS: it settles pumice ISSUE-019. That item established a hole in
// the CHECKING -- tFAW and tRRD are rank-global, the arbiter checks them at its
// STAGE-1b pre-pick (two registers before a command fires), the final-stage
// `w_out_safe` re-validates only the PER-BANK gate, and
// pumice_cmd_history_checker is same-bank by design -- and then closed on
// evidence: 171 sim tests with a rank-global tRRD/tFAW check armed found no
// violation, with the check proved live. "Not observed" is not "impossible",
// and this is the proof that closes that gap.
//
// THE COMPOSITION IS THE POINT. Proving the arbiter alone says nothing: its
// tfaw_ok_i / trrd_ok_i are inputs, so an engine free to drive them can permit
// anything. The real question is about the LOOP -- arbiter issues, timers
// observe, timers gate the arbiter -- so the real global_timers is instantiated
// here and wired to the arbiter's own evt_* outputs. What is proved is a
// property of the pair, which is what runs on silicon.
//
// WHAT IS PROVED
//   * tRRD: no two ACTs closer than t_rrd_i, measured on evt_act_o by a counter
//     this wrapper keeps -- not by anything either DUT exposes.
//   * tFAW: never five ACTs inside a t_faw_i window.
//   * one command per cycle: the DFI carries one slot, so the evt_* strobes are
//     mutually exclusive.
//
// The arbiter is self-contained (it instantiates nothing), so its CAM-side
// inputs are free: the scheduling vectors, the bank readiness and the init and
// refresh ports are driven by the engine, which is the strongest environment --
// any CAM behaviour is allowed, including ones the real CAMs never produce.
//
// SMALL GEOMETRY. 1 rank, 4 banks, 2 entries per CAM, 4-bit row. tRRD and tFAW
// are rank-global, so bank count only has to be enough for the cross-bank case
// that per-bank timers cannot see, which is two.
//
// YOSYS-COMPATIBLE FORM. Both DUTs pre-flattened by sv2v; immediate assertions.

`timescale 1ns / 1ps

module formal_cmd_arb_frfcfs #(
    parameter int NR   = 1,    // NUM_RANKS
    parameter int NB   = 4,    // NUM_BANKS
    parameter int RW   = 4,    // ROW_WIDTH
    parameter int CW   = 4,    // COL_WIDTH
    parameter int IW   = 2,    // AXI_ID_WIDTH
    parameter int NE   = 2,    // NUM_ENTRIES
    parameter int AGEW = 4,    // AGE_WIDTH
    parameter int RKW  = 1,
    parameter int BKW  = 2,
    parameter int PTRW = 1,
    // ISSUE019 arms the tRRD/tFAW spacing assertions -- the ones that caught
    // pumice BUG-021 (a second ACT firing one cycle after the first while
    // trrd_ok_i was already 0). They FAILED until the fire stage re-checked
    // the rank-global windows (w_out_safe); the .sby now sets ISSUE019=1 for
    // every task, so any regression re-opens the bug on prove/cover/issue019
    // alike. Kept as a parameter only so the pre-fix RTL can still be run
    // bare (chparam -set ISSUE019 0) for a mutation-style check.
    // PAL: the DUT's PREPICK_AP_LAST (memory-controllers MC-031). 1 = the
    // arbiter's default; the prove_pal0 task proves pumice's build (0).
    parameter int PAL      = 1,
    // ANRE: the DUT's AP_NEXT_ROW_EARLY (memory-controllers MC-032). 0 = the
    // arbiter's default; prove_anre proves pumice's build (PAL 0, ANRE 1, the
    // row lane built). The change exempts a new-row speculative column from
    // the AP column guard, so a_col_live_row (every task) is the property it
    // leans on: a column fires only to an open bank, on its own row, ready.
    parameter int ANRE     = 0,
    // RHH: the DUT's ROW_HIT_HELD (memory-controllers MC-033 cut 1). The row
    // hit arrives as rd/wr_sch_hit_i, driven here as the compare against the
    // registered bank image -- exactly what formal/mc_common/mc_row_hit_track
    // proves mc_row_hit_track delivers. prove_rhh is pumice's build with it.
    parameter int RHH      = 0,
    // AGSR: the DUT's AP_GUARD_SAME_ROW (memory-controllers BUG-007): the
    // AP column guard waived for a candidate on the same row as every
    // column in flight on its bank. prove_agsr is pumice's build with it;
    // a_no_col_after_ap (every task) checks no column reaches a bank its
    // auto-precharge has closed.
    parameter int AGSR     = 0,
    // memory-controllers BUG-007 gaps 1, 2 and 4 (2026-12-04), each the DUT
    // parameter of the same name: PE = PRE_EARLY (the demand PRE classifies
    // behind its bank's last column and holds at the fire stage), AOC =
    // AP_ON_CONFLICT (a column auto-precharges on a queued other-row demand),
    // RDP = RD_PRIO (the read-priority direction register; its thresholds are
    // shrunk to RDP_STARVE / RDP_BURST / RDP_IDLE so a turn both ways fits the
    // bmc depth). ANL = ANRE_LANE, REFE = REF_EARLY, ADO = AP_DRAIN_OPEN
    // (the same item's bank-interleave, refresh-turn and open-page close
    // terms). prove_fr36 / cover_fr36 are pumice's build with all six.
    // a_pre_live and a_ap_no_sibling (every task) are the properties they lean on.
    parameter int ADO      = 0,    // AP_DRAIN_OPEN
    parameter int ANL      = 0,    // ANRE_LANE (needs ANRE)
    parameter int REFE     = 0,    // REF_EARLY
    // memory-controllers ISSUE-012: PHH = PRE_HOLD_HIT (no demand PRE on a
    // bank whose open row still has live demand outside the pick pipe). It
    // only removes PRE candidates; prove_fr38 / cover_fr38 are pumice's build
    // (fr36's knobs plus this) against every assertion and cover here.
    parameter int PHH      = 0,
    parameter int PE       = 0,
    parameter int AOC      = 0,
    parameter int RDP      = 0,
    parameter int RDP_STARVE = 4,
    parameter int RDP_BURST  = 2,
    parameter int RDP_IDLE   = 3,
    parameter int ISSUE019 = 0,
    // DUAL: build the arbiter's TASK-047 row lane, its runtime enable free.
    // The rank-global windows are then checked over BOTH lanes' ACTs, plus the
    // lane contract (never the main lane's bank, never beside a main-lane row).
    parameter int DUAL = 0,
    // BUG033 arms the tRFC spacing assertion (pumice BUG-033, 2026-11-07): no
    // ACT within t_rfc of a fired REF. The board ILA showed an ACT two DFI
    // cycles behind a pulled-in REF: the recovery counter loads the cycle
    // AFTER the REF fires and the refresh branch shielded that cycle only
    // while refresh_req_i stayed high -- a pull-in request drops when demand
    // returns, so an ACT picked in the REF's fire cycle saw rfc_busy=0. A
    // parameter like ISSUE019, so the pre-fix RTL can be run bare.
    parameter int BUG033 = 0
) (
    input logic aclk,
    input logic aresetn
);

    // ---- CSR-programmed timings: written once at init, then stable ---------
    (* anyconst *) reg [7:0] t_faw, t_rrd, t_wtr, t_rtw, t_ccd;
    always @(*) begin
        // tRRD must be able to BIND: with one command per cycle a spacing of 1
        // holds by construction, so only >= 2 asks anything of the design.
        assume (t_rrd >= 2 && t_rrd <= 4);
        // tFAW past the four-ACT span tRRD alone forces, or it is tRRD being
        // checked twice -- the vacuity that bit global_timers (TASK-035 traps).
        assume (t_faw >= 3*4 + 1 && t_faw <= 18);
        assume (t_wtr >= 1 && t_wtr <= 3);
        assume (t_rtw >= 1 && t_rtw <= 3);
        assume (t_ccd >= 1 && t_ccd <= 3);
    end

    // ---- free arbiter environment (CAM side, init, refresh, config) --------
    (* anyseq *) reg [1:0] page_policy_i, sched_order_mode_i, sched_row_sel_i;
    (* anyseq *) reg [1:0] sched_col_sel_i, sched_access_pref_i, sched_prio_sub_i;
    (* anyseq *) reg [7:0] sched_wr_high_wm_i, sched_wr_batch_max_i, sched_wr_low_wm_i;
    (* anyseq *) reg       sched_qos_en_i, ap_mode_en_i, timeout_pre_req_i;
    (* anyseq *) reg [NE*4-1:0] rd_sch_qos_i, wr_sch_qos_i;
    (* anyseq *) reg [NE-1:0]   rd_sch_age_exceed_i, wr_sch_age_exceed_i;
    (* anyseq *) reg [AGEW-1:0] rd_sch_head_rel_i, wr_sch_head_rel_i;
    (* anyseq *) reg [NB-1:0]   ap_close_i;
    (* anyseq *) reg [BKW-1:0]  timeout_pre_bank_i;
    (* anyseq *) reg            init_cmd_valid_i;
    (* anyseq *) reg [3:0]      init_cmd_op_i;
    (* anyseq *) reg [BKW-1:0]  init_cmd_bank_i;
    (* anyseq *) reg [RW-1:0]   init_cmd_row_i;
    (* anyseq *) reg            refresh_req_i, refresh_drain_i, refresh_kind_i;
    (* anyseq *) reg [BKW-1:0]  refresh_bank_i;
    // tRFC / tRFCpb are CSRs: constant. t_rfc bounded so the window closes
    // inside the bmc depth and an ACT after it is reachable (cover below);
    // t_rfc_pb = 0 makes REFpb use t_rfc too, so one window covers both kinds.
    (* anyconst *) reg [15:0]   t_rfc_i;
    (* anyconst *) reg [7:0]    t_rfc_pb_i;
    always @(*) begin
        assume (t_rfc_i >= 16'd2 && t_rfc_i <= 16'd8);
        assume (t_rfc_pb_i == 8'd0);
    end
    (* anyseq *) reg [NR*NB-1:0] bank_act_ready_i, bank_rdwr_ready_i, bank_pre_ready_i;
    (* anyseq *) reg [NR*NB-1:0] bank_act_ready_la_i, bank_rdwr_ready_la_i, bank_pre_ready_la_i;
    (* anyseq *) reg [NR*NB-1:0] bank_row_active_i;
    (* anyseq *) reg [NR*NB*RW-1:0] bank_open_row_i;
    (* anyseq *) reg [NE-1:0]   wr_sch_valid_i, rd_sch_valid_i;
    (* anyseq *) reg [NE-1:0]   wr_sch_pend_i, rd_sch_pend_i;   // allocated-not-landed (close-on-drain predicate input)
    (* anyseq *) reg [NB-1:0]   drain_close_ok_i;   // page-policy permission to close on drain
    (* anyseq *) reg [NE*BKW-1:0] wr_sch_bank_i, rd_sch_bank_i;
    (* anyseq *) reg [NE*RW-1:0]  wr_sch_row_i, rd_sch_row_i;
    (* anyseq *) reg [NE*CW-1:0]  wr_sch_col_i, rd_sch_col_i;
    (* anyseq *) reg [NE*NE-1:0]  wr_sch_older_i, rd_sch_older_i;
    (* anyseq *) reg            wr_commit_ready_i, rd_issue_ready_i, cmd_ready_i;
    (* anyseq *) reg            dual_issue_en_i;
    wire row2_act_o, row2_pre_o;
    wire [BKW-1:0] row2_bank_o;
    wire [RW-1:0]  row2_row_o;
    // every ACT either lane fires: the rank-global windows count them all
    wire any_act = evt_act_o || row2_act_o;

    // init is complete: this proof is about mission-mode scheduling, and the
    // init sequencer drives the command bus directly before that.
    wire init_done_i = 1'b1;

    wire refresh_grant_o, wr_commit_valid_o, rd_issue_valid_o;
    wire [PTRW-1:0] wr_commit_slot_o, rd_issue_slot_o;
    wire evt_act_o, evt_rd_o, evt_wr_o, evt_pre_o, evt_ap_o;
    wire [RKW-1:0] evt_rank_o;
    wire [BKW-1:0] evt_bank_o;
    wire [RW-1:0]  evt_row_o;
    wire cmd_valid_o; wire [3:0] cmd_op_o;
    wire [RKW-1:0] cmd_rank_o; wire [BKW-1:0] cmd_bank_o;
    wire [RW-1:0] cmd_row_o; wire [CW-1:0] cmd_col_o;

    // the timers' readiness, produced by the REAL global_timers below
    wire [NR-1:0] tfaw_ok_i, trrd_ok_i;

    // RHH: the held row hit, as mc_row_hit_track delivers it (rank 0)
    reg [NB-1:0]    q_bact;
    reg [NB*RW-1:0] q_bopen;
    always @(posedge aclk or negedge aresetn)
        if (!aresetn) begin q_bact <= 0; q_bopen <= 0; end
        else begin q_bact <= bank_row_active_i[NB-1:0]; q_bopen <= bank_open_row_i[NB*RW-1:0]; end
    wire [NE-1:0] rd_hit_h, wr_hit_h;
    genvar ge;
    generate for (ge = 0; ge < NE; ge = ge + 1) begin : g_hit
        wire [BKW-1:0] rb = rd_sch_bank_i[ge*BKW +: BKW];
        wire [BKW-1:0] wb = wr_sch_bank_i[ge*BKW +: BKW];
        assign rd_hit_h[ge] = q_bact[rb] && (rd_sch_row_i[ge*RW +: RW] == q_bopen[rb*RW +: RW]);
        assign wr_hit_h[ge] = q_bact[wb] && (wr_sch_row_i[ge*RW +: RW] == q_bopen[wb*RW +: RW]);
    end endgenerate
    wire twtr_ok_i, trtw_ok_i, tccd_ok_i;

    mc_cmd_arb_frfcfs #(
        .NUM_RANKS(NR), .NUM_BANKS(NB), .ROW_WIDTH(RW), .COL_WIDTH(CW),
        .AXI_ID_WIDTH(IW), .NUM_ENTRIES(NE), .AGE_WIDTH(AGEW),
        .DUAL_ISSUE(DUAL != 0),
        .PREPICK_AP_LAST(PAL != 0),
        .AP_NEXT_ROW_EARLY(ANRE != 0),
        .ROW_HIT_HELD(RHH != 0),
        .AP_GUARD_SAME_ROW(AGSR != 0),
        .PRE_EARLY(PE != 0),
        .ANRE_LANE(ANL != 0),
        .AP_DRAIN_OPEN(ADO != 0),
        .REF_EARLY(REFE != 0),
        .PRE_HOLD_HIT(PHH != 0),
        .AP_ON_CONFLICT(AOC != 0),
        .RD_PRIO(RDP != 0),
        .RD_PRIO_WR_STARVE(RDP_STARVE),
        .RD_PRIO_WR_BURST(RDP_BURST),
        .RD_PRIO_IDLE(RDP_IDLE)
    ) u_arb (
        .aclk(aclk), .aresetn(aresetn),
        .page_policy_i(page_policy_i), .dual_issue_en_i(dual_issue_en_i),
        .sched_order_mode_i(sched_order_mode_i),
        .sched_row_sel_i(sched_row_sel_i), .sched_col_sel_i(sched_col_sel_i),
        .sched_access_pref_i(sched_access_pref_i),
        .sched_wr_high_wm_i(sched_wr_high_wm_i),
        .sched_wr_batch_max_i(sched_wr_batch_max_i),
        .sched_wr_low_wm_i(sched_wr_low_wm_i), .sched_prio_sub_i(sched_prio_sub_i),
        .sched_qos_en_i(sched_qos_en_i), .rd_sch_qos_i(rd_sch_qos_i),
        .wr_sch_qos_i(wr_sch_qos_i), .rd_sch_age_exceed_i(rd_sch_age_exceed_i),
        .wr_sch_age_exceed_i(wr_sch_age_exceed_i),
        .rd_sch_head_rel_i(rd_sch_head_rel_i), .wr_sch_head_rel_i(wr_sch_head_rel_i),
        .ap_mode_en_i(ap_mode_en_i), .ap_close_i(ap_close_i),
        .timeout_pre_req_i(timeout_pre_req_i), .timeout_pre_bank_i(timeout_pre_bank_i),
        .init_done_i(init_done_i), .init_cmd_valid_i(init_cmd_valid_i),
        .init_cmd_op_i(init_cmd_op_i), .init_cmd_bank_i(init_cmd_bank_i),
        .init_cmd_row_i(init_cmd_row_i),
        .refresh_req_i(refresh_req_i), .refresh_drain_i(refresh_drain_i),
        .refresh_kind_i(refresh_kind_i), .refresh_bank_i(refresh_bank_i),
        .refresh_grant_o(refresh_grant_o), .t_rfc_i(t_rfc_i), .t_rfc_pb_i(t_rfc_pb_i),
        .bank_act_ready_i(bank_act_ready_i), .bank_rdwr_ready_i(bank_rdwr_ready_i),
        .bank_pre_ready_i(bank_pre_ready_i), .bank_act_ready_la_i(bank_act_ready_la_i),
        .bank_rdwr_ready_la_i(bank_rdwr_ready_la_i), .bank_pre_ready_la_i(bank_pre_ready_la_i),
        .bank_row_active_i(bank_row_active_i), .bank_open_row_i(bank_open_row_i),
        .tfaw_ok_i(tfaw_ok_i), .trrd_ok_i(trrd_ok_i), .twtr_ok_i(twtr_ok_i),
        .trtw_ok_i(trtw_ok_i), .tccd_ok_i(tccd_ok_i), .t_ccd_i(t_ccd),
        .wr_sch_valid_i(wr_sch_valid_i), .wr_sch_bank_i(wr_sch_bank_i),
        .wr_sch_row_i(wr_sch_row_i), .wr_sch_col_i(wr_sch_col_i),
        .wr_sch_older_i(wr_sch_older_i), .wr_commit_ready_i(wr_commit_ready_i),
        .wr_sch_pend_i(wr_sch_pend_i), .rd_sch_pend_i(rd_sch_pend_i),
        .drain_close_ok_i(drain_close_ok_i),
        .wr_commit_valid_o(wr_commit_valid_o), .wr_commit_slot_o(wr_commit_slot_o),
        .rd_sch_valid_i(rd_sch_valid_i), .rd_sch_bank_i(rd_sch_bank_i),
        .rd_sch_row_i(rd_sch_row_i), .rd_sch_col_i(rd_sch_col_i),
        .rd_sch_older_i(rd_sch_older_i), .rd_issue_ready_i(rd_issue_ready_i),
        .rd_sch_hit_i(rd_hit_h), .wr_sch_hit_i(wr_hit_h),
        .rd_issue_valid_o(rd_issue_valid_o), .rd_issue_slot_o(rd_issue_slot_o),
        .evt_act_o(evt_act_o), .evt_rd_o(evt_rd_o), .evt_wr_o(evt_wr_o),
        .evt_pre_o(evt_pre_o), .evt_ap_o(evt_ap_o), .evt_rank_o(evt_rank_o),
        .evt_bank_o(evt_bank_o), .evt_row_o(evt_row_o),
        .cmd_valid_o(cmd_valid_o), .cmd_ready_i(cmd_ready_i), .cmd_op_o(cmd_op_o),
        .cmd_rank_o(cmd_rank_o), .cmd_bank_o(cmd_bank_o), .cmd_row_o(cmd_row_o),
        .cmd_col_o(cmd_col_o),
        // mc_cmd_arb_frfcfs ports the pumice adapter used to fix (the same values
        // it drove): no ZQ (HAS_ZQ=0), single bank group so the DDR4 long
        // windows are always open. The maint_* port, which replaced the
        // adapter's trn_cmd_* port, is left unconnected exactly as trn_cmd_*
        // was, so it stays a free input of the proof.
        .zq_req_i(1'b0), .zq_grant_o(), .t_zqcs_i(16'd0),
        .tccd_l_ok_i(1'b1), .trrd_l_ok_i(1'b1), .pick_group_o(),
        .row2_act_o(row2_act_o), .row2_pre_o(row2_pre_o),
        .row2_bank_o(row2_bank_o), .row2_row_o(row2_row_o),
        .stall_zq_o()
    );

    // THE LOOP: the arbiter's own events feed the real timers, whose readiness
    // gates the arbiter. Proving the arbiter against free ok_i inputs would
    // prove nothing at all.
    wire [NR-1:0] gt_faw_nz, gt_trrd_nz;
    wire gt_twtr_nz, gt_trtw_nz, gt_tccd_nz;
    mc_global_timers #(.NUM_RANKS(NR), .NUM_BANKS(NB)) u_gt (
        .mc_clk(aclk), .mc_rst_n(aresetn),
        .t_faw_i(t_faw), .t_rrd_i(t_rrd), .t_wtr_global_i(t_wtr),
        .t_rtw_i(t_rtw), .t_ccd_i(t_ccd),
        .evt_act_i(any_act), .evt_act_rank_i(row2_act_o ? '0 : evt_rank_o),
        .evt_rd_i(evt_rd_o), .evt_wr_i(evt_wr_o),
        .tfaw_window_ok_o(tfaw_ok_i), .trrd_window_ok_o(trrd_ok_i),
        .twtr_global_ok_o(twtr_ok_i), .trtw_window_ok_o(trtw_ok_i),
        .tccd_window_ok_o(tccd_ok_i),
        .obs_faw_nz_o(gt_faw_nz), .obs_trrd_nz_o(gt_trrd_nz),
        .obs_twtr_nz_o(gt_twtr_nz), .obs_trtw_nz_o(gt_trtw_nz),
        // DDR4 long/short pair windows: mc_global_timers carries them behind
        // HAS_LS_PAIRS (0 here, the pumice/scoria build), so they are tied off
        .t_ccd_l_i(8'd0), .t_ccd_s_i(8'd0), .t_rrd_l_i(8'd0), .t_rrd_s_i(8'd0),
        .evt_act_bg_i('0), .evt_col_bg_i('0), .cand_rank_i('0), .cand_bg_i('0),
        .tccd_l_window_ok_o(), .tccd_s_window_ok_o(),
        .trrd_l_window_ok_o(), .trrd_s_window_ok_o(),
        .obs_tccd_nz_o(gt_tccd_nz)
    );

    // ---- CAM-side invariants, ASSUMED because they are PROVED -------------
    // The scheduling vectors are free above, which is the strongest
    // environment -- but "strongest" includes CAM states the real CAMs cannot
    // produce, and a counterexample resting on one of those is not a finding.
    // formal/mc_common/mc_rd_cmd_cam proves the age-order matrix is a STRICT ORDER
    // over valid entries (irreflexive, antisymmetric, transitive), so assuming
    // exactly that here is sound: it is a theorem about the block that drives
    // this input, not a convenience.
    reg ok_rd_ord, ok_wr_ord;
    integer oi, oj;
    always @(*) begin
        ok_rd_ord = 1'b1; ok_wr_ord = 1'b1;
        for (oi = 0; oi < NE; oi = oi + 1) begin
            if (rd_sch_older_i[oi*NE + oi]) ok_rd_ord = 1'b0;
            if (wr_sch_older_i[oi*NE + oi]) ok_wr_ord = 1'b0;
            for (oj = 0; oj < NE; oj = oj + 1) begin
                if (oi != oj && rd_sch_valid_i[oi] && rd_sch_valid_i[oj]
                    && (rd_sch_older_i[oi*NE + oj] == rd_sch_older_i[oj*NE + oi]))
                    ok_rd_ord = 1'b0;
                if (oi != oj && wr_sch_valid_i[oi] && wr_sch_valid_i[oj]
                    && (wr_sch_older_i[oi*NE + oj] == wr_sch_older_i[oj*NE + oi]))
                    ok_wr_ord = 1'b0;
            end
        end
    end
    always @(*) if (aresetn) begin
        assume (ok_rd_ord);
        assume (ok_wr_ord);
    end

    reg [7:0] f_past_valid = 0;
    reg [NB-1:0] f_ap_closed;   // BUG-007: banks closed by a fired AP column (see a_no_col_after_ap)
    always @(posedge aclk)
        f_past_valid <= f_past_valid + (f_past_valid < 8'hFF);
    initial assume (!aresetn);
    always @(posedge aclk) if (f_past_valid >= 2) assume (aresetn);

    // =====================================================================
    // INDEPENDENT HISTORY -- the wrapper times the ACTs itself
    // =====================================================================
    localparam int AW = 10;
    reg [AW-1:0] age_act;
    reg          seen_act;
    reg [AW-1:0] faw_age [4];
    reg [2:0]    n_act;

    integer i;
    always @(posedge aclk) begin
        if (!aresetn) begin
            age_act <= 0; seen_act <= 1'b0; n_act <= 0;
            for (i = 0; i < 4; i = i + 1) faw_age[i] <= {AW{1'b1}};
        end else begin
            if (any_act) begin age_act <= 1; seen_act <= 1'b1; end
            else if (age_act != {AW{1'b1}}) age_act <= age_act + 1'b1;

            for (i = 0; i < 4; i = i + 1)
                if (faw_age[i] != {AW{1'b1}}) faw_age[i] <= faw_age[i] + 1'b1;
            if (any_act) begin
                faw_age[3] <= (faw_age[2] == {AW{1'b1}}) ? {AW{1'b1}} : faw_age[2] + 1'b1;
                faw_age[2] <= (faw_age[1] == {AW{1'b1}}) ? {AW{1'b1}} : faw_age[1] + 1'b1;
                faw_age[1] <= (faw_age[0] == {AW{1'b1}}) ? {AW{1'b1}} : faw_age[0] + 1'b1;
                faw_age[0] <= 1;
                if (n_act != 3'd7) n_act <= n_act + 1'b1;
            end
        end
    end

    // tRFC history: the wrapper times the REF itself. refresh_grant_o is the
    // arbiter's fire strobe for a granted REF / REFpb (w_fire_out && r_grant),
    // the same edge r_rfc_cnt loads on.
    reg [AW-1:0] age_ref;
    reg          seen_ref;
    always @(posedge aclk) begin
        if (!aresetn) begin
            age_ref <= 0; seen_ref <= 1'b0;
        end else begin
            if (refresh_grant_o) begin age_ref <= 1; seen_ref <= 1'b1; end
            else if (age_ref != {AW{1'b1}}) age_ref <= age_ref + 1'b1;
        end
    end

    // a live entry on the firing column's (bank, row), other than the slot
    // firing (its sch_valid drops only after the fire)
    reg f_sibling;
    integer si;
    always @(*) begin
        f_sibling = 1'b0;
        for (si = 0; si < NE; si = si + 1) begin
            if ((rd_sch_valid_i[si] || rd_sch_pend_i[si])
                && !(evt_rd_o && (rd_issue_slot_o == si[PTRW-1:0]))
                && (rd_sch_bank_i[si*BKW +: BKW] == evt_bank_o)
                && (rd_sch_row_i[si*RW +: RW] == evt_row_o))
                f_sibling = 1'b1;
            if ((wr_sch_valid_i[si] || wr_sch_pend_i[si])
                && !(evt_wr_o && (wr_commit_slot_o == si[PTRW-1:0]))
                && (wr_sch_bank_i[si*BKW +: BKW] == evt_bank_o)
                && (wr_sch_row_i[si*RW +: RW] == evt_row_o))
                f_sibling = 1'b1;
        end
    end

    // =====================================================================
    // THE ISSUE-019 PROPERTIES
    // =====================================================================
    always @(posedge aclk) if (aresetn && f_past_valid > 2) begin
        // tRRD: no two ACTs closer than t_rrd, ANY banks. This is the one the
        // per-bank bank_timer cannot see and the command-history checker was
        // same-bank-blind to.
        if (ISSUE019 != 0 && any_act && seen_act)
            a_trrd_spacing: assert (age_act >= {2'b0, t_rrd});

        // tFAW: this ACT is the fifth only if four earlier ones exist, and the
        // oldest of those four must have left the window.
        if (ISSUE019 != 0 && any_act && n_act >= 3'd4)
            a_tfaw_window: assert (faw_age[3] >= {2'b0, t_faw});

        // tRFC (BUG-033): no ACT, either lane, inside t_rfc of a fired REF.
        // age_ref is 1 in the cycle after the grant, so an ACT firing in the
        // grant cycle itself is caught by the grant strobe, the one after by
        // age 1 < t_rfc.
        if (BUG033 != 0 && any_act)
            a_trfc_spacing: assert (!refresh_grant_o && (!seen_ref || age_ref >= t_rfc_i[AW-1:0]));

        // a column fires only to a bank that is open on the LIVE image, on the
        // column's own row, with its rdwr window met (MC-032: the new-row
        // speculative column skips the classify-time AP guard; the fire stage
        // is what keeps it off the closing row)
        if (evt_rd_o || evt_wr_o)
            a_col_live_row: assert (bank_row_active_i[evt_bank_o]
                                    && bank_rdwr_ready_i[evt_bank_o]
                                    && (bank_open_row_i[evt_bank_o*RW +: RW] == evt_row_o));

        // one DRAM command per cycle per lane
        a_single_issue: assert ($countones({evt_act_o, evt_rd_o, evt_wr_o, evt_pre_o}) <= 1);

        // TASK-047 lane contract. The row lane is ACT or PRE, never both; it
        // fires only beside a column or an idle main lane (so one DFI word has
        // at most one row command and one ACT); and never to the bank the main
        // lane fires to. Without DUAL the lane is constant 0.
        a_row2_onehot:  assert (!(row2_act_o && row2_pre_o));
        a_row2_no_row:  assert (!((row2_act_o || row2_pre_o) && (evt_act_o || evt_pre_o)));
        a_row2_bank:    assert (!((row2_act_o || row2_pre_o) && (evt_rd_o || evt_wr_o)
                                  && (row2_bank_o == evt_bank_o)));
        if (DUAL == 0)
            a_row2_off: assert (!row2_act_o && !row2_pre_o);

        // memory-controllers BUG-007: once a column fires with auto-precharge
        // its bank is closed until an ACT to it fires (either lane); no
        // column may fire to it in between, whatever the bank image says.
        if (evt_rd_o || evt_wr_o)
            a_no_col_after_ap: assert (!f_ap_closed[evt_bank_o]);

        // BUG-007 gap 1 (PRE_EARLY holds a PRE at the fire stage): a main-lane
        // PRE fires only with its bank's LIVE readiness (tRAS / tRTP / tWR
        // met, no auto-precharge pending) -- the hold waits, it never fires
        // early. (Readiness, not row_active: this environment drives the two
        // independently; mc_bank_timer's safe_pre_o implies the row is open.)
        if (evt_pre_o)
            a_pre_live: assert (bank_pre_ready_i[evt_bank_o]);

        // BUG-007 gap 3 and the refresh turn (ANRE_LANE waives the fired-ACT
        // guard for the AP's next-row ACT; REF_EARLY classifies the ACT
        // behind a REF early): every ACT, either lane, fires only to a bank
        // whose LIVE readiness says closed with tRP / tRC met -- the early
        // classify is held at the fire stage, never let through. (tRFC is
        // a_trfc_spacing.)
        if (evt_act_o)
            a_act_live: assert (bank_act_ready_i[evt_bank_o]);
        if (row2_act_o)
            a_act2_live: assert (bank_act_ready_i[row2_bank_o]);

        // BUG-007 gap 2 (AP_ON_CONFLICT adds a reason to close): whatever
        // armed it, an auto-precharge column never fires while another entry
        // to its (bank, row) is live in either direction, valid or pending --
        // closing under a sibling re-opens the row and can swap write data.
        if ((evt_rd_o || evt_wr_o) && evt_ap_o)
            a_ap_no_sibling: assert (!f_sibling);
    end

    // BUG-007 tracker: banks closed by a fired AP column, reopened by an ACT
    always @(posedge aclk) begin
        if (!aresetn) f_ap_closed <= '0;
        else begin
            if ((evt_rd_o || evt_wr_o) && evt_ap_o) f_ap_closed[evt_bank_o] <= 1'b1;
            if (evt_act_o)  f_ap_closed[evt_bank_o]  <= 1'b0;
            if (row2_act_o) f_ap_closed[row2_bank_o] <= 1'b0;
        end
    end
    // The bank timer's contract, assumed: mc_bank_timer drops safe_rd_o (the
    // arbiter's bank_rdwr_ready_i) from the edge after an auto-precharge
    // column until the bank's next ACT (r_ap_pending). That -- with the fire
    // stage's rdwr check -- is what keeps a column off a closing bank; the
    // arbiter's AP column guard (and AP_GUARD_SAME_ROW's waiver of it) only
    // decides which candidates are worth picking. Without this the free image
    // re-offers the closed row and every build fails a_no_col_after_ap.
    integer fb;
    always @(*) if (aresetn) begin
        for (fb = 0; fb < NB; fb = fb + 1)
            if (f_ap_closed[fb]) assume (!bank_rdwr_ready_i[fb]);
    end
    // non-vacuity cover: two columns to one bank on consecutive cycles under
    // the static close policy. Reachable with AGSR 0 as well in this free
    // environment; the guard's cost is measured on the perf proxy.
    reg f_prev_col; reg [BKW-1:0] f_prev_bank;
    always @(posedge aclk) begin
        f_prev_col  <= aresetn && (evt_rd_o || evt_wr_o);
        f_prev_bank <= evt_bank_o;
    end
    always @(*) if (aresetn)
        c_close_b2b: cover ((evt_rd_o || evt_wr_o) && f_prev_col && (f_prev_bank == evt_bank_o)
                            && (page_policy_i == 2'h1) && !ap_mode_en_i);
    // BUG-007 non-vacuity (cover_fr36). PE: a PRE two cycles after a column
    // to its bank (the earliest the pipeline allows: the PRE enters the
    // pre-pick only once the column has left it). NOT a discriminator: this
    // environment's CAM fields are free, so an entry can change bank between
    // classify and STAGE-1b, and the build without PRE_EARLY reaches it too
    // (checked 2026-12-04); PRE_EARLY's gain is measured on the perf proxy,
    // its safety is a_pre_live.
    // AOC: an auto-precharge under open page with the drain close unarmed,
    // i.e. one only the conflict could have asked for. RDP: both turns.
    reg f_seen_rd, f_seen_wr;
    reg f_prev2_col; reg [BKW-1:0] f_prev2_bank;
    // open page, no runtime policy, for the last four cycles: the column's
    // static AP bit (pre-pick r_ap_snap) was sampled inside that span
    // open page with no runtime policy every cycle since reset (sticky): a
    // held pipe can carry a column's static AP bit (r_ap_snap) from
    // arbitrarily far back
    reg f_open_always;
    always @(posedge aclk)
        if (!aresetn) f_open_always <= 1'b1;
        else if (!((page_policy_i == 2'h0) && !ap_mode_en_i)) f_open_always <= 1'b0;
    always @(posedge aclk) begin
        f_prev2_col  <= f_prev_col;
        f_prev2_bank <= f_prev_bank;
    end
    always @(posedge aclk) begin
        if (!aresetn) begin f_seen_rd <= 1'b0; f_seen_wr <= 1'b0; end
        else begin
            if (evt_rd_o) f_seen_rd <= 1'b1;
            if (evt_wr_o) f_seen_wr <= 1'b1;
        end
    end
    always @(*) if (aresetn) begin
        c_pre_after_col: cover (evt_pre_o && f_prev2_col && (f_prev2_bank == evt_bank_o));
        // (only where something can arm it: unreachable by design otherwise)
        if (AOC != 0 || ADO != 0)
            c_ap_conflict: cover ((evt_rd_o || evt_wr_o) && evt_ap_o && f_open_always
                                  && (page_policy_i == 2'h0) && !ap_mode_en_i
                                  && !drain_close_ok_i[evt_bank_o]);
        c_turn_to_wr:    cover (evt_wr_o && f_seen_rd);
        c_turn_to_rd:    cover (evt_rd_o && f_seen_wr);
        // REFE: the first ACT behind a REF the cycle the recovery counter
        // clears (it loads the cycle after the REF fires, so that is age
        // tRFC + 1). Without REF_EARLY the classify waits for the clear and
        // the pipe adds its three stages.
        if (REFE != 0)
            c_act_on_trfc: cover (evt_act_o && seen_ref && (age_ref == t_rfc_i[AW-1:0] + 10'd1));
    end

    // =====================================================================
    // DOUBLE ISSUE (memory-controllers MC-009, 2026-11-07). The scheduling
    // vectors above are free, so without a CAM model the arbiter could be
    // handed the same schedulable slot forever and "re-issue" it legally.
    // What the real CAMs do: a slot that issues (rd) or commits (wr) leaves
    // the schedulable set the cycle after, and stays out for at least the
    // few cycles it takes to drain and be re-allocated. Model exactly that
    // (a 3-cycle hold is the shortest the CAMs can do) and assert that the
    // arbiter itself never issues a slot inside that hold: in the window
    // before sch_valid has dropped, only the arbiter's own forward guards --
    // the per-entry inflight masks at classify and, since MC-009, the
    // STAGE-1b exclusion from the pre-pick register -- stand between a
    // snapshot that still carries the slot and a second issue of it. With
    // the 1b exclusion removed this fails at the first column re-pick.
    localparam int F_HOLD = 3;
    reg [1:0] f_rd_hold [NE];
    reg [1:0] f_wr_hold [NE];
    reg [NE-1:0] f_rd_busy, f_wr_busy;
    integer hi;
    always @(*) begin
        for (hi = 0; hi < NE; hi = hi + 1) begin
            f_rd_busy[hi] = (f_rd_hold[hi] != 2'd0);
            f_wr_busy[hi] = (f_wr_hold[hi] != 2'd0);
        end
    end
    always @(posedge aclk) begin
        for (hi = 0; hi < NE; hi = hi + 1) begin
            if (!aresetn) begin
                f_rd_hold[hi] <= 2'd0; f_wr_hold[hi] <= 2'd0;
            end else begin
                if (rd_issue_valid_o && rd_issue_slot_o == hi[PTRW-1:0]) f_rd_hold[hi] <= 2'(F_HOLD);
                else if (f_rd_hold[hi] != 2'd0)                           f_rd_hold[hi] <= f_rd_hold[hi] - 2'd1;
                if (wr_commit_valid_o && wr_commit_slot_o == hi[PTRW-1:0]) f_wr_hold[hi] <= 2'(F_HOLD);
                else if (f_wr_hold[hi] != 2'd0)                            f_wr_hold[hi] <= f_wr_hold[hi] - 2'd1;
            end
        end
    end
    // the CAM side of the contract, assumed: a held slot is not schedulable
    always @(*) if (aresetn) begin
        assume ((rd_sch_valid_i & f_rd_busy) == '0);
        assume ((wr_sch_valid_i & f_wr_busy) == '0);
    end
    // the arbiter side, asserted: a held slot is never issued / committed again
    always @(posedge aclk) if (f_past_valid >= 2) begin
        a_no_double_issue:  assert (!(rd_issue_valid_o  && f_rd_busy[rd_issue_slot_o]));
        a_no_double_commit: assert (!(wr_commit_valid_o && f_wr_busy[wr_commit_slot_o]));
    end
    always @(posedge aclk) begin
        // the hold must be able to expire and the slot issue again, or the
        // assertions above are about an environment that never re-offers one
        c_reissue_after_hold: cover (rd_issue_valid_o && $past(f_rd_busy[rd_issue_slot_o], 2) && !f_rd_busy[rd_issue_slot_o]);
        c_two_rd_issues:      cover (rd_issue_valid_o && $past(rd_issue_valid_o, 2));
    end

    // =====================================================================
    // COVER -- a pass is worthless if ACTs never happen
    // =====================================================================
    always @(posedge aclk) if (aresetn) begin
        c_act:        cover (evt_act_o);
        c_two_acts:   cover (evt_act_o && seen_act);
        c_four_acts:  cover (n_act >= 3'd4);
        c_fifth_act:  cover (evt_act_o && n_act >= 3'd4);
        c_act_diff_bank: cover (evt_act_o && seen_act && age_act < 10'd6);
        c_col:        cover (evt_rd_o || evt_wr_o);
        // the tRFC assertion must be able to bind: a REF fires, and an ACT
        // follows it as soon as the design allows. That is t_rfc + 3: the
        // counter clears at t_rfc, the STAGE-1b pre-pick register sees it a
        // cycle later, the pick a cycle after that, the fire one more.
        c_ref:          cover (refresh_grant_o);
        c_ref_then_act: cover (any_act && seen_ref && age_ref <= t_rfc_i[AW-1:0] + 10'd3);
        // the lane must actually fire for its asserts to mean anything
        if (DUAL != 0) begin
            c_row2_act_beside_col: cover (row2_act_o && (evt_rd_o || evt_wr_o));
            c_row2_pre_beside_col: cover (row2_pre_o && (evt_rd_o || evt_wr_o));
            c_row2_then_act:       cover (evt_act_o && seen_act && age_act <= 10'd4);
        end
    end

endmodule
