// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// mc_cmd_arb_bank adaptive direction switch with NO batch cap (memory-
// controllers MC-045): granite on the record store runs DIR_ADAPT with
// dir_batch_max_i = 0 (GRANITE_DIR_BATCH_MAX) and the read-priority register
// built but off at reset (SCHED_POLICY.dir_mode 0). The cap used to bound a
// direction's hold; with it gone the only bound on the waiting direction is
// DIR_ADAPT's starvation term (SCHED_DIR_STARVE). This unit proves it:
//
//   DA_STARVE (spliced into the core, dir_adapt_props.svh): while the
//     direction NOT holding the bus has a column request in every cycle, the
//     bus turns to it within dir_starve_i + 2 cycles -- whatever the holding
//     direction does (it may fire a column every cycle), with the record
//     lock, the row-hit lane and the streak break all free.
//
// The core in granite's configuration (granite_core): EXACT_REC, the row-hit
// lookup lane, REC_LOCK, DIR_ADAPT, HAS_RD_PRIO with the mode off, the MC-034
// knobs, DRAIN_CLOSE_ARMED, the row lane. Free inputs as in the dual harness
// (head records, per-slot facts, timers' readiness, refresh / init /
// maintenance, sink readiness), with the store's own invariants assumed: a
// bank's second record or row-hit lane candidate exists only beside its head
// record. The knobs are static CSRs: anyconst, small enough for the depth
// (dir_starve 1..4, dir_idle 0..6, turnarounds 0..4); dir_adapt_en 1,
// dir_wr_hi 0 (granite's reset: no watermark drain).
//
// Mutant (the Makefile's da_mutant task): the starvation term removed from
// the switch -- the holding direction then keeps the bus for as long as it
// stays productive, and DA_STARVE must fail.
//
// What DA_STARVE does NOT say: that the waiting side is then SERVED. That is
// SERVE (`ifdef SERVE, tasks serve / serve_cover / serve_mutant, and serve_rp
// with pumice's read-priority mode on): a DRAM-side model (below) and the
// bound "a side with a column-ready head fires a column within
// 2 x dir_starve + 12". It caught memory-controllers ISSUE-018: the DIR_ADAPT
// flags (r_stalled / r_starved / r_own_blk) and the read-priority
// r_wr_starved were registered from counters a turn (or a write fire) had
// just cleared, so for one cycle they described the hold that had ended and
// turned the bus straight back -- the waiting side was never served (fail
// at step 31, both modes, on the unfixed RTL; each half of the fix reverted
// fails its own task at step 31). SERVE leaves dir_wr_hi at 0; SERVE_DRAIN
// (task serve_drain) frees it (1..4 of the 8 write records the harness can
// hold, dir_wr_lo below it): memory-controllers ISSUE-020, the write-drain
// term undoing a starvation turn the next cycle. Ruled 2026-12-16 that
// starvation wins: the turn stands until the reads fire a column
// (r_rd_turn); serve_drain_mutant removes that guard and must fail.
//
// SERVE_ROW (tasks serve_row*; memory-controllers BUG-020) covers the side
// SERVE cannot see: one with only ROW work, because its bank holds the other
// direction's row. The two directions want different rows; while the other
// direction holds the bus, a side with a live head and no column-ready one
// gets its row open within dir_starve + 20 cycles (one bank busy; tasks
// serve_row, serve_row_rp) or + 24 (two banks busy, small timings; serve_row2).
// The version without the fix (w_adapt_starved out of w_row_yield; tasks
// serve_row_mutant, serve_row_rp_mutant, serve_row2_mutant) must fail. Two
// banks built; bounded (depth 38 / 42). It says the row OPENS, not that the
// column then fires: that is SERVE's.
//
// YOSYS-COMPATIBLE FORM: the DUT pre-flattened by sv2v; immediate assertions.
`timescale 1ns / 1ps
module formal_dir_adapt #(
    parameter int NUM_BANKS   = 4,
    parameter int ROW_WIDTH   = 4,
    parameter int COL_WIDTH   = 4,
    parameter int NUM_ENTRIES = 4,
    parameter int LA          = 2
) (
    input logic clk,
    input logic rst_n
);
    localparam int RKW   = 1;
    localparam int BKW   = $clog2(NUM_BANKS);
    localparam int RECW  = 17;   // mc_head_rec_t packed, vld the MSB (as the dual / rdprio harnesses)
    localparam int LUN   = 1;    // mc_common_pkg MC_LU_N
    localparam int HXW   = 5;    // mc_common_pkg MC_HX_W
    localparam int MEW   = 1;

    (* anyseq *) reg [1:0]                 page_policy;
    (* anyseq *) reg                       dual_issue_en;
    (* anyseq *) reg                       ap_mode_en, ap_conflict_only, timeout_pre_req;
    (* anyseq *) reg [NUM_BANKS-1:0]       ap_close, drain_close_ok;
    (* anyseq *) reg [BKW-1:0]             timeout_pre_bank;
    (* anyseq *) reg [NUM_BANKS*RECW-1:0]  wr_head, wr_head2, rd_head, rd_head2;
    (* anyseq *) reg [LUN*NUM_BANKS*RECW-1:0] wr_lu, rd_lu;
    (* anyseq *) reg [NUM_ENTRIES*HXW-1:0] wr_slot_x, rd_slot_x;
    (* anyseq *) reg                       lock_brk;
    (* anyseq *) reg [NUM_ENTRIES*ROW_WIDTH-1:0] wr_slot_row, rd_slot_row;
    (* anyseq *) reg [NUM_ENTRIES*COL_WIDTH-1:0] wr_slot_col, rd_slot_col;
    (* anyseq *) reg                       wr_commit_ready_now, rd_issue_ready;
    (* anyseq *) reg                       init_done, init_cmd_valid;
    (* anyseq *) reg [4:0]                 init_cmd_op, maint_op;
    (* anyseq *) reg [BKW-1:0]             init_cmd_bank, refresh_bank, maint_bank;
    (* anyseq *) reg [ROW_WIDTH-1:0]       init_cmd_row, maint_row;
    (* anyseq *) reg [COL_WIDTH-1:0]       maint_col;
    (* anyseq *) reg                       refresh_req, refresh_drain, refresh_kind, rd_ret_busy;
    (* anyseq *) reg [15:0]                t_rfc, t_zqcs;
    (* anyseq *) reg [7:0]                 t_rfc_pb, t_ccd, t_rcd, t_rp, t_wr, t_rtp;
    (* anyseq *) reg                       zq_req, maint_req, maint_busy, maint_hold;
    (* anyseq *) reg [MEW-1:0]             maint_extra;
    (* anyseq *) reg [NUM_BANKS-1:0]       act_rdy, rdwr_rdy, pre_rdy, act_la, rdwr_la, pre_la, row_active;
    (* anyseq *) reg                       tfaw_ok, trrd_ok, twtr_ok, trtw_ok, cmd_ready;
    (* anyseq *) reg [5:0]                 dir_wr_lo;
    (* anyseq *) reg                       dir_close_excl;

`ifdef SERVE_RP
    // SERVE_RP: pumice's read-priority mode on (BP_RD_PRIO; WR_STARVE 512 /
    // WR_BURST 128 scaled to the depth): the write-starvation flip, then the
    // write hold capped at wr_burst columns
    (* anyconst *) reg [11:0] f_wr_starve;
    (* anyconst *) reg [7:0]  f_wr_burst;
    always @(*) assume (f_wr_starve >= 12'd6 && f_wr_starve <= 12'd8 && f_wr_burst >= 8'd2 && f_wr_burst <= 8'd4);
`endif
    // the write-drain watermark: 0 (off, the reset) unless SERVE_DRAIN
`ifdef SERVE_DRAIN
    (* anyconst *) reg [5:0] f_wr_hi;
    always @(*) assume (f_wr_hi >= 6'd1 && f_wr_hi <= 6'd4 && dir_wr_lo < f_wr_hi);
`else
    wire [5:0] f_wr_hi = 6'd0;
`endif
    // the static knobs (CSRs): constant per run, small enough for the depth
    (* anyconst *) reg [11:0] dir_starve;
    (* anyconst *) reg [7:0]  dir_idle, dir_t_rtw, dir_t_wtr, dir_batch_max;
    (* anyconst *) reg [3:0]  dir_close;
    always @(*) begin
`ifdef SERVE
        // SERVE: a starvation bound that covers a turn (the turn, the old
        // side's leftover, the turnaround, the pick pipe) -- below it the
        // two sides ping-pong with neither firing, whatever the switch does;
        // the CSR resets to 512
`ifdef SERVE_ROW
        assume (dir_starve == 12'd6);            // the row bound's depth
`else
        assume (dir_starve >= 12'd6 && dir_starve <= 12'd8);
`endif
`else
        assume (dir_starve >= 12'd1 && dir_starve <= 12'd4);
`endif
`ifndef SERVE
        assume (dir_idle   <= 8'd6);
`endif
        assume (dir_t_rtw  <= 8'd4 && dir_t_wtr <= 8'd4);
        assume (dir_batch_max == 8'd0);          // granite: no batch cap
    end

    // ENVIRONMENT (the store's invariants): a second record or a row-hit lane
    // candidate of a bank exists only beside that bank's head record
    integer b;
    always @(*)
        for (b = 0; b < NUM_BANKS; b = b + 1) begin
            if (wr_head2[b*RECW + RECW-1] || wr_lu[b*RECW + RECW-1]) assume (wr_head[b*RECW + RECW-1]);
            if (rd_head2[b*RECW + RECW-1] || rd_lu[b*RECW + RECW-1]) assume (rd_head[b*RECW + RECW-1]);
        end

    wire                 cmd_valid, cmd_timeout_pre, cmd_ap;
    wire [4:0]           cmd_op;
    wire [RKW-1:0]       cmd_rank;
    wire [BKW-1:0]       cmd_bank, row2_bank;
    wire [ROW_WIDTH-1:0] cmd_row, row2_row;
    wire [COL_WIDTH-1:0] cmd_col;
    wire [MEW-1:0]       cmd_extra;
    wire                 row2_act, row2_pre;
    wire                 evt_act, evt_rd, evt_wr, evt_pre, evt_ap;
    wire [RKW-1:0]       evt_rank;
    wire [BKW-1:0]       evt_bank;
    wire [ROW_WIDTH-1:0] evt_row;
    wire                 dir_flip, dir;
    wire [1:0]           dir_cause;
    wire [7:0]           dir_batch;

    mc_cmd_arb_bank #(.NUM_RANKS(1), .NUM_BANKS(NUM_BANKS), .ROW_WIDTH(ROW_WIDTH), .COL_WIDTH(COL_WIDTH),
                   .NUM_ENTRIES(NUM_ENTRIES), .LA(LA), .DUAL_ISSUE(1'b1), .CLOSE_ON_DRAIN(1'b1),
                   .AP_DRAIN_ARMED(1'b1), .AP_SIBLING_HOLD(1'b1), .ROW_FIRE_STALE(1'b1),
                   .DRAIN_CLOSE_ARMED(1'b1), .HAS_RD_PRIO(1'b1), .EXACT_REC(1'b1),
                   .CAM_LOOKUP(1'b1), .DIR_ADAPT(1'b1), .REC_LOCK(1'b1),
                   .HAS_STALL_STATS(1'b0)) dut (
        .rd_opening_o(),
        .aclk(clk), .aresetn(rst_n), .page_policy_i(page_policy), .dual_issue_en_i(dual_issue_en),
        .ap_mode_en_i(ap_mode_en), .ap_close_i(ap_close), .ap_conflict_only_i(ap_conflict_only),
        .drain_close_ok_i(drain_close_ok), .timeout_pre_req_i(timeout_pre_req), .timeout_pre_bank_i(timeout_pre_bank),
        .wr_head_i(wr_head), .wr_head2_i(wr_head2), .rd_head_i(rd_head), .rd_head2_i(rd_head2),
        .wr_lu_i(wr_lu), .rd_lu_i(rd_lu),
        .rd_slot_x_i(rd_slot_x), .wr_slot_x_i(wr_slot_x), .rec_lock_brk_i(lock_brk),
        .dir_adapt_en_i(1'b1), .dir_wr_hi_i(f_wr_hi), .dir_wr_lo_i(dir_wr_lo), .dir_idle_i(dir_idle),
        .dir_starve_i(dir_starve), .dir_close_i(dir_close), .dir_close_excl_i(dir_close_excl),
        .dir_t_rtw_i(dir_t_rtw), .dir_t_wtr_i(dir_t_wtr),
        .wr_slot_row_i(wr_slot_row), .wr_slot_col_i(wr_slot_col), .rd_slot_row_i(rd_slot_row), .rd_slot_col_i(rd_slot_col),
        .wr_commit_ready_now_i(wr_commit_ready_now), .wr_commit_valid_o(), .wr_commit_slot_o(),
        .rd_issue_ready_i(rd_issue_ready), .rd_issue_valid_o(), .rd_issue_slot_o(),
        .wr_commit_cand_o(), .rd_issue_cand_o(), .cand_bank_o(), .cand_second_o(),
        .init_done_i(init_done), .init_cmd_valid_i(init_cmd_valid), .init_cmd_op_i(init_cmd_op),
        .init_cmd_bank_i(init_cmd_bank), .init_cmd_row_i(init_cmd_row),
        .refresh_req_i(refresh_req), .refresh_drain_i(refresh_drain), .refresh_kind_i(refresh_kind), .refresh_bank_i(refresh_bank),
        .refresh_grant_o(), .t_rfc_i(t_rfc), .t_rfc_pb_i(t_rfc_pb), .rd_ret_busy_i(rd_ret_busy),
        .zq_req_i(zq_req), .zq_grant_o(), .t_zqcs_i(t_zqcs),
        .maint_req_i(maint_req), .maint_grant_o(), .maint_op_i(maint_op), .maint_bank_i(maint_bank), .maint_row_i(maint_row),
        .maint_col_i(maint_col), .maint_extra_i(maint_extra), .maint_busy_i(maint_busy), .maint_hold_i(maint_hold),
        .bank_act_ready_i(act_rdy), .bank_rdwr_ready_i(rdwr_rdy), .bank_pre_ready_i(pre_rdy),
        .bank_act_ready_la_i(act_la), .bank_rdwr_ready_la_i(rdwr_la), .bank_pre_ready_la_i(pre_la), .bank_row_active_i(row_active),
        .tfaw_ok_i(tfaw_ok), .trrd_ok_i(trrd_ok), .twtr_ok_i(twtr_ok), .trtw_ok_i(trtw_ok),
        .t_ccd_i(t_ccd), .t_rcd_i(t_rcd), .t_rp_i(t_rp), .t_wr_i(t_wr), .t_rtp_i(t_rtp), .dir_batch_max_i(dir_batch_max),
`ifdef SERVE_RP
        .rd_prio_en_i(1'b1), .wr_starve_i(f_wr_starve), .wr_burst_i(f_wr_burst),
`else
        .rd_prio_en_i(1'b0), .wr_starve_i(12'd512), .wr_burst_i(8'd128),
`endif
        .evt_act_o(evt_act), .evt_rd_o(evt_rd), .evt_wr_o(evt_wr), .evt_pre_o(evt_pre), .evt_ap_o(evt_ap),
        .evt_rank_o(evt_rank), .evt_bank_o(evt_bank), .evt_row_o(evt_row),
        .cmd_valid_o(cmd_valid), .cmd_timeout_pre_o(cmd_timeout_pre), .cmd_ready_i(cmd_ready), .cmd_op_o(cmd_op),
        .cmd_rank_o(cmd_rank), .cmd_bank_o(cmd_bank), .cmd_row_o(cmd_row), .cmd_col_o(cmd_col), .cmd_ap_o(cmd_ap), .cmd_extra_o(cmd_extra),
        .row2_act_o(row2_act), .row2_pre_o(row2_pre), .row2_bank_o(row2_bank), .row2_row_o(row2_row),
        .stall_bp_o(), .stall_refresh_o(), .stall_turnaround_o(), .stall_tccd_o(),
        .stall_actlimit_o(), .stall_banktimer_o(), .stall_noreq_o(), .stall_zq_o(),
        .dbg_dir_flip_o(dir_flip), .dbg_dir_o(dir), .dbg_dir_cause_o(dir_cause), .dbg_dir_batch_o(dir_batch)
    );

`ifdef SERVE
    // ======================================================================
    // SERVE (memory-controllers ISSUE-018): a minimal DRAM-side model, so a
    // serve bound is not confounded by a free row image. Every input the
    // free harness leaves to the solver that decides whether a column can
    // fire is tied to the core's own commands:
    //   * row image: f_open[b], opened by the core's ACT (main or row lane),
    //     closed by its PRE / auto-precharge (main or row lane). One row per
    //     bank (every queued record targets it): a record is a hit exactly
    //     when the bank was open the cycle before -- the store classifies at
    //     its edge against the REGISTERED image (mc_head_rec_t.hit);
    //     bank_row_active_i is the live image.
    //   * turnarounds: tRTW / tWTR as counters from the core's own column
    //     fires (K_RTW / K_WTR, anyconst 1..4), and the CSR estimates the
    //     switch reads (dir_t_rtw / dir_t_wtr) equal to them;
    //   * every other timer, the sinks and the command port ready; no
    //     refresh, ZQ, maintenance, init or timeout close; no same-id gate;
    //   * a head record stays (same slot) until its own column fires -- a
    //     record leaves the store only by being served.
    // The idle threshold covers a turn into a closed bank (PRE / ACT, then
    // the column through the pick pipe): dir_idle 6..8 (the CSR resets to
    // 32; the board tRTW floor is near 21). Below it the new side is
    // declared stalled before its first column can fire -- the policy
    // working as specified, not a serve failure.
    (* anyconst *) reg [2:0] K_RTW, K_WTR;
    // the static CSRs the free harness leaves anyseq are constant here; the
    // DRAM timings small (tCCD 1..2: a free tCCD holds every column off)
    (* anyconst *) reg [7:0] K_CCD, K_RCD, K_RP, K_WR, K_RTP;
    (* anyconst *) reg [1:0] K_PP;
    (* anyconst *) reg       K_DUAL, K_APM, K_APC, K_EXCL;
    reg [NUM_BANKS-1:0] f_open, f_open_q;
    // which side can hit a bank: every side, while its row is open -- unless
    // SERVE_ROW gives the two directions different rows (below)
    reg [NUM_BANKS-1:0] f_wr_hit, f_rd_hit;
`ifdef SERVE_ROW
    // SERVE_ROW (memory-controllers BUG-020): every write targets row 1 and
    // every read row 0, so a bank open for one side is a row MISS for the
    // other: the waiting side can have a PRE / ACT and no column at all.
    // f_own[b]: the open row is the writes' (the row the ACT carried).
    // f_spent[b]: the row has had F_CAP columns since its ACT, so the bank's
    // records now want another row. The direction switch does not bound a
    // same-row stream (a miss waits while the other side hits: the decode's
    // PRE courtesy); the plane's streak cap does (mc_sched_blk_mask). This
    // ASSUMES that cap, scaled to the depth: no proof covers the cap's own
    // bound (mc_streak_rec proves only its batch membership rule).
`ifdef ROW_ONE_BANK
    localparam int F_CAP = 2;
`else
    localparam int F_CAP = 1;
`endif
    reg [NUM_BANKS-1:0] f_own, f_own_q, f_spent;
    reg [2:0]           f_cols [0:NUM_BANKS-1];
    integer m4, m6;
    always @(posedge clk) begin
        if (!rst_n) begin
            f_own <= '0; f_own_q <= '0; f_spent <= '0;
            for (m4 = 0; m4 < NUM_BANKS; m4 = m4 + 1) f_cols[m4] <= 3'd0;
        end else begin
            f_own_q <= f_own;
            for (m4 = 0; m4 < NUM_BANKS; m4 = m4 + 1) begin
                if (!f_open[m4]) begin
                    f_cols[m4] <= 3'd0; f_spent[m4] <= 1'b0;
                end else if ((evt_rd || evt_wr) && (evt_bank == m4) && !f_spent[m4]) begin
                    f_cols[m4]  <= f_cols[m4] + 3'd1;
                    f_spent[m4] <= (f_cols[m4] + 3'd1 >= 3'(F_CAP));
                end
                if (evt_act && (evt_bank == m4))        f_own[m4] <= evt_row[0];
                else if (row2_act && (row2_bank == m4)) f_own[m4] <= row2_row[0];
            end
        end
    end
    always @(*) begin
        assume (wr_slot_row == {NUM_ENTRIES{ROW_WIDTH'(1)}});
        assume (rd_slot_row == '0);
        f_wr_hit = f_open_q &  f_own_q & ~f_spent;
        f_rd_hit = f_open_q & ~f_own_q & ~f_spent;
        // an open row takes no ACT (the timers' own rule): with act_la free
        // of the image the decode asks for an ACT on an open bank
        assume (act_rdy == ~f_open && act_la == ~f_open);
        // BUG-020's workload: open page (no auto-precharge, no drain close),
        // and columns two cycles apart, so the one command port has room for
        // a row command between them
        assume (!ap_mode_en && ap_close == '0 && drain_close_ok == '0);
        assume (t_ccd == 8'd2);
`ifdef ROW_ONE_BANK
        // ... with every engine on one bank
        for (m6 = 1; m6 < NUM_BANKS; m6 = m6 + 1)
            assume (!wr_head[m6*RECW+RECW-1] && !rd_head[m6*RECW+RECW-1]);
`else
        // ... or on every bank, where the starved side waits out each bank's
        // turn: the timings at their minimum and one column per row, so that
        // the whole wait fits the depth (free timings only stretch it)
        assume (K_RCD == 8'd1 && K_RP == 8'd1 && K_WR == 8'd1 && K_RTP == 8'd1);
        assume (K_RTW == 3'd1 && K_WTR == 3'd1 && K_PP == 2'd0 && !K_APC && !K_EXCL);
`endif
    end
`else
    always @(*) begin f_wr_hit = f_open_q; f_rd_hit = f_open_q; end
`endif
    reg [3:0]           f_rd_since, f_wr_since;
    integer m0, m1, m2, m3;
    always @(posedge clk) begin
        if (!rst_n) begin
            f_open <= '0; f_open_q <= '0;
            f_rd_since <= 4'hF; f_wr_since <= 4'hF;
        end else begin
            f_open_q <= f_open;
            for (m0 = 0; m0 < NUM_BANKS; m0 = m0 + 1) begin
                if ((evt_act && (evt_bank == m0)) || (row2_act && (row2_bank == m0)))
                    f_open[m0] <= 1'b1;
                else if (((evt_pre || evt_ap) && (evt_bank == m0)) || (row2_pre && (row2_bank == m0)))
                    f_open[m0] <= 1'b0;
            end
            f_rd_since <= evt_rd ? 4'd1 : ((f_rd_since != 4'hF) ? f_rd_since + 4'd1 : f_rd_since);
            f_wr_since <= evt_wr ? 4'd1 : ((f_wr_since != 4'hF) ? f_wr_since + 4'd1 : f_wr_since);
        end
    end
    always @(*) begin
        assume (K_RTW >= 3'd1 && K_RTW <= 3'd4 && K_WTR >= 3'd1 && K_WTR <= 3'd4);
        assume (dir_t_rtw == {5'd0, K_RTW} && dir_t_wtr == {5'd0, K_WTR});
        assume (dir_idle >= 8'd6 && dir_idle <= 8'd8);
        assume (K_CCD >= 8'd1 && K_CCD <= 8'd2 && K_RCD <= 8'd4 && K_RP <= 8'd4 && K_WR <= 8'd4 && K_RTP <= 8'd4);
        assume (t_ccd == K_CCD && t_rcd == K_RCD && t_rp == K_RP && t_wr == K_WR && t_rtp == K_RTP);
        assume (page_policy == K_PP && dual_issue_en == K_DUAL && ap_mode_en == K_APM
                && ap_conflict_only == K_APC && dir_close_excl == K_EXCL);
        assume (row_active == f_open);
        assume (trtw_ok == (f_rd_since >= {1'b0, K_RTW}));
        assume (twtr_ok == (f_wr_since >= {1'b0, K_WTR}));
        assume (rdwr_rdy == '1 && pre_rdy == '1 && rdwr_la == '1 && pre_la == '1);
`ifndef SERVE_ROW
        assume (act_rdy == '1 && act_la == '1);
`endif
        assume (tfaw_ok && trrd_ok && cmd_ready && rd_issue_ready && wr_commit_ready_now);
        assume (!refresh_req && !refresh_drain && !zq_req && !maint_req && !maint_busy && !maint_hold && !rd_ret_busy);
        assume (init_done && !init_cmd_valid && !timeout_pre_req);
        for (m1 = 0; m1 < NUM_BANKS; m1 = m1 + 1) begin
            // gated / gsoon (bits 3 / 0) clear; hit (bit 4) from the image
            assume (!wr_head [m1*RECW+3] && !wr_head [m1*RECW+0] && !rd_head [m1*RECW+3] && !rd_head [m1*RECW+0]);
            assume (!wr_head2[m1*RECW+3] && !wr_head2[m1*RECW+0] && !rd_head2[m1*RECW+3] && !rd_head2[m1*RECW+0]);
            assume (!wr_lu   [m1*RECW+3] && !wr_lu   [m1*RECW+0] && !rd_lu   [m1*RECW+3] && !rd_lu   [m1*RECW+0]);
            assume (wr_head [m1*RECW+4] == (wr_head [m1*RECW+RECW-1] && f_wr_hit[m1]));
            assume (rd_head [m1*RECW+4] == (rd_head [m1*RECW+RECW-1] && f_rd_hit[m1]));
            assume (wr_head2[m1*RECW+4] == (wr_head2[m1*RECW+RECW-1] && f_wr_hit[m1]));
            assume (rd_head2[m1*RECW+4] == (rd_head2[m1*RECW+RECW-1] && f_rd_hit[m1]));
            assume (wr_lu   [m1*RECW+4] == (wr_lu   [m1*RECW+RECW-1] && f_wr_hit[m1]));
            assume (rd_lu   [m1*RECW+4] == (rd_lu   [m1*RECW+RECW-1] && f_rd_hit[m1]));
        end
    end
    // a head record leaves only by its own column (vld and slot, bits 16..8)
    reg [NUM_BANKS*RECW-1:0] f_wr_head_q, f_rd_head_q;
    reg                      f_evt_rd_q, f_evt_wr_q;
    reg [BKW-1:0]            f_evt_bank_q;
    reg                      f_srv_pv = 1'b0;
    always @(posedge clk) begin
        f_wr_head_q <= wr_head; f_rd_head_q <= rd_head;
        f_evt_rd_q  <= evt_rd;  f_evt_wr_q  <= evt_wr; f_evt_bank_q <= evt_bank;
        f_srv_pv    <= rst_n;
    end
    always @(*) if (f_srv_pv && rst_n)
        for (m2 = 0; m2 < NUM_BANKS; m2 = m2 + 1) begin
            if (f_wr_head_q[m2*RECW+RECW-1] && !(f_evt_wr_q && (f_evt_bank_q == m2)))
                assume (wr_head[m2*RECW+8 +: 9] == f_wr_head_q[m2*RECW+8 +: 9]);
            if (f_rd_head_q[m2*RECW+RECW-1] && !(f_evt_rd_q && (f_evt_bank_q == m2)))
                assume (rd_head[m2*RECW+8 +: 9] == f_rd_head_q[m2*RECW+8 +: 9]);
        end

    // SERVE: a side with a column-ready head (valid, a hit) in every cycle
    // fires a column within 2 x dir_starve + SRV_SLACK cycles: the rest of
    // its own window (the policy may end it with the other side starved,
    // before the pick pipe reaches the side's column -- a leftover of the
    // other side can close its row), the other side's window (ended by this
    // side's starvation term: DA_STARVE), then its own window's first
    // column. f_srv_*: cycles a side has had a column-ready head with none
    // of its columns fired.
    localparam int SRV_SLACK = 12;
    reg   f_rd_rdy, f_wr_rdy;
    always @(*) begin
        f_rd_rdy = 1'b0; f_wr_rdy = 1'b0;
        for (m3 = 0; m3 < NUM_BANKS; m3 = m3 + 1) begin
`ifdef SERVE_ROW
            // SERVE_ROW: any live head, column-ready or not
            if (rd_head[m3*RECW+RECW-1]) f_rd_rdy = 1'b1;
            if (wr_head[m3*RECW+RECW-1]) f_wr_rdy = 1'b1;
`else
            if (rd_head[m3*RECW+RECW-1] && rd_head[m3*RECW+4]) f_rd_rdy = 1'b1;
            if (wr_head[m3*RECW+RECW-1] && wr_head[m3*RECW+4]) f_wr_rdy = 1'b1;
`endif
        end
    end
    reg [7:0] f_srv_rd, f_srv_wr;
    always @(posedge clk) begin
        if (!rst_n)                  f_srv_rd <= 8'd0;
        else if (evt_rd || !f_rd_rdy) f_srv_rd <= 8'd0;
        else if (f_srv_rd != 8'hFF)  f_srv_rd <= f_srv_rd + 8'd1;
        if (!rst_n)                  f_srv_wr <= 8'd0;
        else if (evt_wr || !f_wr_rdy) f_srv_wr <= 8'd0;
        else if (f_srv_wr != 8'hFF)  f_srv_wr <= f_srv_wr + 8'd1;
    end
`ifdef SERVE_ROW
    // f_row_*: cycles the OTHER direction held the bus while this side had a
    // live head but no column-ready one (f_*_col): what the starvation term counts
    reg f_wr_col, f_rd_col;
    reg [7:0] f_row_wr, f_row_rd;
    always @(posedge clk) begin
        if (!rst_n || !f_wr_rdy || f_wr_col || dir)  f_row_wr <= 8'd0;
        else if (f_row_wr != 8'hFF)          f_row_wr <= f_row_wr + 8'd1;
        if (!rst_n || !f_rd_rdy || f_rd_col || !dir) f_row_rd <= 8'd0;
        else if (f_row_rd != 8'hFF)          f_row_rd <= f_row_rd + 8'd1;
    end
    // the side had no column-ready head at all when its wait reached dir_starve
    reg f_wr_missed, f_rd_missed;
    integer m5;
    always @(*) begin
        f_wr_col = 1'b0; f_rd_col = 1'b0;
        for (m5 = 0; m5 < NUM_BANKS; m5 = m5 + 1) begin
            if (wr_head[m5*RECW+RECW-1] && wr_head[m5*RECW+4]) f_wr_col = 1'b1;
            if (rd_head[m5*RECW+RECW-1] && rd_head[m5*RECW+4]) f_rd_col = 1'b1;
        end
    end
    always @(posedge clk) begin
        if (!rst_n || (f_srv_wr == 8'd0))         f_wr_missed <= 1'b0;
        else if (f_srv_wr == 8'(dir_starve) - 8'd1) f_wr_missed <= !f_wr_col;
        if (!rst_n || (f_srv_rd == 8'd0))         f_rd_missed <= 1'b0;
        else if (f_srv_rd == 8'(dir_starve) - 8'd1) f_rd_missed <= !f_rd_col;
    end
`endif
    always @(posedge clk) if (rst_n && f_srv_pv) begin
`ifdef SERVE_ROW
        a_row_rd: assert (f_row_rd <= 8'(dir_starve) + 8'(`SERVE_ROW));
        a_row_wr: assert (f_row_wr <= 8'(dir_starve) + 8'(`SERVE_ROW));
        // non-vacuity: a side waits out the starvation bound row-only, and
        // its row opens
        c_open_wr: cover (f_wr_col && (f_row_wr >= 8'(dir_starve)));
        c_open_rd: cover (f_rd_col && (f_row_rd >= 8'(dir_starve)));
`else
        a_serve_rd: assert (f_srv_rd <= 8'(2 * dir_starve) + 8'(SRV_SLACK));
        a_serve_wr: assert (f_srv_wr <= 8'(2 * dir_starve) + 8'(SRV_SLACK));
`endif
        // non-vacuity: a side waits out the starvation bound and is served
        c_serve_wr: cover (evt_wr && (f_srv_wr >= 8'(dir_starve)));
        c_serve_rd: cover (evt_rd && (f_srv_rd >= 8'(dir_starve)));
`ifdef SERVE_ROW
        // a starved side with only row work gets its ACT, then its column
        c_row_wr: cover (evt_wr && (f_srv_wr >= 8'(dir_starve)) && f_wr_missed);
        c_row_rd: cover (evt_rd && (f_srv_rd >= 8'(dir_starve)) && f_rd_missed);
`endif
    end
`endif

    reg [7:0] f_past_valid = 0;
    always @(posedge clk) f_past_valid <= f_past_valid + (f_past_valid < 8'hFF);
    initial assume (!rst_n);
    always @(posedge clk) if (f_past_valid >= 2) assume (rst_n);

    // covers: a turn to the waiting side after a hold the starvation term ended
    // is reached (the property's antecedent, non-vacuous), from each direction
    always @(posedge clk) if (rst_n) begin
        c_turn_to_wr: cover (dir_flip && dir);
        c_turn_to_rd: cover (dir_flip && !dir);
    end
endmodule
