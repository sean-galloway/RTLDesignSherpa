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
// What DA_STARVE does NOT say: that the waiting side is then SERVED. The turn
// can be undone the next cycle -- r_starved and r_stalled are registered from
// counters that a turn clears, so for one cycle after a turn they still
// describe the old hold and can turn the bus straight back (seen in the
// counterexamples of a serve property tried on this harness, 2026-12-15;
// memory-controllers ISSUE-018). A serve bound needs a DRAM-side model (open
// rows, timers) this free-input harness does not have.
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
    (* anyseq *) reg                       zq_req, maint_req, maint_busy;
    (* anyseq *) reg [MEW-1:0]             maint_extra;
    (* anyseq *) reg [NUM_BANKS-1:0]       act_rdy, rdwr_rdy, pre_rdy, act_la, rdwr_la, pre_la, row_active;
    (* anyseq *) reg                       tfaw_ok, trrd_ok, twtr_ok, trtw_ok, cmd_ready;
    (* anyseq *) reg [5:0]                 dir_wr_lo;
    (* anyseq *) reg                       dir_close_excl;

    // the static knobs (CSRs): constant per run, small enough for the depth
    (* anyconst *) reg [11:0] dir_starve;
    (* anyconst *) reg [7:0]  dir_idle, dir_t_rtw, dir_t_wtr, dir_batch_max;
    (* anyconst *) reg [3:0]  dir_close;
    always @(*) begin
        assume (dir_starve >= 12'd1 && dir_starve <= 12'd4);
        assume (dir_idle   <= 8'd6);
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
        .dir_adapt_en_i(1'b1), .dir_wr_hi_i(6'd0), .dir_wr_lo_i(dir_wr_lo), .dir_idle_i(dir_idle),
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
        .maint_col_i(maint_col), .maint_extra_i(maint_extra), .maint_busy_i(maint_busy),
        .bank_act_ready_i(act_rdy), .bank_rdwr_ready_i(rdwr_rdy), .bank_pre_ready_i(pre_rdy),
        .bank_act_ready_la_i(act_la), .bank_rdwr_ready_la_i(rdwr_la), .bank_pre_ready_la_i(pre_la), .bank_row_active_i(row_active),
        .tfaw_ok_i(tfaw_ok), .trrd_ok_i(trrd_ok), .twtr_ok_i(twtr_ok), .trtw_ok_i(trtw_ok),
        .t_ccd_i(t_ccd), .t_rcd_i(t_rcd), .t_rp_i(t_rp), .t_wr_i(t_wr), .t_rtp_i(t_rtp), .dir_batch_max_i(dir_batch_max),
        .rd_prio_en_i(1'b0), .wr_starve_i(12'd512), .wr_burst_i(8'd128),
        .evt_act_o(evt_act), .evt_rd_o(evt_rd), .evt_wr_o(evt_wr), .evt_pre_o(evt_pre), .evt_ap_o(evt_ap),
        .evt_rank_o(evt_rank), .evt_bank_o(evt_bank), .evt_row_o(evt_row),
        .cmd_valid_o(cmd_valid), .cmd_timeout_pre_o(cmd_timeout_pre), .cmd_ready_i(cmd_ready), .cmd_op_o(cmd_op),
        .cmd_rank_o(cmd_rank), .cmd_bank_o(cmd_bank), .cmd_row_o(cmd_row), .cmd_col_o(cmd_col), .cmd_ap_o(cmd_ap), .cmd_extra_o(cmd_extra),
        .row2_act_o(row2_act), .row2_pre_o(row2_pre), .row2_bank_o(row2_bank), .row2_row_o(row2_row),
        .stall_bp_o(), .stall_refresh_o(), .stall_turnaround_o(), .stall_tccd_o(),
        .stall_actlimit_o(), .stall_banktimer_o(), .stall_noreq_o(), .stall_zq_o(),
        .dbg_dir_flip_o(dir_flip), .dbg_dir_o(dir), .dbg_dir_cause_o(dir_cause), .dbg_dir_batch_o(dir_batch)
    );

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
