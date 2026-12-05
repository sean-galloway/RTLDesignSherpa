// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// memory-controllers ISSUE-010: a narrow mc_bank_timers (TW < 8, granite and
// gabbro build 5) never enforces a window SHORTER than the CSR asks.
//
// Two instances on the same inputs: the narrow build (TW) and the reference
// at the CSR width (TW = 8, every value held, no guard). The reference's
// readiness is the programmed windows exactly, so
//
//   a_*_never_early   narrow ready -> reference ready, per bank, every cycle
//                     (live outputs: what the scheduler's fire stage reads)
//
// for every CSR value 0..255 (anyconst, static as the board contract says)
// and any command sequence the environment pushes (anyseq strobes, not gated
// by readiness: stronger than the scheduler needs). Before the fix the
// narrow build saturated 40 to 31 and read ready nine cycles early.
//
// task inrange: every CSR fits the narrow timers (<= 2^TW - 1); then the
// guard never arms and the two builds are IDENTICAL on every output,
// live and lookahead (the "cycle-identical to TW = 8" claim).
`timescale 1ns / 1ps
module formal_bank_timers_bound #(
    parameter int NUM_BANKS = 2,
    parameter int ROW_WIDTH = 2,
    parameter int BANK_LA   = 2,
    parameter bit EVT_REG   = 1'b1,
    parameter int TW        = 5,
    parameter bit INRANGE   = 1'b0
) (
    input logic clk,
    input logic rst_n
);
    localparam int BKW = (NUM_BANKS > 1) ? $clog2(NUM_BANKS) : 1;

    (* anyconst *) reg [7:0] t_rcd, t_rp, t_ras, t_rc, t_wr, t_rtp, t_rp_ap_rd, t_rp_ap_wr;
    (* anyseq *) reg evt_act, evt_rd, evt_wr, evt_pre, evt_ap, evt2_act, evt2_pre;
    (* anyseq *) reg [BKW-1:0] evt_bank, evt2_bank;
    (* anyseq *) reg [ROW_WIDTH-1:0] evt_row, evt2_row;

    // one command per lane per cycle; the row lane (ACT / PRE) never shares
    // a bank with the main lane's command in the same cycle (plane contract).
    // No command until the CSR derivatives have registered (f_cfg_done): the
    // CSRs are programmed before traffic, and the block registers what it
    // derives from them (the per-bank loads and the guard's r_ovf alike) one
    // cycle later. Without this the first BMC counterexample was a PRE in the
    // first cycle after reset, before r_ovf could see the CSR.
    reg [7:0] f_past_valid = 0;
    wire f_cfg_done = rst_n && (f_past_valid >= 4);
    always @(*) begin
        if (!f_cfg_done)
            assume (!(evt_act || evt_rd || evt_wr || evt_pre || evt2_act || evt2_pre));
        assume ($countones({evt_act, evt_rd, evt_wr, evt_pre}) <= 1);
        assume (!(evt2_act && evt2_pre));
        if ((evt2_act || evt2_pre) && (evt_act || evt_rd || evt_wr || evt_pre))
            assume (evt2_bank != evt_bank);
    end
    localparam [7:0] TMAX = 8'((1 << TW) - 1);
    always @(*) if (INRANGE)
        assume (t_rcd <= TMAX && t_rp <= TMAX && t_ras <= TMAX && t_rc <= TMAX &&
                t_wr  <= TMAX && t_rtp <= TMAX && t_rp_ap_rd <= TMAX && t_rp_ap_wr <= TMAX);

    wire [NUM_BANKS-1:0] n_act, n_rdwr, n_pre, n_act_la, n_rdwr_la, n_pre_la, n_rv;
    wire [NUM_BANKS-1:0] r_act, r_rdwr, r_pre, r_act_la, r_rdwr_la, r_pre_la, r_rv;
    wire [NUM_BANKS*ROW_WIDTH-1:0] n_row, r_row;

`define FBT_INST(NAME, WIDTH, P) \
    mc_bank_timers #(.NUM_RANKS(1), .NUM_BANKS(NUM_BANKS), .ROW_WIDTH(ROW_WIDTH), \
                     .BANK_LA(BANK_LA), .BANK_LA_AP(1'b1), .TW(WIDTH), .EVT_REG(EVT_REG)) NAME ( \
        .aclk(clk), .aresetn(rst_n), \
        .t_rcd_i(t_rcd), .t_rp_i(t_rp), .t_ras_i(t_ras), .t_rc_i(t_rc), \
        .t_wr_i(t_wr), .t_rtp_i(t_rtp), .t_rp_ap_rd_i(t_rp_ap_rd), .t_rp_ap_wr_i(t_rp_ap_wr), \
        .evt_act_i(evt_act), .evt_rd_i(evt_rd), .evt_wr_i(evt_wr), .evt_pre_i(evt_pre), \
        .evt_ap_i(evt_ap), .evt_rank_i(1'b0), .evt_bank_i(evt_bank), .evt_row_i(evt_row), \
        .evt2_act_i(evt2_act), .evt2_pre_i(evt2_pre), .evt2_bank_i(evt2_bank), .evt2_row_i(evt2_row), \
        .bank_act_ready_la_o(P``act_la), .bank_rdwr_ready_la_o(P``rdwr_la), .bank_pre_ready_la_o(P``pre_la), \
        .bank_act_ready_o(P``act), .bank_rdwr_ready_o(P``rdwr), .bank_pre_ready_o(P``pre), \
        .bank_row_active_o(P``rv), .bank_open_row_o(P``row), .bank_state_o(), \
        .obs_act_cnt_nz_o(), .obs_preblk_nz_o(), .obs_ras_nz_o(), .obs_ap_pending_o() \
    );
    `FBT_INST(u_narrow, TW, n_)
    `FBT_INST(u_ref,    8,  r_)
`undef FBT_INST

    always @(posedge clk) f_past_valid <= f_past_valid + (f_past_valid < 8'hFF);
    initial assume (!rst_n);
    always @(posedge clk) if (f_past_valid >= 2) assume (rst_n);

    // compare once the CSR derivatives are registered (see f_cfg_done)
    wire f_live = f_cfg_done;

    always @(posedge clk) if (f_live) begin
        a_act_never_early:  assert ((n_act  & ~r_act)  == '0);
        a_rdwr_never_early: assert ((n_rdwr & ~r_rdwr) == '0);
        a_pre_never_early:  assert ((n_pre  & ~r_pre)  == '0);
        // Out of range the narrow row image may close an auto-precharged row
        // EARLIER than the reference (its saturated recovery counters fire
        // the self-close sooner); that only withholds readiness, which the
        // three asserts above cover. In range the images are identical.
        if (INRANGE) begin
            a_row_same:     assert (n_rv == r_rv && n_row == r_row);
            a_act_same:     assert (n_act     == r_act);
            a_rdwr_same:    assert (n_rdwr    == r_rdwr);
            a_pre_same:     assert (n_pre     == r_pre);
            a_act_la_same:  assert (n_act_la  == r_act_la);
            a_rdwr_la_same: assert (n_rdwr_la == r_rdwr_la);
            a_pre_la_same:  assert (n_pre_la  == r_pre_la);
        end
    end

    // not vacuous: with an out-of-range CSR the narrow bank goes ready again
    // after the command that armed the guard (the guard releases), on the
    // column path after an ACT and on the self-close path after an RDA
    reg f_act0, f_rda0;
    always @(posedge clk) begin
        if (!f_live) begin
            f_act0 <= 1'b0;
            f_rda0 <= 1'b0;
        end else begin
            // legal commands only: issued while the narrow bank was ready
            if (evt_act && evt_bank == '0 && n_act[0])          f_act0 <= 1'b1;
            if (evt_rd && evt_ap && evt_bank == '0 && n_rdwr[0]) f_rda0 <= 1'b1;
        end
    end
    generate if (INRANGE) begin : g_cov_in
        always @(posedge clk) if (f_live)
            c_inrange_la: cover (n_act_la[0] && !n_act[0]);
    end else begin : g_cov_ovf
        always @(posedge clk) if (f_live) begin
            c_ovf_col:  cover (t_rcd > TMAX && f_act0 && n_rdwr[0]);
            c_ovf_ap:   cover (t_rp_ap_rd > TMAX && f_rda0 && n_act[0]);
        end
    end endgenerate
endmodule
