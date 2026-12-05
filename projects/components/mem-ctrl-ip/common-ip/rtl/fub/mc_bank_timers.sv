// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_bank_timers
// Purpose: Per-(rank,bank) JEDEC "safe" timing for the command scheduler. Thin
//          aggregator: it stamps ONE `mc_bank_timer` per (rank,bank) and fans the
//          scheduler's command-event strobes (evt_*) to the addressed instance
//          as preset strobes. Each mc_bank_timer is FSM-free (preset/decrement
//          countdown timers + a row-open register); the per-command `safe_*`
//          are combinational off those single-stage timers, so the readiness the
//          arbiter reads reflects the just-issued command one cycle later with no
//          multi-stage lag. (The old design double-registered readiness behind a
//          3-state FSM, which let REF/columns slip into stale bank state.)
//
//          tCCD/tWTR/tRTW/tFAW/tRRD turnaround stays global (pumice_global_timers),
//          ANDed by the arbiter. Auto-precharge (RDA/WRA) is handled inside
//          mc_bank_timer via a single r_ap_pending bit.
//
//          Timer width and the out-of-range guard: see the TW parameter and
//          g_ovf_guard (memory-controllers ISSUE-010). A timing CSR above the
//          narrow timers' range is never enforced shorter than programmed; it
//          costs throughput (every bank waits out the longest window after
//          every command), never a JEDEC window.
//
// Documentation: docs/uarch/PUMICE_AXI4_IFC_UARCH.md (scheduler plane)
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_bank_timers
    import mc_common_pkg::*;
#(
    parameter int NUM_RANKS = 1,
    parameter int NUM_BANKS = 8,
    parameter int ROW_WIDTH = 14,
    parameter int RKW = (NUM_RANKS > 1) ? $clog2(NUM_RANKS) : 1,
    parameter int BKW = $clog2(NUM_BANKS),
    parameter int BANK_LA = 0,  // advisory lookahead depth handed to mc_bank_timer
    // Per-bank timer width. The timing CSRs are 8 bits. TW = 8 holds every
    // CSR value. A narrower TW (granite and gabbro build 5: DDR2/DDR3 bank
    // windows at <= 100 MHz fit, tRC 60 ns = 6 cycles) is SAFE FOR EVERY CSR
    // VALUE, not only the ones that fit: a value above 2^TW - 1 arms the
    // out-of-range guard (g_ovf_guard), which holds every bank not-ready long
    // enough to cover any window (memory-controllers ISSUE-010). Before the
    // guard a narrow timer saturated the value, so a programmed 40 was
    // enforced as 31: the window SHORTER than asked, unsafe at the DRAM. In
    // range the guard never arms and the block is cycle-identical to TW = 8.
    parameter int TW      = 8,
    parameter bit BANK_LA_AP = 1'b0, // extrapolate the AP self-close into safe_act_la (mc_bank_timer LA_AP)
    // 1 = each bank's counters load one register after the evt_* strobe
    // (mc_bank_timer SET_LAG): the fire cone drives one flop per bank here
    // and nothing behind it; the readiness outputs stay exact.
    parameter bit EVT_REG    = 1'b0
) (
    input  logic                       aclk,
    input  logic                       aresetn,

    input  logic [7:0]                 t_rcd_i,
    input  logic [7:0]                 t_rp_i,
    input  logic [7:0]                 t_ras_i,
    input  logic [7:0]                 t_rc_i,
    input  logic [7:0]                 t_wr_i,    // WR cmd -> earliest PRE (incl WL+BL/2)
    input  logic [7:0]                 t_rtp_i,   // RD cmd -> earliest PRE
    // The tRP the auto-precharge self-close reloads, per column path (granite
    // TIMINGS_RP_AP; memory-controllers MC-020 decision 2). A controller
    // without the fields ties both to t_rp_i: the behaviour before them.
    input  logic [7:0]                 t_rp_ap_rd_i,   // self-close after an RDA -> ACT
    input  logic [7:0]                 t_rp_ap_wr_i,   // self-close after a WRA -> ACT

    // ----- bank-event strobes from the arbiter -----
    input  logic                       evt_act_i,
    input  logic                       evt_rd_i,
    input  logic                       evt_wr_i,
    input  logic                       evt_pre_i,
    input  logic                       evt_ap_i,   // auto-precharge (with RD/WR)
    input  logic [RKW-1:0]             evt_rank_i,
    input  logic [BKW-1:0]             evt_bank_i,
    input  logic [ROW_WIDTH-1:0]       evt_row_i,
    // Second event set: the scheduler's DUAL_ISSUE row lane (ACT / PRE only),
    // always to a different bank than evt_* in the same cycle. Tie to 0
    // without it.
    input  logic                       evt2_act_i,
    input  logic                       evt2_pre_i,
    input  logic [BKW-1:0]             evt2_bank_i,
    input  logic [ROW_WIDTH-1:0]       evt2_row_i,

    // ----- per-bank readiness to the arbiter (combinational, single-stage) -----
    // advisory lookahead twins (see mc_bank_timer.sv); BANK_LA=0 == the live set
    output logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_act_ready_la_o,
    output logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_rdwr_ready_la_o,
    output logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_pre_ready_la_o,

    output logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_act_ready_o,
    output logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_rdwr_ready_o,
    output logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_pre_ready_o,
    output logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_row_active_o,
    output logic [NUM_RANKS-1:0][NUM_BANKS-1:0][ROW_WIDTH-1:0]  bank_open_row_o,
    output bank_state_e [NUM_RANKS-1:0][NUM_BANKS-1:0]          bank_state_o,

    // ----- observability -----
    output logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 obs_act_cnt_nz_o,
    output logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 obs_preblk_nz_o,
    output logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 obs_ras_nz_o,
    output logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 obs_ap_pending_o
);

    // 8-bit CSR timings -> TW-bit timer loads, saturating (TW < 8 only). A
    // saturated load is NOT the enforced window: g_ovf_guard below covers it.
    logic [TW-1:0] w_t_rcd, w_t_rp, w_t_ras, w_t_rc, w_t_wr, w_t_rtp, w_t_rp_ap_rd, w_t_rp_ap_wr;
    function automatic logic [TW-1:0] sat_tw(input logic [7:0] t);
        if (TW >= 8)        return TW'(t);
        else if (|(t >> TW)) return {TW{1'b1}};
        else                 return TW'(t);
    endfunction
    assign w_t_rcd = sat_tw(t_rcd_i);
    assign w_t_rp  = sat_tw(t_rp_i);
    assign w_t_ras = sat_tw(t_ras_i);
    assign w_t_rc  = sat_tw(t_rc_i);
    assign w_t_wr  = sat_tw(t_wr_i);
    assign w_t_rtp = sat_tw(t_rtp_i);
    assign w_t_rp_ap_rd = sat_tw(t_rp_ap_rd_i);
    assign w_t_rp_ap_wr = sat_tw(t_rp_ap_wr_i);

    // ---- CSR-derived constants, computed ONCE for every bank (MC-007 row 6) ----
    // f_ld(t, d) = max(t - d, 0): the counter load that makes "safe at count
    // == 0" land exactly at C + t (see mc_bank_timer). LD is 1 live and 2 with
    // the registered event strobe (EVT_REG / SET_LAG). Registered because the
    // CSRs are static during traffic; the lag at programming time is one cycle.
    // The auto-precharge self-close reloads at D = 1 always, from its own tRP
    // per path (t_rp_ap_rd / t_rp_ap_wr).
    localparam int LD = EVT_REG ? 2 : 1;
    localparam int LA = BANK_LA;
    function automatic logic [TW-1:0] f_ld(input logic [TW-1:0] t, input int d);
        return (t <= TW'(d)) ? '0 : (t - TW'(d));
    endfunction
    logic [TW-1:0] r_ld_rcd, r_ld_ras, r_ld_rc, r_ld_rp, r_ld_rp1_rd, r_ld_rp1_wr, r_ld_rtp, r_ld_wr;
    logic [TW-1:0] r_rtp_w1, r_wr_w1, r_ras_w1, r_t_rp_ap_rd, r_t_rp_ap_wr;
    logic          r_rtp_le1, r_wr_le1, r_rcd_la, r_ras_la, r_rc_la, r_rp_la, r_rtp_la, r_wr_la;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_ld_rcd <= '0; r_ld_ras <= '0; r_ld_rc <= '0; r_ld_rp <= '0; r_ld_rp1_rd <= '0; r_ld_rp1_wr <= '0;
            r_ld_rtp <= '0; r_ld_wr <= '0; r_rtp_w1 <= '0; r_wr_w1 <= '0; r_ras_w1 <= '0;
            r_t_rp_ap_rd <= '0; r_t_rp_ap_wr <= '0;
            r_rtp_le1 <= 1'b1; r_wr_le1 <= 1'b1;
            r_rcd_la <= 1'b1; r_ras_la <= 1'b1; r_rc_la <= 1'b1; r_rp_la <= 1'b1; r_rtp_la <= 1'b1; r_wr_la <= 1'b1;
        end else begin
            r_ld_rcd  <= f_ld(w_t_rcd, LD);
            r_ld_ras  <= f_ld(w_t_ras, LD);
            r_ld_rc   <= f_ld(w_t_rc,  LD);
            r_ld_rp   <= f_ld(w_t_rp,  LD);
            r_ld_rp1_rd <= f_ld(w_t_rp_ap_rd, 1);
            r_ld_rp1_wr <= f_ld(w_t_rp_ap_wr, 1);
            r_ld_rtp  <= f_ld(w_t_rtp, LD);
            r_ld_wr   <= f_ld(w_t_wr,  LD);
            r_rtp_w1  <= f_ld(w_t_rtp, 1);
            r_wr_w1   <= f_ld(w_t_wr,  1);
            r_ras_w1  <= f_ld(w_t_ras, 1);
            r_t_rp_ap_rd <= w_t_rp_ap_rd;
            r_t_rp_ap_wr <= w_t_rp_ap_wr;
            r_rtp_le1 <= (w_t_rtp <= TW'(1));
            r_wr_le1  <= (w_t_wr  <= TW'(1));
            r_rcd_la  <= (w_t_rcd <= TW'(LA + 1));
            r_ras_la  <= (w_t_ras <= TW'(LA + 1));
            r_rc_la   <= (w_t_rc  <= TW'(LA + 1));
            r_rp_la   <= (w_t_rp  <= TW'(LA + 1));
            r_rtp_la  <= (w_t_rtp <= TW'(LA + 1));
            r_wr_la   <= (w_t_wr  <= TW'(LA + 1));
        end
    )

    // per-bank readiness as the timers compute it; the outputs are these,
    // gated by the out-of-range guard when TW < 8
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0] w_act_rdy, w_rdwr_rdy, w_pre_rdy;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0] w_act_rdy_la, w_rdwr_rdy_la, w_pre_rdy_la;

    for (genvar k = 0; k < NUM_RANKS; k++) begin : g_rank
        for (genvar b = 0; b < NUM_BANKS; b++) begin : g_bank
            // route the scheduler's command event to THIS bank only
            logic w_sel, w_sel2;
            assign w_sel  = (evt_rank_i == RKW'(k)) && (evt_bank_i == BKW'(b));
            assign w_sel2 = (k == 0) && (evt2_bank_i == BKW'(b));   // lane 2 is rank 0

            mc_bank_timer #(.ROW_WIDTH(ROW_WIDTH), .TW(TW), .LA(BANK_LA), .LA_AP(BANK_LA_AP),
                            .SET_LAG(EVT_REG), .ZF_REG(EVT_REG)) u_bt (
                .clk             (aclk),
                .rst_n           (aresetn),
                .ld_rcd_i        (r_ld_rcd),
                .ld_ras_i        (r_ld_ras),
                .ld_rc_i         (r_ld_rc),
                .ld_rp_i         (r_ld_rp),
                .ld_rp1_rd_i     (r_ld_rp1_rd),
                .ld_rp1_wr_i     (r_ld_rp1_wr),
                .ld_rtp_i        (r_ld_rtp),
                .ld_wr_i         (r_ld_wr),
                .t_rp_ap_rd_i    (r_t_rp_ap_rd),
                .t_rp_ap_wr_i    (r_t_rp_ap_wr),
                .rtp_le1_i       (r_rtp_le1),
                .wr_le1_i        (r_wr_le1),
                .rcd_la_i        (r_rcd_la),
                .ras_la_i        (r_ras_la),
                .rc_la_i         (r_rc_la),
                .rp_la_i         (r_rp_la),
                .rtp_la_i        (r_rtp_la),
                .wr_la_i         (r_wr_la),
                .rtp_w1_i        (r_rtp_w1),
                .wr_w1_i         (r_wr_w1),
                .ras_w1_i        (r_ras_w1),
                .set_act_i       ((evt_act_i && w_sel) || (evt2_act_i && w_sel2)),
                .set_rd_i        (evt_rd_i  && w_sel),
                .set_wr_i        (evt_wr_i  && w_sel),
                .set_pre_i       ((evt_pre_i && w_sel) || (evt2_pre_i && w_sel2)),
                .set_ap_i        (evt_ap_i),
                .row_i           ((evt2_act_i && w_sel2) ? evt2_row_i : evt_row_i),
                .safe_act_o      (w_act_rdy [k][b]),
                .safe_rd_o       (w_rdwr_rdy[k][b]),
                .safe_wr_o       (/* == safe_rd */),
                .safe_pre_o      (w_pre_rdy [k][b]),
                .safe_act_la_o   (w_act_rdy_la [k][b]),
                .safe_rdwr_la_o  (w_rdwr_rdy_la[k][b]),
                .safe_pre_la_o   (w_pre_rdy_la [k][b]),
                .row_valid_o     (bank_row_active_o[k][b]),
                .open_row_o      (bank_open_row_o  [k][b]),
                .state_o         (bank_state_o     [k][b]),
                .obs_rcd_nz_o    (obs_act_cnt_nz_o[k][b]),
                .obs_preblk_nz_o (obs_preblk_nz_o [k][b]),
                .obs_ras_nz_o    (obs_ras_nz_o    [k][b]),
                .obs_ap_pending_o(obs_ap_pending_o[k][b])
            );
        end
    end

    // ======================================================================
    // Out-of-range guard (memory-controllers ISSUE-010), TW < 8 only.
    // ======================================================================
    // The per-bank counters hold TW bits. When any timing CSR exceeds
    // 2^TW - 1 (r_ovf), every command arms ONE shared guard counter, and
    // while it runs every bank reads not-ready (live and lookahead). The
    // guard covers the longest window any command can start:
    //   - an explicit window (tRCD, tRAS, tRC, tRP, tRTP, tWR) <= max(t);
    //   - the auto-precharge chain RDA/WRA -> ACT, max(recovery, the rest
    //     of tRAS) + tRP_AP <= 2 x max(t).
    // With G = 2 x max(t), the next command to ANY bank is sampled at least
    // G + 1 edges after the last one, which is >= every window that command
    // (or any earlier one) started. The per-bank timers keep running
    // (saturated); the guard only ever withholds readiness, so nothing is
    // enforced SHORTER than programmed. In range r_ovf is 0, the guard never
    // loads, and the outputs are the timers' own: cycle-identical to TW = 8.
    //
    // The cost is throughput, by design: an out-of-range configuration
    // serialises the controller (one command per ~2 x max(t) cycles). It is
    // the safe answer for a slow part or a fast clock beyond what the build
    // was sized for; the answer for performance there is a wider TW.
    //
    // Timing: the guard loads from a REGISTERED any-event bit (r_evt_q, one
    // endpoint on the scheduler's fire cone, like EVT_REG's lag), and the
    // block is two flops ORed into each readiness output. These flops sit in
    // this generate scope, NOT directly in u_bank_timers: the board XDCs
    // false-path u_bank_timers/r_*_reg (the static CSR derivatives above),
    // and r_evt_q / r_guard / r_blk* are live state that must stay timed.
    if (TW < 8) begin : g_ovf_guard
        localparam int GW = 9;                  // G <= 2 x 255 = 510
        logic [7:0] w_tmax;                     // max over the eight CSRs
        always_comb begin
            w_tmax = t_rcd_i;
            if (t_rp_i       > w_tmax) w_tmax = t_rp_i;
            if (t_ras_i      > w_tmax) w_tmax = t_ras_i;
            if (t_rc_i       > w_tmax) w_tmax = t_rc_i;
            if (t_wr_i       > w_tmax) w_tmax = t_wr_i;
            if (t_rtp_i      > w_tmax) w_tmax = t_rtp_i;
            if (t_rp_ap_rd_i > w_tmax) w_tmax = t_rp_ap_rd_i;
            if (t_rp_ap_wr_i > w_tmax) w_tmax = t_rp_ap_wr_i;
        end
        logic w_evt_any;
        assign w_evt_any = evt_act_i || evt_rd_i || evt_wr_i || evt_pre_i
                        || evt2_act_i || evt2_pre_i;

        // r_ovf / r_ovf_ld: the CSR side, registered once (static in traffic).
        // r_evt_q: a command was sampled at the last edge E (armed only).
        // r_guard: loads G - 1 at E + 1 and counts down, so the hold covers
        //          the cycles after edges E .. E + G - 1 (next command E + G + 1
        //          at the earliest; readiness reads 1 after edge E + G).
        // r_blk / r_blk_la: registered from the NEXT guard value, so each
        //          output stays one LUT from flops (live: guard != 0;
        //          lookahead: guard > BANK_LA, not zero within BANK_LA cycles).
        logic          r_ovf, r_evt_q, r_blk, r_blk_la;
        logic [GW-1:0] r_ovf_ld, r_guard, w_guard_nxt;
        assign w_guard_nxt = r_evt_q         ? r_ovf_ld
                           : (r_guard != '0) ? (r_guard - 1'b1)
                           :                   '0;
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                r_ovf    <= 1'b0;
                r_ovf_ld <= '0;
                r_evt_q  <= 1'b0;
                r_guard  <= '0;
                r_blk    <= 1'b0;
                r_blk_la <= 1'b0;
            end else begin
                r_ovf    <= (w_tmax > 8'((1 << TW) - 1));
                r_ovf_ld <= {1'b0, w_tmax} + {1'b0, w_tmax} - GW'(1);   // G - 1
                r_evt_q  <= r_ovf && w_evt_any;
                r_guard  <= w_guard_nxt;
                r_blk    <= (w_guard_nxt != '0);
                r_blk_la <= (w_guard_nxt > GW'(BANK_LA));
            end
        )
        // r_evt_q covers the cycle after the command itself (the guard loads
        // one edge later); G - 1 >= 63 > BANK_LA whenever r_ovf is set, so it
        // holds the lookahead there, where it is needed: without it every
        // OTHER bank's _la would read ready for one cycle under a fresh guard.
        // In the live hold it is redundant -- the commanded bank's own timer
        // already holds that cycle and older windows are under the previous
        // load (formal/mc_common/mc_bank_timers: the mutation dropping it
        // passes bound_bmc) -- and is kept so both holds are one shape.
        logic w_hold, w_hold_la;
        assign w_hold    = r_evt_q || r_blk;
        assign w_hold_la = r_evt_q || r_blk_la;
        assign bank_act_ready_o     = w_act_rdy     & {(NUM_RANKS*NUM_BANKS){!w_hold}};
        assign bank_rdwr_ready_o    = w_rdwr_rdy    & {(NUM_RANKS*NUM_BANKS){!w_hold}};
        assign bank_pre_ready_o     = w_pre_rdy     & {(NUM_RANKS*NUM_BANKS){!w_hold}};
        assign bank_act_ready_la_o  = w_act_rdy_la  & {(NUM_RANKS*NUM_BANKS){!w_hold_la}};
        assign bank_rdwr_ready_la_o = w_rdwr_rdy_la & {(NUM_RANKS*NUM_BANKS){!w_hold_la}};
        assign bank_pre_ready_la_o  = w_pre_rdy_la  & {(NUM_RANKS*NUM_BANKS){!w_hold_la}};
    end else begin : g_no_guard
        // TW >= 8 holds every CSR value: the timers' readiness is the output.
        assign bank_act_ready_o     = w_act_rdy;
        assign bank_rdwr_ready_o    = w_rdwr_rdy;
        assign bank_pre_ready_o     = w_pre_rdy;
        assign bank_act_ready_la_o  = w_act_rdy_la;
        assign bank_rdwr_ready_la_o = w_rdwr_rdy_la;
        assign bank_pre_ready_la_o  = w_pre_rdy_la;
    end

endmodule : mc_bank_timers
