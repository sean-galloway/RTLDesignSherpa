// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_row_lane
// Purpose: The DUAL_ISSUE row lane, shared by both scheduler pick cores
//          (mc_cmd_arb_frfcfs, pumice; mc_cmd_arb_bank, granite). On a DFI 1:2
//          word the main lane carries a column on its phase; this lane puts a
//          demand ACT or PRE to ANOTHER bank on DFI_PHASE.row_phase beside it,
//          one row command per word (memory-controllers MC-014, pumice
//          TASK-047, MC-028).
//
//          Four stages:
//            candidates  per (bank, direction) pair, from the core's REGISTERED
//                        requests: a demand ACT or PRE whose bank has no column
//                        pending in either direction; a PRE only in the riding
//                        column's direction (ride_wr_i), and with ACT_SAME_DIR
//                        an ACT too
//            pick        ACT before PRE, then the age tie-break and the rotor
//                        (aged_i, below_i; a core with neither ties them low
//                        and gets the lowest pair)
//            register    {vld, pair, class}: HOLD keeps it, an update loads
//                        this cycle's pick, otherwise it is dropped
//            fire        the live bank state and timers, the core's own terms
//                        (core_ok_i, core_fire_i). A blocked command HOLDS
//                        while the core still wants it (core_ok_i, and no
//                        refresh busy for an ACT) and its bank is in the
//                        state it needs (closed or closing_i for an ACT, open
//                        for a PRE); otherwise it is dropped and re-picked
//
//          The row address is the core's: one core latches it with the pick,
//          the other looks it up at the fire (its bank head can move while the
//          lane holds). MC-028 step A (2026-11-28) moved the two cores' copies
//          here unchanged; step B settled every rule the copies disagreed on
//          by measurement on both perf proxies. ACT_SAME_DIR is the one that
//          stayed apart (see the parameter).
//
// Parameters:
//   - NUM_BANKS:    banks; pairs are NPAIR = 2 * NUM_BANKS, pair p = {bank, is_wr}
//   - ACT_SAME_DIR: 1 = an ACT only in ride_wr_i's direction (pumice); 0 =
//                   either (granite). Measured both ways on both cores
//                   (MC-028, 2026-11-28): the FR-FCFS core's 8-entry pool
//                   cannot see the other direction's coming stream, so an
//                   ACT for it opens a row it closes again (mixed -20.8 %,
//                   PRE +59 %); the bank core's queues do see it, and gating
//                   costs it the batch flip's open row (mixed -4.8 %). The
//                   PRE rule is common: either direction cost the FR-FCFS core
//                   1.8 % mixed and the bank core nothing.
// Notes:
//   - Everything into the candidate and pick stages must be registers (both
//     cores' timing rested on that; the pick reads none of the main select).
//   - The fire stage never drives en_i into fire: a core that wants the
//     runtime enable in the gate puts it in core_ok_i.
//   - No assertions here; properties live in formal/mc_common.
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_row_lane #(
    parameter int NUM_BANKS    = 8,
    parameter bit ACT_SAME_DIR = 1'b0,
    localparam int NPAIR = 2*NUM_BANKS,
    localparam int PAIRW = (NPAIR > 1) ? $clog2(NPAIR) : 1,
    localparam int BKW   = (NUM_BANKS > 1) ? $clog2(NUM_BANKS) : 1
) (
    input  logic                  aclk,
    input  logic                  aresetn,

    // runtime enable (DUAL_ISSUE && dual_issue_en_i); gates the ride flags
    input  logic                  en_i,

    // ---- candidates (registers only) --------------------------------------
    input  logic [NPAIR-1:0]      act_req_i,    // demand ACT request
    input  logic [NPAIR-1:0]      pre_req_i,    // demand PRE request
    input  logic [NPAIR-1:0]      col_pend_i,   // a column is pending on the pair
    input  logic                  ride_wr_i,    // the riding column's direction

    // ---- pick --------------------------------------------------------------
    input  logic                  load_en_i,    // the core lets the lane load this cycle
    input  logic [NPAIR-1:0]      aged_i,       // the pair's head is past its age threshold
    input  logic [NPAIR-1:0]      below_i,      // pairs below the rotor

    // ---- register ----------------------------------------------------------
    input  logic                  upd_i,        // load (else drop) when not holding

    // ---- fire (live) -------------------------------------------------------
    input  logic [NUM_BANKS-1:0]  bank_row_active_i,
    input  logic [NUM_BANKS-1:0]  bank_act_ready_i,
    input  logic [NUM_BANKS-1:0]  bank_pre_ready_i,
    input  logic [NUM_BANKS-1:0]  closing_i,    // closing: a held ACT may wait for it
    input  logic                  tfaw_ok_i,
    input  logic                  trrd_ok_i,
    input  logic                  rfc_busy_i,
    input  logic                  core_ok_i,    // the core's gate terms (both fire and hold)
    input  logic                  core_fire_i,  // the core's fire-only terms

    // ---- outputs -----------------------------------------------------------
    output logic                  ride_any_o,   // en_i && a rideable row request
    output logic                  ride_act_o,   // en_i && a rideable ACT
    output logic                  ride_pre_o,   // en_i && a rideable PRE
    output logic                  load_o,       // the register loads a pick this edge
    output logic [NPAIR-1:0]      pick_onehot_o,
    output logic [PAIRW-1:0]      pick_pair_o,
    output logic                  pick_act_o,   // the pick's class is ACT (else PRE)
    output logic                  vld_o,
    output logic [PAIRW-1:0]      pair_o,
    output logic [BKW-1:0]        bank_o,
    output logic                  act_o,        // the held class is ACT (else PRE)
    output logic                  fire_o,
    output logic                  act_fire_o,
    output logic                  pre_fire_o,
    output logic                  hold_o
);

    // ---- helpers -----------------------------------------------------------
    function automatic logic [NPAIR-1:0] lsb_onehot(input logic [NPAIR-1:0] v);
        logic [NPAIR-1:0] o;
        for (int i = 0; i < NPAIR; i++) begin
            o[i] = v[i];
            for (int j = 0; j < i; j++) o[i] = o[i] & ~v[j];
        end
        return o;
    endfunction
    function automatic logic [NPAIR-1:0] rr_onehot(input logic [NPAIR-1:0] s,
                                                   input logic [NPAIR-1:0] aged,
                                                   input logic [NPAIR-1:0] below);
        logic [NPAIR-1:0] sa, sau, su;
        sa  = s & aged;
        sau = sa & ~below;
        su  = s & ~below;
        if (|sa) return (|sau) ? lsb_onehot(sau) : lsb_onehot(sa);
        else     return (|su)  ? lsb_onehot(su)  : lsb_onehot(s);
    endfunction

    // ---- candidates --------------------------------------------------------
    // A bank with a column pending is streaming an open row: an ACT there is
    // impossible and a PRE there would close it under the column.
    logic [NUM_BANKS-1:0] w_bank_busy;
    logic [NPAIR-1:0]     w_act_cand, w_pre_cand;
    always_comb begin
        for (int b = 0; b < NUM_BANKS; b++)
            w_bank_busy[b] = col_pend_i[2*b] || col_pend_i[2*b+1];
        for (int p = 0; p < NPAIR; p++) begin
            w_act_cand[p] = act_req_i[p] && !w_bank_busy[p >> 1]
                         && (!ACT_SAME_DIR || (p[0] == ride_wr_i));
            w_pre_cand[p] = pre_req_i[p] && !w_bank_busy[p >> 1] && (p[0] == ride_wr_i);
        end
    end
    assign ride_any_o = en_i && (|(w_act_cand | w_pre_cand));
    assign ride_act_o = en_i && (|w_act_cand);
    assign ride_pre_o = en_i && (|w_pre_cand);

    // ---- pick --------------------------------------------------------------
    logic [NPAIR-1:0] w_sel;
    logic             w_pick_act;
    assign w_pick_act = |w_act_cand;
    assign w_sel      = w_pick_act ? w_act_cand : w_pre_cand;
    assign pick_onehot_o = rr_onehot(w_sel, aged_i, below_i);
    always_comb begin
        pick_pair_o = '0;
        for (int p = 0; p < NPAIR; p++) if (pick_onehot_o[p]) pick_pair_o |= PAIRW'(p);
    end
    assign pick_act_o = w_pick_act;
    assign load_o     = load_en_i && (|w_sel);

    // ---- register ----------------------------------------------------------
    // r_vld is set only by a load (a non-empty pick) or kept by a hold, so a
    // valid register always holds an ACT or a PRE.
    logic             r_vld, r_act;
    logic [PAIRW-1:0] r_pair;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_vld <= 1'b0; r_act <= 1'b0; r_pair <= '0;
        end else if (hold_o) begin
            r_vld <= 1'b1;
        end else if (upd_i) begin
            r_vld     <= load_o;
            r_pair    <= pick_pair_o;
            r_act     <= w_pick_act;
        end else begin
            r_vld <= 1'b0;
        end
    )
    assign vld_o     = r_vld;
    assign pair_o    = r_pair;
    assign bank_o    = BKW'(r_pair >> 1);
    assign act_o     = r_act;

    // ---- fire --------------------------------------------------------------
    logic w_state_ok, w_timer_ok, w_ok;
    always_comb begin
        w_state_ok = r_act ? !bank_row_active_i[bank_o] : bank_row_active_i[bank_o];
        w_timer_ok = r_act ? (bank_act_ready_i[bank_o] && tfaw_ok_i && trrd_ok_i)
                           : bank_pre_ready_i[bank_o];
        w_ok       = r_vld && w_state_ok && !(r_act && rfc_busy_i) && core_ok_i;
    end
    assign fire_o     = w_ok && w_timer_ok && core_fire_i;
    assign act_fire_o = fire_o &&  r_act;
    assign pre_fire_o = fire_o && !r_act;
    // HOLD: the core still wants the command (core_ok_i, no refresh busy for
    // an ACT) and the bank is in, or closing into, the state it needs.
    // Otherwise the register reloads: a command the core has given up on
    // (its record gone, its bank taken by the main lane) must not block the
    // lane until the bank state changes
    assign hold_o = r_vld && !fire_o && core_ok_i && !(r_act && rfc_busy_i)
                 && (r_act ? (!bank_row_active_i[bank_o] || closing_i[bank_o])
                           : bank_row_active_i[bank_o]);

endmodule : mc_row_lane
