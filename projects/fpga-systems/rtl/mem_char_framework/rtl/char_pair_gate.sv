// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: char_pair_gate
// Purpose: Couple one read generator (refills) to one write generator
//          (victims) the way a write-back cache's victim buffer does
//
// Documentation: vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/task/active/MC-054.md
//==============================================================================
// Description:
//   memory-controllers MC-054 (the Micro Architect's ruling of 2026-12-21): a
//   board cell that behaves like the traffic basalt-wb-l2 puts on a DDR
//   controller. The free-running engines cannot: their reader and writer never
//   wait on each other. basalt's rule, which this gate imposes on the two
//   channels without touching the engines:
//
//     - every refill (AR) takes a victim slot, and the slot is held until that
//       victim's write response (B) returns;
//     - a refill waits while all cfg_depth slots are held;
//     - one copy engine moves victims out one at a time, cfg_copy cycles each,
//       starting with the oldest refill that has not been copied;
//     - a victim's AW waits until its copy is done (AW i follows AR i).
//
//   The stall is VALID gating, and it is AXI-legal with no hold state: a gate
//   lowers its allowance only on its own channel's handshake (an AR takes a
//   slot, an AW takes a copied victim). A VALID the gate has let through
//   therefore stays up until it is accepted. Everything else (B and R, W and
//   its AW ordering) passes through untouched; W of a held AW waits in the
//   unit's W-order queue as it always does.
//
//   en_i low passes both channels straight through. The counters clear on
//   clear_i (the generators' GO) and while disarmed, so each armed run starts
//   with every slot free. Armed, the two generators must run the same
//   txn_count: a refill without a victim would hold its slot for ever.
//
// Parameters:
//   - CNTW: counter width; must hold cfg_depth plus the copies in flight
//     (refills are bounded by cfg_depth, so 5 bits cover depth <= 15).
//==============================================================================
`timescale 1ns / 1ps
`include "reset_defs.svh"

module char_pair_gate #(
    parameter int CNTW = 5
) (
    input  logic       clk,
    input  logic       rst_n,

    input  logic       en_i,
    input  logic [3:0] depth_i,
    input  logic [7:0] copy_i,
    input  logic       clear_i,

    // refill reader's AR, engine side in, merge side out
    input  logic       ar_valid_i,
    output logic       ar_ready_o,
    output logic       ar_valid_o,
    input  logic       ar_ready_i,

    // victim writer's AW, engine side in, merge side out
    input  logic       aw_valid_i,
    output logic       aw_ready_o,
    output logic       aw_valid_o,
    input  logic       aw_ready_i,

    // victim writer's B (observed only)
    input  logic       b_hs_i
);

    logic [CNTW-1:0] r_slots;     // refills whose victim's B has not returned
    logic [CNTW-1:0] r_to_copy;   // refills whose victim is not copied yet
    logic [CNTW-1:0] r_copied;    // copied victims whose AW has not issued
    logic [7:0]      r_copy_cnt;  // cycles spent on the current copy

    logic w_ar_allow, w_aw_allow, w_ar_hs, w_aw_hs, w_copy_done, w_clear;

    assign w_clear    = clear_i || !en_i;
    assign w_ar_allow = !en_i || (r_slots < CNTW'(depth_i));
    assign w_aw_allow = !en_i || (r_copied != '0);

    assign ar_valid_o = ar_valid_i && w_ar_allow;
    assign ar_ready_o = ar_ready_i && w_ar_allow;
    assign aw_valid_o = aw_valid_i && w_aw_allow;
    assign aw_ready_o = aw_ready_i && w_aw_allow;

    assign w_ar_hs     = ar_valid_o && ar_ready_i;
    assign w_aw_hs     = aw_valid_o && aw_ready_i;
    assign w_copy_done = (r_to_copy != '0) && (r_copy_cnt >= copy_i);

    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_slots    <= '0;
            r_to_copy  <= '0;
            r_copied   <= '0;
            r_copy_cnt <= '0;
        end else if (w_clear) begin
            r_slots    <= '0;
            r_to_copy  <= '0;
            r_copied   <= '0;
            r_copy_cnt <= '0;
        end else begin
            r_slots    <= r_slots + CNTW'(w_ar_hs) - CNTW'(b_hs_i);
            r_to_copy  <= r_to_copy + CNTW'(w_ar_hs) - CNTW'(w_copy_done);
            r_copied   <= r_copied + CNTW'(w_copy_done) - CNTW'(w_aw_hs);
            r_copy_cnt <= (w_copy_done || (r_to_copy == '0)) ? '0 : r_copy_cnt + 8'd1;
        end
    )

`ifdef FORMAL
    // The gate never withdraws a VALID it let through (AXI A3.2.1).
    logic r_past_valid;
    initial r_past_valid = 1'b0;
    always_ff @(posedge clk) r_past_valid <= 1'b1;
    always_ff @(posedge clk) begin
        if (r_past_valid && rst_n && $past(rst_n) && !$past(w_clear)) begin
            if ($past(ar_valid_o && !ar_ready_i) && ar_valid_i) assert (ar_valid_o);
            if ($past(aw_valid_o && !aw_ready_i) && aw_valid_i) assert (aw_valid_o);
        end
    end
`endif

endmodule : char_pair_gate
