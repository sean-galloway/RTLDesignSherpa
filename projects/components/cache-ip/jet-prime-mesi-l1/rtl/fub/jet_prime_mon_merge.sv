// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: jet_prime_mon_merge
// Purpose:
//   Merges jet_prime_top's MonBus clients (the l1_monlite core observer,
//   the fabric plane's transport observers and the J7 jet_prime_monlite)
//   onto the top's single MonBus port at one packet a cycle, round-robin,
//   with no idle cycle between grants.
//
// Documentation: projects/components/cache-ip/jet-prime-mesi-l1/docs/delta/07_observer_path.md
// Subsystem: jet-prime
//
// Author: sean galloway
// Created: 2026-12-05

`timescale 1ns / 1ps

`include "reset_defs.svh"

//==============================================================================
// Module: jet_prime_mon_merge
//==============================================================================
// Description:
//   Why not monbus_arbiter: its arbiter runs in grant-acknowledge mode, and
//   a grant whose client has no other requester beside it is dropped for a
//   cycle before the next grant, so a client alone on the arbiter gets one
//   packet every two cycles. On the reference rig (cache 0, r128k_we64,
//   depth 16) the arbiter sat idle with a request waiting in 13,718 of
//   125,093 cycles while the observers waited on it in 35,426 client-cycles,
//   and the observers lost 5,646 events.
//
//   Intake: each client lands in its own two-deep gaxi_skid_buffer, and
//   in_ready[i] is that skid's registered wr_ready. A client's ready
//   therefore depends on no other client's valid and on nothing outside
//   the merge: no combinational path runs from one observer's output
//   register through the pick and back into another observer (or itself).
//   Two entries keep one packet a cycle per client.
//
//   Pick: among the skids' heads, whenever the output register is empty or
//   being taken (w_load). Round-robin from the client after the last one
//   granted: with r_last = k, the priority order is k+1, k+2, ...,
//   k+CLIENTS-1, k (indices mod CLIENTS) -- a ROTATION of the order, not a
//   reflection. Checked at a non-symmetric input in
//   formal/jet-prime/jet_prime_mon_merge (ap_rr_bound: a waiting client is
//   passed over at most CLIENTS-1 times). A grant is made in every cycle a
//   head is waiting and the output can load: no idle grant.
//
//   Output: a register (valid, packet, timestamp). The consumer's
//   mon_ready reaches only w_load and the skids' read side, both inside
//   this block.
//
//------------------------------------------------------------------------------
// Parameters:
//------------------------------------------------------------------------------
//   CLIENTS:
//     Description: number of MonBus clients, 2..8
//     Type: int
//
//------------------------------------------------------------------------------
// Notes:
//   - Valid/ready on both sides; a client's packet and timestamp are held
//     while it is valid and not taken (the observers' output registers).
//
//------------------------------------------------------------------------------
// Related Modules:
//   - Instantiated by: jet_prime_top, jet_prime_ace_top
//   - Intake: gaxi_skid_buffer gen_in[i].u_in (DEPTH 2) per client
//   - Package: ocelus_common_pkg
//
//------------------------------------------------------------------------------
// Test:
//   Formal: formal/jet-prime/jet_prime_mon_merge
//   System: projects/fpga-systems/Genesys2/cache-ip/ref/dv/tests/test_ref_harness_axil.py
//     (observer_exact_test)
//
//==============================================================================

module jet_prime_mon_merge
    import ocelus_common_pkg::*;
#(
    parameter int  CLIENTS = 3,
    localparam int CW      = $clog2(CLIENTS)
)(
    input  logic                aclk,
    input  logic                aresetn,

    input  logic                in_valid     [CLIENTS],
    output logic                in_ready     [CLIENTS],
    input  monitor_packet_t     in_packet    [CLIENTS],
    input  monbus_timestamp_t   in_timestamp [CLIENTS],

    output logic                mon_valid,
    input  logic                mon_ready,
    output monitor_packet_t     mon_packet,
    output monbus_timestamp_t   mon_timestamp
);

    initial begin
        if (CLIENTS < 2 || CLIENTS > 8)
            $error("jet_prime_mon_merge: CLIENTS must be 2..8");
    end

    localparam int SW = MONBUS_PKT_WIDTH + MONBUS_TS_WIDTH;

    logic               w_h_valid [CLIENTS];   // skid heads
    logic               w_h_ready [CLIENTS];
    logic [SW-1:0]      w_h_data  [CLIENTS];

    logic [CW-1:0]      r_last;
    logic               r_out_valid;
    logic [SW-1:0]      r_out_data;
    logic               w_load;
    logic               w_any;
    logic [CW-1:0]      w_pick;
    logic [CW:0]        w_idx;

    // ------------------------------------------------------------------
    // Per-client intake skids: in_ready is a flop of the client's own skid
    // ------------------------------------------------------------------
    for (genvar i = 0; i < CLIENTS; i++) begin : gen_in
        gaxi_skid_buffer #(
            .DATA_WIDTH (SW),
            .DEPTH      (2)
        ) u_in (
            .axi_aclk    (aclk),
            .axi_aresetn (aresetn),
            .wr_valid    (in_valid[i]),
            .wr_ready    (in_ready[i]),
            .wr_data     ({in_timestamp[i], in_packet[i]}),
            .rd_valid    (w_h_valid[i]),
            .rd_ready    (w_h_ready[i]),
            .rd_data     (w_h_data[i]),
            /* verilator lint_off PINCONNECTEMPTY */
            .count       (),
            .rd_count    ()
            /* verilator lint_on PINCONNECTEMPTY */
        );
    end

    assign w_load = ~r_out_valid | mon_ready;

    // round-robin over the heads: scan offsets CLIENTS..1 so the smallest
    // offset after r_last that is valid is assigned last and wins
    // (rotation by r_last+1). The index r_last + off wraps by one
    // subtraction (r_last < CLIENTS, off <= CLIENTS), not a modulo.
    always_comb begin
        w_any  = 1'b0;
        w_pick = r_last;
        w_idx  = '0;
        for (int off = CLIENTS; off >= 1; off--) begin
            w_idx = (CW+1)'(r_last) + (CW+1)'(off);
            if (w_idx >= (CW+1)'(CLIENTS)) begin
                w_idx = w_idx - (CW+1)'(CLIENTS);
            end
            if (w_h_valid[w_idx[CW-1:0]]) begin
                w_any  = 1'b1;
                w_pick = w_idx[CW-1:0];
            end
        end
    end

    always_comb begin
        for (int i = 0; i < CLIENTS; i++) begin
            w_h_ready[i] = w_load & w_any & (w_pick == CW'(i));
        end
    end

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_last      <= CW'(CLIENTS - 1);
            r_out_valid <= 1'b0;
        end else if (w_load) begin
            r_out_valid <= w_any;
            if (w_any) begin
                r_last <= w_pick;
            end
        end
    )

    // output payload: loaded only with a beat
    always_ff @(posedge aclk) begin
        if (w_load & w_any) begin
            r_out_data <= w_h_data[w_pick];
        end
    end

    assign mon_valid     = r_out_valid;
    assign mon_packet    = r_out_data[MONBUS_PKT_WIDTH-1:0];
    assign mon_timestamp = r_out_data[SW-1:MONBUS_PKT_WIDTH];

endmodule : jet_prime_mon_merge
