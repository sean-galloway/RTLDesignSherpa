// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_rd_return_lanes
// Purpose: AR-order read return for a store with a FEW read queues (aplite,
//          memory-controllers MC-051): one plain FIFO ("lane") per read queue
//          in place of mc_rd_return_ring's per-slot ring.
//
//          A read queue issues its reads in order, and DRAM returns reads in
//          issue order, so the returns of ONE queue are already in AR order.
//          Only the interleave between queues has to be undone:
//            * issue FIFO: the lane of each issued burst, issue order. Its
//              head steers the returning beats into that lane's FIFO.
//            * order FIFO: the lane of each admitted burst, AR order. Its head
//              names the lane the drain reads next.
//          No read is ever held back for ordering, so the pick needs no
//          same-id or AR-order column gate (mc_cmd_arb_bank GATED_ROW), and
//          no slot is tracked by number.
//
//          Storage: one block RAM, each lane owning DEPTH bursts of it. The
//          admission credit bounds the bursts of ALL lanes to DEPTH, so no
//          lane can overflow and a return beat always has room.
//          FSM-free: pointers, one occupancy count, the 2-deep prefetch skid
//          of mc_rd_return_ring over the registered-read block RAM.
//
// Parameters:
//   - NUM_LANES: read queues (2 or more)
//   - DEPTH: DRAM bursts in flight, admission to drain (power of 2)
//   - AXI_DATA_WIDTH, AXI_BEATS_PER_BURST: beat width, beats per DRAM burst
// Notes:
//   - alloc_lane_i / issue_lane_i: the read queue of the burst. The lane of a
//     burst must be the same at both, and each lane must issue in AR order.
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_rd_return_lanes #(
    parameter int NUM_LANES           = 2,
    parameter int DEPTH               = 32,
    parameter int AXI_DATA_WIDTH      = 64,
    parameter int AXI_BEATS_PER_BURST = 4,

    parameter int DW  = AXI_DATA_WIDTH,
    parameter int LNW = (NUM_LANES > 1) ? $clog2(NUM_LANES) : 1,
    parameter int BCW = (AXI_BEATS_PER_BURST > 1) ? $clog2(AXI_BEATS_PER_BURST) : 1,
    parameter int OCW = $clog2(DEPTH + 1)
) (
    input  logic                aclk,
    input  logic                aresetn,

    // Admission, AR order
    input  logic                alloc_valid_i,
    output logic                alloc_ready_o,
    input  logic [LNW-1:0]      alloc_lane_i,

    // Column issue
    input  logic                issue_valid_i,
    output logic                issue_ready_o,
    input  logic [LNW-1:0]      issue_lane_i,

    // DFI read return, issue order
    input  logic                dfi_ret_valid_i,
    output logic                dfi_ret_ready_o,
    input  logic [DW-1:0]       dfi_ret_data_i,
    input  logic [1:0]          dfi_ret_resp_i,
    input  logic                dfi_ret_last_i,

    // Drain, AR order
    output logic                drain_valid_o,
    input  logic                drain_ready_i,
    output logic [DW-1:0]       drain_data_o,
    output logic [1:0]          drain_resp_o,
    output logic                drain_last_o,

    output logic [OCW-1:0]      occ_o,
    output logic                busy_o,
    output logic                err_orphan_o   // a return beat with no issued read
);

    localparam int LANE_BEATS = DEPTH * AXI_BEATS_PER_BURST;
    localparam int BAW        = $clog2(LANE_BEATS);
    localparam int MW         = DW + 2;
    localparam int SKID_DEPTH = 2;

    generate if ((NUM_LANES < 2) || (DEPTH != (1 << $clog2(DEPTH)))) begin : g_bad
        $error("mc_rd_return_lanes: NUM_LANES must be 2 or more and DEPTH a power of 2");
    end endgenerate

    // ---- admission credit ---------------------------------------------------
    logic [OCW-1:0] r_occ;                 // admitted, not yet drained
    logic           w_alloc, w_free;
    assign alloc_ready_o = (r_occ != OCW'(DEPTH));
    assign w_alloc       = alloc_valid_i && alloc_ready_o;

    // ---- AR-order and issue-order lane FIFOs --------------------------------
    logic           w_ord_vld, w_ord_pop, w_iss_vld, w_iss_pop;
    logic [LNW-1:0] w_ord_lane, w_iss_lane;

    gaxi_fifo_sync #(.DATA_WIDTH(LNW), .DEPTH(DEPTH)) u_order_q (
        .axi_aclk   (aclk),
        .axi_aresetn(aresetn),
        .wr_valid   (w_alloc),
        .wr_ready   (),                    // bounded by the admission credit
        .wr_data    (alloc_lane_i),
        .rd_ready   (w_ord_pop),
        .count      (),
        .rd_valid   (w_ord_vld),
        .rd_data    (w_ord_lane)
    );

    gaxi_fifo_sync #(.DATA_WIDTH(LNW), .DEPTH(DEPTH)) u_issue_q (
        .axi_aclk   (aclk),
        .axi_aresetn(aresetn),
        .wr_valid   (issue_valid_i),
        .wr_ready   (issue_ready_o),
        .wr_data    (issue_lane_i),
        .rd_ready   (w_iss_pop),
        .count      (),
        .rd_valid   (w_iss_vld),
        .rd_data    (w_iss_lane)
    );

    // ---- fill: a return beat goes to the issue head's lane ------------------
    logic [BAW:0] r_wptr [NUM_LANES];      // beats; the MSB tells full from empty
    logic [BAW:0] r_rptr [NUM_LANES];
    logic         w_ret_fire;
    assign dfi_ret_ready_o = w_iss_vld;
    assign w_ret_fire      = dfi_ret_valid_i && w_iss_vld;
    assign w_iss_pop       = w_ret_fire && dfi_ret_last_i;
    assign err_orphan_o    = dfi_ret_valid_i && !w_iss_vld;

    // ---- fetch: the order head's lane, a beat as soon as it has landed ------
    logic [BCW-1:0] r_fbeat;
    logic [1:0]     r_credits, r_sk_cnt;
    logic           r_sk_rd, r_sk_wr, r_if_valid, r_if_last;
    logic           w_dr_fire, w_fetch, w_fbeat_last;
    logic [MW-1:0]  r_sk_data [SKID_DEPTH];
    logic           r_sk_last [SKID_DEPTH];

    assign w_fbeat_last = (r_fbeat == BCW'(AXI_BEATS_PER_BURST - 1));
    assign w_fetch      = w_ord_vld && (r_wptr[w_ord_lane] != r_rptr[w_ord_lane])
                       && ((r_credits != 2'd0) || w_dr_fire);
    assign w_ord_pop    = w_fetch && w_fbeat_last;

    // ---- block RAM, registered read, no reset -------------------------------
    (* ram_style = "block" *)
    logic [MW-1:0] r_mem [NUM_LANES * LANE_BEATS];
    logic [MW-1:0] r_rd_q;
    always_ff @(posedge aclk) begin
        if (w_ret_fire) r_mem[{w_iss_lane, r_wptr[w_iss_lane][BAW-1:0]}] <= {dfi_ret_resp_i, dfi_ret_data_i};
        if (w_fetch)    r_rd_q <= r_mem[{w_ord_lane, r_rptr[w_ord_lane][BAW-1:0]}];
    end

    // ---- skid and drain -----------------------------------------------------
    assign drain_valid_o = (r_sk_cnt != 2'd0);
    assign {drain_resp_o, drain_data_o} = r_sk_data[r_sk_rd];
    assign drain_last_o  = r_sk_last[r_sk_rd];
    assign w_dr_fire     = drain_valid_o && drain_ready_i;
    assign w_free        = w_dr_fire && drain_last_o;

    always_ff @(posedge aclk) begin
        if (r_if_valid) begin
            r_sk_data[r_sk_wr] <= r_rd_q;
            r_sk_last[r_sk_wr] <= r_if_last;
        end
    end

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_occ <= '0;
            r_fbeat <= '0;
            r_if_valid <= 1'b0; r_if_last <= 1'b0;
            r_sk_rd <= 1'b0; r_sk_wr <= 1'b0; r_sk_cnt <= 2'd0;
            r_credits <= 2'(SKID_DEPTH);
            for (int l = 0; l < NUM_LANES; l++) begin
                r_wptr[l] <= '0;
                r_rptr[l] <= '0;
            end
        end else begin
            r_occ <= r_occ + (w_alloc ? OCW'(1) : OCW'(0)) - (w_free ? OCW'(1) : OCW'(0));
            if (w_ret_fire) r_wptr[w_iss_lane] <= r_wptr[w_iss_lane] + 1'b1;
            if (w_fetch) begin
                r_rptr[w_ord_lane] <= r_rptr[w_ord_lane] + 1'b1;
                r_fbeat            <= w_fbeat_last ? '0 : r_fbeat + 1'b1;
            end
            r_if_valid <= w_fetch;
            r_if_last  <= w_fbeat_last;
            if (r_if_valid) r_sk_wr <= ~r_sk_wr;
            if (w_dr_fire)  r_sk_rd <= ~r_sk_rd;
            r_sk_cnt  <= r_sk_cnt  + (r_if_valid ? 2'd1 : 2'd0) - (w_dr_fire ? 2'd1 : 2'd0);
            r_credits <= r_credits - (w_fetch    ? 2'd1 : 2'd0) + (w_dr_fire ? 2'd1 : 2'd0);
        end
    )

    assign occ_o  = r_occ;
    assign busy_o = (r_occ != '0);

endmodule : mc_rd_return_lanes
