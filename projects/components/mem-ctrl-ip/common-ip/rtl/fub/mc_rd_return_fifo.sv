// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_rd_return_fifo
// Purpose: the read return path of an IN-ORDER read store (aplite, MC-051):
//          a plain data FIFO with the same ports as mc_rd_return_ring.
//
//          mc_rd_return_ring hands each read a ticket (a ring slot) at AR
//          admission and drains in AR order, because a scheduler that issues
//          out of order returns data out of order. A store that issues reads
//          in AR order (mc_dir_fifo_store, one in-order queue per direction)
//          over an in-order DFI returns them in AR order already, so the
//          ring's reorder does nothing. Here the returns are simply queued.
//
//          What stays from the ring is the RESERVATION: alloc_ready_o admits
//          a read only while a burst's worth of FIFO room is unclaimed, so a
//          return beat always finds room (dfi_ret_ready_o is 1) and DFI never
//          waits on the host's RREADY. The claim is released when the burst's
//          last beat drains. Same lesson as the B FIFO in mc_dir_fifo_store:
//          room reserved at admission, never at the far end of the pipe.
//
//          The ticket outputs are a tail counter (a store that never reorders
//          reads ignores them); issue notify is accepted every cycle and only
//          counted, for the orphan check.
//
// Parameters (the ring's names, so the plane selects either module):
//   - DEPTH: reads in flight (power of 2); the FIFO holds DEPTH bursts
//   - AXI_DATA_WIDTH, AXI_BEATS_PER_BURST: one read = AXI_BEATS_PER_BURST beats
//   - MERGE_MARK_REG / RET_BYPASS / RET_FALLTHRU / PER_ID: must be 0 (no
//     combiner, no per-id release: neither applies to an in-order store)
// Notes:
//   - Correct only behind a store that issues reads in AR order; the plane
//     selects it with RD_RET_FIFO (aplite only, ruled 2026-12-23).
//   - Every return beat is drained as it arrives: R may gap between the
//     beats of one burst (legal AXI; the ring waited for a whole burst).
//
// Documentation: vault/tracking/.../memory-controllers/task/active/MC-051.md

`timescale 1ns / 1ps
`include "reset_defs.svh"

module mc_rd_return_fifo #(
    parameter int DEPTH           = 32,
    parameter bit MERGE_MARK_REG  = 1'b0,
    parameter bit RET_BYPASS      = 1'b0,
    parameter bit RET_FALLTHRU    = 1'b0,
    parameter bit PER_ID          = 1'b0,
    parameter int AXI_ID_WIDTH    = 8,
    parameter int META_W          = 3 + 16 + AXI_ID_WIDTH,
    parameter int AXI_DATA_WIDTH  = 64,
    parameter int AXI_BEATS_PER_BURST = 4,
    // Derived
    parameter int DW  = AXI_DATA_WIDTH,
    parameter int TW  = $clog2(DEPTH),
    parameter int OCW = $clog2(DEPTH + 1)
) (
    input  logic                aclk,
    input  logic                aresetn,

    input  logic                alloc_valid_i,
    output logic                alloc_ready_o,
    output logic [TW-1:0]       alloc_ticket_o,
    input  logic                alloc_merge_i,
    input  logic [TW-1:0]       alloc_src_i,
    input  logic [META_W-1:0]   alloc_meta_i,

    input  logic                issue_valid_i,
    output logic                issue_ready_o,
    input  logic [TW-1:0]       issue_ticket_i,

    input  logic                dfi_ret_valid_i,
    output logic                dfi_ret_ready_o,
    input  logic [DW-1:0]       dfi_ret_data_i,
    input  logic [1:0]          dfi_ret_resp_i,
    input  logic                dfi_ret_last_i,

    output logic                drain_valid_o,
    input  logic                drain_ready_i,
    output logic [DW-1:0]       drain_data_o,
    output logic [1:0]          drain_resp_o,
    output logic                drain_last_o,
    output logic [META_W-1:0]   drain_meta_o,

    output logic [OCW-1:0]      occ_o,
    output logic                busy_o,
    output logic                err_orphan_o
);

    localparam int FD = DEPTH * AXI_BEATS_PER_BURST;   // beats
    localparam int FW = DW + 2 + 1;                    // {last, resp, data}

    // elaboration checks (as mc_rd_return_ring's g_bad)
    generate if (MERGE_MARK_REG || RET_BYPASS || RET_FALLTHRU || PER_ID) begin : g_bad_mode
        $error("mc_rd_return_fifo: no combiner, bypass or per-id release (in-order store only)");
    end endgenerate
    generate if ((DEPTH < 2) || ((DEPTH & (DEPTH - 1)) != 0)) begin : g_bad_depth
        $error("mc_rd_return_fifo: DEPTH must be a power of 2, at least 2");
    end endgenerate

    logic [OCW-1:0] r_occ;      // reads admitted, last beat not yet drained
    logic [OCW-1:0] r_iss;      // reads issued, last beat not yet returned
    logic [TW-1:0]  r_tail;
    logic           w_alloc, w_drain_end, w_ret_end, w_iss;

    assign alloc_ready_o  = (r_occ != OCW'(DEPTH));
    assign alloc_ticket_o = r_tail;
    assign w_alloc        = alloc_valid_i && alloc_ready_o;
    assign issue_ready_o  = 1'b1;
    assign w_iss          = issue_valid_i;
    // room for every admitted read's beats is reserved: always ready
    assign dfi_ret_ready_o = 1'b1;
    assign w_ret_end       = dfi_ret_valid_i && dfi_ret_last_i;
    assign w_drain_end     = drain_valid_o && drain_ready_i && drain_last_o;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_occ  <= '0;
            r_iss  <= '0;
            r_tail <= '0;
        end else begin
            r_occ  <= r_occ + (w_alloc ? OCW'(1) : OCW'(0)) - (w_drain_end ? OCW'(1) : OCW'(0));
            r_iss  <= r_iss + (w_iss   ? OCW'(1) : OCW'(0)) - (w_ret_end   ? OCW'(1) : OCW'(0));
            if (w_alloc) r_tail <= r_tail + 1'b1;
        end
    )

    logic          w_fifo_wr_ready;
    logic [FW-1:0] w_fifo_rd_data;
    gaxi_fifo_sync #(.DATA_WIDTH(FW), .DEPTH(FD)) u_ret_fifo (
        .axi_aclk   (aclk),
        .axi_aresetn(aresetn),
        .wr_valid   (dfi_ret_valid_i),
        .wr_ready   (w_fifo_wr_ready),
        .wr_data    ({dfi_ret_last_i, dfi_ret_resp_i, dfi_ret_data_i}),
        .rd_ready   (drain_ready_i),
        .count      (),
        .rd_valid   (drain_valid_o),
        .rd_data    (w_fifo_rd_data)
    );
    assign {drain_last_o, drain_resp_o, drain_data_o} = w_fifo_rd_data;
    assign drain_meta_o = '0;

    assign occ_o  = r_occ;
    assign busy_o = (r_occ != '0);
    // contract break: a return with no issued read, an issue past the
    // admitted count, or a return the reservation did not cover
    assign err_orphan_o = (dfi_ret_valid_i && (r_iss == '0) && !w_iss)
                        || (w_iss && (r_iss == r_occ) && !w_alloc)
                        || (dfi_ret_valid_i && !w_fifo_wr_ready);

    wire _unused = &{1'b0, alloc_merge_i, alloc_src_i, alloc_meta_i, issue_ticket_i};

endmodule : mc_rd_return_fifo
