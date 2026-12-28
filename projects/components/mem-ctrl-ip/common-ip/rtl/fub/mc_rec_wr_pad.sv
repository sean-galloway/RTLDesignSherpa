// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_rec_wr_pad
// Description: The axi4-plane's write padder (Micro Architect ruling
//          2026-12-27: a partial DRAM burst is padded in the axi4-plane,
//          whatever storage-plane follows). mc_rec_wr_intake passes the
//          host's W beats unpadded; this block turns them into whole DRAM
//          bursts: zero-strobe beats ahead of a record's first requested
//          beat (skip) and after its last (keep), and a last flag on the
//          final beat of every burst. A storage-plane takes every beat as it
//          comes and never pads.
//
//   record tap (left, skip, keep) -> window queue, AW order
//   wd in (host beats)            -> wd out (BEATS beats per burst)
//
// Parameters:
//   - AXI_DATA_WIDTH: beat width
//   - AXI_BEATS_PER_BURST: beats per DRAM burst (power of 2)
//   - Q_DEPTH: records whose beats have not all passed (power of 2); the
//     plane holds the record handshake while the queue is full
// Notes:
//   - FSM-free: a beat counter and a burst counter over the queue head.
//   - While a pad beat is driven the host side is held off (wd_ready_o low).
//   - Error AWs have no record and no beats here: the intake drops them.
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_rec_wr_pad
    import mc_rec_pkg::*;
#(
    parameter int AXI_DATA_WIDTH      = 64,
    parameter int AXI_BEATS_PER_BURST = 4,
    parameter int Q_DEPTH             = 32,
    // Derived
    parameter int DW  = AXI_DATA_WIDTH,
    parameter int SW  = AXI_DATA_WIDTH / 8,
    parameter int LW  = MC_REC_LEFT_W,
    parameter int BCW = (AXI_BEATS_PER_BURST > 1) ? $clog2(AXI_BEATS_PER_BURST) : 1
) (
    input  logic            aclk,
    input  logic            aresetn,

    // record tap: one pulse per record handed to the storage-plane
    input  logic            rec_push_i,
    output logic            rec_room_o,
    input  logic [LW-1:0]   rec_left_i,
    input  logic [BCW-1:0]  rec_skip_i,
    input  logic [BCW-1:0]  rec_keep_i,

    // the host's beats, unpadded, AW order
    input  logic            wd_valid_i,
    output logic            wd_ready_o,
    input  logic [DW-1:0]   wd_data_i,
    input  logic [SW-1:0]   wd_strb_i,

    // whole DRAM bursts
    output logic            wd_valid_o,
    input  logic            wd_ready_i,
    output logic [DW-1:0]   wd_data_o,
    output logic [SW-1:0]   wd_strb_o,
    output logic            wd_last_o,     // last beat of a DRAM burst

    output logic            busy_o
);

    localparam int QW = LW + 2 * BCW;

    logic            w_q_valid, w_q_pop;
    logic [QW-1:0]   w_q_data;
    logic [LW-1:0]   w_q_left;
    logic [BCW-1:0]  w_q_skip, w_q_keep;

    gaxi_fifo_sync #(.DATA_WIDTH(QW), .DEPTH(Q_DEPTH)) u_win_q (
        .axi_aclk   (aclk),
        .axi_aresetn(aresetn),
        .wr_valid   (rec_push_i),
        .wr_ready   (rec_room_o),
        .wr_data    ({rec_left_i, rec_skip_i, rec_keep_i}),
        .rd_ready   (w_q_pop),
        .count      (),
        .rd_valid   (w_q_valid),
        .rd_data    (w_q_data)
    );
    assign {w_q_left, w_q_skip, w_q_keep} = w_q_data;

    logic [BCW-1:0] r_beat;
    logic [LW-1:0]  r_burst;
    logic           w_first, w_lastb, w_pad, w_fire, w_bl;

    assign w_first = (r_burst == '0);
    assign w_lastb = (r_burst == (w_q_left - LW'(1)));
    assign w_pad   = (w_first && (r_beat < w_q_skip)) || (w_lastb && (r_beat > w_q_keep));
    assign w_bl    = (r_beat == BCW'(AXI_BEATS_PER_BURST - 1));

    assign wd_valid_o = w_q_valid && (w_pad || wd_valid_i);
    assign wd_data_o  = w_pad ? '0 : wd_data_i;
    assign wd_strb_o  = w_pad ? '0 : wd_strb_i;
    assign wd_last_o  = w_bl;
    assign wd_ready_o = w_q_valid && !w_pad && wd_ready_i;

    assign w_fire  = wd_valid_o && wd_ready_i;
    assign w_q_pop = w_fire && w_bl && w_lastb;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_beat  <= '0;
            r_burst <= '0;
        end else if (w_fire) begin
            r_beat <= w_bl ? '0 : (r_beat + 1'b1);
            if (w_bl) r_burst <= w_lastb ? '0 : (r_burst + 1'b1);
        end
    )

    assign busy_o = w_q_valid;

endmodule : mc_rec_wr_pad
