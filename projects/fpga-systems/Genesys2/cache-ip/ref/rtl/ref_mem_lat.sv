// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: ref_mem_lat
// Purpose:
//   The reference rig's programmable memory read latency (basalt TASK-001
//   step 6, basalt PRD D11): an AR-channel delay line in front of the
//   block-RAM memory, so the rig's memory can be made as far away as DRAM
//   and the latency swept.  Rig collateral, not cache RTL.
//
// Subsystem: fpga-systems / cache-ip reference rig
//
// Author: sean galloway
// Created: 2026-12-02
//==============================================================================
// Description:
//   Every AR accepted on the slave side is queued with a release time,
//   r_now + i_lat; the head is presented to memory once r_now has reached
//   its release time.  The queue keeps AXI's AR order, so the stage changes
//   no ordering, only when each read reaches memory.  It is pipelined: up to
//   DEPTH reads wait at once, each delayed by the same amount, so the
//   latency costs no read bandwidth (a DRAM-like latency, not a slower
//   memory).  R, AW, W and B do not pass through here.
//
//   The delay seen by a read, AR accept to memory AR, is max(i_lat, 1)
//   cycles plus any wait for memory's arready; i_lat 0 and 1 are the same.
//   i_lat is a CSR the host writes while the rig is idle; a change while
//   reads wait applies only to the reads accepted after it.
//
//------------------------------------------------------------------------------
// Parameters:
//   AR_W  -- the packed AR payload width (the harness packs every AR field)
//   DEPTH -- reads that can wait at once; a full queue drops s_arready
//   LAT_W -- width of i_lat (latency 0 .. 2**LAT_W - 1 cycles)
//------------------------------------------------------------------------------
// Notes:
//   - The release compare is a wrap-safe difference on a TIME_W-bit cycle
//     counter: correct while no read waits more than 2**(TIME_W-1) cycles
//     past its release time, which memory's arready never approaches.
//   - The queue is gaxi_fifo_sync in mux-read mode.
//------------------------------------------------------------------------------
// Related Modules:
//   - Instantiated by: ref_harness (REF_CACHE_SEL 4 to 6), between the
//     memory master (onyx, or basalt in SEL 6) and sdpram_slave_axi4_axi4
//------------------------------------------------------------------------------
// Test:
//   Location: projects/fpga-systems/Genesys2/cache-ip/ref/dv/tests/test_ref_harness_axil.py (mem_lat_test)
//   Run: cd projects/fpga-systems/Genesys2/cache-ip/ref/dv/tests && make clean-all && make run-all-gate-parallel
//==============================================================================
`timescale 1ns / 1ps
`include "reset_defs.svh"

module ref_mem_lat #(
    parameter int AR_W  = 64,
    parameter int DEPTH = 32,
    parameter int LAT_W = 12
) (
    input  logic             aclk,
    input  logic             aresetn,
    input  logic [LAT_W-1:0] i_lat,

    input  logic             s_arvalid,
    output logic             s_arready,
    input  logic [AR_W-1:0]  s_ar,

    output logic             m_arvalid,
    input  logic             m_arready,
    output logic [AR_W-1:0]  m_ar
);

    localparam int TIME_W = LAT_W + 8;

    logic [TIME_W-1:0] r_now;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_now <= '0;
        end else begin
            r_now <= r_now + 1'b1;
        end
    )

    logic                     w_q_valid;
    logic [TIME_W+AR_W-1:0]   w_q_data;
    logic [TIME_W-1:0]        w_q_due;
    logic [TIME_W-1:0]        w_q_wait;
    logic                     w_q_ready;
    logic                     w_released;

    gaxi_fifo_sync #(
        .REGISTERED (0),
        .DATA_WIDTH (TIME_W + AR_W),
        .DEPTH      (DEPTH)
    ) u_q (
        .axi_aclk    (aclk),
        .axi_aresetn (aresetn),
        .wr_valid    (s_arvalid),
        .wr_ready    (s_arready),
        .wr_data     ({r_now + TIME_W'(i_lat), s_ar}),
        .rd_ready    (w_q_ready),
        .count       (),
        .rd_valid    (w_q_valid),
        .rd_data     (w_q_data)
    );

    assign w_q_due    = w_q_data[TIME_W+AR_W-1 -: TIME_W];
    assign w_q_wait   = r_now - w_q_due;
    assign w_released = ~w_q_wait[TIME_W-1];   // r_now has reached the release time

    assign m_arvalid = w_q_valid & w_released;
    assign m_ar      = w_q_data[AR_W-1:0];
    assign w_q_ready = m_arready & w_released;

endmodule : ref_mem_lat
