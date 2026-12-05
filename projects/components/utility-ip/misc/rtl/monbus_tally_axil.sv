// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: monbus_tally_axil
// Purpose: Drop-in replacement for the monitor-trace capture SRAM (debug_sram)
//          in the STREAM monitor harness. Instead of storing beats it tabulates
//          them into a direct-mapped count SRAM (monbus_pkt_tally).
//
//          FOUR clean AXIL ports — two write, two read — with NO overloading
//          (each channel does exactly one job; the earlier design tied off a
//          read channel and jammed count-reads onto the config port, which bred
//          bugs):
//
//            WRITE ports
//              rec_*   record ingest : monbus group RAW 3-beat records -> beat
//                                      reassembler -> tally. Address ignored.
//              cfgw_*  config write  : program the legal-set CAM via registers
//                                      (0x100 CAM_CLEAR, 0x108 CAM_KEY,
//                                      0x110 CAM_LOAD={valid,index}).
//            READ ports
//              cnt_*   count read    : rdata = tally bin count at araddr>>2.
//              cfgr_*  config read   : rdata = tally config/status (identity,
//                                      profile mode, sizing) — a live readback,
//                                      never tied off.
//
//          Splitting ingest from config keeps the sweeping-address record
//          stream from ever colliding with host config, and splitting the two
//          read ports keeps count readback independent of config readback.
//
//          Raw-record layout on the ingest write stream (USE_COMPRESSION == 0):
//            beat0 = {tag[3:0]=0, source_ts[59:0]}
//            beat1 = packet[127:64]
//            beat2 = packet[63:0]
//          A mod-3 counter on accepted rec_w beats reconstructs each 128-bit
//          packet; on beat2 it is pushed to the tally.
//
//          The ports past ingest and the tally itself are
//          monbus_tally_lanes_axil (one lane); a design whose MonBus clients
//          can feed packet streams directly uses that module with a lane per
//          client instead.
//
// Subsystem: NexysA7/stream_characterization (monitor flow)
// Author: sean galloway

`timescale 1ns / 1ps
`include "reset_defs.svh"

module monbus_tally_axil
    import ocelus_common_pkg::*;
#(
    parameter int ADDR_WIDTH       = 32,
    parameter int DATA_WIDTH       = 64,   // AXIL data width (monbus beats are 64b)
    parameter int TALLY_COUNT_WIDTH = 32,
    parameter int TALLY_ADDR_BITS   = 7,    // >= clog2(N_PROFILE+1)
    parameter int TALLY_NUM_LATCH   = 4,
    // The legal-set CAM ALWAYS routes packets to dense bins (agent-resolved);
    // the set is loaded over cfgw_* (host), never the record-ingest channel.
    parameter int N_PROFILE         = 64,
    parameter int PROF_IDX_W        = (N_PROFILE > 1) ? $clog2(N_PROFILE) : 1,
    parameter int PROF_KEY_W        = 32,
    parameter int LSEL_WIDTH        = (TALLY_NUM_LATCH > 1) ? $clog2(TALLY_NUM_LATCH) : 1,
    parameter int LFILL_WIDTH       = $clog2(TALLY_NUM_LATCH + 1)
) (
    input  logic                    aclk,
    input  logic                    aresetn,

    // === WRITE port 1: record ingest (AW/W/B only) ===
    input  logic [ADDR_WIDTH-1:0]   rec_awaddr,
    input  logic [2:0]              rec_awprot,
    input  logic                    rec_awvalid,
    output logic                    rec_awready,
    input  logic [DATA_WIDTH-1:0]   rec_wdata,
    input  logic [DATA_WIDTH/8-1:0] rec_wstrb,
    input  logic                    rec_wvalid,
    output logic                    rec_wready,
    output logic [1:0]              rec_bresp,
    output logic                    rec_bvalid,
    input  logic                    rec_bready,

    // === READ port 1: count / bin readback (AR/R only) ===
    input  logic [ADDR_WIDTH-1:0]   cnt_araddr,
    input  logic [2:0]              cnt_arprot,
    input  logic                    cnt_arvalid,
    output logic                    cnt_arready,
    output logic [DATA_WIDTH-1:0]   cnt_rdata,
    output logic [1:0]              cnt_rresp,
    output logic                    cnt_rvalid,
    input  logic                    cnt_rready,

    // === WRITE port 2: config (AW/W/B only) — profile CAM load/clear ===
    input  logic [ADDR_WIDTH-1:0]   cfgw_awaddr,
    input  logic [2:0]              cfgw_awprot,
    input  logic                    cfgw_awvalid,
    output logic                    cfgw_awready,
    input  logic [DATA_WIDTH-1:0]   cfgw_wdata,
    input  logic [DATA_WIDTH/8-1:0] cfgw_wstrb,
    input  logic                    cfgw_wvalid,
    output logic                    cfgw_wready,
    output logic [1:0]              cfgw_bresp,
    output logic                    cfgw_bvalid,
    input  logic                    cfgw_bready,

    // === READ port 2: config / status readback (AR/R only) ===
    input  logic [ADDR_WIDTH-1:0]   cfgr_araddr,
    input  logic [2:0]              cfgr_arprot,
    input  logic                    cfgr_arvalid,
    output logic                    cfgr_arready,
    output logic [DATA_WIDTH-1:0]   cfgr_rdata,
    output logic [1:0]              cfgr_rresp,
    output logic                    cfgr_rvalid,
    input  logic                    cfgr_rready,

    // Tally window control (from the harness CSR)
    input  logic                    tally_freeze,
    input  logic                    tally_flush,      // no-op (no cache); kept for compat
    output logic                    tally_flush_busy, // high while a clear walk runs
    input  logic                    tally_clear
);

    // ------------------------------------------------------------------------
    // WRITE port 1 — record ingest: accept AW (address ignored) and W beats;
    // reassemble every 3 beats into a 128-bit packet and push to the tally.
    // ------------------------------------------------------------------------
    logic        w_w_hs, w_tally_in_ready;
    logic [1:0]  r_beat;                          // 3-beat record counter (0,1,2)
    assign rec_awready = 1'b1;                    // always accept addresses
    // Beats 0/1 are consumed immediately; the record-completing beat 2 is
    // stalled until the tally can accept, so no count is ever dropped.
    assign rec_wready  = (r_beat == 2'd2) ? w_tally_in_ready : 1'b1;
    assign w_w_hs      = rec_wvalid & rec_wready;

    // B response: one per (aw,w) pair.  The producers (monbus group write
    // masters, amba BUG-039 pipelined issue) keep several writes outstanding,
    // so this is a DOWN-COUNTER of accepted-but-unreturned Bs rather than a
    // level: every accepted W owes one B; every consumed B retires one.  Bs
    // return in the order the writes completed (single AXIL ID), so the level
    // with in-order handshakes is an exact per-write response.
    logic [3:0] r_b_pending;
    logic       w_b_hs;
    assign w_b_hs = rec_bvalid & rec_bready;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_b_pending <= 4'd0;
        else case ({w_w_hs, w_b_hs})
            2'b10:   r_b_pending <= r_b_pending + 4'd1;   // owe one
            2'b01:   r_b_pending <= r_b_pending - 4'd1;   // retire one
            default: ;                                   // both: net zero
        endcase
    )
    assign rec_bvalid = (r_b_pending != 4'd0);
    assign rec_bresp  = 2'b00;

    // 3-beat record reassembler.
    logic [63:0]                r_pkt_hi;    // packet[127:64] from beat1
    logic [MONBUS_TS_WIDTH-1:0] r_ts;        // ts from beat0
    logic                       w_pkt_valid; // pulse: full packet ready
    monitor_packet_t            w_pkt;
    monbus_timestamp_t          w_pkt_ts;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_beat   <= 2'd0;
            r_pkt_hi <= '0;
            r_ts     <= '0;
        end else if (w_w_hs) begin
            // The record phase is NOT reset by tally_clear. A beat is never
            // dropped (beat 2 stalls on rec_wready; the producer shares this
            // reset), so the phase cannot drift -- and a clear landing while
            // a record is partly delivered (e.g. beats 0 / 1 taken, beat 2
            // stalled by a freeze) used to restart the count there, taking
            // beat 2 as a new record's beat 0: every later packet's halves
            // were shifted by one beat (header in packet[63:0]) and landed
            // in UNEXPECTED until a later clear happened to fall on a record
            // boundary (the ref rig's onyx window cell, SEED=69690). The
            // 2026-11-02 settle -> freeze -> clear protocol only narrowed
            // that window; it is no longer needed for alignment.
            case (r_beat)
                2'd0: begin r_ts <= rec_wdata[MONBUS_TS_WIDTH-1:0]; r_beat <= 2'd1; end
                2'd1: begin r_pkt_hi <= rec_wdata;                  r_beat <= 2'd2; end
                default:                                            r_beat <= 2'd0;
            endcase
        end
    )
    assign w_pkt_valid = w_w_hs & (r_beat == 2'd2);
    assign w_pkt       = {r_pkt_hi, rec_wdata};   // {pkt_hi, pkt_lo}
    assign w_pkt_ts    = r_ts;

    // ------------------------------------------------------------------------
    // Everything else -- the config write port and its generated registers,
    // the count and config read ports, the tally -- is monbus_tally_lanes_axil
    // with one lane at the original two-cycle tally rate. The reassembled
    // packets are that lane's stream.
    // ------------------------------------------------------------------------
    monbus_tally_lanes_axil #(
        .ADDR_WIDTH        (ADDR_WIDTH),
        .DATA_WIDTH        (DATA_WIDTH),
        .TALLY_COUNT_WIDTH (TALLY_COUNT_WIDTH),
        .TALLY_ADDR_BITS   (TALLY_ADDR_BITS),
        .TALLY_NUM_LATCH   (TALLY_NUM_LATCH),
        .N_PROFILE         (N_PROFILE),
        .N_LANES           (1),
        .ONE_PER_CYCLE     (1'b0),
        .PROF_IDX_W        (PROF_IDX_W),
        .PROF_KEY_W        (PROF_KEY_W)
    ) u_lanes (
        .aclk        (aclk),
        .aresetn     (aresetn),
        .in_valid    (w_pkt_valid),
        .in_ready    (w_tally_in_ready),
        .in_packet   (w_pkt),
        .in_ts       (w_pkt_ts),
        .cnt_araddr  (cnt_araddr),  .cnt_arprot (cnt_arprot),  .cnt_arvalid(cnt_arvalid),
        .cnt_arready (cnt_arready), .cnt_rdata  (cnt_rdata),   .cnt_rresp  (cnt_rresp),
        .cnt_rvalid  (cnt_rvalid),  .cnt_rready (cnt_rready),
        .cfgw_awaddr (cfgw_awaddr), .cfgw_awprot(cfgw_awprot), .cfgw_awvalid(cfgw_awvalid),
        .cfgw_awready(cfgw_awready),.cfgw_wdata (cfgw_wdata),  .cfgw_wstrb (cfgw_wstrb),
        .cfgw_wvalid (cfgw_wvalid), .cfgw_wready(cfgw_wready), .cfgw_bresp (cfgw_bresp),
        .cfgw_bvalid (cfgw_bvalid), .cfgw_bready(cfgw_bready),
        .cfgr_araddr (cfgr_araddr), .cfgr_arprot(cfgr_arprot), .cfgr_arvalid(cfgr_arvalid),
        .cfgr_arready(cfgr_arready),.cfgr_rdata (cfgr_rdata),  .cfgr_rresp (cfgr_rresp),
        .cfgr_rvalid (cfgr_rvalid), .cfgr_rready(cfgr_rready),
        .tally_freeze    (tally_freeze),
        .tally_flush     (tally_flush),
        .tally_flush_busy(tally_flush_busy),
        .tally_clear     (tally_clear)
    );

    /* verilator lint_off UNUSEDSIGNAL */
    wire w_rec_unused = &{1'b0, rec_awaddr, rec_awprot, rec_wstrb};
    /* verilator lint_on UNUSEDSIGNAL */

endmodule : monbus_tally_axil
