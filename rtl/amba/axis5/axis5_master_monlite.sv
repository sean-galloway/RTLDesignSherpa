// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: axis5_master_monlite
// Purpose: AXI5-Stream Master with the lite stream ocelus (axis_monitor_lite) -- axis5_master plus a tap on its fub_axis_* (FUB-side) port
//
// Documentation: docs/markdown/rtl-amba/monitor/axi_monitor_lite_wrappers.md
// Subsystem: amba
//
// Author: sean galloway
// Created: 2026-09-27
//
// ============================================================================
// The lite-ocelus sibling of axis5_master (amba/ocelus-lite TASK-003). The
// stream endpoint is passed through untouched; axis_monitor_lite TAPS the
// downstream (m_axis_*) port -- the external one -- and emits the AXIS packet
// classes (Stream, Credit, Channel) plus Error / Timeout / Completion on the
// same monbus handshake, UNIT/AGENT ids and 128-bit packet as every other
// ocelus, so the arbiter, group and host tooling see one more producer.
// The ocelus drives nothing: both tvalid and tready of the tapped port are
// inputs to it, and an event the monbus will not take is dropped and COUNTED.
//
// Every core parameter and port is declared here verbatim from axis5_master
// and passed through by name. cfg_monitor_enable gates the tap and holds the
// ocelus clear; cfg_timeout_cycles is MICROSECONDS, 0 = never.
// ============================================================================
`timescale 1ns / 1ps
`include "reset_defs.svh"
module axis5_master_monlite
#(
    // ---- Ocelus parameters ----
    parameter bit          USE_MONITOR            = 1'b1,   // 0 = omit the ocelus, tie its outputs
    parameter logic [7:0]  UNIT_ID                = 8'h09,
    parameter logic [15:0] AGENT_ID               = 16'h0064,
    parameter int          OUT_DEPTH              = 4,      // monbus output queue, a power of two
    parameter int          ACLK_MHZ               = 100,
    parameter int          CFI_MIN_FREQ_MHZ       = ACLK_MHZ,
    parameter int          CFI_MAX_FREQ_MHZ       = ACLK_MHZ,
    // ---- Core parameters (passed through verbatim to axis5_master) ----
    parameter int      SKID_DEPTH           = 4,
    parameter int      AXIS_DATA_WIDTH      = 32,
    parameter int      AXIS_ID_WIDTH        = 8,
    parameter int      AXIS_DEST_WIDTH      = 4,
    parameter int      AXIS_USER_WIDTH      = 1,
    parameter bit      ENABLE_WAKEUP        = 1,  // Enable TWAKEUP signal
    parameter bit      ENABLE_PARITY        = 0,  // Enable the *CHK check signals (IHI 0051B ch. 5)
    parameter int      DW                   = AXIS_DATA_WIDTH,
    parameter int      IW                   = AXIS_ID_WIDTH,
    parameter int      DESTW                = AXIS_DEST_WIDTH,
    parameter int      UW                   = AXIS_USER_WIDTH,
    parameter int      SW                   = DW / 8,
    parameter int      IW_WIDTH             = (IW > 0) ? IW : 1,
    parameter int      DESTW_WIDTH          = (DESTW > 0) ? DESTW : 1,
    parameter int      UW_WIDTH             = (UW > 0) ? UW : 1,
    parameter int      TDATACHK_W           = SW,                     // IHI 0051B Table 5-1
    parameter int      TSTRBCHK_W           = (SW + 7) / 8,
    parameter int      TIDCHK_W             = (IW_WIDTH + 7) / 8,
    parameter int      TDESTCHK_W           = (DESTW_WIDTH + 7) / 8,
    parameter int      TUSERCHK_W           = (UW_WIDTH + 7) / 8
) (
    input  logic                      aclk,
    input  logic                      aresetn,
    input  logic [DW-1:0]             fub_axis_tdata,
    input  logic [SW-1:0]             fub_axis_tstrb,
    input  logic                      fub_axis_tlast,
    input  logic [IW_WIDTH-1:0]       fub_axis_tid,
    input  logic [DESTW_WIDTH-1:0]    fub_axis_tdest,
    input  logic [UW_WIDTH-1:0]       fub_axis_tuser,
    input  logic                      fub_axis_tvalid,
    output logic                      fub_axis_tready,
    input  logic                      fub_axis_twakeup,
    input  logic [TDATACHK_W-1:0]     fub_axis_tdatachk,
    input  logic [TSTRBCHK_W-1:0]     fub_axis_tstrbchk,
    input  logic                     fub_axis_tlastchk,
    input  logic [TIDCHK_W-1:0]       fub_axis_tidchk,
    input  logic [TDESTCHK_W-1:0]     fub_axis_tdestchk,
    input  logic [TUSERCHK_W-1:0]     fub_axis_tuserchk,
    output logic [DW-1:0]             m_axis_tdata,
    output logic [SW-1:0]             m_axis_tstrb,
    output logic                      m_axis_tlast,
    output logic [IW_WIDTH-1:0]       m_axis_tid,
    output logic [DESTW_WIDTH-1:0]    m_axis_tdest,
    output logic [UW_WIDTH-1:0]       m_axis_tuser,
    output logic                      m_axis_tvalid,
    input  logic                      m_axis_tready,
    output logic                      m_axis_twakeup,
    output logic [TDATACHK_W-1:0]      m_axis_tdatachk,
    output logic [TSTRBCHK_W-1:0]      m_axis_tstrbchk,
    output logic                       m_axis_tlastchk,
    output logic [TIDCHK_W-1:0]        m_axis_tidchk,
    output logic [TDESTCHK_W-1:0]      m_axis_tdestchk,
    output logic [TUSERCHK_W-1:0]      m_axis_tuserchk,
    output logic                       m_axis_tvalidchk,
    input  logic                       m_axis_treadychk,
    output logic                       m_axis_twakeupchk,
    output logic                      busy,
    output logic                      parity_error,  // Parity error detected
    // ---- Ocelus control (the lite's own set: nothing here it cannot honour) ----
    input  logic                                  cam_clear,           // sync clear of the ocelus's state (named as on the AXI lite wrappers). Legal only while idle
    input  logic                                  cfg_monitor_enable,  // 0 = ocelus inert, state held clear
    input  logic                                  cfg_error_enable,
    input  logic                                  cfg_timeout_enable,
    input  logic                                  cfg_compl_enable,
    input  logic                                  cfg_credit_enable,
    input  logic                                  cfg_channel_enable,
    input  logic                                  cfg_stream_enable,
    input  logic                                  cfg_strb_check_enable, // Error/STRB_INVALID on an all-zero TSTRB beat
    input  logic [15:0]                           cfg_timeout_cycles,  // MICROSECONDS of stall or in-packet gap; 0 = never
    input  logic [3:0]                            cfg_freq_sel,        // counter_freq_invariant LUT index
    input  logic [15:0]                           cfg_axis_pkt_mask,   // drop mask by packet type
    input  logic [31:0]                           cfg_stall_threshold, // stall CYCLES above which Credit/BACKPRESSURE reports; 0 = off
    input  ocelus_common_pkg::monbus_timestamp_t i_mon_time,
    // ---- Ocelus bus ----
    output logic                                  monbus_valid,
    input  logic                                  monbus_ready,
    output ocelus_common_pkg::monitor_packet_t   monbus_packet,
    output ocelus_common_pkg::monbus_timestamp_t monbus_timestamp,
    // ---- Status ----
    output logic                                  in_packet,           // a beat accepted on the tapped port, TLAST not yet seen
    output logic [31:0]                           packet_count,        // packets completed on the tapped port
    output logic [15:0]                           error_count,         // error packets emitted
    output logic [15:0]                           dropped_count        // events lost to monbus backpressure since the last report
);
    // ------------------------------------------------------------------------
    // The core, passed through untouched (nothing gates the stream)
    // ------------------------------------------------------------------------
    axis5_master #(
        .SKID_DEPTH            (SKID_DEPTH),
        .AXIS_DATA_WIDTH       (AXIS_DATA_WIDTH),
        .AXIS_ID_WIDTH         (AXIS_ID_WIDTH),
        .AXIS_DEST_WIDTH       (AXIS_DEST_WIDTH),
        .AXIS_USER_WIDTH       (AXIS_USER_WIDTH),
        .ENABLE_WAKEUP         (ENABLE_WAKEUP),
        .ENABLE_PARITY         (ENABLE_PARITY),
        .DW                    (DW),
        .IW                    (IW),
        .DESTW                 (DESTW),
        .UW                    (UW),
        .SW                    (SW),
        .IW_WIDTH              (IW_WIDTH),
        .DESTW_WIDTH           (DESTW_WIDTH),
        .UW_WIDTH              (UW_WIDTH),
        .TDATACHK_W            (TDATACHK_W),
        .TSTRBCHK_W            (TSTRBCHK_W),
        .TIDCHK_W              (TIDCHK_W),
        .TDESTCHK_W            (TDESTCHK_W),
        .TUSERCHK_W            (TUSERCHK_W)
    ) u_core (
        .aclk                  (aclk),
        .aresetn               (aresetn),
        .fub_axis_tdata        (fub_axis_tdata),
        .fub_axis_tstrb        (fub_axis_tstrb),
        .fub_axis_tlast        (fub_axis_tlast),
        .fub_axis_tid          (fub_axis_tid),
        .fub_axis_tdest        (fub_axis_tdest),
        .fub_axis_tuser        (fub_axis_tuser),
        .fub_axis_tvalid       (fub_axis_tvalid),
        .fub_axis_tready       (fub_axis_tready),
        .fub_axis_twakeup      (fub_axis_twakeup),
        .fub_axis_tdatachk     (fub_axis_tdatachk),
        .fub_axis_tstrbchk     (fub_axis_tstrbchk),
        .fub_axis_tlastchk     (fub_axis_tlastchk),
        .fub_axis_tidchk       (fub_axis_tidchk),
        .fub_axis_tdestchk     (fub_axis_tdestchk),
        .fub_axis_tuserchk     (fub_axis_tuserchk),
        .m_axis_tdata          (m_axis_tdata),
        .m_axis_tstrb          (m_axis_tstrb),
        .m_axis_tlast          (m_axis_tlast),
        .m_axis_tid            (m_axis_tid),
        .m_axis_tdest          (m_axis_tdest),
        .m_axis_tuser          (m_axis_tuser),
        .m_axis_tvalid         (m_axis_tvalid),
        .m_axis_tready         (m_axis_tready),
        .m_axis_twakeup        (m_axis_twakeup),
        .m_axis_tdatachk       (m_axis_tdatachk),
        .m_axis_tstrbchk       (m_axis_tstrbchk),
        .m_axis_tlastchk       (m_axis_tlastchk),
        .m_axis_tidchk         (m_axis_tidchk),
        .m_axis_tdestchk       (m_axis_tdestchk),
        .m_axis_tuserchk       (m_axis_tuserchk),
        .m_axis_tvalidchk      (m_axis_tvalidchk),
        .m_axis_treadychk      (m_axis_treadychk),
        .m_axis_twakeupchk     (m_axis_twakeupchk),
        .busy                  (busy),
        .parity_error          (parity_error)
    );

    // ------------------------------------------------------------------------
    // The tap. cfg_monitor_enable gates tvalid into the ocelus and holds it
    // clear; cfg_timeout_cycles == 0 maps to the lite's "never" (16'hFFFF).
    // ------------------------------------------------------------------------
    logic        w_mon_tvalid;
    logic [15:0] w_timeout_cnt;
    logic        w_mon_busy;
    // Monitor tap: the FUB-side handshake (Micro Architect rule: monitors always tap the
    // FUB side, for timing -- the tap then never sits on the external bus I/O).
    // monitor-lite has no block_ready: a command that finds no free slot is
    // counted in refused_count, never stalled.
    assign w_mon_tvalid  = fub_axis_tvalid & cfg_monitor_enable;
    assign w_timeout_cnt = (cfg_timeout_cycles == 16'h0) ? 16'hFFFF : cfg_timeout_cycles;

    if (USE_MONITOR) begin : gen_monitor_lite
        axis_monitor_lite #(
            .UNIT_ID          (UNIT_ID),
            .AGENT_ID         (AGENT_ID),
            .DATA_WIDTH       (AXIS_DATA_WIDTH),
            .ID_WIDTH         (AXIS_ID_WIDTH),
            .DEST_WIDTH       (AXIS_DEST_WIDTH),
            .OUT_DEPTH        (OUT_DEPTH),
            .CFI_MIN_FREQ_MHZ (CFI_MIN_FREQ_MHZ),
            .CFI_MAX_FREQ_MHZ (CFI_MAX_FREQ_MHZ)
        ) u_axis_monitor_lite (
            .aclk                  (aclk),
            .aresetn               (aresetn),
            .clear                 (cam_clear | ~cfg_monitor_enable),
            .i_mon_time            (i_mon_time),
            .axis_tvalid           (w_mon_tvalid),
            .axis_tready           (fub_axis_tready),
            .axis_tlast            (fub_axis_tlast),
            .axis_tid              (fub_axis_tid),
            .axis_tdest            (fub_axis_tdest),
            .axis_tstrb            (fub_axis_tstrb),
            .cfg_freq_sel          (cfg_freq_sel),
            .cfg_timeout_cnt       (w_timeout_cnt),
            .cfg_error_enable      (cfg_error_enable),
            .cfg_timeout_enable    (cfg_timeout_enable),
            .cfg_compl_enable      (cfg_compl_enable),
            .cfg_credit_enable     (cfg_credit_enable),
            .cfg_channel_enable    (cfg_channel_enable),
            .cfg_stream_enable     (cfg_stream_enable),
            .cfg_strb_check_enable (cfg_strb_check_enable),
            .cfg_stall_threshold   (cfg_stall_threshold),
            .cfg_axis_pkt_mask     (cfg_axis_pkt_mask),
            .monbus_valid          (monbus_valid),
            .monbus_ready          (monbus_ready),
            .monbus_packet         (monbus_packet),
            .monbus_timestamp      (monbus_timestamp),
            .busy                  (w_mon_busy),
            .in_packet             (in_packet),
            .packet_count          (packet_count),
            .error_count           (error_count),
            .dropped_count         (dropped_count)
        );
    end else begin : gen_no_monitor
        assign monbus_valid     = 1'b0;
        assign monbus_packet    = '0;
        assign monbus_timestamp = '0;
        assign w_mon_busy       = 1'b0;
        assign in_packet        = 1'b0;
        assign packet_count     = '0;
        assign error_count      = '0;
        assign dropped_count    = '0;
    end

    /* verilator lint_off UNUSEDSIGNAL */
    logic unused_mon_busy;
    assign unused_mon_busy = w_mon_busy;   // the _cg twin folds it into its wake term
    /* verilator lint_on UNUSEDSIGNAL */

endmodule : axis5_master_monlite
