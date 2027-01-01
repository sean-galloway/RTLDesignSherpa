// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: aplite_top_geared
// Purpose: aplite, the DDR2 budget controller (memory-controllers MC-051).
//          It is granite_top_geared with its build options set for the least
//          area: same RTL, same ports, same CSR map, no logic here. This file
//          is the one place aplite's options are written down.
//
//          What is different from granite:
//            STORE_QUEUES 2      two read and two write queues, not one per bank
//            DUAL_ISSUE 0        no row lane
//            HAS_PAGE_POLICY 0   no run-time page-policy engine: page modes 1, 3
//                                and 4 do not exist, a bank closes on drain
//            HAS_AGE 0           no pool age
//            RD_RET_DEPTH 32     granite's board build has 64
//            FIXED_TIMINGS 1     the T_* constants, not registers
//
//          aplite is for one or two threads at a time.
//
// Parameters (everything else is fixed):
//   - geometry: as granite_top_geared
//   - T_*: the JEDEC timings in aclk cycles. The defaults are the Nexys A7 at
//     75 MHz. Another clock or device needs its own set; the board build derives
//     it (build-perf/host/granite_fixed_timings.py).
//   - FIXED_TIMINGS: 0 builds the timing registers, for a control build only.
//   - APLITE_PERF_CNT: the PERF_* counters.
//
// Notes:
//   - The TIMINGS_* registers read back the constants and drop writes; tREFI
//     stays a register.
//
// Documentation: budget-ip/aplite-ddr2-lpddr2/README.md
`timescale 1ns / 1ps

module aplite_top_geared
#(
    // ---- host AXI data width (free) ----
    parameter int HOST_AXI_DATA_WIDTH = 128,
    parameter int AXI_USER_WIDTH  = 8,

    // ---- geometry ----
    parameter int AXI_ID_WIDTH    = 8,
    parameter int AXI_ADDR_WIDTH  = 32,
    parameter int NUM_RANKS       = 1,
    parameter int NUM_BANKS       = 8,
    parameter int ROW_WIDTH       = 14,
    parameter int COL_WIDTH       = 10,
    parameter int DFI_RATE        = 2,
    parameter int DRAM_BEAT_WIDTH = 64,
    parameter int DRAM_DEVICE_WIDTH = DRAM_BEAT_WIDTH,
    parameter int DRAM_BL         = 8,
    parameter bit HAS_LPDDR2      = 1'b1,  // LPDDR2 training plane built (0 = DDR2 only)
    parameter bit DFI_CDC_EN      = 1'b1,  // 0 = aclk and dfi_clk are one clock
    parameter bit APLITE_PERF_CNT = 1'b0,  // PERF_* counters; 0 = the registers read 0

    // ---- JEDEC timings, aclk cycles ----
    parameter bit FIXED_TIMINGS   = 1'b1,
    parameter int T_RCD  = 2,   parameter int T_RP  = 2,  parameter int T_RAS = 4,
    parameter int T_RC   = 5,   parameter int T_WR  = 3,  parameter int T_RTP = 1,
    parameter int T_FAW  = 4,   parameter int T_RRD = 1,  parameter int T_WTR = 3,
    parameter int T_RTW  = 21,  parameter int T_CCD = 1,  parameter int T_RFC = 10,
    parameter int T_RP_AP_RD = 1, parameter int T_RP_AP_WR = 2,

    // ---- derived ----
    parameter int DW   = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int HSW  = HOST_AXI_DATA_WIDTH / 8,
    parameter int IW   = AXI_ID_WIDTH,
    parameter int AW   = AXI_ADDR_WIDTH,
    parameter int DFI_DATA_WIDTH = DW,
    parameter int DFI_STRB_WIDTH = DW / 8,
    parameter int DFI_EN_WIDTH   = DFI_RATE,
    parameter int DFI_VALID_WIDTH = DFI_RATE,
    parameter int DFI_ADDR_BUS_W = ROW_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W = $clog2(NUM_BANKS) * DFI_RATE,
    parameter int DFI_CTRL_BUS_W = 1 * DFI_RATE,
    parameter int DFI_CS_BUS_W   = NUM_RANKS * DFI_RATE,
    parameter int CSR_ADDR_W     = 12
) (
    input  logic aclk, aresetn, dfi_clk, dfi_rstn,

    // ---- register cpuif (PeakRDL passthrough) ----
    input  logic                    s_cpuif_req,
    input  logic                    s_cpuif_req_is_wr,
    input  logic [CSR_ADDR_W-1:0]   s_cpuif_addr,
    input  logic [31:0]             s_cpuif_wr_data,
    input  logic [31:0]             s_cpuif_wr_biten,
    output logic                    s_cpuif_req_stall_wr,
    output logic                    s_cpuif_req_stall_rd,
    output logic                    s_cpuif_rd_ack,
    output logic                    s_cpuif_rd_err,
    output logic [31:0]             s_cpuif_rd_data,
    output logic                    s_cpuif_wr_ack,
    output logic                    s_cpuif_wr_err,

    output logic                    init_done_o,

    // ---- test: refresh alignment (memory-controllers MC-025) ----
    // One-cycle pulse, synchronous to aclk: reloads the tREFI countdown with
    // the programmed tREFI, so the char harness can start refresh a fixed
    // number of cycles after a run's launch. Tie 0 in a product; with it 0
    // the controller is unchanged.
    input  logic                    refi_reload_i,

    // ---- Ocelus packet writer (HAS_MON; idle when 0) ----
    output logic           mon_irq_o,          // one pulse per error record landed
    output logic           m_axil_mon_awvalid,
    input  logic           m_axil_mon_awready,
    output logic [31:0]    m_axil_mon_awaddr,
    output logic [2:0]     m_axil_mon_awprot,
    output logic           m_axil_mon_wvalid,
    input  logic           m_axil_mon_wready,
    output logic [63:0]    m_axil_mon_wdata,
    output logic [7:0]     m_axil_mon_wstrb,
    input  logic           m_axil_mon_bvalid,
    output logic           m_axil_mon_bready,
    input  logic [1:0]     m_axil_mon_bresp,
    // ---- host AXI4 (HOST_AXI_DATA_WIDTH) ----
    input  logic [IW-1:0]  s_axi_awid,   input logic [AW-1:0] s_axi_awaddr,
    input  logic [7:0]     s_axi_awlen,  input logic [2:0]    s_axi_awsize,
    input  logic [1:0]     s_axi_awburst,input logic          s_axi_awlock,
    input  logic [3:0]     s_axi_awcache,input logic [2:0]    s_axi_awprot,
    input  logic [3:0]     s_axi_awqos,  input logic [3:0]    s_axi_awregion,
    input  logic [AXI_USER_WIDTH-1:0] s_axi_awuser, input logic s_axi_awvalid,
    output logic           s_axi_awready,
    input  logic [HOST_AXI_DATA_WIDTH-1:0] s_axi_wdata,
    input  logic [HSW-1:0] s_axi_wstrb,
    input  logic           s_axi_wlast,  input logic [AXI_USER_WIDTH-1:0] s_axi_wuser,
    input  logic           s_axi_wvalid, output logic         s_axi_wready,
    output logic [IW-1:0]  s_axi_bid,    output logic [1:0]   s_axi_bresp,
    output logic [AXI_USER_WIDTH-1:0] s_axi_buser, output logic s_axi_bvalid,
    input  logic           s_axi_bready,
    input  logic [IW-1:0]  s_axi_arid,   input logic [AW-1:0] s_axi_araddr,
    input  logic [7:0]     s_axi_arlen,  input logic [2:0]    s_axi_arsize,
    input  logic [1:0]     s_axi_arburst,input logic          s_axi_arlock,
    input  logic [3:0]     s_axi_arcache,input logic [2:0]    s_axi_arprot,
    input  logic [3:0]     s_axi_arqos,  input logic [3:0]    s_axi_arregion,
    input  logic [AXI_USER_WIDTH-1:0] s_axi_aruser, input logic s_axi_arvalid,
    output logic           s_axi_arready,
    output logic [IW-1:0]  s_axi_rid,    output logic [HOST_AXI_DATA_WIDTH-1:0] s_axi_rdata,
    output logic [1:0]     s_axi_rresp,  output logic          s_axi_rlast,
    output logic [AXI_USER_WIDTH-1:0] s_axi_ruser, output logic s_axi_rvalid,
    input  logic           s_axi_rready,

    // ---- DFI 2.1 pin bus (straight through) ----
    output logic [DFI_ADDR_BUS_W-1:0]  dfi_address_o,
    output logic [DFI_BANK_BUS_W-1:0]  dfi_bank_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_cas_n_o, dfi_ras_n_o, dfi_we_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_cs_n_o, dfi_odt_o,
    output logic [DFI_DATA_WIDTH-1:0]  dfi_wrdata_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_wrdata_en_o,
    output logic [DFI_STRB_WIDTH-1:0]  dfi_wrdata_mask_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_rddata_en_o,
    input  logic [DFI_DATA_WIDTH-1:0]  dfi_rddata_i,
    input  logic [DFI_VALID_WIDTH-1:0] dfi_rddata_valid_i,
    output logic                       dfi_init_start_o,
    input  logic                       dfi_init_complete_i
);

    granite_top_geared #(
        // ---- aplite's options ----
        .NUM_ENTRIES      (8),
        .STORE_QUEUES     (2),
        .DUAL_ISSUE       (1'b0),
        .HAS_PAGE_POLICY  (1'b0),
        .HAS_AGE          (1'b0),
        .RD_RET_DEPTH     (32),
        .FIXED_TIMINGS    (FIXED_TIMINGS),
        .T_RCD (T_RCD), .T_RP  (T_RP),  .T_RAS (T_RAS), .T_RC  (T_RC),
        .T_WR  (T_WR),  .T_RTP (T_RTP), .T_FAW (T_FAW), .T_RRD (T_RRD),
        .T_WTR (T_WTR), .T_RTW (T_RTW), .T_CCD (T_CCD), .T_RFC (T_RFC),
        .T_RP_AP_RD (T_RP_AP_RD), .T_RP_AP_WR (T_RP_AP_WR),
        .GRANITE_PERF_CNT (APLITE_PERF_CNT),
        // ---- geometry ----
        .HOST_AXI_DATA_WIDTH (HOST_AXI_DATA_WIDTH),
        .AXI_USER_WIDTH   (AXI_USER_WIDTH),
        .AXI_ID_WIDTH     (AXI_ID_WIDTH),
        .AXI_ADDR_WIDTH   (AXI_ADDR_WIDTH),
        .NUM_RANKS        (NUM_RANKS),
        .NUM_BANKS        (NUM_BANKS),
        .ROW_WIDTH        (ROW_WIDTH),
        .COL_WIDTH        (COL_WIDTH),
        .DFI_RATE         (DFI_RATE),
        .DRAM_BEAT_WIDTH  (DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH(DRAM_DEVICE_WIDTH),
        .DRAM_BL          (DRAM_BL),
        .HAS_LPDDR2       (HAS_LPDDR2),
        .DFI_CDC_EN       (DFI_CDC_EN),
        .CSR_ADDR_W       (CSR_ADDR_W)
    ) u_granite (.*);

endmodule : aplite_top_geared
