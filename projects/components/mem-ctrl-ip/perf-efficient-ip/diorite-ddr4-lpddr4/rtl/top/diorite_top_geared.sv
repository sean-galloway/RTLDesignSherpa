// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: diorite_top_geared
// Purpose: The diorite (DDR4 perf-efficient product) host-facing top.
//          gabbro_top_geared's shape on diorite_core:
//            - host AXI at a free data width, geared to diorite_core's DFI-word
//              AXI (DW = DRAM_BEAT_WIDTH * DFI_RATE = 256 at the sim design
//              point) by the formally-verified axi4_dwidth_converter_wr / _rd;
//              bypassed by a generate when HOST_AXI_DATA_WIDTH == DW;
//            - the PeakRDL diorite_csr block on a PeakRDL cpuif passthrough
//              (gabbro's CSR bus flavour), driving every CSR-fed diorite_core
//              input by field name and taking every status and telemetry
//              output back as a read-only field;
//            - the tRTW floor at the PHY read window (granite / scoria BUG-014);
//            - one reset_sync per clock domain (diorite_core uses aresetn /
//              dfi_rstn as given and leaves synchronization to the top);
//            - the DDR4 DFI 4.0 pin bus straight out (one command per DFI
//              cycle: no per-phase command buses), with dfi_reset_n, dfi_cke,
//              dfi_act_n, dfi_bg, the data-phase chip selects and the
//              write-leveling handshake.
// Parameters:
//   - HOST_AXI_DATA_WIDTH: host AXI data width; must relate to DW by a power
//     of two (G:1 or 1:G). Default 128 (half the DFI word).
//   - AXI_USER_WIDTH: AXI user width carried to the core (UW).
//   - geometry / knobs: as diorite_core, defaults = diorite_pkg (sim point).
//   - DIR_BATCH_MAX: the direction register's column cap; SCHED_WR_WM.
//     wr_batch_max reads the package value.
//   - CSR_ADDR_W: the CSR block's address width (12, a 4 KB map).
// Notes:
//   - memtype is PHY_TIMING.memtype (0 = DDR4, 1 = LPDDR4), carried to the
//     core as andesite does; only the DDR4 branch is built (LPDDR4 latches
//     STATUS.init_error).
//   - init starts by itself out of reset (the DDR4 sequencer does not wait for
//     dfi_init_complete, MC-066); software programs INIT_* / MR0..MR6 and
//     pulses CTRL.init_force_restart, only while the controller is idle (no
//     restart quiesce, MC-066). See regs/diorite_csr.rdl.
//
// Documentation: config/product_config.md ; regs/generated/docs/diorite_csr.md
`timescale 1ns / 1ps

module diorite_top_geared
    import mc_common_pkg::*;
    import diorite_pkg::*;
#(
    // the scheduler settings (CFG_*): one file per controller, see its header
`include "diorite_sched_cfg.svh"
    // ---- host AXI data width (free) ----
    parameter int HOST_AXI_DATA_WIDTH = 128,
    parameter int AXI_USER_WIDTH  = 8,

    // ---- core geometry (mirror diorite_core) ----
    parameter int AXI_ID_WIDTH    = 8,
    parameter int AXI_ADDR_WIDTH  = 32,
    parameter int NUM_RANKS       = DIORITE_NUM_RANKS,
    parameter int NUM_CS          = NUM_RANKS,
    parameter int NUM_BANKS       = DIORITE_NUM_BANKS,
    parameter int ROW_WIDTH       = DIORITE_ROW_WIDTH,
    parameter int COL_WIDTH       = DIORITE_COL_WIDTH,
    parameter int NUM_BG          = DIORITE_NUM_BG,
    parameter int ADDR_WIDTH      = DIORITE_ADDR_WIDTH,
    parameter int DFI_RATE        = DIORITE_DFI_RATE,
    parameter int DRAM_BEAT_WIDTH = DIORITE_DRAM_BEAT_WIDTH,
    parameter int DRAM_DEVICE_WIDTH = DIORITE_DRAM_DEVICE_WIDTH,
    parameter int DRAM_BL         = DIORITE_DRAM_BL,
    parameter int NUM_ENTRIES     = CFG_NUM_ENTRIES,
    parameter int RD_RET_DEPTH    = 32,
    parameter int CMD_DELAY       = 0,
    parameter int AGE_WIDTH       = 16,
    // 1 = mc_store_bank_fifo; 0 = entry store, archived, elaboration error
    parameter int STORE_BACKEND   = 1,
    parameter int BANK_FIFO_DEPTH = 8,    // 0 = NUM_ENTRIES (pool-only admission)
    parameter bit HEAD2_EN        = 1'b1, // 0 = one head record per bank (FIFO store)
    parameter bit DFI_CDC_EN      = 1'b1, // 0 = aclk and dfi_clk are one clock
    // AXI-plane / scheduler / DFI knobs, diorite_core's (= gabbro's) defaults
    parameter int AXI_SKID_DEPTH   = 2,
    parameter bit HAS_PAGE_POLICY  = CFG_HAS_PAGE_POLICY,
    parameter int BANK_CAP_MIXED   = 6,
    // store pool age across the bank queues (granite MC-058, ported
    // 2026-12-26); 0 compiles the ages out
    parameter bit HAS_AGE          = 1'b1,
    parameter bit PP_TIMEOUT_CLOSE = CFG_PP_TIMEOUT_CLOSE,
    parameter int BANK_TW          = CFG_BANK_TW,
    parameter bit BANK_EVT_REG     = CFG_BANK_EVT_REG,
    parameter bit NARROW_EN        = 1'b0,
    // performance counters (PERF_* CSRs); 0 = not built, the registers read 0
    parameter bit DIORITE_PERF_CNT = 1'b0,
    // Ocelus observability (mc_ocelus_plane in the core; MON_* CSRs at 0x200)
    parameter bit          HAS_MON        = 1'b0,
    parameter int          MON_ACLK_MHZ   = DIORITE_ACLK_MHZ,
    parameter logic [7:0]  MON_UNIT_ID    = 8'h20,
    parameter logic [15:0] MON_AGENT_RD   = 16'h0010,
    parameter logic [15:0] MON_AGENT_WR   = 16'h0011,
    parameter logic [15:0] MON_AGENT_CORE = 16'h0012,
    parameter int DFI_CMD_FIFO_DEPTH = 8,
    parameter int DFI_WD_FIFO_DEPTH  = 16,
    parameter int DFI_RD_FIFO_DEPTH  = 4,
    parameter int DIR_BATCH_MAX   = DIORITE_DIR_BATCH_MAX,
    parameter bit FIXED_TIMINGS   = 1'b0,  // 1 = T_* constants replace the TIMINGS CSRs
    // diorite_core's T_* defaults (DDR4-1600 at 200 MHz, see its header)
    parameter int T_RCD  = 3,   parameter int T_RP  = 3,  parameter int T_RAS = 7,
    parameter int T_RC   = 10,  parameter int T_WR  = 7,  parameter int T_RTP = 2,
    parameter int T_FAW  = 5,   parameter int T_RRD = 1,  parameter int T_WTR = 5,
    parameter int T_RTW  = 2,   parameter int T_CCD = 1,
    parameter int T_RRD_L = 2,  parameter int T_CCD_L = 2,
    parameter int T_RFC = 52,   parameter int T_RFC_2X = 32, parameter int T_RFC_4X = 22,
    parameter int T_RP_AP_RD = 3, parameter int T_RP_AP_WR = 3,

    // ---- derived ----
    parameter int DW   = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int CSW  = DW / 8,
    parameter int HSW  = HOST_AXI_DATA_WIDTH / 8,
    parameter int IW   = AXI_ID_WIDTH,
    parameter int AW   = AXI_ADDR_WIDTH,
    parameter int DFI_DATA_WIDTH  = DW,
    parameter int DFI_STRB_WIDTH  = DW / 8,
    parameter int DFI_EN_WIDTH    = DFI_RATE,
    parameter int DFI_VALID_WIDTH = DFI_RATE,
    parameter int BKW             = $clog2(NUM_BANKS),
    parameter int CSR_ADDR_W      = 12,
    parameter int PHW             = (DFI_RATE > 1) ? $clog2(DFI_RATE) : 1,
    // The active DFI gear is the build's DFI_RATE (DFI_PHASE.gear_ratio is
    // read-only and driven from this parameter), as on gabbro.
    parameter int GEAR_RATIO      = (DFI_RATE > 1) ? $clog2(DFI_RATE) : 0
) (
    input  logic aclk,
    input  logic aresetn,
    input  logic dfi_clk,
    input  logic dfi_rstn,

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
    output logic                    init_err_o,

    // ---- test: refresh alignment (memory-controllers MC-025); tie 0 in a product ----
    input  logic                    refi_reload_i,

    // ---- Ocelus packet writer (HAS_MON; idle when 0) ----
    output logic           mon_irq_o,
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

    // ---- DFI 4.0 pin bus (straight through from diorite_core) ----
    output logic [ADDR_WIDTH-1:0]      dfi_address_o,
    output logic [BKW-1:0]             dfi_bank_o,       // flat {BG, BA}; BA = [1:0]
    output logic [1:0]                 dfi_bg_o,
    output logic                       dfi_act_n_o,
    output logic                       dfi_ras_n_o,
    output logic                       dfi_cas_n_o,
    output logic                       dfi_we_n_o,
    output logic [NUM_RANKS-1:0]       dfi_cs_o,         // active low (CS_n)
    output logic                       dfi_cke_o,
    output logic [NUM_RANKS-1:0]       dfi_odt_o,
    output logic                       dfi_reset_n_o,    // DDR4 RESET_n (aclk-domain level)
    output logic                       dfi_parity_in_o,
    output logic [DFI_DATA_WIDTH-1:0]  dfi_wrdata_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_wrdata_en_o,
    output logic [DFI_STRB_WIDTH-1:0]  dfi_wrdata_mask_o,
    output logic [NUM_RANKS-1:0]       dfi_wrdata_cs_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_rddata_en_o,
    input  logic [DFI_DATA_WIDTH-1:0]  dfi_rddata_i,
    input  logic [DFI_VALID_WIDTH-1:0] dfi_rddata_valid_i,
    input  logic [DFI_STRB_WIDTH-1:0]  dfi_rddata_dbi_i,
    output logic [NUM_RANKS-1:0]       dfi_rddata_cs_o,
    output logic                       dfi_init_start_o,
    input  logic                       dfi_init_complete_i,
    // write-leveling handshake (per CS)
    output logic [NUM_CS-1:0]          dfi_phylvl_req_cs_n_o,
    input  logic [NUM_CS-1:0]          dfi_phylvl_ack_cs_n_i,
    output logic [NUM_CS-1:0]          dfi_phy_wrlvl_cs_n_o,
    output logic                       dfi_wrlvl_strobe_o,
    input  logic                       dfi_prime_dq_i      // dfi_clk domain
);

    // ===================================================================
    // HARD WIDTH CONSTRAINT: HOST_AXI_DATA_WIDTH and the DFI word DW must
    // relate by a power-of-two ratio (the converters' contract). An
    // elaboration-time check, not an assertion.
    // ===================================================================
    localparam int W_HI  = (HOST_AXI_DATA_WIDTH >= DW) ? HOST_AXI_DATA_WIDTH : DW;
    localparam int W_LO  = (HOST_AXI_DATA_WIDTH >= DW) ? DW : HOST_AXI_DATA_WIDTH;
    localparam int W_RAT = W_HI / W_LO;
    localparam bit W_OK  = (W_LO >= 8) && (W_HI % W_LO == 0)
                         && (W_RAT == (1 << $clog2(W_RAT)));
    generate
        if (!W_OK) begin : g_bad_width
            $error("diorite_top_geared: HOST_AXI_DATA_WIDTH=%0d and DW=%0d %s",
                   HOST_AXI_DATA_WIDTH, DW, "must relate by a power-of-two ratio");
        end
    endgenerate

    // ---- tRTW floor geometry: one read's DQ occupancy in DFI cycles. Same
    // derivation as diorite_core's RD_EN_CYC_CORE (a phase carries
    // DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH device beats): BL8 over 4 phases of
    // 64 b on a 32-bit DQ is ONE DFI cycle.
    localparam int BL_SHIFT_TOP  = (DRAM_BEAT_WIDTH > DRAM_DEVICE_WIDTH)
                                 ? $clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH) : 0;
    localparam int BL_PHASES_TOP = DRAM_BL >> BL_SHIFT_TOP;
    localparam int RD_EN_CYC_TOP = (BL_PHASES_TOP + DFI_RATE - 1) / DFI_RATE;

    // ---- synchronized resets ----
    logic w_aresetn;
    logic w_dfi_rstn;

    // ---- core-side (DW-width) AXI nets between the converters and diorite_core ----
    logic [IW-1:0]  c_awid;   logic [AW-1:0] c_awaddr;
    logic [7:0]     c_awlen;  logic [2:0]    c_awsize;
    logic [1:0]     c_awburst;logic          c_awlock;
    logic [3:0]     c_awcache;logic [2:0]    c_awprot;
    logic [3:0]     c_awqos;  logic [3:0]    c_awregion;
    logic [AXI_USER_WIDTH-1:0] c_awuser;
    logic           c_awvalid, c_awready;
    logic [DW-1:0]  c_wdata;  logic [CSW-1:0] c_wstrb;
    logic           c_wlast;  logic [AXI_USER_WIDTH-1:0] c_wuser;
    logic           c_wvalid, c_wready;
    logic [IW-1:0]  c_bid;    logic [1:0]    c_bresp;
    logic [AXI_USER_WIDTH-1:0] c_buser;
    logic           c_bvalid, c_bready;
    logic [IW-1:0]  c_arid;   logic [AW-1:0] c_araddr;
    logic [7:0]     c_arlen;  logic [2:0]    c_arsize;
    logic [1:0]     c_arburst;logic          c_arlock;
    logic [3:0]     c_arcache;logic [2:0]    c_arprot;
    logic [3:0]     c_arqos;  logic [3:0]    c_arregion;
    logic [AXI_USER_WIDTH-1:0] c_aruser;
    logic           c_arvalid, c_arready;
    logic [IW-1:0]  c_rid;    logic [DW-1:0] c_rdata;
    logic [1:0]     c_rresp;  logic          c_rlast;
    logic [AXI_USER_WIDTH-1:0] c_ruser;
    logic           c_rvalid, c_rready;

    // ---- CSR block ----
    diorite_csr_pkg::diorite_csr__in_t  hwif_in;
    diorite_csr_pkg::diorite_csr__out_t hwif_out;

    // ---- core status / telemetry, back to the CSR read-only fields ----
    logic [3:0]  w_ref_pending;
    logic [15:0] w_ref_refi_cnt;
    logic [3:0]  w_ref_drain_remaining;
    logic [15:0] w_ref_grants_total;
    logic [3:0]  w_ref_pullin_credit;
    logic [15:0] w_ref_postpone_events;
    logic [15:0] w_ref_pullin_events;
    logic        w_wrlvl_en;
    logic [2:0]  w_rtt_nom, w_rtt_wr, w_rtt_park;
    logic        w_rd_dbi_en, w_wr_dbi_en, w_parity_en;
    logic        w_zq_busy, w_zq_overdue;
    logic [15:0] w_zq_total;
    logic [31:0] w_zq_interval_cnt;
    logic        w_wl_result_valid, w_wl_result, w_wl_timeout, w_wl_ever_done;
    logic [15:0] w_wl_attempts, w_wl_flips;
    logic [2:0]  w_wl_state;
    logic [31:0] w_stat_wr_merge, w_stat_rd_merge;
    mc_perf_stat_t w_perf;
    mc_age_perf_stat_t w_perf_age;

    // ---- Ocelus: MON_* CSRs -> the core's config struct, status back ----
    mc_mon_cfg_t  w_mon_cfg;
    mc_mon_stat_t w_mon_stat;

    // ---- config decoded from the CSR ----
    page_policy_e w_page_policy;
    memtype_e     w_memtype;
    logic [8:0]   w_t_rtw_floor_raw;
    logic [7:0]   w_t_rtw_floor, w_t_rtw_eff;

    // ===================================================================
    // Boundary reset synchronization: aresetn and dfi_rstn are treated as
    // asynchronous-assert inputs of unknown deassert quality. One N=3
    // reset_sync per clock domain (scoria_top's pair; diorite_core's header
    // leaves this to the top). Each resets a whole domain, so REPLICATED_OUT
    // (handbook reset-and-clocking: the synchronizer's one output net is the
    // recovery path of the whole domain).
    // ===================================================================
    reset_sync #(
        .N             (3),
        .KEEP_ATTRS    (1'b1),
        .IN_ACTIVE_LOW (1'b1),
        .OUT_ACTIVE_LOW(1'b1),
        .ASYNC_ASSERT  (1'b1),
        .REPLICATED_OUT(1'b1)
    ) u_reset_sync_aclk (
        .clk        (aclk),
        .rst_n      (aresetn),
        .sync_rst_n (w_aresetn)
    );

    reset_sync #(
        .N             (3),
        .KEEP_ATTRS    (1'b1),
        .IN_ACTIVE_LOW (1'b1),
        .OUT_ACTIVE_LOW(1'b1),
        .ASYNC_ASSERT  (1'b1),
        .REPLICATED_OUT(1'b1)
    ) u_reset_sync_dfi_clk (
        .clk        (dfi_clk),
        .rst_n      (dfi_rstn),
        .sync_rst_n (w_dfi_rstn)
    );

    // ===================================================================
    // Host AXI gearing
    // ===================================================================
    generate
    if (HOST_AXI_DATA_WIDTH == DW) begin : g_direct
        assign c_awid=s_axi_awid; assign c_awaddr=s_axi_awaddr; assign c_awlen=s_axi_awlen;
        assign c_awsize=s_axi_awsize; assign c_awburst=s_axi_awburst; assign c_awlock=s_axi_awlock;
        assign c_awcache=s_axi_awcache; assign c_awprot=s_axi_awprot; assign c_awqos=s_axi_awqos;
        assign c_awregion=s_axi_awregion; assign c_awuser=s_axi_awuser;
        assign c_awvalid=s_axi_awvalid;
        assign s_axi_awready=c_awready;
        assign c_wdata=s_axi_wdata; assign c_wstrb=s_axi_wstrb; assign c_wlast=s_axi_wlast;
        assign c_wuser=s_axi_wuser; assign c_wvalid=s_axi_wvalid; assign s_axi_wready=c_wready;
        assign s_axi_bid=c_bid; assign s_axi_bresp=c_bresp; assign s_axi_buser=c_buser;
        assign s_axi_bvalid=c_bvalid; assign c_bready=s_axi_bready;
        assign c_arid=s_axi_arid; assign c_araddr=s_axi_araddr; assign c_arlen=s_axi_arlen;
        assign c_arsize=s_axi_arsize; assign c_arburst=s_axi_arburst; assign c_arlock=s_axi_arlock;
        assign c_arcache=s_axi_arcache; assign c_arprot=s_axi_arprot; assign c_arqos=s_axi_arqos;
        assign c_arregion=s_axi_arregion; assign c_aruser=s_axi_aruser;
        assign c_arvalid=s_axi_arvalid;
        assign s_axi_arready=c_arready;
        assign s_axi_rid=c_rid; assign s_axi_rdata=c_rdata; assign s_axi_rresp=c_rresp;
        assign s_axi_rlast=c_rlast; assign s_axi_ruser=c_ruser; assign s_axi_rvalid=c_rvalid;
        assign c_rready=s_axi_rready;
    end else begin : g_conv
        axi4_dwidth_converter_wr #(
            .S_AXI_DATA_WIDTH(HOST_AXI_DATA_WIDTH),
            .M_AXI_DATA_WIDTH(DW),
            .AXI_ID_WIDTH    (IW),
            .AXI_ADDR_WIDTH  (AW),
            .AXI_USER_WIDTH  (AXI_USER_WIDTH)
        ) u_wr_conv (
            .aclk          (aclk),
            .aresetn       (w_aresetn),
            .s_axi_awid    (s_axi_awid),
            .s_axi_awaddr  (s_axi_awaddr),
            .s_axi_awlen   (s_axi_awlen),
            .s_axi_awsize  (s_axi_awsize),
            .s_axi_awburst (s_axi_awburst),
            .s_axi_awlock  (s_axi_awlock),
            .s_axi_awcache (s_axi_awcache),
            .s_axi_awprot  (s_axi_awprot),
            .s_axi_awqos   (s_axi_awqos),
            .s_axi_awregion(s_axi_awregion),
            .s_axi_awuser  (s_axi_awuser),
            .s_axi_awvalid (s_axi_awvalid),
            .s_axi_awready (s_axi_awready),
            .s_axi_wdata   (s_axi_wdata),
            .s_axi_wstrb   (s_axi_wstrb),
            .s_axi_wlast   (s_axi_wlast),
            .s_axi_wuser   (s_axi_wuser),
            .s_axi_wvalid  (s_axi_wvalid),
            .s_axi_wready  (s_axi_wready),
            .s_axi_bid     (s_axi_bid),
            .s_axi_bresp   (s_axi_bresp),
            .s_axi_buser   (s_axi_buser),
            .s_axi_bvalid  (s_axi_bvalid),
            .s_axi_bready  (s_axi_bready),
            .m_axi_awid    (c_awid),
            .m_axi_awaddr  (c_awaddr),
            .m_axi_awlen   (c_awlen),
            .m_axi_awsize  (c_awsize),
            .m_axi_awburst (c_awburst),
            .m_axi_awlock  (c_awlock),
            .m_axi_awcache (c_awcache),
            .m_axi_awprot  (c_awprot),
            .m_axi_awqos   (c_awqos),
            .m_axi_awregion(c_awregion),
            .m_axi_awuser  (c_awuser),
            .m_axi_awvalid (c_awvalid),
            .m_axi_awready (c_awready),
            .m_axi_wdata   (c_wdata),
            .m_axi_wstrb   (c_wstrb),
            .m_axi_wlast   (c_wlast),
            .m_axi_wuser   (c_wuser),
            .m_axi_wvalid  (c_wvalid),
            .m_axi_wready  (c_wready),
            .m_axi_bid     (c_bid),
            .m_axi_bresp   (c_bresp),
            .m_axi_buser   (c_buser),
            .m_axi_bvalid  (c_bvalid),
            .m_axi_bready  (c_bready)
        );

        axi4_dwidth_converter_rd #(
            .S_AXI_DATA_WIDTH(HOST_AXI_DATA_WIDTH),
            .M_AXI_DATA_WIDTH(DW),
            .AXI_ID_WIDTH    (IW),
            .AXI_ADDR_WIDTH  (AW),
            .AXI_USER_WIDTH  (AXI_USER_WIDTH)
        ) u_rd_conv (
            .aclk          (aclk),
            .aresetn       (w_aresetn),
            .s_axi_arid    (s_axi_arid),
            .s_axi_araddr  (s_axi_araddr),
            .s_axi_arlen   (s_axi_arlen),
            .s_axi_arsize  (s_axi_arsize),
            .s_axi_arburst (s_axi_arburst),
            .s_axi_arlock  (s_axi_arlock),
            .s_axi_arcache (s_axi_arcache),
            .s_axi_arprot  (s_axi_arprot),
            .s_axi_arqos   (s_axi_arqos),
            .s_axi_arregion(s_axi_arregion),
            .s_axi_aruser  (s_axi_aruser),
            .s_axi_arvalid (s_axi_arvalid),
            .s_axi_arready (s_axi_arready),
            .s_axi_rid     (s_axi_rid),
            .s_axi_rdata   (s_axi_rdata),
            .s_axi_rresp   (s_axi_rresp),
            .s_axi_rlast   (s_axi_rlast),
            .s_axi_ruser   (s_axi_ruser),
            .s_axi_rvalid  (s_axi_rvalid),
            .s_axi_rready  (s_axi_rready),
            .m_axi_arid    (c_arid),
            .m_axi_araddr  (c_araddr),
            .m_axi_arlen   (c_arlen),
            .m_axi_arsize  (c_arsize),
            .m_axi_arburst (c_arburst),
            .m_axi_arlock  (c_arlock),
            .m_axi_arcache (c_arcache),
            .m_axi_arprot  (c_arprot),
            .m_axi_arqos   (c_arqos),
            .m_axi_arregion(c_arregion),
            .m_axi_aruser  (c_aruser),
            .m_axi_arvalid (c_arvalid),
            .m_axi_arready (c_arready),
            .m_axi_rid     (c_rid),
            .m_axi_rdata   (c_rdata),
            .m_axi_rresp   (c_rresp),
            .m_axi_rlast   (c_rlast),
            .m_axi_ruser   (c_ruser),
            .m_axi_rvalid  (c_rvalid),
            .m_axi_rready  (c_rready)
        );
    end
    endgenerate

    // ===================================================================
    // CSR block and its hardware interface
    // ===================================================================
    always_comb begin
        w_mon_cfg.rd_enable           = hwif_out.MON_CTRL.RD_EN.value;
        w_mon_cfg.wr_enable           = hwif_out.MON_CTRL.WR_EN.value;
        w_mon_cfg.core_enable         = hwif_out.MON_CTRL.CORE_EN.value;
        w_mon_cfg.error_enable        = hwif_out.MON_CTRL.ERROR_EN.value;
        w_mon_cfg.compl_enable        = hwif_out.MON_CTRL.COMPL_EN.value;
        w_mon_cfg.timeout_enable      = hwif_out.MON_CTRL.TIMEOUT_EN.value;
        w_mon_cfg.threshold_enable    = hwif_out.MON_CTRL.THRESH_EN.value;
        w_mon_cfg.timeout_us          = hwif_out.MON_CTRL.TIMEOUT_US.value;
        w_mon_cfg.freq_sel            = hwif_out.MON_CTRL.FREQ_SEL.value;
        w_mon_cfg.active_threshold    = hwif_out.MON_CORE_EV.ACTIVE_THRESH.value;
        w_mon_cfg.latency_threshold   = hwif_out.MON_LATENCY_THRESH.VAL.value;
        w_mon_cfg.axi_pkt_mask        = hwif_out.MON_ROUTE.PKT_MASK.value;
        w_mon_cfg.core_ev_en          = hwif_out.MON_CORE_EV.EV_EN.value;
        w_mon_cfg.err_select          = hwif_out.MON_ROUTE.ERR_SELECT.value;
        w_mon_cfg.base_addr           = hwif_out.MON_BASE_ADDR.VAL.value;
        w_mon_cfg.limit_addr          = hwif_out.MON_LIMIT_ADDR.VAL.value;
        w_mon_cfg.flush_watermark     = hwif_out.MON_WATERMARK.FLUSH.value;
        w_mon_cfg.err_base_addr       = hwif_out.MON_ERR_BASE_ADDR.VAL.value;
        w_mon_cfg.err_limit_addr      = hwif_out.MON_ERR_LIMIT_ADDR.VAL.value;
        w_mon_cfg.err_flush_watermark = hwif_out.MON_WATERMARK.ERR_FLUSH.value;
    end

    always_comb begin
        hwif_in = '{default: '0};
        // FIXED_TIMINGS: the registers hold what the scheduler was built with,
        // so a host write is ignored and a read-back tells the truth.
        if (FIXED_TIMINGS) begin
            hwif_in.TIMINGS_RC_RCD_RP_RAS.tRCD = '{next: 8'(T_RCD), we: 1'b1};
            hwif_in.TIMINGS_RC_RCD_RP_RAS.tRP = '{next: 8'(T_RP), we: 1'b1};
            hwif_in.TIMINGS_RC_RCD_RP_RAS.tRAS = '{next: 8'(T_RAS), we: 1'b1};
            hwif_in.TIMINGS_RC_RCD_RP_RAS.tRC = '{next: 8'(T_RC), we: 1'b1};
            hwif_in.TIMINGS_RP_AP.tRP_AP_RD = '{next: 8'(T_RP_AP_RD), we: 1'b1};
            hwif_in.TIMINGS_RP_AP.tRP_AP_WR = '{next: 8'(T_RP_AP_WR), we: 1'b1};
            hwif_in.TIMINGS_CL_CWL_WR.tWR = '{next: 8'(T_WR), we: 1'b1};
            hwif_in.TIMINGS_RTP_RTW.tRTP = '{next: 8'(T_RTP), we: 1'b1};
            hwif_in.TIMINGS_RTP_RTW.tRTW = '{next: 8'(T_RTW), we: 1'b1};
            hwif_in.TIMINGS_RRD_FAW_WTR_CCD.tFAW = '{next: 8'(T_FAW), we: 1'b1};
            hwif_in.TIMINGS_RRD_FAW_WTR_CCD.tRRD = '{next: 8'(T_RRD), we: 1'b1};
            hwif_in.TIMINGS_RRD_FAW_WTR_CCD.tWTR = '{next: 8'(T_WTR), we: 1'b1};
            hwif_in.TIMINGS_RRD_FAW_WTR_CCD.tCCD = '{next: 8'(T_CCD), we: 1'b1};
            hwif_in.TIMINGS_RFC_REFI.tRFC = '{next: 16'(T_RFC), we: 1'b1};
            hwif_in.TIMINGS_RFC_FGR.tRFC_2x = '{next: 16'(T_RFC_2X), we: 1'b1};
            hwif_in.TIMINGS_RFC_FGR.tRFC_4x = '{next: 16'(T_RFC_4X), we: 1'b1};
            hwif_in.TIMINGS_BG_LS.tCCD_L = '{next: 8'(T_CCD_L), we: 1'b1};
            hwif_in.TIMINGS_BG_LS.tCCD_S = '{next: 8'(T_CCD), we: 1'b1};
            hwif_in.TIMINGS_BG_LS.tRRD_L = '{next: 8'(T_RRD_L), we: 1'b1};
            hwif_in.TIMINGS_BG_LS.tRRD_S = '{next: 8'(T_RRD), we: 1'b1};
        end
        hwif_in.STATUS.init_done.next                  = init_done_o;
        hwif_in.STATUS.init_error.next                 = init_err_o;
        // mode-register shadow policy decode (MR_DECODE)
        hwif_in.MR_DECODE.rtt_nom.next                 = w_rtt_nom;
        hwif_in.MR_DECODE.rtt_wr.next                  = w_rtt_wr;
        hwif_in.MR_DECODE.rtt_park.next                = w_rtt_park;
        hwif_in.MR_DECODE.rd_dbi_en.next               = w_rd_dbi_en;
        hwif_in.MR_DECODE.wr_dbi_en.next               = w_wr_dbi_en;
        hwif_in.MR_DECODE.parity_enable.next           = w_parity_en;
        // ZQ calibration
        hwif_in.ZQ_STATUS.zqcs_total.next              = w_zq_total;
        hwif_in.ZQ_STATUS.zq_busy.next                 = w_zq_busy;
        hwif_in.ZQ_STATUS.zq_overdue.next              = w_zq_overdue;
        hwif_in.ZQ_OBS_INTERVAL.zq_interval_cnt.next   = w_zq_interval_cnt;
        // write leveling
        hwif_in.WRLVL_STATUS0.wrlvl_attempts.next      = w_wl_attempts;
        hwif_in.WRLVL_STATUS0.wrlvl_flips.next         = w_wl_flips;
        hwif_in.WRLVL_STATUS1.wrlvl_result.next        = w_wl_result;
        hwif_in.WRLVL_STATUS1.wrlvl_result_valid.next  = w_wl_result_valid;
        hwif_in.WRLVL_STATUS1.wrlvl_timeout.next       = w_wl_timeout;
        hwif_in.WRLVL_STATUS1.wrlvl_ever_done.next     = w_wl_ever_done;
        hwif_in.WRLVL_STATUS1.wrlvl_state.next         = w_wl_state;
        hwif_in.WRLVL_STATUS1.wrlvl_en.next            = w_wrlvl_en;
        // refresh
        hwif_in.REF_STATUS.ref_pending.next            = w_ref_pending;
        hwif_in.REF_STATUS.drain_remaining.next        = w_ref_drain_remaining;
        hwif_in.REF_STATUS.pullin_credit.next          = w_ref_pullin_credit;
        hwif_in.REF_STATUS.refi_cnt.next               = w_ref_refi_cnt;
        hwif_in.REF_STATS_REF.VAL.next                 = 32'(w_ref_grants_total);
        hwif_in.REF_STATS_POSTPONE.VAL.next            = 32'(w_ref_postpone_events);
        hwif_in.REF_STATS_PULLIN.VAL.next              = 32'(w_ref_pullin_events);
        hwif_in.DFI_PHASE.gear_ratio.next              = 2'(GEAR_RATIO); // build-driven, read-only
        // store combining
        hwif_in.STORE_STATS_MERGE.VAL.next             = w_stat_wr_merge;
        hwif_in.STORE_STATS_RD_MERGE.VAL.next          = w_stat_rd_merge;
        // performance counters: the snapped shadows (all 0 when not built)
        hwif_in.PERF_INFO.built.next                   = DIORITE_PERF_CNT;
        hwif_in.PERF_CYCLES_LO.VAL.next                = w_perf.cycles[31:0];
        hwif_in.PERF_CYCLES_HI.VAL.next                = w_perf.cycles[47:32];
        hwif_in.PERF_CMD_RD.VAL.next                   = w_perf.cmd_rd;
        hwif_in.PERF_CMD_RDA.VAL.next                  = w_perf.cmd_rda;
        hwif_in.PERF_CMD_WR.VAL.next                   = w_perf.cmd_wr;
        hwif_in.PERF_CMD_WRA.VAL.next                  = w_perf.cmd_wra;
        hwif_in.PERF_CMD_ACT.VAL.next                  = w_perf.cmd_act;
        hwif_in.PERF_CMD_PRE.VAL.next                  = w_perf.cmd_pre;
        hwif_in.PERF_ROW_HIT.VAL.next                  = w_perf.row_hit;
        hwif_in.PERF_ROW_EMPTY.VAL.next                = w_perf.row_empty;
        hwif_in.PERF_ROW_CONFLICT.VAL.next             = w_perf.row_conflict;
        hwif_in.PERF_AR_STALL.VAL.next                 = w_perf.ar_stall;
        hwif_in.PERF_RDQ_OCC_SUM_LO.VAL.next           = w_perf.rdq_occ_sum[31:0];
        hwif_in.PERF_RDQ_OCC_SUM_HI.VAL.next           = w_perf.rdq_occ_sum[47:32];
        hwif_in.PERF_RDQ_OCC_MAX.VAL.next              = w_perf.rdq_occ_max;
        hwif_in.PERF_RD_LAT_SUM_LO.VAL.next            = w_perf.rd_lat_sum[31:0];
        hwif_in.PERF_RD_LAT_SUM_HI.VAL.next            = w_perf.rd_lat_sum[47:32];
        hwif_in.PERF_RD_LAT_CNT.VAL.next               = w_perf.rd_lat_cnt;
        hwif_in.PERF_AGE_RET.VAL.next                  = w_perf_age.ret;
        hwif_in.PERF_AGE_RET_OOO.VAL.next              = w_perf_age.ret_ooo;
        hwif_in.PERF_AGE_RET_TIE.VAL.next              = w_perf_age.ret_tie;
        hwif_in.PERF_AGE_CYC_ANY0.VAL.next             = w_perf_age.cyc_any0;
        hwif_in.PERF_AGE_CYC_MULTI0.VAL.next           = w_perf_age.cyc_multi0;
        hwif_in.PERF_AGE_HEADS0_MAX.VAL.next           = w_perf_age.heads0_max;
        hwif_in.PERF_AGE_RET_NONE0.VAL.next            = w_perf_age.ret_none0;
        hwif_in.PERF_AGE_RET_H2_0.VAL.next             = w_perf_age.ret_h2_0;
        hwif_in.PERF_AGE_CYC_H2_0.VAL.next             = w_perf_age.cyc_h2_0;
        hwif_in.PERF_QDEPTH_WR_MAX.VAL.next            = w_perf_age.wq_depth_max;
        hwif_in.PERF_QDEPTH_RD_MAX.VAL.next            = w_perf_age.rq_depth_max;
        hwif_in.PERF_QDEPTH_WR_OVER.VAL.next           = w_perf_age.wq_over;
        hwif_in.PERF_QDEPTH_RD_OVER.VAL.next           = w_perf_age.rq_over;
        // Ocelus
        hwif_in.MON_ERR_STATUS.REC_COUNT.next          = w_mon_stat.err_rec_count;
        hwif_in.MON_ERR_STATUS.DROPPED.next            = w_mon_stat.dropped_count;
        hwif_in.MON_RD_STATS.ERRORS.next               = w_mon_stat.rd_error_count;
        hwif_in.MON_RD_STATS.COMPLETIONS.next          = w_mon_stat.rd_compl_count;
        hwif_in.MON_WR_STATS.ERRORS.next               = w_mon_stat.wr_error_count;
        hwif_in.MON_WR_STATS.COMPLETIONS.next          = w_mon_stat.wr_compl_count;
        hwif_in.MON_CORE_STATS.ERRORS.next             = w_mon_stat.core_error_count;
    end

    diorite_csr u_csr (
        .clk                 (aclk),
        .rst                 (~w_aresetn),
        .s_cpuif_req         (s_cpuif_req),
        .s_cpuif_req_is_wr   (s_cpuif_req_is_wr),
        .s_cpuif_addr        (s_cpuif_addr),
        .s_cpuif_wr_data     (s_cpuif_wr_data),
        .s_cpuif_wr_biten    (s_cpuif_wr_biten),
        .s_cpuif_req_stall_wr(s_cpuif_req_stall_wr),
        .s_cpuif_req_stall_rd(s_cpuif_req_stall_rd),
        .s_cpuif_rd_ack      (s_cpuif_rd_ack),
        .s_cpuif_rd_err      (s_cpuif_rd_err),
        .s_cpuif_rd_data     (s_cpuif_rd_data),
        .s_cpuif_wr_ack      (s_cpuif_wr_ack),
        .s_cpuif_wr_err      (s_cpuif_wr_err),
        .hwif_in             (hwif_in),
        .hwif_out            (hwif_out)
    );

    // ---- page-policy override (REFRESH_TUNING.page_policy_or) ----
    localparam page_policy_e PAGE_POLICY_BUILD_DEFAULT = PAGE_POLICY_OPEN;
    always_comb begin
        unique case (hwif_out.REFRESH_TUNING.page_policy_or.value)
            2'd1:    w_page_policy = PAGE_POLICY_OPEN;
            2'd2:    w_page_policy = PAGE_POLICY_CLOSE;
            default: w_page_policy = PAGE_POLICY_BUILD_DEFAULT;
        endcase
    end

    // ---- tRTW FLOOR (granite / scoria BUG-014): a read's data must leave the
    // DQ bus before the write's arrives, so tRTW is never below
    //   t_rddata_en + RD_EN_CYC_TOP - t_phy_wrlat
    // computed one bit wider and clamped to [0, 255] at both ends: at 0 when
    // t_phy_wrlat exceeds the read window (granite's 8-bit form wraps to ~255
    // there), and at 255 when the window exceeds the 8-bit tRTW field
    // (t_rddata_en 255, t_phy_wrlat 0 is 256, which an 8-bit cast wrapped to
    // a floor of 0 -- no floor at all at the largest read window).
    always_comb begin
        w_t_rtw_floor_raw = 9'(hwif_out.PHY_TIMING.t_rddata_en.value) + 9'(RD_EN_CYC_TOP);
        if (w_t_rtw_floor_raw <= 9'(hwif_out.PHY_TIMING.t_phy_wrlat.value))
            w_t_rtw_floor = 8'd0;
        else if ((w_t_rtw_floor_raw - 9'(hwif_out.PHY_TIMING.t_phy_wrlat.value)) > 9'd255)
            w_t_rtw_floor = 8'd255;
        else
            w_t_rtw_floor = 8'(w_t_rtw_floor_raw - 9'(hwif_out.PHY_TIMING.t_phy_wrlat.value));
        w_t_rtw_eff = (hwif_out.TIMINGS_RTP_RTW.tRTW.value > w_t_rtw_floor)
                    ? hwif_out.TIMINGS_RTP_RTW.tRTW.value
                    : w_t_rtw_floor;
    end

    // ---- PHY_TIMING.memtype -> the core's memory type (andesite's mapping) ----
    assign w_memtype = hwif_out.PHY_TIMING.memtype.value ? MEMTYPE_LPDDR4 : MEMTYPE_DDR4;

    // ---- DFI_PHASE.rd_phase / wr_phase -> the core's PHW-bit phase ----
    // The fields are 3 bits (the layout of the other three maps; converged
    // 2026-12-28) and the core's ports are PHW bits. A value above
    // DFI_RATE-1 is not legal; it is CLAMPED to the build's last phase, never
    // wrapped: a plain slice of the low bits would run phase 4 on phase 0.
    // Checked at a non-symmetric input: on a 4-phase build (PHMAX 3) field 5
    // gives phase 3, where a 2-bit slice would give 1. No row_phase: the DFI
    // 4.0 plane has no row lane.
    localparam logic [2:0] PHMAX = 3'(DFI_RATE - 1);
    logic [2:0]     w_rd_phase_x, w_wr_phase_x;
    logic [PHW-1:0] w_rd_phase, w_wr_phase;
    always_comb begin
        w_rd_phase_x  = 3'(hwif_out.DFI_PHASE.rd_phase.value);
        w_wr_phase_x  = 3'(hwif_out.DFI_PHASE.wr_phase.value);
        w_rd_phase    = PHW'((w_rd_phase_x > PHMAX) ? PHMAX : w_rd_phase_x);
        w_wr_phase    = PHW'((w_wr_phase_x > PHMAX) ? PHMAX : w_wr_phase_x);
    end

    // ===================================================================
    // Controller core (fixed DW width)
    // ===================================================================
    diorite_core #(
        .AXI_ID_WIDTH      (IW),
        .AXI_ADDR_WIDTH    (AW),
        .UW                (AXI_USER_WIDTH),
        .NUM_RANKS         (NUM_RANKS),
        .NUM_CS            (NUM_CS),
        .NUM_BANKS         (NUM_BANKS),
        .ROW_WIDTH         (ROW_WIDTH),
        .COL_WIDTH         (COL_WIDTH),
        .NUM_BG            (NUM_BG),
        .ADDR_WIDTH        (ADDR_WIDTH),
        .DFI_RATE          (DFI_RATE),
        .DRAM_BEAT_WIDTH   (DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH (DRAM_DEVICE_WIDTH),
        .DRAM_BL           (DRAM_BL),
        .NUM_ENTRIES       (NUM_ENTRIES),
        .RD_RET_DEPTH      (RD_RET_DEPTH),
        .CMD_DELAY         (CMD_DELAY),
        .AGE_WIDTH         (AGE_WIDTH),
        .STORE_BACKEND     (STORE_BACKEND),
        .BANK_FIFO_DEPTH   (BANK_FIFO_DEPTH),
        .HEAD2_EN          (HEAD2_EN),
        .DFI_CDC_EN        (DFI_CDC_EN),
        .AXI_SKID_DEPTH    (AXI_SKID_DEPTH),
        .HAS_PAGE_POLICY   (HAS_PAGE_POLICY),
        .BANK_CAP_MIXED    (BANK_CAP_MIXED),
        .HAS_AGE           (HAS_AGE),
        .PP_TIMEOUT_CLOSE  (PP_TIMEOUT_CLOSE),
        .BANK_TW           (BANK_TW),
        .BANK_EVT_REG      (BANK_EVT_REG),
        .NARROW_EN         (NARROW_EN),
        .DIORITE_PERF_CNT  (DIORITE_PERF_CNT),
        .HAS_MON           (HAS_MON),
        .MON_ACLK_MHZ      (MON_ACLK_MHZ),
        .MON_UNIT_ID       (MON_UNIT_ID),
        .MON_AGENT_RD      (MON_AGENT_RD),
        .MON_AGENT_WR      (MON_AGENT_WR),
        .MON_AGENT_CORE    (MON_AGENT_CORE),
        .DFI_CMD_FIFO_DEPTH(DFI_CMD_FIFO_DEPTH),
        .DFI_WD_FIFO_DEPTH (DFI_WD_FIFO_DEPTH),
        .DFI_RD_FIFO_DEPTH (DFI_RD_FIFO_DEPTH),
        .FIXED_TIMINGS     (FIXED_TIMINGS),
        .T_RCD (T_RCD), .T_RP (T_RP),   .T_RAS (T_RAS), .T_RC  (T_RC),  .T_WR  (T_WR),
        .T_RTP (T_RTP), .T_FAW (T_FAW), .T_RRD (T_RRD), .T_WTR (T_WTR), .T_RTW (T_RTW),
        .T_CCD (T_CCD), .T_RRD_L (T_RRD_L), .T_CCD_L (T_CCD_L),
        .T_RFC (T_RFC), .T_RFC_2X (T_RFC_2X), .T_RFC_4X (T_RFC_4X), .T_RP_AP_RD (T_RP_AP_RD), .T_RP_AP_WR (T_RP_AP_WR)
    ) u_core (
        .aclk                        (aclk),
        .aresetn                     (w_aresetn),
        .dfi_clk                     (dfi_clk),
        .dfi_rstn                    (w_dfi_rstn),
        .memtype_i                   (w_memtype),
        // scheduler / page policy
        .page_policy_i               (w_page_policy),
        .page_mode_i                 (hwif_out.PAGE_POLICY_CFG.policy_mode.value),
        .page_tr_init_i              (hwif_out.PAGE_TIMEOUT_CFG.tr_init.value),
        .sched_order_mode_i          (hwif_out.SCHED_POLICY.order_mode.value),
        .sched_row_sel_i             (hwif_out.SCHED_POLICY.row_sel.value),
        .sched_col_sel_i             (hwif_out.SCHED_POLICY.col_sel.value),
        .sched_access_pref_i         (hwif_out.SCHED_POLICY.access_pref.value),
        .sched_wr_high_wm_i          (hwif_out.SCHED_WR_WM.wr_high_wm.value),
        // the cap SCHED_WR_WM.wr_batch_max reports (read-only at the package value)
        .sched_wr_batch_max_i        (8'(DIR_BATCH_MAX)),
        .sched_wr_low_wm_i           (hwif_out.SCHED_WR_WM.wr_low_wm.value),
        .sched_rd_prio_en_i          (hwif_out.SCHED_POLICY.dir_mode.value),
        .sched_wr_starve_i           (hwif_out.SCHED_DIR_RP.wr_starve.value),
        .sched_wr_burst_i            (hwif_out.SCHED_DIR_RP.wr_burst.value),
        .sched_prio_sub_i            (hwif_out.SCHED_POLICY.prio_sub.value),
        .sched_qos_en_i              (hwif_out.SCHED_POLICY.qos_en.value),
        .sched_age_thresh_i          (hwif_out.SCHED_POLICY.age_thresh.value),
        // address map
        .bank_lsb_i                  (hwif_out.ADDR_MAP.bank_lsb.value),
        .hash_en_i                   (hwif_out.ADDR_MAP.hash_en.value),
        .hash_seed_i                 (hwif_out.ADDR_MAP.hash_seed.value),
        // JEDEC timings
        .t_rcd_i                     (hwif_out.TIMINGS_RC_RCD_RP_RAS.tRCD.value),
        .t_rp_i                      (hwif_out.TIMINGS_RC_RCD_RP_RAS.tRP.value),
        .t_ras_i                     (hwif_out.TIMINGS_RC_RCD_RP_RAS.tRAS.value),
        .t_rc_i                      (hwif_out.TIMINGS_RC_RCD_RP_RAS.tRC.value),
        .t_wr_i                      (hwif_out.TIMINGS_CL_CWL_WR.tWR.value),
        .t_rtp_i                     (hwif_out.TIMINGS_RTP_RTW.tRTP.value),
        .t_rp_ap_rd_i                (hwif_out.TIMINGS_RP_AP.tRP_AP_RD.value),
        .t_rp_ap_wr_i                (hwif_out.TIMINGS_RP_AP.tRP_AP_WR.value),
        .t_faw_i                     (hwif_out.TIMINGS_RRD_FAW_WTR_CCD.tFAW.value),
        .t_rrd_i                     (hwif_out.TIMINGS_RRD_FAW_WTR_CCD.tRRD.value),
        .t_wtr_i                     (hwif_out.TIMINGS_RRD_FAW_WTR_CCD.tWTR.value),
        .t_rtw_i                     (w_t_rtw_eff),
        .t_ccd_i                     (hwif_out.TIMINGS_RRD_FAW_WTR_CCD.tCCD.value),
        .t_ccd_l_i                   (hwif_out.TIMINGS_BG_LS.tCCD_L.value),
        .t_ccd_s_i                   (hwif_out.TIMINGS_BG_LS.tCCD_S.value),
        .t_rrd_l_i                   (hwif_out.TIMINGS_BG_LS.tRRD_L.value),
        .t_rrd_s_i                   (hwif_out.TIMINGS_BG_LS.tRRD_S.value),
        // refresh
        .t_refi_i                    (hwif_out.TIMINGS_RFC_REFI.tREFI.value),
        .refi_reload_i               (refi_reload_i),
        .t_rfc_i                     (hwif_out.TIMINGS_RFC_REFI.tRFC.value),
        .fgr_factor_i                (hwif_out.REF_FGR_CFG.fgr_factor.value),
        .t_rfc_2x_i                  (hwif_out.TIMINGS_RFC_FGR.tRFC_2x.value),
        .t_rfc_4x_i                  (hwif_out.TIMINGS_RFC_FGR.tRFC_4x.value),
        .refresh_burst_i             (hwif_out.PHY_TIMING.refresh_burst.value),
        .ref_postpone_i              (hwif_out.REF_CTRL.postpone_limit.value),
        .ref_pullin_i                (hwif_out.REF_CTRL.pullin_limit.value),
        .ref_elastic_en_i            (hwif_out.REF_CTRL.elastic_en.value),
        .ref_pullin_idle_streak_i    (hwif_out.REF_CTRL.pullin_idle_streak.value),
        .ref_postpone_demand_streak_i(hwif_out.REF_CTRL.postpone_demand_streak.value),
        .ref_tcr_en_i                (hwif_out.REF_CTRL.tcr_en.value),
        .ref_trefi_derate_i          (hwif_out.REF_CTRL.trefi_derate.value),
        .ref_pending_o               (w_ref_pending),
        .obs_ref_refi_cnt_o          (w_ref_refi_cnt),
        .obs_ref_drain_remaining_o   (w_ref_drain_remaining),
        .obs_ref_grants_total_o      (w_ref_grants_total),
        .obs_ref_pullin_credit_o     (w_ref_pullin_credit),
        .obs_ref_postpone_events_o   (w_ref_postpone_events),
        .obs_ref_pullin_events_o     (w_ref_pullin_events),
        // init
        .t_init_wait_i               (hwif_out.INIT_TIMING0.t_init_wait.value),
        .t_dll_wait_i                (hwif_out.INIT_TIMING0.t_dll_wait.value),
        .t_mrd_wait_i                (hwif_out.INIT_TIMING1.t_mrd_wait.value),
        .t_cke_wait_i                (hwif_out.INIT_TIMING3.t_cke_wait.value),
        .t_mod_wait_i                (hwif_out.INIT_TIMING3.t_mod_wait.value),
        .t_zqinit_wait_i             (hwif_out.INIT_TIMING2.t_zqinit_wait.value),
        .mr0_i                       (hwif_out.MR0.VAL.value),
        .mr1_i                       (hwif_out.MR1.VAL.value),
        .mr2_i                       (hwif_out.MR2.VAL.value),
        .mr3_i                       (hwif_out.MR3.VAL.value),
        .mr4_i                       (hwif_out.MR4.VAL.value),
        .mr5_i                       (hwif_out.MR5.VAL.value),
        .mr6_i                       (hwif_out.MR6.VAL.value),
        .init_restart_i              (hwif_out.CTRL.init_force_restart.value),
        .wrlvl_en_o                  (w_wrlvl_en),
        .init_done_o                 (init_done_o),
        .init_err_o                  (init_err_o),
        .rtt_nom_o                   (w_rtt_nom),
        .rtt_wr_o                    (w_rtt_wr),
        .rtt_park_o                  (w_rtt_park),
        .rd_dbi_en_o                 (w_rd_dbi_en),
        .wr_dbi_en_o                 (w_wr_dbi_en),
        .parity_enable_o             (w_parity_en),
        // DFI framing
        .rd_phase_i                  (w_rd_phase),
        .wr_phase_i                  (w_wr_phase),
        .fast_rd_en_i                (hwif_out.SCHED_POLICY.fast_rd_release.value),
        .fast_rearm_span_i           (hwif_out.SCHED_POLICY.fast_rearm_span.value),
        .t_phy_wrlat_i               (hwif_out.PHY_TIMING.t_phy_wrlat.value),
        .t_rddata_en_i               (hwif_out.PHY_TIMING.t_rddata_en.value),
        .t_phy_wrdata_i              (hwif_out.PHY_TIMING.t_phy_wrdata.value),
        .odt_static_i                (hwif_out.PHY_TIMING.odt_static.value),
        .gear_i                      (2'(GEAR_RATIO)),
        // ZQ calibration
        .zq_en_i                     (hwif_out.ZQ_CFG.zq_enable.value),
        .zq_interval_i               (hwif_out.ZQ_INTERVAL.zq_interval.value),
        .t_zqcs_i                    (hwif_out.ZQ_CFG.t_zqcs.value),
        .zq_placement_i              (hwif_out.ZQ_CFG.placement.value),
        .zq_overdue_max_i            (hwif_out.ZQ_CFG.overdue_max.value),
        .t_zq_i                      (hwif_out.ZQ_LP4_CFG.t_zq.value),
        .zq_mpc_opcode_i             (hwif_out.ZQ_LP4_CFG.zq_mpc_opcode.value),
        .zq_busy_o                   (w_zq_busy),
        .zq_total_o                  (w_zq_total),
        .zq_interval_cnt_o           (w_zq_interval_cnt),
        .zq_overdue_o                (w_zq_overdue),
        // write leveling
        .wrlvl_strobe_i              (hwif_out.WRLVL_CFG.wrlvl_strobe.value),
        .wrlvl_cs_sel_i              (hwif_out.WRLVL_CFG.wrlvl_cs_sel.value),
        .t_wldqsen_i                 (hwif_out.WRLVL_TIMING0.t_wldqsen.value),
        .t_wlmrd_i                   (hwif_out.WRLVL_TIMING0.t_wlmrd.value),
        .t_wlmrd_max_i               (hwif_out.WRLVL_TIMING1.t_wlmrd_max.value),
        .t_wlo_i                     (hwif_out.WRLVL_TIMING1.t_wlo.value),
        .t_wloe_i                    (hwif_out.WRLVL_TIMING2.t_wloe.value),
        .wrlvl_result_valid_o        (w_wl_result_valid),
        .wrlvl_result_o              (w_wl_result),
        .wrlvl_attempts_o            (w_wl_attempts),
        .wrlvl_flips_o               (w_wl_flips),
        .wrlvl_timeout_o             (w_wl_timeout),
        .wrlvl_ever_done_o           (w_wl_ever_done),
        .wrlvl_state_o               (w_wl_state),
        // store combining telemetry
        .perf_snap_i                 (hwif_out.PERF_CTRL.snap.value),
        .perf_qd_wr_thresh_i         (hwif_out.PERF_QDEPTH_CFG.wr_thresh.value),
        .perf_qd_rd_thresh_i         (hwif_out.PERF_QDEPTH_CFG.rd_thresh.value),
        .perf_stat_o                 (w_perf),
        .perf_age_stat_o             (w_perf_age),
        .stat_wr_merge_o             (w_stat_wr_merge),
        .stat_rd_merge_o             (w_stat_rd_merge),
        // Ocelus
        .mon_cfg_i                   (w_mon_cfg),
        .mon_stat_o                  (w_mon_stat),
        .mon_irq_o                   (mon_irq_o),
        .m_axil_mon_awvalid          (m_axil_mon_awvalid),
        .m_axil_mon_awready          (m_axil_mon_awready),
        .m_axil_mon_awaddr           (m_axil_mon_awaddr),
        .m_axil_mon_awprot           (m_axil_mon_awprot),
        .m_axil_mon_wvalid           (m_axil_mon_wvalid),
        .m_axil_mon_wready           (m_axil_mon_wready),
        .m_axil_mon_wdata            (m_axil_mon_wdata),
        .m_axil_mon_wstrb            (m_axil_mon_wstrb),
        .m_axil_mon_bvalid           (m_axil_mon_bvalid),
        .m_axil_mon_bready           (m_axil_mon_bready),
        .m_axil_mon_bresp            (m_axil_mon_bresp),
        // core-side AXI (DW)
        .s_axi_awid                  (c_awid),
        .s_axi_awaddr                (c_awaddr),
        .s_axi_awlen                 (c_awlen),
        .s_axi_awsize                (c_awsize),
        .s_axi_awburst               (c_awburst),
        .s_axi_awlock                (c_awlock),
        .s_axi_awcache               (c_awcache),
        .s_axi_awprot                (c_awprot),
        .s_axi_awqos                 (c_awqos),
        .s_axi_awregion              (c_awregion),
        .s_axi_awuser                (c_awuser),
        .s_axi_awvalid               (c_awvalid),
        .s_axi_awready               (c_awready),
        .s_axi_wdata                 (c_wdata),
        .s_axi_wstrb                 (c_wstrb),
        .s_axi_wlast                 (c_wlast),
        .s_axi_wuser                 (c_wuser),
        .s_axi_wvalid                (c_wvalid),
        .s_axi_wready                (c_wready),
        .s_axi_bid                   (c_bid),
        .s_axi_bresp                 (c_bresp),
        .s_axi_buser                 (c_buser),
        .s_axi_bvalid                (c_bvalid),
        .s_axi_bready                (c_bready),
        .s_axi_arid                  (c_arid),
        .s_axi_araddr                (c_araddr),
        .s_axi_arlen                 (c_arlen),
        .s_axi_arsize                (c_arsize),
        .s_axi_arburst               (c_arburst),
        .s_axi_arlock                (c_arlock),
        .s_axi_arcache               (c_arcache),
        .s_axi_arprot                (c_arprot),
        .s_axi_arqos                 (c_arqos),
        .s_axi_arregion              (c_arregion),
        .s_axi_aruser                (c_aruser),
        .s_axi_arvalid               (c_arvalid),
        .s_axi_arready               (c_arready),
        .s_axi_rid                   (c_rid),
        .s_axi_rdata                 (c_rdata),
        .s_axi_rresp                 (c_rresp),
        .s_axi_rlast                 (c_rlast),
        .s_axi_ruser                 (c_ruser),
        .s_axi_rvalid                (c_rvalid),
        .s_axi_rready                (c_rready),
        // DFI 4.0
        .dfi_address_o               (dfi_address_o),
        .dfi_bank_o                  (dfi_bank_o),
        .dfi_bg_o                    (dfi_bg_o),
        .dfi_act_n_o                 (dfi_act_n_o),
        .dfi_ras_n_o                 (dfi_ras_n_o),
        .dfi_cas_n_o                 (dfi_cas_n_o),
        .dfi_we_n_o                  (dfi_we_n_o),
        .dfi_cs_o                    (dfi_cs_o),
        .dfi_cke_o                   (dfi_cke_o),
        .dfi_odt_o                   (dfi_odt_o),
        .dfi_reset_n_o               (dfi_reset_n_o),
        .dfi_parity_in_o             (dfi_parity_in_o),
        .dfi_wrdata_o                (dfi_wrdata_o),
        .dfi_wrdata_en_o             (dfi_wrdata_en_o),
        .dfi_wrdata_mask_o           (dfi_wrdata_mask_o),
        .dfi_wrdata_cs_o             (dfi_wrdata_cs_o),
        .dfi_rddata_en_o             (dfi_rddata_en_o),
        .dfi_rddata_i                (dfi_rddata_i),
        .dfi_rddata_valid_i          (dfi_rddata_valid_i),
        .dfi_rddata_dbi_i            (dfi_rddata_dbi_i),
        .dfi_rddata_cs_o             (dfi_rddata_cs_o),
        .dfi_init_start_o            (dfi_init_start_o),
        .dfi_init_complete_i         (dfi_init_complete_i),
        .dfi_phylvl_req_cs_n_o       (dfi_phylvl_req_cs_n_o),
        .dfi_phylvl_ack_cs_n_i       (dfi_phylvl_ack_cs_n_i),
        .dfi_phy_wrlvl_cs_n_o        (dfi_phy_wrlvl_cs_n_o),
        .dfi_wrlvl_strobe_o          (dfi_wrlvl_strobe_o),
        .dfi_prime_dq_i              (dfi_prime_dq_i)
    );

endmodule : diorite_top_geared
