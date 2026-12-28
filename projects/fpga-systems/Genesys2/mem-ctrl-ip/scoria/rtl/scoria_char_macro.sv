// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: scoria_char_macro
// Purpose: The shared characterization engines bound to the scoria DDR3
//          research controller (scoria_top_geared). scoria TASK-010: a copy
//          of gabbro_char_macro (the gabbro board gate's, unmodified there)
//          with the controller swapped; scoria_top_geared is port- and
//          knob-compatible with gabbro_top_geared. scoria_char_macro's
//          composition with the controller swapped: char_engine_block and
//          apb4_to_peakrdl are SHARED, so a bandwidth number from this macro
//          is comparable with scoria's, pumice's and granite's.
//
// Parameters:
//   - AXI_DATA_WIDTH: engine / host AXI width. 256 = the DFI word
//     (DRAM_BEAT_WIDTH * DFI_RATE): scoria_top_geared bypasses its width
//     converters (the board build, as granite's 64-bit board). Any other
//     power-of-two ratio is geared by axi4_dwidth_converter_wr / _rd, whose
//     read side holds one burst per ID in flight.
//   - NARROW_EN: mc_axi4_narrow_pack behind the host edge (narrow INCR
//     bursts, e.g. the 16-byte half-burst char families on the 32-byte port).
//   - DUAL_ISSUE: the controller's row lane (scoria TASK-001 / scoria TASK-010), built by
//     default; the host turns it on (SCHED_POLICY.dual_issue,
//     DFI_PHASE.row_phase off the k7ddrphy's rd 2 / wr 3).
//   - geometry (NUM_BANKS, ROW_WIDTH, COL_WIDTH, DFI_RATE, DRAM_*): the
//     Genesys2 board, 2 x MT41J256M16 on a 32-bit DQ, k7ddrphy nphases 4.
//   - NUM_GEN, GEN_MAX_OUTSTANDING: generator array shape (chargen_regs).
// Notes:
//   - Everything the controller is configured with lives in its own PeakRDL
//     block (scoria_csr) behind the APB shim; unlike scoria_char_macro there
//     are no memtype / t_phy_wrlat / t_rddata_en ports -- those are scoria CSR
//     fields, programmed by name from the host.
//   - The DFI bus leaves the macro unterminated: the board top wires it to the
//     LiteDRAM k7ddrphy (through the harness's alignment stages), the sim TB to
//     the framework DFISlavePHY BFM.
//   - dfi_init_complete_i is the PHY's handshake; the k7ddrphy has none, so the
//     harness ties it high and scoria's init sequencer starts at reset release
//     with the CSR reset values (which ARE the Genesys2 board point).
//   - HAS_MON = 0: no Ocelus plane. Its AXI-Lite packet writer is idle and
//     answered by a tie-off.
//   - refi_reload: the engines' launch-aligned tREFI reload (memory-controllers
//     MC-025), wired as granite_char_macro wires it; inert unless the host
//     enables REF_ALIGN.
//
// Documentation: projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/README.md

`timescale 1ns / 1ps

`include "reset_defs.svh"

module scoria_char_macro
    import mc_common_pkg::*;   // Vivado: package export of family symbols is not honoured
    import scoria_pkg::*;
#(
    // ---- host AXI (engines -> controller) ----
    parameter int AXI_ADDR_WIDTH   = 32,
    parameter int AXI_DATA_WIDTH   = 256,
    parameter int AXI_ID_WIDTH     = 8,
    parameter int AXI_USER_WIDTH   = 8,
    parameter int AXI_STRB_WIDTH   = AXI_DATA_WIDTH / 8,
    parameter int BURST_LEN_WIDTH  = 8,
    // ---- APB (controller CSR window + chargen window) ----
    parameter int APB_ADDR_WIDTH   = 12,
    parameter int APB_DATA_WIDTH   = 32,
    parameter int APB_STRB_WIDTH   = APB_DATA_WIDTH / 8,
    parameter int APB_PROT_WIDTH   = 3,
    // ---- geometry (scoria_pkg = the Genesys2 board) ----
    parameter int NUM_RANKS        = SCORIA_G2_NUM_RANKS,
    parameter int NUM_BANKS        = SCORIA_G2_NUM_BANKS,
    parameter int ROW_WIDTH        = SCORIA_G2_ROW_WIDTH,
    parameter int COL_WIDTH        = SCORIA_G2_COL_WIDTH,
    parameter int DFI_RATE         = SCORIA_G2_DFI_RATE,
    parameter int DRAM_BEAT_WIDTH  = SCORIA_G2_DRAM_BEAT_WIDTH,
    parameter int DRAM_DEVICE_WIDTH = SCORIA_G2_DRAM_DEVICE_WIDTH,
    parameter int DRAM_BL          = SCORIA_G2_DRAM_BL,
    // ---- controller build knobs (scoria_top_geared's defaults) ----
    parameter bit HAS_MON          = 1'b0,
    parameter bit NARROW_EN        = 1'b0,   // must be 0 (MC-060: no narrow pack in scoria_core)
    // the pick core's row lane (scoria TASK-001 / scoria TASK-010); 1 = the FPGA SKU. Runtime
    // enable SCHED_POLICY.dual_issue + DFI_PHASE.row_phase (the host's).
    parameter bit DUAL_ISSUE       = 1'b1,
    // ---- engines ----
    parameter int BURST_LEN_MULTIPLE = 1,
    parameter int NUM_GEN          = 4,
    parameter int GEN_MAX_OUTSTANDING = 32,
    parameter int TXN_COUNT_WIDTH  = 16,
    parameter int INDEX_WIDTH      = 16,
    parameter int STRIDE_WIDTH     = 24,
    parameter int RD_DBG_FIFO_DEPTH = 0,
    // ---- derived -- do not override ----
    parameter int DFI_DATA_WIDTH   = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int DFI_STRB_WIDTH   = DFI_DATA_WIDTH / 8,
    parameter int DFI_EN_WIDTH     = DFI_RATE,
    parameter int DFI_VALID_WIDTH  = DFI_RATE,
    parameter int DFI_ADDR_BUS_W   = ROW_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W   = $clog2(NUM_BANKS) * DFI_RATE,
    parameter int DFI_CTRL_BUS_W   = 1 * DFI_RATE,
    parameter int DFI_CS_BUS_W     = NUM_RANKS * DFI_RATE,
    parameter int IW = AXI_ID_WIDTH,
    parameter int AW = AXI_ADDR_WIDTH,
    parameter int DW = AXI_DATA_WIDTH,
    parameter int UW = AXI_USER_WIDTH,
    parameter int SW = AXI_STRB_WIDTH
) (
    input  logic                       mc_clk,
    input  logic                       mc_rst_n,
    input  logic                       pclk,
    input  logic                       presetn,

    // ---- chargen APB (traffic-generator config) ----
    input  logic                       s_chargen_apb_PSEL,
    input  logic                       s_chargen_apb_PENABLE,
    output logic                       s_chargen_apb_PREADY,
    input  logic [APB_ADDR_WIDTH-1:0]  s_chargen_apb_PADDR,
    input  logic                       s_chargen_apb_PWRITE,
    input  logic [APB_DATA_WIDTH-1:0]  s_chargen_apb_PWDATA,
    input  logic [APB_STRB_WIDTH-1:0]  s_chargen_apb_PSTRB,
    input  logic [APB_PROT_WIDTH-1:0]  s_chargen_apb_PPROT,
    output logic [APB_DATA_WIDTH-1:0]  s_chargen_apb_PRDATA,
    output logic                       s_chargen_apb_PSLVERR,

    output logic                       gen_wr_started,
    output logic                       gen_rd_started,
    output logic                       gen_wr_done,
    output logic                       gen_rd_done,
    output logic                       gen_any_error,
    output logic                       gen_crc_match,

    // ---- controller CSR APB (scoria_csr behind apb4_to_peakrdl) ----
    input  logic                       s_apb_PSEL,
    input  logic                       s_apb_PENABLE,
    output logic                       s_apb_PREADY,
    input  logic [APB_ADDR_WIDTH-1:0]  s_apb_PADDR,
    input  logic                       s_apb_PWRITE,
    input  logic [APB_DATA_WIDTH-1:0]  s_apb_PWDATA,
    input  logic [APB_STRB_WIDTH-1:0]  s_apb_PSTRB,
    input  logic [APB_PROT_WIDTH-1:0]  s_apb_PPROT,
    output logic [APB_DATA_WIDTH-1:0]  s_apb_PRDATA,
    output logic                       s_apb_PSLVERR,

    output logic                       init_done_o,

    // ---- DFI 3.1 (scoria_top_geared's pin bus, unmodified) ----
    output logic [DFI_ADDR_BUS_W-1:0]  dfi_address_o,
    output logic [DFI_BANK_BUS_W-1:0]  dfi_bank_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_cas_n_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_ras_n_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_we_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_cs_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_cke_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_odt_o,
    output logic                       dfi_reset_n_o,
    output logic [DFI_DATA_WIDTH-1:0]  dfi_wrdata_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_wrdata_en_o,
    output logic [DFI_STRB_WIDTH-1:0]  dfi_wrdata_mask_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_rddata_en_o,
    input  logic [DFI_DATA_WIDTH-1:0]  dfi_rddata_i,
    input  logic [DFI_VALID_WIDTH-1:0] dfi_rddata_valid_i,
    output logic                       dfi_init_start_o,
    input  logic                       dfi_init_complete_i,

    // ---- read-data debug / perf (shared engines) ----
    output logic                       rd_dbg_valid,
    input  logic                       rd_dbg_ready,
    output logic [DW-1:0]              rd_dbg_actual,
    output logic [DW-1:0]              rd_dbg_expected,
    output logic                       rd_dbg_mismatch,
    input  logic                       perf_clear,
    input  logic                       perf_freeze,
    output logic [31:0]                perf_wr_prod,
    output logic [31:0]                perf_wr_bp,
    output logic [31:0]                perf_wr_starv,
    output logic [31:0]                perf_wr_idle,
    output logic [31:0]                perf_rd_prod,
    output logic [31:0]                perf_rd_bp,
    output logic [31:0]                perf_rd_starv,
    output logic [31:0]                perf_rd_idle,
    input  logic                       i_hist_metric,
    input  logic [3:0]                 i_hist_bin,
    input  logic [2:0]                 i_hist_stat,
    output logic [31:0]                perf_wr_hist_count,
    output logic [31:0]                perf_wr_hist_total,
    output logic [31:0]                perf_rd_hist_count,
    output logic [31:0]                perf_rd_hist_total
);

    // =====================================================================
    // Engine <-> controller AXI4
    // =====================================================================
    logic [IW-1:0] wr_awid;    logic [AW-1:0] wr_awaddr;
    logic [7:0]    wr_awlen;   logic [2:0]    wr_awsize;
    logic [1:0]    wr_awburst; logic          wr_awlock;
    logic [3:0]    wr_awcache, wr_awqos, wr_awregion;
    logic [2:0]    wr_awprot;  logic [UW-1:0] wr_awuser, wr_wuser;
    logic          wr_awvalid, wr_awready;
    logic [DW-1:0] wr_wdata;   logic [SW-1:0] wr_wstrb;
    logic          wr_wlast, wr_wvalid, wr_wready;
    logic [IW-1:0] wr_bid;     logic [1:0]    wr_bresp;
    logic [UW-1:0] wr_buser;   logic          wr_bvalid, wr_bready;
    logic [IW-1:0] rd_arid;    logic [AW-1:0] rd_araddr;
    logic [7:0]    rd_arlen;   logic [2:0]    rd_arsize;
    logic [1:0]    rd_arburst; logic          rd_arlock;
    logic [3:0]    rd_arcache, rd_arqos, rd_arregion;
    logic [2:0]    rd_arprot;  logic [UW-1:0] rd_aruser, rd_ruser;
    logic          rd_arvalid, rd_arready;
    logic [IW-1:0] rd_rid;     logic [DW-1:0] rd_rdata;
    logic [1:0]    rd_rresp;   logic          rd_rlast, rd_rvalid, rd_rready;

    logic w_refi_reload;   // char_engine_block -> scoria_top_geared (MC-025)

    char_engine_block #(
        .AXI_ADDR_WIDTH     (AXI_ADDR_WIDTH),
        .AXI_DATA_WIDTH     (AXI_DATA_WIDTH),
        .AXI_ID_WIDTH       (AXI_ID_WIDTH),
        .AXI_USER_WIDTH     (AXI_USER_WIDTH),
        .AXI_STRB_WIDTH     (AXI_STRB_WIDTH),
        .BURST_LEN_WIDTH    (BURST_LEN_WIDTH),
        .BURST_LEN_MULTIPLE (BURST_LEN_MULTIPLE),
        .APB_ADDR_WIDTH     (APB_ADDR_WIDTH),
        .APB_DATA_WIDTH     (APB_DATA_WIDTH),
        .APB_STRB_WIDTH     (APB_STRB_WIDTH),
        .APB_PROT_WIDTH     (APB_PROT_WIDTH),
        .NUM_BANKS          (NUM_BANKS),
        .NUM_GEN            (NUM_GEN),
        .GEN_MAX_OUTSTANDING(GEN_MAX_OUTSTANDING),
        .TXN_COUNT_WIDTH    (TXN_COUNT_WIDTH),
        .INDEX_WIDTH        (INDEX_WIDTH),
        .STRIDE_WIDTH       (STRIDE_WIDTH),
        .RD_DBG_FIFO_DEPTH  (RD_DBG_FIFO_DEPTH)
    ) u_engines (
        .mc_clk (mc_clk), .mc_rst_n (mc_rst_n),
        .pclk   (pclk),   .presetn  (presetn),
        .s_chargen_apb_PSEL   (s_chargen_apb_PSEL),
        .s_chargen_apb_PENABLE(s_chargen_apb_PENABLE),
        .s_chargen_apb_PREADY (s_chargen_apb_PREADY),
        .s_chargen_apb_PADDR  (s_chargen_apb_PADDR),
        .s_chargen_apb_PWRITE (s_chargen_apb_PWRITE),
        .s_chargen_apb_PWDATA (s_chargen_apb_PWDATA),
        .s_chargen_apb_PSTRB  (s_chargen_apb_PSTRB),
        .s_chargen_apb_PPROT  (s_chargen_apb_PPROT),
        .s_chargen_apb_PRDATA (s_chargen_apb_PRDATA),
        .s_chargen_apb_PSLVERR(s_chargen_apb_PSLVERR),
        .gen_wr_started (gen_wr_started),
        .gen_rd_started (gen_rd_started),
        .gen_wr_done    (gen_wr_done),
        .gen_rd_done    (gen_rd_done),
        .gen_any_error  (gen_any_error),
        .gen_crc_match  (gen_crc_match),
        .refi_reload_o  (w_refi_reload),
        .rd_dbg_valid   (rd_dbg_valid),
        .rd_dbg_ready   (rd_dbg_ready),
        .rd_dbg_actual  (rd_dbg_actual),
        .rd_dbg_expected(rd_dbg_expected),
        .rd_dbg_mismatch(rd_dbg_mismatch),
        .perf_clear     (perf_clear),
        .perf_freeze    (perf_freeze),
        .perf_wr_prod   (perf_wr_prod),
        .perf_wr_bp     (perf_wr_bp),
        .perf_wr_starv  (perf_wr_starv),
        .perf_wr_idle   (perf_wr_idle),
        .perf_rd_prod   (perf_rd_prod),
        .perf_rd_bp     (perf_rd_bp),
        .perf_rd_starv  (perf_rd_starv),
        .perf_rd_idle   (perf_rd_idle),
        .i_hist_metric  (i_hist_metric),
        .i_hist_bin     (i_hist_bin),
        .i_hist_stat    (i_hist_stat),
        .perf_wr_hist_count(perf_wr_hist_count),
        .perf_wr_hist_total(perf_wr_hist_total),
        .perf_rd_hist_count(perf_rd_hist_count),
        .perf_rd_hist_total(perf_rd_hist_total),
        .m_axi_awid   (wr_awid),   .m_axi_awaddr (wr_awaddr),
        .m_axi_awlen  (wr_awlen),  .m_axi_awsize (wr_awsize),
        .m_axi_awburst(wr_awburst),.m_axi_awlock (wr_awlock),
        .m_axi_awcache(wr_awcache),.m_axi_awprot (wr_awprot),
        .m_axi_awqos  (wr_awqos),  .m_axi_awregion(wr_awregion),
        .m_axi_awuser (wr_awuser), .m_axi_awvalid(wr_awvalid),
        .m_axi_awready(wr_awready),
        .m_axi_wdata  (wr_wdata),  .m_axi_wstrb  (wr_wstrb),
        .m_axi_wlast  (wr_wlast),  .m_axi_wuser  (wr_wuser),
        .m_axi_wvalid (wr_wvalid), .m_axi_wready (wr_wready),
        .m_axi_bid    (wr_bid),    .m_axi_bresp  (wr_bresp),
        .m_axi_buser  (wr_buser),  .m_axi_bvalid (wr_bvalid),
        .m_axi_bready (wr_bready),
        .m_axi_arid   (rd_arid),   .m_axi_araddr (rd_araddr),
        .m_axi_arlen  (rd_arlen),  .m_axi_arsize (rd_arsize),
        .m_axi_arburst(rd_arburst),.m_axi_arlock (rd_arlock),
        .m_axi_arcache(rd_arcache),.m_axi_arprot (rd_arprot),
        .m_axi_arqos  (rd_arqos),  .m_axi_arregion(rd_arregion),
        .m_axi_aruser (rd_aruser), .m_axi_arvalid(rd_arvalid),
        .m_axi_arready(rd_arready),
        .m_axi_rid    (rd_rid),    .m_axi_rdata  (rd_rdata),
        .m_axi_rresp  (rd_rresp),  .m_axi_rlast  (rd_rlast),
        .m_axi_ruser  (rd_ruser),  .m_axi_rvalid (rd_rvalid),
        .m_axi_rready (rd_rready)
    );

    // =====================================================================
    // APB -> PeakRDL cpuif for scoria_csr (shared converter)
    // =====================================================================
    logic                        ctrl_cpuif_req, ctrl_cpuif_req_is_wr;
    logic [APB_ADDR_WIDTH-1:0]   ctrl_cpuif_addr;
    logic [APB_DATA_WIDTH-1:0]   ctrl_cpuif_wr_data, ctrl_cpuif_wr_biten;
    logic                        ctrl_cpuif_req_stall_wr, ctrl_cpuif_req_stall_rd;
    logic                        ctrl_cpuif_rd_ack, ctrl_cpuif_rd_err;
    logic [APB_DATA_WIDTH-1:0]   ctrl_cpuif_rd_data;
    logic                        ctrl_cpuif_wr_ack, ctrl_cpuif_wr_err;

    apb4_to_peakrdl #(
        .ADDR_WIDTH (APB_ADDR_WIDTH),
        .DATA_WIDTH (APB_DATA_WIDTH),
        .PROT_WIDTH (APB_PROT_WIDTH)
    ) u_csr_shim (
        .aclk        (mc_clk),   .aresetn (mc_rst_n),
        .pclk        (pclk),     .presetn (presetn),
        .s_apb_PSEL  (s_apb_PSEL),   .s_apb_PENABLE(s_apb_PENABLE),
        .s_apb_PREADY(s_apb_PREADY), .s_apb_PADDR  (s_apb_PADDR),
        .s_apb_PWRITE(s_apb_PWRITE), .s_apb_PWDATA (s_apb_PWDATA),
        .s_apb_PSTRB (s_apb_PSTRB),  .s_apb_PPROT  (s_apb_PPROT),
        .s_apb_PRDATA(s_apb_PRDATA), .s_apb_PSLVERR(s_apb_PSLVERR),
        .cpuif_req         (ctrl_cpuif_req),
        .cpuif_req_is_wr   (ctrl_cpuif_req_is_wr),
        .cpuif_addr        (ctrl_cpuif_addr),
        .cpuif_wr_data     (ctrl_cpuif_wr_data),
        .cpuif_wr_biten    (ctrl_cpuif_wr_biten),
        .cpuif_req_stall_wr(ctrl_cpuif_req_stall_wr),
        .cpuif_req_stall_rd(ctrl_cpuif_req_stall_rd),
        .cpuif_rd_ack      (ctrl_cpuif_rd_ack),
        .cpuif_rd_err      (ctrl_cpuif_rd_err),
        .cpuif_rd_data     (ctrl_cpuif_rd_data),
        .cpuif_wr_ack      (ctrl_cpuif_wr_ack),
        .cpuif_wr_err      (ctrl_cpuif_wr_err)
    );

    // =====================================================================
    // Ocelus packet-writer tie-off. HAS_MON = 0 on this build, so the writer
    // never raises a valid; accept-and-OKAY keeps it drained if a later build
    // turns the plane on without giving it a memory.
    // =====================================================================
    logic        w_mon_awvalid, w_mon_wvalid, w_mon_bready;
    logic        r_mon_bvalid;
    `ALWAYS_FF_RST(mc_clk, mc_rst_n,
        if (`RST_ASSERTED(mc_rst_n))                   r_mon_bvalid <= 1'b0;
        else if (r_mon_bvalid && w_mon_bready)         r_mon_bvalid <= 1'b0;
        else if (!r_mon_bvalid && w_mon_awvalid && w_mon_wvalid)
                                                       r_mon_bvalid <= 1'b1;
    )

    // =====================================================================
    // The controller. dfi_clk = mc_clk: the board has one controller clock
    // (sys, 100 MHz at the board point) and the k7ddrphy takes its DFI on that clock, so the DFI
    // crossing is compiled out (DFI_CDC_EN = 0).
    // =====================================================================
    scoria_top_geared #(
        .HOST_AXI_DATA_WIDTH (AXI_DATA_WIDTH),
        .AXI_USER_WIDTH      (AXI_USER_WIDTH),
        .AXI_ID_WIDTH        (AXI_ID_WIDTH),
        .AXI_ADDR_WIDTH      (AXI_ADDR_WIDTH),
        .NUM_RANKS           (NUM_RANKS),
        .NUM_BANKS           (NUM_BANKS),
        .ROW_WIDTH           (ROW_WIDTH),
        .COL_WIDTH           (COL_WIDTH),
        .DFI_RATE            (DFI_RATE),
        .DRAM_BEAT_WIDTH     (DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH   (DRAM_DEVICE_WIDTH),
        .DRAM_BL             (DRAM_BL),
        .DFI_CDC_EN          (1'b0),
        .HAS_MON             (HAS_MON),
        .NUM_ENTRIES         (SCORIA_G2_NUM_ENTRIES),
        .MON_ACLK_MHZ        (SCORIA_G2_ACLK_MHZ),
        .NARROW_EN           (NARROW_EN),
        .DUAL_ISSUE          (DUAL_ISSUE),
        .CSR_ADDR_W          (APB_ADDR_WIDTH)
    ) u_ctrl (
        .aclk                  (mc_clk),
        .aresetn               (mc_rst_n),
        .dfi_clk               (mc_clk),
        .dfi_rstn              (mc_rst_n),
        .s_cpuif_req           (ctrl_cpuif_req),
        .s_cpuif_req_is_wr     (ctrl_cpuif_req_is_wr),
        .s_cpuif_addr          (ctrl_cpuif_addr),
        .s_cpuif_wr_data       (ctrl_cpuif_wr_data),
        .s_cpuif_wr_biten      (ctrl_cpuif_wr_biten),
        .s_cpuif_req_stall_wr  (ctrl_cpuif_req_stall_wr),
        .s_cpuif_req_stall_rd  (ctrl_cpuif_req_stall_rd),
        .s_cpuif_rd_ack        (ctrl_cpuif_rd_ack),
        .s_cpuif_rd_err        (ctrl_cpuif_rd_err),
        .s_cpuif_rd_data       (ctrl_cpuif_rd_data),
        .s_cpuif_wr_ack        (ctrl_cpuif_wr_ack),
        .s_cpuif_wr_err        (ctrl_cpuif_wr_err),
        .init_done_o           (init_done_o),
        .refi_reload_i         (w_refi_reload),
        .mon_irq_o             (),
        .m_axil_mon_awvalid    (w_mon_awvalid),
        .m_axil_mon_awready    (!r_mon_bvalid),
        .m_axil_mon_awaddr     (),
        .m_axil_mon_awprot     (),
        .m_axil_mon_wvalid     (w_mon_wvalid),
        .m_axil_mon_wready     (!r_mon_bvalid),
        .m_axil_mon_wdata      (),
        .m_axil_mon_wstrb      (),
        .m_axil_mon_bvalid     (r_mon_bvalid),
        .m_axil_mon_bready     (w_mon_bready),
        .m_axil_mon_bresp      (2'b00),
        .s_axi_awid            (wr_awid),
        .s_axi_awaddr          (wr_awaddr),
        .s_axi_awlen           (wr_awlen),
        .s_axi_awsize          (wr_awsize),
        .s_axi_awburst         (wr_awburst),
        .s_axi_awlock          (wr_awlock),
        .s_axi_awcache         (wr_awcache),
        .s_axi_awprot          (wr_awprot),
        .s_axi_awqos           (wr_awqos),
        .s_axi_awregion        (wr_awregion),
        .s_axi_awuser          (wr_awuser),
        .s_axi_awvalid         (wr_awvalid),
        .s_axi_awready         (wr_awready),
        .s_axi_wdata           (wr_wdata),
        .s_axi_wstrb           (wr_wstrb),
        .s_axi_wlast           (wr_wlast),
        .s_axi_wuser           (wr_wuser),
        .s_axi_wvalid          (wr_wvalid),
        .s_axi_wready          (wr_wready),
        .s_axi_bid             (wr_bid),
        .s_axi_bresp           (wr_bresp),
        .s_axi_buser           (wr_buser),
        .s_axi_bvalid          (wr_bvalid),
        .s_axi_bready          (wr_bready),
        .s_axi_arid            (rd_arid),
        .s_axi_araddr          (rd_araddr),
        .s_axi_arlen           (rd_arlen),
        .s_axi_arsize          (rd_arsize),
        .s_axi_arburst         (rd_arburst),
        .s_axi_arlock          (rd_arlock),
        .s_axi_arcache         (rd_arcache),
        .s_axi_arprot          (rd_arprot),
        .s_axi_arqos           (rd_arqos),
        .s_axi_arregion        (rd_arregion),
        .s_axi_aruser          (rd_aruser),
        .s_axi_arvalid         (rd_arvalid),
        .s_axi_arready         (rd_arready),
        .s_axi_rid             (rd_rid),
        .s_axi_rdata           (rd_rdata),
        .s_axi_rresp           (rd_rresp),
        .s_axi_rlast           (rd_rlast),
        .s_axi_ruser           (rd_ruser),
        .s_axi_rvalid          (rd_rvalid),
        .s_axi_rready          (rd_rready),
        .dfi_address_o         (dfi_address_o),
        .dfi_bank_o            (dfi_bank_o),
        .dfi_cas_n_o           (dfi_cas_n_o),
        .dfi_ras_n_o           (dfi_ras_n_o),
        .dfi_we_n_o            (dfi_we_n_o),
        .dfi_cs_n_o            (dfi_cs_n_o),
        .dfi_odt_o             (dfi_odt_o),
        .dfi_cke_o             (dfi_cke_o),
        .dfi_reset_n_o         (dfi_reset_n_o),
        .dfi_wrdata_o          (dfi_wrdata_o),
        .dfi_wrdata_en_o       (dfi_wrdata_en_o),
        .dfi_wrdata_mask_o     (dfi_wrdata_mask_o),
        .dfi_rddata_en_o       (dfi_rddata_en_o),
        // One rank: the data-phase chip selects are constant 0 in scoria_core
        // and the k7ddrphy has no port for them.
        .dfi_wrdata_cs_n_o     (),
        .dfi_rddata_cs_n_o     (),
        .dfi_rddata_i          (dfi_rddata_i),
        .dfi_rddata_valid_i    (dfi_rddata_valid_i),
        .dfi_init_start_o      (dfi_init_start_o),
        .dfi_init_complete_i   (dfi_init_complete_i),
        // Write leveling on this board is the k7ddrphy's own (wlevel_en /
        // wlevel_strobe CSRs through harness_csr's PHY indirection, the way
        // LiteDRAM's BIOS levels it). The controller's DFI 3.1 leveling
        // handshake has no PHY partner: ack idle (high), prime DQ 0.
        .dfi_phylvl_req_cs_n_o (),
        .dfi_phylvl_ack_cs_n_i ({NUM_RANKS{1'b1}}),
        .dfi_phy_wrlvl_cs_n_o  (),
        .dfi_wrlvl_strobe_o    (),
        .dfi_prime_dq_i        (1'b0)
    );

endmodule : scoria_char_macro
