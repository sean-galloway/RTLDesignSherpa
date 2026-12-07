// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: litedram_ddr3_char_harness
// Purpose: gabbro_char_harness with the controller taken out: the host UART
//          path, gabbro's generated config bridge, harness_csr, the shared
//          char engines (char_engine_block) and the characterization timer,
//          with the engines' AXI4 master leaving on m_axi_* for LiteDRAM's
//          AXI user port. The board top adds the LiteDRAM core (its own PLL,
//          k7ddrphy, BIOS calibration) and the pads; the cocotb TB wraps THIS
//          module around LiteDRAM's simulation core, so the sim gate and the
//          bitstream run the same harness.
//
// It is the DDR3 counterpart of the Nexys A7 flows-litedram-uart
// char_engine_harness (pumice's harness minus pumice): the same engines, the
// same harness_csr, the same bridge as gabbro's harness, so a number from
// here and a number from gabbro_char_harness are one measurement of two
// controllers. Shared pieces, by reference: uart_axil_bridge, harness_csr,
// led_status_driver, char_engine_block (mem_char_framework) and gabbro's
// generated 1x4 bridge bridge_gabbro_char_axil (gabbro/rtl/bridges). The
// timer block is gabbro_char_harness's, unchanged.
//
// Address map (gabbro's): controller window 0x0 TERMINATED (PREADY 1,
// PRDATA 0, PSLVERR 0 -- LiteDRAM has no controller CSRs the host can
// reach), harness_csr 0x10000, obs_apb 0x90000 terminated, chargen 0xA0000.
// harness_csr BUILD_ID reads "LDR3" (0x4C44_5233) so the host can tell
// LiteDRAM's bitstream from gabbro's ("DDR3"); the BUILD_* geometry words
// report the same board as gabbro (DFI rate 4, BL8, 15 row / 3 bank bits,
// 256-bit AXI, 64-bit DFI phase word, 32-bit DQ).
//
// Parameters:
//   - CLKS_PER_BIT: UART divisor (CLK_HZ / 115200: 868 at 100 MHz).
//   - CLK_HZ: the LiteDRAM sys clock (user_clk) the harness runs on.
//   - AXI_DATA_WIDTH: engine AXI width = LiteDRAM's user port (256: the
//     native port on this board, no width converter in the crossbar).
//   - AXI_ID_WIDTH / AXI_USER_WIDTH: the engines' (8 / 8); the core takes
//     the id, LiteDRAM's port has no user signals.
//   - NUM_GEN: generator array shape (4, gabbro's board build).
//   - geometry CFG_*: reported in BUILD_* only (LiteDRAM's map is its own).
// Notes:
//   - init_done is LiteDRAM's (its BIOS raises it after init + leveling);
//     init_fail is its init_error. harness STATUS.init_done reads them.
//   - Soft reset (CTRL.soft_reset) takes down the engines and the timer; the
//     LiteDRAM core has no user-side reset input and is not touched.
//   - No DFI here: the harness's DFI tuning / PHY CSR window read 0.
//
// Documentation: projects/fpga-systems/Genesys2/mem-ctrl-ip/litedram/README.md

`timescale 1ns / 1ps

`include "reset_defs.svh"

module litedram_ddr3_char_harness
    import mem_char_pkg::*;
#(
    parameter int CLKS_PER_BIT   = 868,     // 100 MHz / 115200 baud
    parameter int CLK_HZ         = 100_000_000,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int AXI_DATA_WIDTH = 256,
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_USER_WIDTH = 8,
    parameter int NUM_GEN        = 4,
    // ---- reported geometry: the Genesys 2 (2 x MT41J256M16, 32-bit DQ) ----
    parameter int CFG_DFI_RATE      = 4,
    parameter int CFG_DRAM_BL       = 8,
    parameter int CFG_ROW_WIDTH     = 15,
    parameter int CFG_NUM_BANKS     = 8,
    parameter int CFG_DRAM_BEAT_W   = 64,
    parameter int CFG_DRAM_DEVICE_W = 32,
    // ---- derived -- do not override ---------------------------------------
    parameter int AW = AXI_ADDR_WIDTH,
    parameter int DW = AXI_DATA_WIDTH,
    parameter int IW = AXI_ID_WIDTH,
    parameter int UW = AXI_USER_WIDTH,
    parameter int SW = AXI_DATA_WIDTH / 8
) (
    input  logic aclk,          // LiteDRAM user_clk (CLK_HZ)
    input  logic aresetn,       // ~user_rst

    // ---- board ------------------------------------------------------------
    input  logic        i_uart_rx,
    output logic        o_uart_tx,
    output logic [7:0]  o_led,

    // ---- LiteDRAM status --------------------------------------------------
    input  logic        i_init_done,
    input  logic        i_init_fail,

    // ---- engines -> LiteDRAM AXI user port --------------------------------
    output logic [IW-1:0]  m_axi_awid,
    output logic [AW-1:0]  m_axi_awaddr,
    output logic [7:0]     m_axi_awlen,
    output logic [2:0]     m_axi_awsize,
    output logic [1:0]     m_axi_awburst,
    output logic           m_axi_awvalid,
    input  logic           m_axi_awready,
    output logic [DW-1:0]  m_axi_wdata,
    output logic [SW-1:0]  m_axi_wstrb,
    output logic           m_axi_wlast,
    output logic           m_axi_wvalid,
    input  logic           m_axi_wready,
    input  logic [IW-1:0]  m_axi_bid,
    input  logic [1:0]     m_axi_bresp,
    input  logic           m_axi_bvalid,
    output logic           m_axi_bready,
    output logic [IW-1:0]  m_axi_arid,
    output logic [AW-1:0]  m_axi_araddr,
    output logic [7:0]     m_axi_arlen,
    output logic [2:0]     m_axi_arsize,
    output logic [1:0]     m_axi_arburst,
    output logic           m_axi_arvalid,
    input  logic           m_axi_arready,
    input  logic [IW-1:0]  m_axi_rid,
    input  logic [DW-1:0]  m_axi_rdata,
    input  logic [1:0]     m_axi_rresp,
    input  logic           m_axi_rlast,
    input  logic           m_axi_rvalid,
    output logic           m_axi_rready
);
    // =====================================================================
    // Soft reset: harness_csr pulses it; it takes down the engines and the
    // timer, not the UART, the config bridge or harness_csr (the host must
    // complete the write that pulsed it), and not the LiteDRAM core.
    // =====================================================================
    logic w_soft_reset_pulse;
    logic r_soft_rst_n;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn))      r_soft_rst_n <= 1'b0;
        else if (w_soft_reset_pulse)     r_soft_rst_n <= 1'b0;
        else                             r_soft_rst_n <= 1'b1;
    )
    logic unit_aresetn;
    assign unit_aresetn = aresetn & r_soft_rst_n;

    // =====================================================================
    // Host: UART -> AXI4-Lite
    // =====================================================================
    logic [31:0] uart_awaddr, uart_wdata, uart_araddr, uart_rdata;
    logic [3:0]  uart_wstrb;
    logic [2:0]  uart_awprot, uart_arprot;
    logic [1:0]  uart_bresp, uart_rresp;
    logic        uart_awvalid, uart_awready, uart_wvalid, uart_wready;
    logic        uart_bvalid,  uart_bready;
    logic        uart_arvalid, uart_arready, uart_rvalid, uart_rready;

    uart_axil_bridge #(
        .AXIL_ADDR_WIDTH (32),
        .AXIL_DATA_WIDTH (32),
        .CLKS_PER_BIT    (CLKS_PER_BIT)
    ) u_uart (
        .aclk     (aclk),
        .aresetn  (aresetn),
        .i_uart_rx(i_uart_rx),
        .o_uart_tx(o_uart_tx),
        .m_axil_awaddr (uart_awaddr),  .m_axil_awprot (uart_awprot),
        .m_axil_awvalid(uart_awvalid), .m_axil_awready(uart_awready),
        .m_axil_wdata  (uart_wdata),   .m_axil_wstrb  (uart_wstrb),
        .m_axil_wvalid (uart_wvalid),  .m_axil_wready (uart_wready),
        .m_axil_bresp  (uart_bresp),   .m_axil_bvalid (uart_bvalid),
        .m_axil_bready (uart_bready),
        .m_axil_araddr (uart_araddr),  .m_axil_arprot (uart_arprot),
        .m_axil_arvalid(uart_arvalid), .m_axil_arready(uart_arready),
        .m_axil_rdata  (uart_rdata),   .m_axil_rresp  (uart_rresp),
        .m_axil_rvalid (uart_rvalid),  .m_axil_rready (uart_rready)
    );

    // =====================================================================
    // Config decode: gabbro's generated 1x4 bridge, by reference. The
    // controller window and obs_apb are answered here (LiteDRAM has no
    // host-visible controller CSRs, and there is no EXT_AXI client).
    // =====================================================================
    logic         ctrl_psel, ctrl_penable, ctrl_pwrite;
    logic [31:0]  ctrl_paddr, ctrl_pwdata;
    logic [3:0]   ctrl_pstrb;
    logic [2:0]   ctrl_pprot;
    logic         cg_psel, cg_penable, cg_pwrite, cg_pready, cg_pslverr;
    logic [31:0]  cg_paddr_full, cg_pwdata, cg_prdata;
    logic [3:0]   cg_pstrb;
    logic [2:0]   cg_pprot;
    logic         obs_psel, obs_penable, obs_pwrite;
    logic [31:0]  obs_paddr, obs_pwdata;
    logic [3:0]   obs_pstrb;
    logic [2:0]   obs_pprot;

    logic        w_unmapped_irq;
    logic [31:0] w_unmapped_addr;
    logic [7:0]  w_unmapped_count;

    logic [31:0] s1_awaddr, s1_wdata, s1_araddr, s1_rdata;
    logic [3:0]  s1_wstrb;
    logic [2:0]  s1_awprot, s1_arprot;
    logic [1:0]  s1_bresp, s1_rresp;
    logic        s1_awvalid, s1_awready, s1_wvalid, s1_wready;
    logic        s1_bvalid, s1_bready, s1_arvalid, s1_arready;
    logic        s1_rvalid, s1_rready;

    // NOT unit_aresetn: the soft reset is itself a write through this bridge
    // (gabbro_char_harness's wiring and reason).
    bridge_gabbro_char_axil u_bridge (
        .aclk    (aclk),
        .aresetn (aresetn),
        .host_axi_awaddr (uart_awaddr),  .host_axi_awprot (uart_awprot),
        .host_axi_awvalid(uart_awvalid), .host_axi_awready(uart_awready),
        .host_axi_wdata  (uart_wdata),   .host_axi_wstrb  (uart_wstrb),
        .host_axi_wvalid (uart_wvalid),  .host_axi_wready (uart_wready),
        .host_axi_bresp  (uart_bresp),   .host_axi_bvalid (uart_bvalid),
        .host_axi_bready (uart_bready),
        .host_axi_araddr (uart_araddr),  .host_axi_arprot (uart_arprot),
        .host_axi_arvalid(uart_arvalid), .host_axi_arready(uart_arready),
        .host_axi_rdata  (uart_rdata),   .host_axi_rresp  (uart_rresp),
        .host_axi_rvalid (uart_rvalid),  .host_axi_rready (uart_rready),
        // controller window: terminated
        .gabbro_apb_PSEL   (ctrl_psel),    .gabbro_apb_PADDR  (ctrl_paddr),
        .gabbro_apb_PENABLE(ctrl_penable), .gabbro_apb_PWRITE (ctrl_pwrite),
        .gabbro_apb_PWDATA (ctrl_pwdata),  .gabbro_apb_PSTRB  (ctrl_pstrb),
        .gabbro_apb_PPROT  (ctrl_pprot),   .gabbro_apb_PRDATA (32'h0),
        .gabbro_apb_PREADY (1'b1),         .gabbro_apb_PSLVERR(1'b0),
        .harness_csr_axi_awaddr (s1_awaddr),  .harness_csr_axi_awprot (s1_awprot),
        .harness_csr_axi_awvalid(s1_awvalid), .harness_csr_axi_awready(s1_awready),
        .harness_csr_axi_wdata  (s1_wdata),   .harness_csr_axi_wstrb  (s1_wstrb),
        .harness_csr_axi_wvalid (s1_wvalid),  .harness_csr_axi_wready (s1_wready),
        .harness_csr_axi_bresp  (s1_bresp),   .harness_csr_axi_bvalid (s1_bvalid),
        .harness_csr_axi_bready (s1_bready),
        .harness_csr_axi_araddr (s1_araddr),  .harness_csr_axi_arprot (s1_arprot),
        .harness_csr_axi_arvalid(s1_arvalid), .harness_csr_axi_arready(s1_arready),
        .harness_csr_axi_rdata  (s1_rdata),   .harness_csr_axi_rresp  (s1_rresp),
        .harness_csr_axi_rvalid (s1_rvalid),  .harness_csr_axi_rready (s1_rready),
        // obs_apb: no client in this build, terminated
        .obs_apb_PSEL     (obs_psel),
        .obs_apb_PADDR    (obs_paddr),
        .obs_apb_PENABLE  (obs_penable),
        .obs_apb_PWRITE   (obs_pwrite),
        .obs_apb_PWDATA   (obs_pwdata),
        .obs_apb_PSTRB    (obs_pstrb),
        .obs_apb_PPROT    (obs_pprot),
        .obs_apb_PRDATA   (32'h0),
        .obs_apb_PREADY   (1'b1),
        .obs_apb_PSLVERR  (1'b0),
        .chargen_apb_PSEL   (cg_psel),    .chargen_apb_PADDR  (cg_paddr_full),
        .chargen_apb_PENABLE(cg_penable), .chargen_apb_PWRITE (cg_pwrite),
        .chargen_apb_PWDATA (cg_pwdata),  .chargen_apb_PSTRB  (cg_pstrb),
        .chargen_apb_PPROT  (cg_pprot),   .chargen_apb_PRDATA (cg_prdata),
        .chargen_apb_PREADY (cg_pready),  .chargen_apb_PSLVERR(cg_pslverr),
        .unmapped_irq   (w_unmapped_irq),
        .unmapped_addr  (w_unmapped_addr),
        .unmapped_count (w_unmapped_count),
        .unmapped_clear (w_soft_reset_pulse)
    );

    // =====================================================================
    // harness_csr -- board control, status, timer, perf (shared block)
    // =====================================================================
    logic        w_perf_clear, w_perf_freeze;
    logic        w_obs_hist_metric, w_obs_hist_bus_sel;
    logic [3:0]  w_obs_hist_bin;
    logic [2:0]  w_obs_hist_stat;
    logic [31:0] w_perf_wr_prod, w_perf_wr_bp, w_perf_wr_starv, w_perf_wr_idle;
    logic [31:0] w_perf_rd_prod, w_perf_rd_bp, w_perf_rd_starv, w_perf_rd_idle;
    logic [31:0] w_wr_hist_count, w_wr_hist_total;
    logic [31:0] w_rd_hist_count, w_rd_hist_total;
    logic        w_gen_wr_started, w_gen_rd_started;
    logic        w_gen_wr_done, w_gen_rd_done, w_gen_any_error, w_gen_crc_match;
    logic        w_rd_dbg_valid, w_rd_dbg_mismatch;
    logic [DW-1:0] w_rd_dbg_actual, w_rd_dbg_expected;
    logic        w_clear_stats_pulse, w_freeze_trace;
    logic        w_timer_clear_pulse;
    logic        w_timer_done, w_timer_running, w_timer_pass;
    logic [63:0] w_timer_cycles;
    logic [63:0] w_timer_r_first, w_timer_r_last;
    logic [63:0] w_timer_w_first, w_timer_w_last;

    harness_csr #(
        .AW                (32),
        .DW                (32),
        .AXI_ID_WIDTH      (AXI_ID_WIDTH),
        .BUILD_ID          (32'h4C44_5233),     // "LDR3": LiteDRAM DDR3
        .BUILD_VERSION     (1),
        .CFG_DFI_RATE      (CFG_DFI_RATE),
        .CFG_DRAM_BL       (CFG_DRAM_BL),
        .CFG_ROW_WIDTH     (CFG_ROW_WIDTH),
        .CFG_BANK_WIDTH    ($clog2(CFG_NUM_BANKS)),
        .CFG_AXI_DATA_W    (AXI_DATA_WIDTH),
        .CFG_DRAM_BEAT_W   (CFG_DRAM_BEAT_W),
        .CFG_DRAM_DEVICE_W (CFG_DRAM_DEVICE_W),
        .CFG_CLK_HZ        (CLK_HZ)
    ) u_harness_csr (
        .aclk    (aclk),
        .aresetn (aresetn),
        .s_awaddr (s1_awaddr),  .s_awprot (s1_awprot),
        .s_awvalid(s1_awvalid), .s_awready(s1_awready),
        .s_wdata  (s1_wdata),   .s_wstrb  (s1_wstrb),
        .s_wvalid (s1_wvalid),  .s_wready (s1_wready),
        .s_bresp  (s1_bresp),   .s_bvalid (s1_bvalid), .s_bready(s1_bready),
        .s_araddr (s1_araddr),  .s_arprot (s1_arprot),
        .s_arvalid(s1_arvalid), .s_arready(s1_arready),
        .s_rdata  (s1_rdata),   .s_rresp  (s1_rresp),
        .s_rvalid (s1_rvalid),  .s_rready (s1_rready),
        .o_clear_stats_pulse (w_clear_stats_pulse),
        .o_freeze_trace      (w_freeze_trace),
        .o_soft_reset_pulse  (w_soft_reset_pulse),
        .i_wr_done           (w_gen_wr_done),
        .i_rd_done           (w_gen_rd_done),
        .i_wr_error          (w_gen_any_error),
        .i_rd_error          (w_gen_any_error | w_rd_dbg_mismatch),
        .i_init_done         (i_init_done),
        .i_init_fail         (i_init_fail),
        .i_dbg_wr_ptr        (32'h0),
        .i_dbg_overflow      (1'b0),
        .i_dbg_clear_busy    (1'b0),
        .i_crc_match         (w_gen_crc_match),
        .o_timer_clear_pulse    (w_timer_clear_pulse),
        .o_timer_expected_beats (),
        .i_timer_done    (w_timer_done),
        .i_timer_running (w_timer_running),
        .i_timer_pass    (w_timer_pass),
        .i_timer_cycles  (w_timer_cycles),
        .i_timer_r_first (w_timer_r_first),
        .i_timer_r_last  (w_timer_r_last),
        .i_timer_w_first (w_timer_w_first),
        .i_timer_w_last  (w_timer_w_last),
        .o_rd_resp_delay_cyc (),
        .o_wr_resp_delay_cyc (),
        .o_perf_clear        (w_perf_clear),
        .o_perf_freeze       (w_perf_freeze),
        .i_obs_rd_prod  (w_perf_rd_prod),  .i_obs_rd_bp    (w_perf_rd_bp),
        .i_obs_rd_starv (w_perf_rd_starv), .i_obs_rd_idle  (w_perf_rd_idle),
        .i_obs_wr_prod  (w_perf_wr_prod),  .i_obs_wr_bp    (w_perf_wr_bp),
        .i_obs_wr_starv (w_perf_wr_starv), .i_obs_wr_idle  (w_perf_wr_idle),
        .o_obs_hist_metric  (w_obs_hist_metric),
        .o_obs_hist_bin     (w_obs_hist_bin),
        .o_obs_hist_stat    (w_obs_hist_stat),
        .o_obs_hist_bus_sel (w_obs_hist_bus_sel),
        .i_obs_rd_hist_count (w_rd_hist_count),
        .i_obs_rd_hist_total (w_rd_hist_total),
        .i_obs_wr_hist_count (w_wr_hist_count),
        .i_obs_wr_hist_total (w_wr_hist_total),
        // pumice-era controller ports and the DFI / PHY windows: no consumer
        .o_mem_variant       (),
        .o_t_phy_wrlat       (),
        .o_t_rddata_en       (),
        .o_rd_in_order       (),
        .o_cap_lookahead_max (),
        .o_cap_synth_mask    (),
        .o_cmd_delay         (),
        .o_rddata_delay      (),
        .o_phy_csr_adr       (),
        .o_phy_csr_we        (),
        .o_phy_csr_dat_w     (),
        .i_phy_csr_dat_r     (32'h0)
    );

    // =====================================================================
    // The shared char engines (gabbro_char_macro's instance, minus the
    // controller): one AXI4 master, straight out to LiteDRAM's user port.
    // =====================================================================
    logic          w_awlock, w_arlock;
    logic [3:0]    w_awcache, w_arcache, w_awqos, w_arqos, w_awregion, w_arregion;
    logic [2:0]    w_awprot, w_arprot;
    logic [UW-1:0] w_awuser, w_wuser, w_aruser;
    logic          w_refi_reload;

    char_engine_block #(
        .AXI_ADDR_WIDTH     (AXI_ADDR_WIDTH),
        .AXI_DATA_WIDTH     (AXI_DATA_WIDTH),
        .AXI_ID_WIDTH       (AXI_ID_WIDTH),
        .AXI_USER_WIDTH     (AXI_USER_WIDTH),
        .AXI_STRB_WIDTH     (SW),
        .BURST_LEN_WIDTH    (8),
        .BURST_LEN_MULTIPLE (1),
        .APB_ADDR_WIDTH     (12),
        .APB_DATA_WIDTH     (32),
        .APB_STRB_WIDTH     (4),
        .APB_PROT_WIDTH     (3),
        .NUM_BANKS          (CFG_NUM_BANKS),
        .NUM_GEN            (NUM_GEN),
        .GEN_MAX_OUTSTANDING(32),
        .TXN_COUNT_WIDTH    (16),
        .INDEX_WIDTH        (16),
        .STRIDE_WIDTH       (24),
        .RD_DBG_FIFO_DEPTH  (0)
    ) u_engines (
        .mc_clk (aclk), .mc_rst_n (unit_aresetn),
        .pclk   (aclk), .presetn  (unit_aresetn),
        .s_chargen_apb_PSEL   (cg_psel),
        .s_chargen_apb_PENABLE(cg_penable),
        .s_chargen_apb_PREADY (cg_pready),
        .s_chargen_apb_PADDR  (cg_paddr_full[11:0]),
        .s_chargen_apb_PWRITE (cg_pwrite),
        .s_chargen_apb_PWDATA (cg_pwdata),
        .s_chargen_apb_PSTRB  (cg_pstrb),
        .s_chargen_apb_PPROT  (cg_pprot),
        .s_chargen_apb_PRDATA (cg_prdata),
        .s_chargen_apb_PSLVERR(cg_pslverr),
        .gen_wr_started (w_gen_wr_started),
        .gen_rd_started (w_gen_rd_started),
        .gen_wr_done    (w_gen_wr_done),
        .gen_rd_done    (w_gen_rd_done),
        .gen_any_error  (w_gen_any_error),
        .gen_crc_match  (w_gen_crc_match),
        .refi_reload_o  (w_refi_reload),     // LiteDRAM refreshes on its own
        .rd_dbg_valid   (w_rd_dbg_valid),
        .rd_dbg_ready   (1'b1),
        .rd_dbg_actual  (w_rd_dbg_actual),
        .rd_dbg_expected(w_rd_dbg_expected),
        .rd_dbg_mismatch(w_rd_dbg_mismatch),
        .perf_clear     (w_perf_clear),
        .perf_freeze    (w_perf_freeze),
        .perf_wr_prod   (w_perf_wr_prod),
        .perf_wr_bp     (w_perf_wr_bp),
        .perf_wr_starv  (w_perf_wr_starv),
        .perf_wr_idle   (w_perf_wr_idle),
        .perf_rd_prod   (w_perf_rd_prod),
        .perf_rd_bp     (w_perf_rd_bp),
        .perf_rd_starv  (w_perf_rd_starv),
        .perf_rd_idle   (w_perf_rd_idle),
        .i_hist_metric  (w_obs_hist_metric),
        .i_hist_bin     (w_obs_hist_bin),
        .i_hist_stat    (w_obs_hist_stat),
        .perf_wr_hist_count(w_wr_hist_count),
        .perf_wr_hist_total(w_wr_hist_total),
        .perf_rd_hist_count(w_rd_hist_count),
        .perf_rd_hist_total(w_rd_hist_total),
        .m_axi_awid   (m_axi_awid),   .m_axi_awaddr  (m_axi_awaddr),
        .m_axi_awlen  (m_axi_awlen),  .m_axi_awsize  (m_axi_awsize),
        .m_axi_awburst(m_axi_awburst),.m_axi_awlock  (w_awlock),
        .m_axi_awcache(w_awcache),    .m_axi_awprot  (w_awprot),
        .m_axi_awqos  (w_awqos),      .m_axi_awregion(w_awregion),
        .m_axi_awuser (w_awuser),     .m_axi_awvalid (m_axi_awvalid),
        .m_axi_awready(m_axi_awready),
        .m_axi_wdata  (m_axi_wdata),  .m_axi_wstrb   (m_axi_wstrb),
        .m_axi_wlast  (m_axi_wlast),  .m_axi_wuser   (w_wuser),
        .m_axi_wvalid (m_axi_wvalid), .m_axi_wready  (m_axi_wready),
        .m_axi_bid    (m_axi_bid),    .m_axi_bresp   (m_axi_bresp),
        .m_axi_buser  ('0),           .m_axi_bvalid  (m_axi_bvalid),
        .m_axi_bready (m_axi_bready),
        .m_axi_arid   (m_axi_arid),   .m_axi_araddr  (m_axi_araddr),
        .m_axi_arlen  (m_axi_arlen),  .m_axi_arsize  (m_axi_arsize),
        .m_axi_arburst(m_axi_arburst),.m_axi_arlock  (w_arlock),
        .m_axi_arcache(w_arcache),    .m_axi_arprot  (w_arprot),
        .m_axi_arqos  (w_arqos),      .m_axi_arregion(w_arregion),
        .m_axi_aruser (w_aruser),     .m_axi_arvalid (m_axi_arvalid),
        .m_axi_arready(m_axi_arready),
        .m_axi_rid    (m_axi_rid),    .m_axi_rdata   (m_axi_rdata),
        .m_axi_rresp  (m_axi_rresp),  .m_axi_rlast   (m_axi_rlast),
        .m_axi_ruser  ('0),           .m_axi_rvalid  (m_axi_rvalid),
        .m_axi_rready (m_axi_rready)
    );

    // =====================================================================
    // Characterization timer -- gabbro_char_harness's block, unchanged, so a
    // LiteDRAM window and a gabbro window are the same measurement.
    // =====================================================================
    logic [63:0] r_cycles;
    logic        r_running, r_done;
    logic [63:0] r_w_first, r_w_last, r_r_first, r_r_last;
    logic        r_w_first_valid, r_r_first_valid;
    logic        r_w_last_valid, r_r_last_valid;
    logic        r_wr_kicked, r_rd_kicked;

    logic w_run_start;
    assign w_run_start = w_gen_wr_started | w_gen_rd_started;
    logic w_all_kicked_done;
    assign w_all_kicked_done = (r_wr_kicked | r_rd_kicked)
                             & (~r_wr_kicked | w_gen_wr_done)
                             & (~r_rd_kicked | w_gen_rd_done);

    `ALWAYS_FF_RST(aclk, unit_aresetn,
        if (`RST_ASSERTED(unit_aresetn)) begin
            r_cycles        <= '0;
            r_running       <= 1'b0;
            r_done          <= 1'b0;
            r_w_first       <= '0; r_w_last <= '0;
            r_r_first       <= '0; r_r_last <= '0;
            r_w_first_valid <= 1'b0;
            r_r_first_valid <= 1'b0;
            r_w_last_valid  <= 1'b0;
            r_r_last_valid  <= 1'b0;
            r_wr_kicked     <= 1'b0;
            r_rd_kicked     <= 1'b0;
        end else if (w_timer_clear_pulse) begin
            r_cycles        <= '0;
            r_running       <= 1'b0;
            r_done          <= 1'b0;
            r_w_first       <= '0; r_w_last <= '0;
            r_r_first       <= '0; r_r_last <= '0;
            r_w_first_valid <= 1'b0;
            r_r_first_valid <= 1'b0;
            r_w_last_valid  <= 1'b0;
            r_r_last_valid  <= 1'b0;
            r_wr_kicked     <= 1'b0;
            r_rd_kicked     <= 1'b0;
        end else begin
            if (w_gen_wr_started) r_wr_kicked <= 1'b1;
            if (w_gen_rd_started) r_rd_kicked <= 1'b1;
            if (w_run_start && !r_running) r_running <= 1'b1;
            if (w_gen_wr_started && !r_w_first_valid) begin
                r_w_first       <= r_cycles;
                r_w_first_valid <= 1'b1;
            end
            if (w_gen_rd_started && !r_r_first_valid) begin
                r_r_first       <= r_cycles;
                r_r_first_valid <= 1'b1;
            end
            if (r_running) begin
                r_cycles <= r_cycles + 64'd1;
                if (w_gen_wr_done && !r_w_last_valid) begin
                    r_w_last       <= r_cycles;
                    r_w_last_valid <= 1'b1;
                end
                if (w_gen_rd_done && !r_r_last_valid) begin
                    r_r_last       <= r_cycles;
                    r_r_last_valid <= 1'b1;
                end
                if (w_all_kicked_done) begin
                    r_running <= 1'b0;
                    r_done    <= 1'b1;
                end
            end
        end
    )

    assign w_timer_cycles  = r_cycles;
    assign w_timer_running = r_running;
    assign w_timer_done    = r_done;
    assign w_timer_pass    = r_done & ~w_gen_any_error & ~w_rd_dbg_mismatch
                           & w_gen_crc_match;
    assign w_timer_w_first = r_w_first;
    assign w_timer_w_last  = r_w_last;
    assign w_timer_r_first = r_r_first;
    assign w_timer_r_last  = r_r_last;

    // =====================================================================
    // Board status LEDs (gabbro_char_harness's map; bit 2 = LiteDRAM init).
    // =====================================================================
    logic [7:0] w_led_status;
    assign w_led_status = {
        w_gen_any_error | w_rd_dbg_mismatch | w_unmapped_irq | i_init_fail,  // 7: wrong
        w_rd_dbg_mismatch,                    // 6: and it was read DATA
        w_gen_rd_done,                        // 5: read phase finished
        w_gen_wr_done,                        // 4: write phase finished
        w_gen_wr_started | w_gen_rd_started,  // 3: traffic running
        i_init_done,                          // 2: LiteDRAM init + leveling done
        w_unmapped_irq,                       // 1: STRAY ACCESS -- host map wrong
        unit_aresetn                          // 0: out of reset
    };

    led_status_driver #(
        .FPGA_CLK_HZ (CLK_HZ),
        .NUM_LEDS    (8)
    ) u_led (
        .aclk     (aclk),
        .aresetn  (aresetn),
        .i_status (w_led_status),
        .o_led    (o_led)
    );

    // Debug-only observability with no CSR port, and the terminated windows'
    // request side -- kept for an ILA, not read by the host.
    logic w_unused;
    assign w_unused = ^{w_unmapped_addr, w_unmapped_count, w_rd_dbg_valid,
                        w_rd_dbg_actual, w_rd_dbg_expected, w_obs_hist_bus_sel,
                        w_clear_stats_pulse, w_freeze_trace, w_refi_reload,
                        w_awlock, w_arlock, w_awcache, w_arcache, w_awqos, w_arqos,
                        w_awregion, w_arregion, w_awprot, w_arprot,
                        w_awuser, w_wuser, w_aruser,
                        ctrl_psel, ctrl_penable, ctrl_pwrite, ctrl_paddr,
                        ctrl_pwdata, ctrl_pstrb, ctrl_pprot,
                        obs_psel, obs_penable, obs_pwrite, obs_paddr,
                        obs_pwdata, obs_pstrb, obs_pprot};

endmodule : litedram_ddr3_char_harness
