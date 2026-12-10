// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: basalt_gabbro_tb_top
// Purpose: basalt TASK-002 in simulation. gabbro_char_harness as the board
//          builds it under GABBRO_EXT_CLIENT -- the EXT_AXI insertion point
//          on, 64-bit engines (AXI_DATA_WIDTH 64, NARROW_EN 0), gabbro_top_
//          geared gearing 64 -> 256 -- with gabbro_ext_client (basalt and its
//          bypass) in the path and its registers on obs_apb. The PHY-side DFI
//          leaves on phy_dfi_* for the framework DFISlavePHY with the k7ddrphy
//          contract, as gabbro's own gate (gabbro_char_uart_tb_top) has it; no
//          PHY, pads or clocking top.
//
// Documentation: projects/fpga-systems/Genesys2/cache-ip/basalt/README.md
// Subsystem: fpga-systems / cache-ip
//
// Created: 2026-12-05

`timescale 1ns / 1ps

module basalt_gabbro_tb_top
    import gabbro_pkg::*;
#(
    parameter int CLKS_PER_BIT      = 4,
    parameter int CLK_HZ            = 100_000_000,
    parameter int AXI_DATA_WIDTH    = 64,
    parameter int NUM_GEN           = 4,
    parameter bit GABBRO_PERF_CNT   = 1'b1,   // the board build's default (build-gabbro/Makefile)
    parameter int NUM_RANKS         = GABBRO_NUM_RANKS,
    parameter int NUM_BANKS         = GABBRO_NUM_BANKS,
    parameter int ROW_WIDTH         = GABBRO_ROW_WIDTH,
    parameter int COL_WIDTH         = GABBRO_COL_WIDTH,
    parameter int DFI_RATE          = GABBRO_DFI_RATE,
    parameter int DRAM_BL           = GABBRO_DRAM_BL,
    parameter int DRAM_BEAT_WIDTH   = GABBRO_DRAM_BEAT_WIDTH,
    parameter int DRAM_DEVICE_WIDTH = GABBRO_DRAM_DEVICE_WIDTH,
    parameter int DFI_DATA_WIDTH    = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int DFI_STRB_WIDTH    = DFI_DATA_WIDTH / 8,
    parameter int DFI_ADDR_BUS_W    = ROW_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W    = $clog2(NUM_BANKS) * DFI_RATE,
    parameter int DFI_CTRL_BUS_W    = DFI_RATE,
    parameter int DFI_CS_BUS_W      = NUM_RANKS * DFI_RATE
) (
    input  logic aclk,
    input  logic aresetn,
    input  logic i_uart_rx,
    output logic o_uart_tx
);

    // ---- PHY-side DFI (DFISlavePHY binds by the phy_dfi_ prefix) ----
    logic [DFI_ADDR_BUS_W-1:0]  phy_dfi_address;
    logic [DFI_BANK_BUS_W-1:0]  phy_dfi_bank;
    logic [DFI_CTRL_BUS_W-1:0]  phy_dfi_cas_n;
    logic [DFI_CTRL_BUS_W-1:0]  phy_dfi_ras_n;
    logic [DFI_CTRL_BUS_W-1:0]  phy_dfi_we_n;
    logic [DFI_CS_BUS_W-1:0]    phy_dfi_cs_n;
    logic [DFI_CS_BUS_W-1:0]    phy_dfi_cke;
    logic [DFI_CS_BUS_W-1:0]    phy_dfi_odt;
    logic                       phy_dfi_reset_n;
    logic [DFI_DATA_WIDTH-1:0]  phy_dfi_wrdata;
    logic [DFI_RATE-1:0]        phy_dfi_wrdata_en;
    logic [DFI_STRB_WIDTH-1:0]  phy_dfi_wrdata_mask;
    logic [DFI_RATE-1:0]        phy_dfi_rddata_en;

    // BFM-driven
    logic [DFI_DATA_WIDTH-1:0]  phy_dfi_rddata;
    logic [DFI_RATE-1:0]        phy_dfi_rddata_valid;
    logic                       phy_dfi_init_complete;   // unused: the harness ties it high
    logic                       phy_dfi_ctrlupd_ack;
    logic                       phy_dfi_phyupd_req;
    logic [1:0]                 phy_dfi_phyupd_type;

    // Present so the BFM's signal binding resolves; the harness has none.
    logic                       phy_dfi_init_start;
    logic [DFI_CS_BUS_W-1:0]    phy_dfi_dram_clk_disable;
    logic                       phy_dfi_ctrlupd_req, phy_dfi_phyupd_ack;
    logic                       phy_dfi_error, phy_dfi_error_info, phy_dfi_crc_alert;
    logic                       phy_dfi_training_active, phy_dfi_training_phase;
    logic                       phy_dfi_parity_check, phy_dfi_freq_change_ack;
    logic                       phy_dfi_freq_change_req, phy_dfi_disconnect_req;
    logic                       phy_dfi_phymstr_req;
    assign phy_dfi_init_start       = 1'b0;
    assign phy_dfi_dram_clk_disable = '0;
    assign phy_dfi_ctrlupd_req      = 1'b0;
    assign phy_dfi_phyupd_ack       = 1'b0;


    // ---- the insertion point: engines <-> client <-> controller ----
    localparam int IW = 8;
    localparam int UW = 8;
    logic [IW-1:0]               e_awid;
    logic [32-1:0]               e_awaddr;
    logic [8-1:0]                e_awlen;
    logic [3-1:0]                e_awsize;
    logic [2-1:0]                e_awburst;
    logic                        e_awlock;
    logic [4-1:0]                e_awcache;
    logic [3-1:0]                e_awprot;
    logic [4-1:0]                e_awqos;
    logic [4-1:0]                e_awregion;
    logic [UW-1:0]               e_awuser;
    logic                        e_awvalid;
    logic                        e_awready;
    logic [AXI_DATA_WIDTH-1:0]   e_wdata;
    logic [AXI_DATA_WIDTH/8-1:0] e_wstrb;
    logic                        e_wlast;
    logic [UW-1:0]               e_wuser;
    logic                        e_wvalid;
    logic                        e_wready;
    logic [IW-1:0]               e_bid;
    logic [2-1:0]                e_bresp;
    logic [UW-1:0]               e_buser;
    logic                        e_bvalid;
    logic                        e_bready;
    logic [IW-1:0]               e_arid;
    logic [32-1:0]               e_araddr;
    logic [8-1:0]                e_arlen;
    logic [3-1:0]                e_arsize;
    logic [2-1:0]                e_arburst;
    logic                        e_arlock;
    logic [4-1:0]                e_arcache;
    logic [3-1:0]                e_arprot;
    logic [4-1:0]                e_arqos;
    logic [4-1:0]                e_arregion;
    logic [UW-1:0]               e_aruser;
    logic                        e_arvalid;
    logic                        e_arready;
    logic [IW-1:0]               e_rid;
    logic [AXI_DATA_WIDTH-1:0]   e_rdata;
    logic [2-1:0]                e_rresp;
    logic                        e_rlast;
    logic [UW-1:0]               e_ruser;
    logic                        e_rvalid;
    logic                        e_rready;
    logic [IW-1:0]               c_awid;
    logic [32-1:0]               c_awaddr;
    logic [8-1:0]                c_awlen;
    logic [3-1:0]                c_awsize;
    logic [2-1:0]                c_awburst;
    logic                        c_awlock;
    logic [4-1:0]                c_awcache;
    logic [3-1:0]                c_awprot;
    logic [4-1:0]                c_awqos;
    logic [4-1:0]                c_awregion;
    logic [UW-1:0]               c_awuser;
    logic                        c_awvalid;
    logic                        c_awready;
    logic [AXI_DATA_WIDTH-1:0]   c_wdata;
    logic [AXI_DATA_WIDTH/8-1:0] c_wstrb;
    logic                        c_wlast;
    logic [UW-1:0]               c_wuser;
    logic                        c_wvalid;
    logic                        c_wready;
    logic [IW-1:0]               c_bid;
    logic [2-1:0]                c_bresp;
    logic [UW-1:0]               c_buser;
    logic                        c_bvalid;
    logic                        c_bready;
    logic [IW-1:0]               c_arid;
    logic [32-1:0]               c_araddr;
    logic [8-1:0]                c_arlen;
    logic [3-1:0]                c_arsize;
    logic [2-1:0]                c_arburst;
    logic                        c_arlock;
    logic [4-1:0]                c_arcache;
    logic [3-1:0]                c_arprot;
    logic [4-1:0]                c_arqos;
    logic [4-1:0]                c_arregion;
    logic [UW-1:0]               c_aruser;
    logic                        c_arvalid;
    logic                        c_arready;
    logic [IW-1:0]               c_rid;
    logic [AXI_DATA_WIDTH-1:0]   c_rdata;
    logic [2-1:0]                c_rresp;
    logic                        c_rlast;
    logic [UW-1:0]               c_ruser;
    logic                        c_rvalid;
    logic                        c_rready;
    logic        obs_psel, obs_penable, obs_pwrite, obs_pready, obs_pslverr;
    logic [31:0] obs_paddr, obs_pwdata, obs_prdata;
    logic [3:0]  obs_pstrb;
    logic [2:0]  obs_pprot;

    gabbro_char_harness #(
        .CLKS_PER_BIT      (CLKS_PER_BIT),
        .NUM_RANKS         (NUM_RANKS),
        .NUM_BANKS         (NUM_BANKS),
        .ROW_WIDTH         (ROW_WIDTH),
        .COL_WIDTH         (COL_WIDTH),
        .DFI_RATE          (DFI_RATE),
        .DRAM_BL           (DRAM_BL),
        .DRAM_BEAT_WIDTH   (DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH (DRAM_DEVICE_WIDTH),
        .AXI_DATA_WIDTH    (AXI_DATA_WIDTH),
        .NARROW_EN         (1'b0),
        .EXT_AXI           (1'b1),
        .CLK_HZ            (CLK_HZ),
        .GABBRO_PERF_CNT   (GABBRO_PERF_CNT),
        .NUM_GEN           (NUM_GEN)
    ) u_dut (
        .aclk              (aclk),
        .aresetn           (aresetn),
        .i_uart_rx         (i_uart_rx),
        .o_uart_tx         (o_uart_tx),
        .o_led             (),
        .o_dfi_address     (phy_dfi_address),
        .o_dfi_bank        (phy_dfi_bank),
        .o_dfi_cas_n       (phy_dfi_cas_n),
        .o_dfi_ras_n       (phy_dfi_ras_n),
        .o_dfi_we_n        (phy_dfi_we_n),
        .o_dfi_cs_n        (phy_dfi_cs_n),
        .o_dfi_cke         (phy_dfi_cke),
        .o_dfi_odt         (phy_dfi_odt),
        .o_dfi_reset_n     (phy_dfi_reset_n),
        .o_dfi_wrdata      (phy_dfi_wrdata),
        .o_dfi_wrdata_en   (phy_dfi_wrdata_en),
        .o_dfi_wrdata_mask (phy_dfi_wrdata_mask),
        .o_dfi_rddata_en   (phy_dfi_rddata_en),
        .i_dfi_rddata      (phy_dfi_rddata),
        .i_dfi_rddata_valid(phy_dfi_rddata_valid),
        // No PHY CSR bank in sim: reads return 0.
        .o_phy_csr_adr     (),
        .o_phy_csr_we      (),
        .o_phy_csr_dat_w   (),
        .i_phy_csr_dat_r   (32'h0),
        .m_eng_axi_awid     (e_awid),
        .m_eng_axi_awaddr   (e_awaddr),
        .m_eng_axi_awlen    (e_awlen),
        .m_eng_axi_awsize   (e_awsize),
        .m_eng_axi_awburst  (e_awburst),
        .m_eng_axi_awlock   (e_awlock),
        .m_eng_axi_awcache  (e_awcache),
        .m_eng_axi_awprot   (e_awprot),
        .m_eng_axi_awqos    (e_awqos),
        .m_eng_axi_awregion (e_awregion),
        .m_eng_axi_awuser   (e_awuser),
        .m_eng_axi_awvalid  (e_awvalid),
        .m_eng_axi_awready  (e_awready),
        .m_eng_axi_wdata    (e_wdata),
        .m_eng_axi_wstrb    (e_wstrb),
        .m_eng_axi_wlast    (e_wlast),
        .m_eng_axi_wuser    (e_wuser),
        .m_eng_axi_wvalid   (e_wvalid),
        .m_eng_axi_wready   (e_wready),
        .m_eng_axi_bid      (e_bid),
        .m_eng_axi_bresp    (e_bresp),
        .m_eng_axi_buser    (e_buser),
        .m_eng_axi_bvalid   (e_bvalid),
        .m_eng_axi_bready   (e_bready),
        .m_eng_axi_arid     (e_arid),
        .m_eng_axi_araddr   (e_araddr),
        .m_eng_axi_arlen    (e_arlen),
        .m_eng_axi_arsize   (e_arsize),
        .m_eng_axi_arburst  (e_arburst),
        .m_eng_axi_arlock   (e_arlock),
        .m_eng_axi_arcache  (e_arcache),
        .m_eng_axi_arprot   (e_arprot),
        .m_eng_axi_arqos    (e_arqos),
        .m_eng_axi_arregion (e_arregion),
        .m_eng_axi_aruser   (e_aruser),
        .m_eng_axi_arvalid  (e_arvalid),
        .m_eng_axi_arready  (e_arready),
        .m_eng_axi_rid      (e_rid),
        .m_eng_axi_rdata    (e_rdata),
        .m_eng_axi_rresp    (e_rresp),
        .m_eng_axi_rlast    (e_rlast),
        .m_eng_axi_ruser    (e_ruser),
        .m_eng_axi_rvalid   (e_rvalid),
        .m_eng_axi_rready   (e_rready),
        .s_ext_axi_awid     (c_awid),
        .s_ext_axi_awaddr   (c_awaddr),
        .s_ext_axi_awlen    (c_awlen),
        .s_ext_axi_awsize   (c_awsize),
        .s_ext_axi_awburst  (c_awburst),
        .s_ext_axi_awlock   (c_awlock),
        .s_ext_axi_awcache  (c_awcache),
        .s_ext_axi_awprot   (c_awprot),
        .s_ext_axi_awqos    (c_awqos),
        .s_ext_axi_awregion (c_awregion),
        .s_ext_axi_awuser   (c_awuser),
        .s_ext_axi_awvalid  (c_awvalid),
        .s_ext_axi_awready  (c_awready),
        .s_ext_axi_wdata    (c_wdata),
        .s_ext_axi_wstrb    (c_wstrb),
        .s_ext_axi_wlast    (c_wlast),
        .s_ext_axi_wuser    (c_wuser),
        .s_ext_axi_wvalid   (c_wvalid),
        .s_ext_axi_wready   (c_wready),
        .s_ext_axi_bid      (c_bid),
        .s_ext_axi_bresp    (c_bresp),
        .s_ext_axi_buser    (c_buser),
        .s_ext_axi_bvalid   (c_bvalid),
        .s_ext_axi_bready   (c_bready),
        .s_ext_axi_arid     (c_arid),
        .s_ext_axi_araddr   (c_araddr),
        .s_ext_axi_arlen    (c_arlen),
        .s_ext_axi_arsize   (c_arsize),
        .s_ext_axi_arburst  (c_arburst),
        .s_ext_axi_arlock   (c_arlock),
        .s_ext_axi_arcache  (c_arcache),
        .s_ext_axi_arprot   (c_arprot),
        .s_ext_axi_arqos    (c_arqos),
        .s_ext_axi_arregion (c_arregion),
        .s_ext_axi_aruser   (c_aruser),
        .s_ext_axi_arvalid  (c_arvalid),
        .s_ext_axi_arready  (c_arready),
        .s_ext_axi_rid      (c_rid),
        .s_ext_axi_rdata    (c_rdata),
        .s_ext_axi_rresp    (c_rresp),
        .s_ext_axi_rlast    (c_rlast),
        .s_ext_axi_ruser    (c_ruser),
        .s_ext_axi_rvalid   (c_rvalid),
        .s_ext_axi_rready   (c_rready),
        .o_obs_apb_psel    (obs_psel),
        .o_obs_apb_penable (obs_penable),
        .o_obs_apb_paddr   (obs_paddr),
        .o_obs_apb_pwrite  (obs_pwrite),
        .o_obs_apb_pwdata  (obs_pwdata),
        .o_obs_apb_pstrb   (obs_pstrb),
        .o_obs_apb_pprot   (obs_pprot),
        .i_obs_apb_prdata  (obs_prdata),
        .i_obs_apb_pready  (obs_pready),
        .i_obs_apb_pslverr (obs_pslverr)
    );

    gabbro_ext_client #(
        .AXI_DATA_WIDTH (AXI_DATA_WIDTH),
        .AXI_ID_WIDTH   (IW),
        .AXI_USER_WIDTH (UW)
    ) u_client (
        .aclk     (aclk),
        .aresetn  (aresetn),
        .s_eng_axi_awid     (e_awid),
        .s_eng_axi_awaddr   (e_awaddr),
        .s_eng_axi_awlen    (e_awlen),
        .s_eng_axi_awsize   (e_awsize),
        .s_eng_axi_awburst  (e_awburst),
        .s_eng_axi_awlock   (e_awlock),
        .s_eng_axi_awcache  (e_awcache),
        .s_eng_axi_awprot   (e_awprot),
        .s_eng_axi_awqos    (e_awqos),
        .s_eng_axi_awregion (e_awregion),
        .s_eng_axi_awuser   (e_awuser),
        .s_eng_axi_awvalid  (e_awvalid),
        .s_eng_axi_awready  (e_awready),
        .s_eng_axi_wdata    (e_wdata),
        .s_eng_axi_wstrb    (e_wstrb),
        .s_eng_axi_wlast    (e_wlast),
        .s_eng_axi_wuser    (e_wuser),
        .s_eng_axi_wvalid   (e_wvalid),
        .s_eng_axi_wready   (e_wready),
        .s_eng_axi_bid      (e_bid),
        .s_eng_axi_bresp    (e_bresp),
        .s_eng_axi_buser    (e_buser),
        .s_eng_axi_bvalid   (e_bvalid),
        .s_eng_axi_bready   (e_bready),
        .s_eng_axi_arid     (e_arid),
        .s_eng_axi_araddr   (e_araddr),
        .s_eng_axi_arlen    (e_arlen),
        .s_eng_axi_arsize   (e_arsize),
        .s_eng_axi_arburst  (e_arburst),
        .s_eng_axi_arlock   (e_arlock),
        .s_eng_axi_arcache  (e_arcache),
        .s_eng_axi_arprot   (e_arprot),
        .s_eng_axi_arqos    (e_arqos),
        .s_eng_axi_arregion (e_arregion),
        .s_eng_axi_aruser   (e_aruser),
        .s_eng_axi_arvalid  (e_arvalid),
        .s_eng_axi_arready  (e_arready),
        .s_eng_axi_rid      (e_rid),
        .s_eng_axi_rdata    (e_rdata),
        .s_eng_axi_rresp    (e_rresp),
        .s_eng_axi_rlast    (e_rlast),
        .s_eng_axi_ruser    (e_ruser),
        .s_eng_axi_rvalid   (e_rvalid),
        .s_eng_axi_rready   (e_rready),
        .m_ctl_axi_awid     (c_awid),
        .m_ctl_axi_awaddr   (c_awaddr),
        .m_ctl_axi_awlen    (c_awlen),
        .m_ctl_axi_awsize   (c_awsize),
        .m_ctl_axi_awburst  (c_awburst),
        .m_ctl_axi_awlock   (c_awlock),
        .m_ctl_axi_awcache  (c_awcache),
        .m_ctl_axi_awprot   (c_awprot),
        .m_ctl_axi_awqos    (c_awqos),
        .m_ctl_axi_awregion (c_awregion),
        .m_ctl_axi_awuser   (c_awuser),
        .m_ctl_axi_awvalid  (c_awvalid),
        .m_ctl_axi_awready  (c_awready),
        .m_ctl_axi_wdata    (c_wdata),
        .m_ctl_axi_wstrb    (c_wstrb),
        .m_ctl_axi_wlast    (c_wlast),
        .m_ctl_axi_wuser    (c_wuser),
        .m_ctl_axi_wvalid   (c_wvalid),
        .m_ctl_axi_wready   (c_wready),
        .m_ctl_axi_bid      (c_bid),
        .m_ctl_axi_bresp    (c_bresp),
        .m_ctl_axi_buser    (c_buser),
        .m_ctl_axi_bvalid   (c_bvalid),
        .m_ctl_axi_bready   (c_bready),
        .m_ctl_axi_arid     (c_arid),
        .m_ctl_axi_araddr   (c_araddr),
        .m_ctl_axi_arlen    (c_arlen),
        .m_ctl_axi_arsize   (c_arsize),
        .m_ctl_axi_arburst  (c_arburst),
        .m_ctl_axi_arlock   (c_arlock),
        .m_ctl_axi_arcache  (c_arcache),
        .m_ctl_axi_arprot   (c_arprot),
        .m_ctl_axi_arqos    (c_arqos),
        .m_ctl_axi_arregion (c_arregion),
        .m_ctl_axi_aruser   (c_aruser),
        .m_ctl_axi_arvalid  (c_arvalid),
        .m_ctl_axi_arready  (c_arready),
        .m_ctl_axi_rid      (c_rid),
        .m_ctl_axi_rdata    (c_rdata),
        .m_ctl_axi_rresp    (c_rresp),
        .m_ctl_axi_rlast    (c_rlast),
        .m_ctl_axi_ruser    (c_ruser),
        .m_ctl_axi_rvalid   (c_rvalid),
        .m_ctl_axi_rready   (c_rready),
        .s_apb_psel    (obs_psel),
        .s_apb_penable (obs_penable),
        .s_apb_paddr   (obs_paddr),
        .s_apb_pwrite  (obs_pwrite),
        .s_apb_pwdata  (obs_pwdata),
        .s_apb_pstrb   (obs_pstrb),
        .s_apb_pprot   (obs_pprot),
        .s_apb_prdata  (obs_prdata),
        .s_apb_pready  (obs_pready),
        .s_apb_pslverr (obs_pslverr)
    );

    wire unused = ^{ phy_dfi_init_complete, phy_dfi_ctrlupd_ack, phy_dfi_phyupd_req,
                     phy_dfi_phyupd_type, phy_dfi_error, phy_dfi_error_info,
                     phy_dfi_crc_alert, phy_dfi_training_active,
                     phy_dfi_training_phase, phy_dfi_parity_check,
                     phy_dfi_freq_change_ack, phy_dfi_freq_change_req,
                     phy_dfi_disconnect_req, phy_dfi_phymstr_req };

endmodule : basalt_gabbro_tb_top
