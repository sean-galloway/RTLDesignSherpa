// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: basalt_granite_tb_top
// Purpose: basalt TASK-001 rig (b) in simulation. granite_char_harness with
//          every FPGA-SKU default at the board's DFI shape (rate 2, 32-bit
//          beat, x16, BL4), the EXT_AXI insertion point on, and
//          granite_ext_client (basalt and its bypass) in the path, as
//          granite_char_top builds them under GRANITE_EXT_CLIENT. The UART is
//          granite's; the DFI bus leaves on phy_dfi_* for the cocotb
//          DFISlavePHY model (no a7ddrphy or clocking, as in granite's sim TB).
//
// Documentation: projects/fpga-systems/NexysA7/cache-ip/basalt/README.md
// Subsystem: fpga-systems / cache-ip
//
// Created: 2026-12-03

`timescale 1ns / 1ps

module basalt_granite_tb_top #(
    parameter int FPGA_CLK_HZ     = 100_000_000,
    parameter int UART_BAUD       =  25_000_000,   // CLKS_PER_BIT = 4
    parameter int ROW_WIDTH       = 13,
    parameter int DRAM_BEAT_WIDTH = 32,
    parameter int DRAM_DEVICE_WIDTH = 16,
    parameter int DFI_RATE        = 2,
    parameter int DRAM_BL         = 4,
    parameter int DFI_ADDR_BUS_W  = ROW_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W  = 3 * DFI_RATE,
    parameter int DFI_DATA_WIDTH  = DFI_RATE * DRAM_BEAT_WIDTH,
    parameter int DFI_STRB_WIDTH  = DFI_DATA_WIDTH / 8
) (
    input  logic aclk,
    input  logic aresetn,
    input  logic i_uart_rx,
    output logic o_uart_tx
);

    localparam int IW = 8;
    localparam int UW = 8;

    logic [DFI_ADDR_BUS_W-1:0]   phy_dfi_address;
    logic [DFI_BANK_BUS_W-1:0]   phy_dfi_bank;
    logic [DFI_RATE-1:0]         phy_dfi_cas_n, phy_dfi_ras_n, phy_dfi_we_n;
    logic [DFI_RATE-1:0]         phy_dfi_cs_n, phy_dfi_cke, phy_dfi_odt;
    logic [DFI_DATA_WIDTH-1:0]   phy_dfi_wrdata;
    logic [DFI_RATE-1:0]         phy_dfi_wrdata_en;
    logic [DFI_STRB_WIDTH-1:0]   phy_dfi_wrdata_mask;
    logic [DFI_RATE-1:0]         phy_dfi_rddata_en;
    logic [DFI_RATE-1:0]         phy_dfi_dram_clk_disable;
    logic                        phy_dfi_init_start;
    logic                        phy_dfi_ctrlupd_req;
    logic                        phy_dfi_phyupd_ack;
    // BFM-driven inputs
    logic [DFI_DATA_WIDTH-1:0]   phy_dfi_rddata;
    logic [DFI_RATE-1:0]         phy_dfi_rddata_valid;
    logic                        phy_dfi_init_complete;
    logic                        phy_dfi_ctrlupd_ack;
    logic                        phy_dfi_phyupd_req;
    logic [1:0]                  phy_dfi_phyupd_type;
    // v3+ signals, declared so the BFM's binding succeeds
    logic phy_dfi_error, phy_dfi_error_info, phy_dfi_crc_alert;
    logic phy_dfi_training_active, phy_dfi_training_phase, phy_dfi_parity_check;
    logic phy_dfi_freq_change_ack, phy_dfi_freq_change_req;
    logic phy_dfi_disconnect_req, phy_dfi_phymstr_req;

    logic [IW-1:0] e_awid;
    logic [32-1:0] e_awaddr;
    logic [8-1:0] e_awlen;
    logic [3-1:0] e_awsize;
    logic [2-1:0] e_awburst;
    logic e_awlock;
    logic [4-1:0] e_awcache;
    logic [3-1:0] e_awprot;
    logic [4-1:0] e_awqos;
    logic [4-1:0] e_awregion;
    logic [UW-1:0] e_awuser;
    logic e_awvalid;
    logic e_awready;
    logic [64-1:0] e_wdata;
    logic [8-1:0] e_wstrb;
    logic e_wlast;
    logic [UW-1:0] e_wuser;
    logic e_wvalid;
    logic e_wready;
    logic [IW-1:0] e_bid;
    logic [2-1:0] e_bresp;
    logic [UW-1:0] e_buser;
    logic e_bvalid;
    logic e_bready;
    logic [IW-1:0] e_arid;
    logic [32-1:0] e_araddr;
    logic [8-1:0] e_arlen;
    logic [3-1:0] e_arsize;
    logic [2-1:0] e_arburst;
    logic e_arlock;
    logic [4-1:0] e_arcache;
    logic [3-1:0] e_arprot;
    logic [4-1:0] e_arqos;
    logic [4-1:0] e_arregion;
    logic [UW-1:0] e_aruser;
    logic e_arvalid;
    logic e_arready;
    logic [IW-1:0] e_rid;
    logic [64-1:0] e_rdata;
    logic [2-1:0] e_rresp;
    logic e_rlast;
    logic [UW-1:0] e_ruser;
    logic e_rvalid;
    logic e_rready;
    logic [IW-1:0] x_awid;
    logic [32-1:0] x_awaddr;
    logic [8-1:0] x_awlen;
    logic [3-1:0] x_awsize;
    logic [2-1:0] x_awburst;
    logic x_awlock;
    logic [4-1:0] x_awcache;
    logic [3-1:0] x_awprot;
    logic [4-1:0] x_awqos;
    logic [4-1:0] x_awregion;
    logic [UW-1:0] x_awuser;
    logic x_awvalid;
    logic x_awready;
    logic [64-1:0] x_wdata;
    logic [8-1:0] x_wstrb;
    logic x_wlast;
    logic [UW-1:0] x_wuser;
    logic x_wvalid;
    logic x_wready;
    logic [IW-1:0] x_bid;
    logic [2-1:0] x_bresp;
    logic [UW-1:0] x_buser;
    logic x_bvalid;
    logic x_bready;
    logic [IW-1:0] x_arid;
    logic [32-1:0] x_araddr;
    logic [8-1:0] x_arlen;
    logic [3-1:0] x_arsize;
    logic [2-1:0] x_arburst;
    logic x_arlock;
    logic [4-1:0] x_arcache;
    logic [3-1:0] x_arprot;
    logic [4-1:0] x_arqos;
    logic [4-1:0] x_arregion;
    logic [UW-1:0] x_aruser;
    logic x_arvalid;
    logic x_arready;
    logic [IW-1:0] x_rid;
    logic [64-1:0] x_rdata;
    logic [2-1:0] x_rresp;
    logic x_rlast;
    logic [UW-1:0] x_ruser;
    logic x_rvalid;
    logic x_rready;
    logic        o_psel, o_penable, o_pwrite, o_pready, o_pslverr;
    logic [31:0] o_paddr, o_pwdata, o_prdata;
    logic [3:0]  o_pstrb;
    logic [2:0]  o_pprot;

    granite_char_harness #(
        .FPGA_CLK_HZ       (FPGA_CLK_HZ),
        .UART_BAUD         (UART_BAUD),
        .AXI_DATA_WIDTH    (64),
        .AXI_ID_WIDTH      (IW),
        .AXI_USER_WIDTH    (UW),
        .ROW_WIDTH         (ROW_WIDTH),
        .DRAM_BEAT_WIDTH   (DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH (DRAM_DEVICE_WIDTH),
        .DFI_RATE          (DFI_RATE),
        .DRAM_BL           (DRAM_BL),
        .BURST_LEN_MULTIPLE((DRAM_BL * DRAM_DEVICE_WIDTH) / 64),
        .HAS_LPDDR2        (1'b0),
        .RD_RET_DEPTH      (64),
        .EXT_AXI           (1'b1)
    ) u_granite (
        .aclk        (aclk),
        .aresetn     (aresetn),
        .i_uart_rx   (i_uart_rx),
        .o_uart_tx   (o_uart_tx),
        .o_led           (),
        .o_seven_seg_an  (),
        .o_seven_seg_seg (),
        .o_seven_seg_dp  (),
        .o_dfi_address        (phy_dfi_address),
        .o_dfi_bank           (phy_dfi_bank),
        .o_dfi_cas_n          (phy_dfi_cas_n),
        .o_dfi_ras_n          (phy_dfi_ras_n),
        .o_dfi_we_n           (phy_dfi_we_n),
        .o_dfi_cs_n           (phy_dfi_cs_n),
        .o_dfi_cke            (phy_dfi_cke),
        .o_dfi_odt            (phy_dfi_odt),
        .o_dfi_wrdata         (phy_dfi_wrdata),
        .o_dfi_wrdata_mask    (phy_dfi_wrdata_mask),
        .o_dfi_wrdata_en      (phy_dfi_wrdata_en),
        .o_dfi_rddata_en      (phy_dfi_rddata_en),
        .i_dfi_rddata         (phy_dfi_rddata),
        .i_dfi_rddata_valid   (phy_dfi_rddata_valid),
        .o_dfi_dram_clk_disable (phy_dfi_dram_clk_disable),
        .o_dfi_init_start     (phy_dfi_init_start),
        .i_dfi_init_complete  (phy_dfi_init_complete),
        .o_dfi_ctrlupd_req    (phy_dfi_ctrlupd_req),
        .i_dfi_ctrlupd_ack    (phy_dfi_ctrlupd_ack),
        .i_dfi_phyupd_req     (phy_dfi_phyupd_req),
        .o_dfi_phyupd_ack     (phy_dfi_phyupd_ack),
        .i_dfi_phyupd_type    (phy_dfi_phyupd_type),
        .o_phy_csr_adr        (),
        .o_phy_csr_we         (),
        .o_phy_csr_dat_w      (),
        .i_phy_csr_dat_r      (32'b0),
        .m_eng_axi_awid      (e_awid),
        .m_eng_axi_awaddr    (e_awaddr),
        .m_eng_axi_awlen     (e_awlen),
        .m_eng_axi_awsize    (e_awsize),
        .m_eng_axi_awburst   (e_awburst),
        .m_eng_axi_awlock    (e_awlock),
        .m_eng_axi_awcache   (e_awcache),
        .m_eng_axi_awprot    (e_awprot),
        .m_eng_axi_awqos     (e_awqos),
        .m_eng_axi_awregion  (e_awregion),
        .m_eng_axi_awuser    (e_awuser),
        .m_eng_axi_awvalid   (e_awvalid),
        .m_eng_axi_awready   (e_awready),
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
        .m_eng_axi_arid      (e_arid),
        .m_eng_axi_araddr    (e_araddr),
        .m_eng_axi_arlen     (e_arlen),
        .m_eng_axi_arsize    (e_arsize),
        .m_eng_axi_arburst   (e_arburst),
        .m_eng_axi_arlock    (e_arlock),
        .m_eng_axi_arcache   (e_arcache),
        .m_eng_axi_arprot    (e_arprot),
        .m_eng_axi_arqos     (e_arqos),
        .m_eng_axi_arregion  (e_arregion),
        .m_eng_axi_aruser    (e_aruser),
        .m_eng_axi_arvalid   (e_arvalid),
        .m_eng_axi_arready   (e_arready),
        .m_eng_axi_rid      (e_rid),
        .m_eng_axi_rdata    (e_rdata),
        .m_eng_axi_rresp    (e_rresp),
        .m_eng_axi_rlast    (e_rlast),
        .m_eng_axi_ruser    (e_ruser),
        .m_eng_axi_rvalid   (e_rvalid),
        .m_eng_axi_rready   (e_rready),
        .s_ext_axi_awid      (x_awid),
        .s_ext_axi_awaddr    (x_awaddr),
        .s_ext_axi_awlen     (x_awlen),
        .s_ext_axi_awsize    (x_awsize),
        .s_ext_axi_awburst   (x_awburst),
        .s_ext_axi_awlock    (x_awlock),
        .s_ext_axi_awcache   (x_awcache),
        .s_ext_axi_awprot    (x_awprot),
        .s_ext_axi_awqos     (x_awqos),
        .s_ext_axi_awregion  (x_awregion),
        .s_ext_axi_awuser    (x_awuser),
        .s_ext_axi_awvalid   (x_awvalid),
        .s_ext_axi_awready   (x_awready),
        .s_ext_axi_wdata    (x_wdata),
        .s_ext_axi_wstrb    (x_wstrb),
        .s_ext_axi_wlast    (x_wlast),
        .s_ext_axi_wuser    (x_wuser),
        .s_ext_axi_wvalid   (x_wvalid),
        .s_ext_axi_wready   (x_wready),
        .s_ext_axi_bid      (x_bid),
        .s_ext_axi_bresp    (x_bresp),
        .s_ext_axi_buser    (x_buser),
        .s_ext_axi_bvalid   (x_bvalid),
        .s_ext_axi_bready   (x_bready),
        .s_ext_axi_arid      (x_arid),
        .s_ext_axi_araddr    (x_araddr),
        .s_ext_axi_arlen     (x_arlen),
        .s_ext_axi_arsize    (x_arsize),
        .s_ext_axi_arburst   (x_arburst),
        .s_ext_axi_arlock    (x_arlock),
        .s_ext_axi_arcache   (x_arcache),
        .s_ext_axi_arprot    (x_arprot),
        .s_ext_axi_arqos     (x_arqos),
        .s_ext_axi_arregion  (x_arregion),
        .s_ext_axi_aruser    (x_aruser),
        .s_ext_axi_arvalid   (x_arvalid),
        .s_ext_axi_arready   (x_arready),
        .s_ext_axi_rid      (x_rid),
        .s_ext_axi_rdata    (x_rdata),
        .s_ext_axi_rresp    (x_rresp),
        .s_ext_axi_rlast    (x_rlast),
        .s_ext_axi_ruser    (x_ruser),
        .s_ext_axi_rvalid   (x_rvalid),
        .s_ext_axi_rready   (x_rready),
        .o_obs_apb_psel    (o_psel),
        .o_obs_apb_penable (o_penable),
        .o_obs_apb_paddr   (o_paddr),
        .o_obs_apb_pwrite  (o_pwrite),
        .o_obs_apb_pwdata  (o_pwdata),
        .o_obs_apb_pstrb   (o_pstrb),
        .o_obs_apb_pprot   (o_pprot),
        .i_obs_apb_prdata  (o_prdata),
        .i_obs_apb_pready  (o_pready),
        .i_obs_apb_pslverr (o_pslverr)
    );

    granite_ext_client #(
        .AXI_DATA_WIDTH (64),
        .AXI_ID_WIDTH   (IW),
        .AXI_USER_WIDTH (UW)
    ) u_client (
        .aclk     (aclk),
        .aresetn  (aresetn),
        .s_eng_axi_awid      (e_awid),
        .s_eng_axi_awaddr    (e_awaddr),
        .s_eng_axi_awlen     (e_awlen),
        .s_eng_axi_awsize    (e_awsize),
        .s_eng_axi_awburst   (e_awburst),
        .s_eng_axi_awlock    (e_awlock),
        .s_eng_axi_awcache   (e_awcache),
        .s_eng_axi_awprot    (e_awprot),
        .s_eng_axi_awqos     (e_awqos),
        .s_eng_axi_awregion  (e_awregion),
        .s_eng_axi_awuser    (e_awuser),
        .s_eng_axi_awvalid   (e_awvalid),
        .s_eng_axi_awready   (e_awready),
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
        .s_eng_axi_arid      (e_arid),
        .s_eng_axi_araddr    (e_araddr),
        .s_eng_axi_arlen     (e_arlen),
        .s_eng_axi_arsize    (e_arsize),
        .s_eng_axi_arburst   (e_arburst),
        .s_eng_axi_arlock    (e_arlock),
        .s_eng_axi_arcache   (e_arcache),
        .s_eng_axi_arprot    (e_arprot),
        .s_eng_axi_arqos     (e_arqos),
        .s_eng_axi_arregion  (e_arregion),
        .s_eng_axi_aruser    (e_aruser),
        .s_eng_axi_arvalid   (e_arvalid),
        .s_eng_axi_arready   (e_arready),
        .s_eng_axi_rid      (e_rid),
        .s_eng_axi_rdata    (e_rdata),
        .s_eng_axi_rresp    (e_rresp),
        .s_eng_axi_rlast    (e_rlast),
        .s_eng_axi_ruser    (e_ruser),
        .s_eng_axi_rvalid   (e_rvalid),
        .s_eng_axi_rready   (e_rready),
        .m_ctl_axi_awid      (x_awid),
        .m_ctl_axi_awaddr    (x_awaddr),
        .m_ctl_axi_awlen     (x_awlen),
        .m_ctl_axi_awsize    (x_awsize),
        .m_ctl_axi_awburst   (x_awburst),
        .m_ctl_axi_awlock    (x_awlock),
        .m_ctl_axi_awcache   (x_awcache),
        .m_ctl_axi_awprot    (x_awprot),
        .m_ctl_axi_awqos     (x_awqos),
        .m_ctl_axi_awregion  (x_awregion),
        .m_ctl_axi_awuser    (x_awuser),
        .m_ctl_axi_awvalid   (x_awvalid),
        .m_ctl_axi_awready   (x_awready),
        .m_ctl_axi_wdata    (x_wdata),
        .m_ctl_axi_wstrb    (x_wstrb),
        .m_ctl_axi_wlast    (x_wlast),
        .m_ctl_axi_wuser    (x_wuser),
        .m_ctl_axi_wvalid   (x_wvalid),
        .m_ctl_axi_wready   (x_wready),
        .m_ctl_axi_bid      (x_bid),
        .m_ctl_axi_bresp    (x_bresp),
        .m_ctl_axi_buser    (x_buser),
        .m_ctl_axi_bvalid   (x_bvalid),
        .m_ctl_axi_bready   (x_bready),
        .m_ctl_axi_arid      (x_arid),
        .m_ctl_axi_araddr    (x_araddr),
        .m_ctl_axi_arlen     (x_arlen),
        .m_ctl_axi_arsize    (x_arsize),
        .m_ctl_axi_arburst   (x_arburst),
        .m_ctl_axi_arlock    (x_arlock),
        .m_ctl_axi_arcache   (x_arcache),
        .m_ctl_axi_arprot    (x_arprot),
        .m_ctl_axi_arqos     (x_arqos),
        .m_ctl_axi_arregion  (x_arregion),
        .m_ctl_axi_aruser    (x_aruser),
        .m_ctl_axi_arvalid   (x_arvalid),
        .m_ctl_axi_arready   (x_arready),
        .m_ctl_axi_rid      (x_rid),
        .m_ctl_axi_rdata    (x_rdata),
        .m_ctl_axi_rresp    (x_rresp),
        .m_ctl_axi_rlast    (x_rlast),
        .m_ctl_axi_ruser    (x_ruser),
        .m_ctl_axi_rvalid   (x_rvalid),
        .m_ctl_axi_rready   (x_rready),
        .s_apb_psel     (o_psel),
        .s_apb_penable  (o_penable),
        .s_apb_paddr    (o_paddr),
        .s_apb_pwrite   (o_pwrite),
        .s_apb_pwdata   (o_pwdata),
        .s_apb_pstrb    (o_pstrb),
        .s_apb_pprot    (o_pprot),
        .s_apb_prdata   (o_prdata),
        .s_apb_pready   (o_pready),
        .s_apb_pslverr  (o_pslverr)
    );

    wire unused = |{ phy_dfi_error, phy_dfi_error_info, phy_dfi_crc_alert,
                     phy_dfi_training_active, phy_dfi_training_phase,
                     phy_dfi_parity_check, phy_dfi_freq_change_ack,
                     phy_dfi_freq_change_req, phy_dfi_disconnect_req,
                     phy_dfi_phymstr_req,
                     phy_dfi_init_start, phy_dfi_dram_clk_disable,
                     phy_dfi_ctrlupd_req, phy_dfi_phyupd_ack };

endmodule : basalt_granite_tb_top
