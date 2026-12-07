// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: litedram_ddr3_char_uart_tb_top
// Purpose: cocotb wrapper for the LiteDRAM DDR3 yardstick's sim gate: the
//          FULL litedram_ddr3_char_harness (the board's harness, unchanged)
//          on LiteX's simulation core litedram_genesys2_ddr3_sim, generated
//          from the SAME yml as the board core (LiteDRAM controller + 256-bit
//          AXI frontend + VexRiscv BIOS), with SDRAMPHYModel in place of the
//          k7ddrphy and the pads. The host program drives it over a cocotb
//          UART with the byte stream it sends the Genesys 2.
//
// The sim core runs on `clk` (its user_clk is that clock); the harness takes
// the core's user_clk and user_rst as the board top does, ANDed with the TB
// reset. The core's BIOS initialises the model and raises init_done.
//
// Parameters: CLKS_PER_BIT (sim UART divisor), CLK_HZ (reported in BUILD_CLK_HZ).

`timescale 1ns / 1ps

module litedram_ddr3_char_uart_tb_top #(
    parameter int CLKS_PER_BIT = 4,
    parameter int CLK_HZ       = 100_000_000
) (
    input  logic aclk,
    input  logic aresetn,
    input  logic i_uart_rx,
    output logic o_uart_tx
);
    localparam int AW = 32;
    localparam int DW = 256;
    localparam int IW = 8;
    localparam int CORE_AW = 30;

    logic          user_clk, user_rst, init_done, init_error;
    logic [IW-1:0] ax_awid, ax_arid, ax_bid, ax_rid;
    logic [AW-1:0] ax_awaddr, ax_araddr;
    logic [7:0]    ax_awlen, ax_arlen;
    logic [2:0]    ax_awsize, ax_arsize;
    logic [1:0]    ax_awburst, ax_arburst, ax_bresp, ax_rresp;
    logic          ax_awvalid, ax_awready, ax_arvalid, ax_arready;
    logic [DW-1:0] ax_wdata, ax_rdata;
    logic [DW/8-1:0] ax_wstrb;
    logic          ax_wlast, ax_wvalid, ax_wready;
    logic          ax_bvalid, ax_bready, ax_rlast, ax_rvalid, ax_rready;
    logic [7:0]    led;

    litedram_genesys2_ddr3_sim u_litedram (
        .clk        (aclk),
        .sim_trace  (1'b0),
        .init_done  (init_done),
        .init_error (init_error),
        .uart_rx    (1'b1),
        .uart_tx    (),
        .user_clk   (user_clk),
        .user_rst   (user_rst),
        .user_port_axi_0_awvalid (ax_awvalid),
        .user_port_axi_0_awready (ax_awready),
        .user_port_axi_0_awaddr  (ax_awaddr[CORE_AW-1:0]),
        .user_port_axi_0_awburst (ax_awburst),
        .user_port_axi_0_awlen   (ax_awlen),
        .user_port_axi_0_awsize  (ax_awsize),
        .user_port_axi_0_awid    (ax_awid),
        .user_port_axi_0_wvalid  (ax_wvalid),
        .user_port_axi_0_wready  (ax_wready),
        .user_port_axi_0_wdata   (ax_wdata),
        .user_port_axi_0_wstrb   (ax_wstrb),
        .user_port_axi_0_wlast   (ax_wlast),
        .user_port_axi_0_bvalid  (ax_bvalid),
        .user_port_axi_0_bready  (ax_bready),
        .user_port_axi_0_bresp   (ax_bresp),
        .user_port_axi_0_bid     (ax_bid),
        .user_port_axi_0_arvalid (ax_arvalid),
        .user_port_axi_0_arready (ax_arready),
        .user_port_axi_0_araddr  (ax_araddr[CORE_AW-1:0]),
        .user_port_axi_0_arburst (ax_arburst),
        .user_port_axi_0_arlen   (ax_arlen),
        .user_port_axi_0_arsize  (ax_arsize),
        .user_port_axi_0_arid    (ax_arid),
        .user_port_axi_0_rvalid  (ax_rvalid),
        .user_port_axi_0_rready  (ax_rready),
        .user_port_axi_0_rdata   (ax_rdata),
        .user_port_axi_0_rresp   (ax_rresp),
        .user_port_axi_0_rlast   (ax_rlast),
        .user_port_axi_0_rid     (ax_rid)
    );

    litedram_ddr3_char_harness #(
        .CLKS_PER_BIT   (CLKS_PER_BIT),
        .CLK_HZ         (CLK_HZ),
        .AXI_ADDR_WIDTH (AW),
        .AXI_DATA_WIDTH (DW),
        .AXI_ID_WIDTH   (IW)
    ) u_harness (
        .aclk        (user_clk),
        .aresetn     (aresetn & !user_rst),
        .i_uart_rx   (i_uart_rx),
        .o_uart_tx   (o_uart_tx),
        .o_led       (led),
        .i_init_done (init_done),
        .i_init_fail (init_error),
        .m_axi_awid   (ax_awid),    .m_axi_awaddr (ax_awaddr),
        .m_axi_awlen  (ax_awlen),   .m_axi_awsize (ax_awsize),
        .m_axi_awburst(ax_awburst), .m_axi_awvalid(ax_awvalid),
        .m_axi_awready(ax_awready),
        .m_axi_wdata  (ax_wdata),   .m_axi_wstrb  (ax_wstrb),
        .m_axi_wlast  (ax_wlast),   .m_axi_wvalid (ax_wvalid),
        .m_axi_wready (ax_wready),
        .m_axi_bid    (ax_bid),     .m_axi_bresp  (ax_bresp),
        .m_axi_bvalid (ax_bvalid),  .m_axi_bready (ax_bready),
        .m_axi_arid   (ax_arid),    .m_axi_araddr (ax_araddr),
        .m_axi_arlen  (ax_arlen),   .m_axi_arsize (ax_arsize),
        .m_axi_arburst(ax_arburst), .m_axi_arvalid(ax_arvalid),
        .m_axi_arready(ax_arready),
        .m_axi_rid    (ax_rid),     .m_axi_rdata  (ax_rdata),
        .m_axi_rresp  (ax_rresp),   .m_axi_rlast  (ax_rlast),
        .m_axi_rvalid (ax_rvalid),  .m_axi_rready (ax_rready)
    );

    logic w_unused;
    assign w_unused = ^{led, ax_awaddr[AW-1:CORE_AW], ax_araddr[AW-1:CORE_AW]};

endmodule : litedram_ddr3_char_uart_tb_top
