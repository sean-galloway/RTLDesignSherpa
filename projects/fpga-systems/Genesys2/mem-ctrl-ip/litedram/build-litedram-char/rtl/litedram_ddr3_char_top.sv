// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: litedram_ddr3_char_top
// Purpose: Genesys 2 board top for the LiteDRAM DDR3 characterization
//          yardstick: the generated litedram_genesys2_ddr3 core (its own PLL,
//          k7ddrphy, VexRiscv BIOS that initialises and levels the DRAM at
//          boot, controller, 256-bit AXI user port) and
//          litedram_ddr3_char_harness (gabbro's host path, bridge,
//          harness_csr, char engines and timer) on the core's user_clk,
//          driving the user port. Same pins, same board point, same engines
//          and host program as gabbro_char_top, so the CSVs compare cell for
//          cell with gabbro's.
//
// Parameters:
//   - CLK_HZ: the core's sys clock = user_clk (litedram_genesys2_ddr3_char.yml
//     sys_clk_freq, 100 MHz: 400 MHz CK, DDR3-800, CL6 / CWL5). Sets the UART
//     divisor and the harness's BUILD_CLK_HZ; it must match the yml.
//   - CLKS_PER_BIT: CLK_HZ / 115200, rounded (868).
// Notes:
//   - The core's BIOS console UART is tied idle (rx 1, tx open): the board's
//     one FT232R UART is the harness's host link.
//   - cpu_reset_n is active LOW (R19); the core's rst is active HIGH. The
//     harness is reset by the core's user_rst (PLL lock + the core's CRG).
//   - The core's 30-bit AXI address covers the whole 1 GiB; the engines'
//     upper two address bits are dropped (the host keeps them zero).
//
// Documentation: projects/fpga-systems/Genesys2/mem-ctrl-ip/litedram/README.md

`timescale 1ns / 1ps

module litedram_ddr3_char_top #(
    parameter int CLK_HZ       = 100_000_000,
    parameter int CLKS_PER_BIT = (CLK_HZ + 57_600) / 115_200
) (
    // ---- board ------------------------------------------------------------
    input  wire        clk200_p,
    input  wire        clk200_n,
    input  wire        cpu_reset_n,
    input  wire        uart_rx,
    output wire        uart_tx,
    output wire [7:0]  led,

    // ---- DDR3 (2 x MT41J256M16, 32-bit) -----------------------------------
    output wire [14:0] ddram_a,
    output wire [2:0]  ddram_ba,
    output wire        ddram_ras_n,
    output wire        ddram_cas_n,
    output wire        ddram_we_n,
    output wire        ddram_cs_n,
    output wire [3:0]  ddram_dm,
    inout  wire [31:0] ddram_dq,
    inout  wire [3:0]  ddram_dqs_p,
    inout  wire [3:0]  ddram_dqs_n,
    output wire        ddram_clk_p,
    output wire        ddram_clk_n,
    output wire        ddram_cke,
    output wire        ddram_odt,
    output wire        ddram_reset_n
);

    localparam int AW = 32;
    localparam int DW = 256;     // = the core's user port (native, no converter)
    localparam int IW = 8;
    localparam int CORE_AW = 30; // 1 GiB

    // ---- differential board clock -> single-ended -------------------------
    wire w_clk200;
    IBUFDS #(
        .DIFF_TERM    ("FALSE"),
        .IBUF_LOW_PWR ("TRUE"),
        .IOSTANDARD   ("LVDS")
    ) u_clk200_ibufds (
        .I  (clk200_p),
        .IB (clk200_n),
        .O  (w_clk200)
    );

    wire w_user_clk, w_user_rst;
    wire w_init_done, w_init_error, w_pll_locked;

    wire [IW-1:0] ax_awid, ax_arid, ax_bid, ax_rid;
    wire [AW-1:0] ax_awaddr, ax_araddr;
    wire [7:0]    ax_awlen, ax_arlen;
    wire [2:0]    ax_awsize, ax_arsize;
    wire [1:0]    ax_awburst, ax_arburst, ax_bresp, ax_rresp;
    wire          ax_awvalid, ax_awready, ax_arvalid, ax_arready;
    wire [DW-1:0] ax_wdata, ax_rdata;
    wire [DW/8-1:0] ax_wstrb;
    wire          ax_wlast, ax_wvalid, ax_wready;
    wire          ax_bvalid, ax_bready, ax_rlast, ax_rvalid, ax_rready;

    // =====================================================================
    // LiteDRAM core: PLL, k7ddrphy, BIOS init + leveling, controller, port
    // =====================================================================
    litedram_genesys2_ddr3 u_litedram (
        .clk            (w_clk200),
        .rst            (!cpu_reset_n),
        .pll_locked     (w_pll_locked),
        .init_done      (w_init_done),
        .init_error     (w_init_error),
        .uart_rx        (1'b1),          // BIOS console idle
        .uart_tx        (),
        .user_clk       (w_user_clk),
        .user_rst       (w_user_rst),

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
        .user_port_axi_0_rid     (ax_rid),

        .ddram_a        (ddram_a),
        .ddram_ba       (ddram_ba),
        .ddram_ras_n    (ddram_ras_n),
        .ddram_cas_n    (ddram_cas_n),
        .ddram_we_n     (ddram_we_n),
        .ddram_cs_n     (ddram_cs_n),
        .ddram_dm       (ddram_dm),
        .ddram_dq       (ddram_dq),
        .ddram_dqs_p    (ddram_dqs_p),
        .ddram_dqs_n    (ddram_dqs_n),
        .ddram_clk_p    (ddram_clk_p),
        .ddram_clk_n    (ddram_clk_n),
        .ddram_cke      (ddram_cke),
        .ddram_odt      (ddram_odt),
        .ddram_reset_n  (ddram_reset_n)
    );

    // =====================================================================
    // The harness on user_clk, driving the user port
    // =====================================================================
    litedram_ddr3_char_harness #(
        .CLKS_PER_BIT   (CLKS_PER_BIT),
        .CLK_HZ         (CLK_HZ),
        .AXI_ADDR_WIDTH (AW),
        .AXI_DATA_WIDTH (DW),
        .AXI_ID_WIDTH   (IW)
    ) u_harness (
        .aclk        (w_user_clk),
        .aresetn     (!w_user_rst),
        .i_uart_rx   (uart_rx),
        .o_uart_tx   (uart_tx),
        .o_led       (led),
        .i_init_done (w_init_done),
        .i_init_fail (w_init_error),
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

    // pll_locked is folded into user_rst by the core's CRG; the engines'
    // address bits above the 1 GiB window never reach it.
    wire w_unused;
    assign w_unused = ^{w_pll_locked, ax_awaddr[AW-1:CORE_AW], ax_araddr[AW-1:CORE_AW]};

endmodule : litedram_ddr3_char_top
