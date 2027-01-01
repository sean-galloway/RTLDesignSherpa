// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: granite_char_top
// Purpose: FPGA pin-level top for the Granite DDR2/LPDDR2 characterization
//          harness. Sibling of build-perf/rtl/ddr2_char_top.sv; swaps the
//          controller instance to the Granite macro.
//
// Target board: Digilent Nexys A7-100T (xc7a100tcsg324-1)
//
// Pin mapping (from granite_char_top.xdc; keep port names in lockstep):
//   CLK100MHZ       100 MHz system clock (E3)
//   CPU_RESETN      center pushbutton (C12, active-low)
//   UART_TXD_IN     FTDI -> FPGA RX     (C4)
//   UART_RXD_OUT    FPGA -> FTDI TX     (D4)
//   LED[15:0]       harness status
//   AN[7:0], CA..CG, DP  4-digit 7-segment
//
//   DDR2 pads:  ddram_a[12:0], ddram_ba[2:0], ddram_ras_n, ddram_cas_n,
//   ddram_we_n, ddram_cs_n, ddram_cke, ddram_odt, ddram_dm[1:0],
//   ddram_dq[15:0], ddram_dqs_p[1:0], ddram_dqs_n[1:0], ddram_clk_p,
//   ddram_clk_n.

`timescale 1ns / 1ps

`include "reset_defs.svh"

module granite_char_top #(
    parameter int ROW_WIDTH = 13
) (
    input  logic        CLK100MHZ,
    input  logic        CPU_RESETN,

    input  logic        UART_TXD_IN,
    output logic        UART_RXD_OUT,

    output logic [15:0] LED,

    output logic [7:0]  AN,
    output logic        CA, CB, CC, CD,
    output logic        CE, CF, CG,
    output logic        DP,

    // ---------------- DDR2 pads (Micron MT47H64M16HR-25E) ----------------
    output logic [ROW_WIDTH-1:0] ddram_a,
    output logic [2:0]  ddram_ba,
    output logic        ddram_ras_n,
    output logic        ddram_cas_n,
    output logic        ddram_we_n,
    output logic        ddram_cs_n,
    output logic        ddram_cke,
    output logic        ddram_odt,
    output logic [1:0]  ddram_dm,
    inout  wire  [15:0] ddram_dq,
    inout  wire  [1:0]  ddram_dqs_p,
    inout  wire  [1:0]  ddram_dqs_n,
    output logic        ddram_clk_p,
    output logic        ddram_clk_n
);

    // Reset synchronisation (async assert, sync deassert)
    (* ASYNC_REG = "TRUE" *) logic r_rst_meta;
    (* ASYNC_REG = "TRUE" *) logic r_rst_sync;
    `ALWAYS_FF_RST(CLK100MHZ, CPU_RESETN,
        if (`RST_ASSERTED(CPU_RESETN)) begin
            r_rst_meta <= 1'b0;
            r_rst_sync <= 1'b0;
        end else begin
            r_rst_meta <= 1'b1;
            r_rst_sync <= r_rst_meta;
        end
    )

`ifdef GRANITE_DFI4_100
`define GRANITE_DFI4_ANY
`elsif GRANITE_DFI4
`define GRANITE_DFI4_ANY
`endif
    // Clock generation for the a7ddrphy. Default and GRANITE_SYS_100: 1:2
    // (nphases=2). GRANITE_DFI4 / GRANITE_DFI4_100: 1:4 (nphases=4), see
    // the plans below.
    // Granite A7 plan: 75 MHz sys / 300 MT/s DDR2-300.
    // IDELAYCTRL needs a dedicated 200 MHz ref.
    //   * DDR2_CHAR_SYNTH: real MMCME2_BASE + BUFGs + IDELAYCTRL (Vivado).
    //   * else (verilator/cocotb): all clocks alias CLK100MHZ, locked=1.
    wire w_sys, w_sys2x, w_sys2x_dqs, w_idelay;
    // GRANITE_DFI4: the four-phase a7ddrphy (nphases=4) serializes on sys4x
    // (= 4 x sys) with sys4x_dqs at 90 degrees; sys2x stays for its own
    // logic. In the MMCM the 90-degree output slot (CLKOUT2) carries the
    // DQS clock in both plans, so under DFI4 it runs at 4x and CLKOUT4 adds
    // sys4x. w_sys2x_dqs is then unused.
    wire w_sys4x, w_sys4x_dqs;
    wire w_clk_locked;
    (* mark_debug = "true" *) wire w_idelay_rdy;

`ifdef DDR2_CHAR_SYNTH
    wire w_sys_i, w_sys2x_i, w_sys2x_dqs_i, w_idelay_i, w_clkfb_i, w_clkfb;
    wire w_sys4x_i;
`ifdef GRANITE_SYS_66
    // Optional 66.67 MHz known-good fallback (same as pumice default).
    localparam real MMCM_MULT = 8.0;   // VCO = 800 MHz
    localparam real MMCM_CO0  = 12.0;  // sys       = 66.67 MHz
    localparam int  MMCM_CO1  = 6;     // sys2x     = 133.3 MHz (DDR2-266)
    localparam int  MMCM_CO2  = 6;     // sys2x_dqs = 133.3 MHz
    localparam int  MMCM_CO3  = 4;     // idelay    = 200 MHz (/4)
    localparam int  MMCM_CO4  = 4;     // CLKOUT4 unused in the 1:2 plans
`elsif GRANITE_DFI4_100
    // 100 MHz sys, DFI 1:4: sys2x 200, sys4x 400 = DDR2-800 (CK 400 MHz),
    // BL8, peak 1.6 GB/s. VCO 800.
    localparam real MMCM_MULT = 8.0;   // VCO = 800 MHz
    localparam real MMCM_CO0  = 8.0;   // sys       = 100 MHz
    localparam int  MMCM_CO1  = 4;     // sys2x     = 200 MHz
    localparam int  MMCM_CO2  = 2;     // sys4x_dqs = 400 MHz (90 deg)
    localparam int  MMCM_CO3  = 4;     // idelay    = 200 MHz (/4)
    localparam int  MMCM_CO4  = 2;     // sys4x     = 400 MHz
`elsif GRANITE_DFI4
    // 75 MHz sys, DFI 1:4: sys2x 150, sys4x 300 = DDR2-600 (CK 300 MHz),
    // BL8, peak 1.2 GB/s. VCO 600, idelay 200 (/3).
    localparam real MMCM_MULT = 6.0;   // VCO = 600 MHz
    localparam real MMCM_CO0  = 8.0;   // sys       = 75 MHz
    localparam int  MMCM_CO1  = 4;     // sys2x     = 150 MHz
    localparam int  MMCM_CO2  = 2;     // sys4x_dqs = 300 MHz (90 deg)
    localparam int  MMCM_CO3  = 3;     // idelay    = 200 MHz (/3)
    localparam int  MMCM_CO4  = 2;     // sys4x     = 300 MHz
`elsif GRANITE_SYS_100
    // 100 MHz sys / 200 MHz sys2x = DDR2-400 (granite 100 MHz board point,
    // same plan as pumice's PUMICE_SYS_100). sys2x MUST be exactly 2 x sys:
    // the a7ddrphy serializers take CLKDIV = sys and CLK = sys2x, and the
    // earlier 100 / 150 "timing-push" plan (3:2) levelled no read eye and
    // mismatched every beat on the board (2026-10-29).
    localparam real MMCM_MULT = 8.0;   // VCO = 800 MHz
    localparam real MMCM_CO0  = 8.0;   // sys       = 100 MHz
    localparam int  MMCM_CO1  = 4;     // sys2x     = 200 MHz (DDR2-400)
    localparam int  MMCM_CO2  = 4;     // sys2x_dqs = 200 MHz
    localparam int  MMCM_CO3  = 4;     // idelay    = 200 MHz (/4)
    localparam int  MMCM_CO4  = 4;     // CLKOUT4 unused in the 1:2 plans
`else
    // DEFAULT: 75 MHz sys / 150 MHz sys2x = DDR2-300 (Granite A7 plan).
    localparam real MMCM_MULT = 6.0;   // VCO = 600 MHz
    localparam real MMCM_CO0  = 8.0;   // sys       = 75 MHz
    localparam int  MMCM_CO1  = 4;     // sys2x     = 150 MHz (DDR2-300)
    localparam int  MMCM_CO2  = 4;     // sys2x_dqs = 150 MHz
    localparam int  MMCM_CO3  = 3;     // idelay    = 200 MHz (/3)
    localparam int  MMCM_CO4  = 3;     // CLKOUT4 unused in the 1:2 plans
`endif
    MMCME2_BASE #(
        .CLKIN1_PERIOD   (10.0),
        .DIVCLK_DIVIDE   (1),
        .CLKFBOUT_MULT_F (MMCM_MULT),
        .CLKOUT0_DIVIDE_F(MMCM_CO0),
        .CLKOUT1_DIVIDE  (MMCM_CO1),
        .CLKOUT2_DIVIDE  (MMCM_CO2),
        .CLKOUT2_PHASE   (90.0),
        .CLKOUT3_DIVIDE  (MMCM_CO3),
        .CLKOUT4_DIVIDE  (MMCM_CO4)
    ) u_mmcm (
        .CLKIN1   (CLK100MHZ),
        .CLKFBIN  (w_clkfb),
        .CLKFBOUT (w_clkfb_i),
        .CLKFBOUTB(),
        .CLKOUT0  (w_sys_i),      .CLKOUT0B(),
        .CLKOUT1  (w_sys2x_i),    .CLKOUT1B(),
        .CLKOUT2  (w_sys2x_dqs_i),.CLKOUT2B(),
        .CLKOUT3  (w_idelay_i),   .CLKOUT3B(),
        .CLKOUT4  (w_sys4x_i), .CLKOUT5(), .CLKOUT6(),
        .LOCKED   (w_clk_locked),
        .PWRDWN   (1'b0),
        .RST      (~CPU_RESETN)
    );
    BUFG u_bufg_fb  (.I(w_clkfb_i),      .O(w_clkfb));
    BUFG u_bufg_sys (.I(w_sys_i),        .O(w_sys));
    BUFG u_bufg_2x  (.I(w_sys2x_i),      .O(w_sys2x));
    BUFG u_bufg_idly(.I(w_idelay_i),     .O(w_idelay));
`ifdef GRANITE_DFI4_ANY
    BUFG u_bufg_4x  (.I(w_sys4x_i),      .O(w_sys4x));
    BUFG u_bufg_4xd (.I(w_sys2x_dqs_i),  .O(w_sys4x_dqs));   // CLKOUT2 at 4x under DFI4
    assign w_sys2x_dqs = 1'b0;
`else
    BUFG u_bufg_2xd (.I(w_sys2x_dqs_i),  .O(w_sys2x_dqs));
    assign w_sys4x     = 1'b0;
    assign w_sys4x_dqs = 1'b0;
`endif
    IDELAYCTRL u_idelayctrl (.REFCLK(w_idelay), .RST(~w_clk_locked), .RDY(w_idelay_rdy));
`else
    assign w_sys       = CLK100MHZ;
    assign w_sys2x     = CLK100MHZ;
    assign w_sys2x_dqs = CLK100MHZ;
    assign w_sys4x     = CLK100MHZ;
    assign w_sys4x_dqs = CLK100MHZ;
    assign w_idelay    = CLK100MHZ;
    assign w_idelay_rdy = 1'b1;
    assign w_clk_locked = 1'b1;
`endif

    wire aclk    = w_sys;
    wire aresetn = r_rst_sync & w_clk_locked & w_idelay_rdy;

    // 7-segment glue
    logic [6:0] w_seg;
    assign CA = w_seg[0];
    assign CB = w_seg[1];
    assign CC = w_seg[2];
    assign CD = w_seg[3];
    assign CE = w_seg[4];
    assign CF = w_seg[5];
    assign CG = w_seg[6];

    // Flat DFI wires (harness <-> adapter <-> a7ddrphy)
`ifdef GRANITE_DFI4_ANY
    // DFI 1:4 moves 128 bits per MC cycle (4 phases x 2 device beats x 16);
    // a 64-bit host port at the same clock would cap the harness at half
    // the DRAM peak (600 of 1200 MB/s at 75 MHz, measured in the proxy), so
    // the engines and the host port run at the core width (GEAR-1 in the
    // geared top, converters bypassed).
    localparam int AXI_DATA_WIDTH  = 128;
`else
    localparam int AXI_DATA_WIDTH  = 64;
`endif
    localparam int DRAM_BEAT_WIDTH = 32;
    localparam int DRAM_DEVICE_WIDTH = 16;
`ifdef GRANITE_DFI4_ANY
    // DFI 1:4 with BL8: one BL8 burst (8 device beats, 4 DFI phases of 2) per
    // MC cycle, so one column command per cycle fills the bus (at BL4 it
    // would fill half of it: TASK-003 item 6).
    localparam int DFI_RATE        = 4;
`else
    localparam int DFI_RATE        = 2;
`endif
    localparam int DFI_DATA_WIDTH  = DFI_RATE * DRAM_BEAT_WIDTH;
    localparam int DFI_STRB_WIDTH  = DFI_DATA_WIDTH / 8;
`ifdef GRANITE_DFI4_ANY
    localparam int DRAM_BL         = 8;
`else
    localparam int DRAM_BL         = 4;
`endif
    localparam int BURST_LEN_MULTIPLE = (DRAM_BL * DRAM_DEVICE_WIDTH) / AXI_DATA_WIDTH;
    localparam int DFI_ADDR_BUS_W  = ROW_WIDTH * DFI_RATE;
    localparam int DFI_BANK_BUS_W  = 3 * DFI_RATE;

    (* mark_debug = "true" *) logic [DFI_ADDR_BUS_W-1:0]     w_dfi_address;
    (* mark_debug = "true" *) logic [DFI_BANK_BUS_W-1:0]     w_dfi_bank;
    (* mark_debug = "true" *) logic [DFI_RATE-1:0]           w_dfi_cas_n, w_dfi_ras_n, w_dfi_we_n;
    (* mark_debug = "true" *) logic [DFI_RATE-1:0]           w_dfi_cs_n;
    logic [DFI_RATE-1:0]           w_dfi_cke, w_dfi_odt;
    (* mark_debug = "true" *) logic [DFI_DATA_WIDTH-1:0]     w_dfi_wrdata;
    logic [DFI_STRB_WIDTH-1:0]     w_dfi_wrdata_mask;
    (* mark_debug = "true" *) logic [DFI_RATE-1:0]           w_dfi_wrdata_en;
    (* mark_debug = "true" *) logic [DFI_RATE-1:0]           w_dfi_rddata_en;
    (* mark_debug = "true" *) logic [DFI_DATA_WIDTH-1:0]     w_dfi_rddata;
    (* mark_debug = "true" *) logic [DFI_RATE-1:0]           w_dfi_rddata_valid;
    logic [DFI_RATE-1:0]           w_dfi_dram_clk_disable;
    logic                          w_dfi_init_start;
    logic                          w_dfi_init_complete;
    logic                          w_dfi_ctrlupd_req;
    logic                          w_dfi_phyupd_ack;

    // a7ddrphy calibration CSR bus
    logic [9:0]  w_phy_csr_adr;
    logic        w_phy_csr_we;
    logic [31:0] w_phy_csr_dat_w;
    logic [31:0] w_phy_csr_dat_r;

    // ------------------------------------------------------------------
    // Client hook (default off). GRANITE_EXT_CLIENT builds a module named
    // granite_ext_client, supplied by the client's own filelist, in the path
    // between granite's engines and its controller (the harness's EXT_AXI
    // insertion point), with the bridge's spare obs_apb window (0x0009_0000)
    // for its registers. basalt TASK-001 rig (b) is the client: basalt, with
    // a bypass, in front of granite (projects/fpga-systems/NexysA7/cache-ip/
    // basalt-granite). Without the define the harness connects the engines to
    // the controller itself and these nets are tied off.
    // ------------------------------------------------------------------
    localparam int IW = 8;      // the harness's AXI_ID_WIDTH default
    localparam int UW = 8;      // the harness's AXI_USER_WIDTH default
    logic [IW-1:0] w_eng_awid;
    logic [32-1:0] w_eng_awaddr;
    logic [8-1:0] w_eng_awlen;
    logic [3-1:0] w_eng_awsize;
    logic [2-1:0] w_eng_awburst;
    logic w_eng_awlock;
    logic [4-1:0] w_eng_awcache;
    logic [3-1:0] w_eng_awprot;
    logic [4-1:0] w_eng_awqos;
    logic [4-1:0] w_eng_awregion;
    logic [UW-1:0] w_eng_awuser;
    logic w_eng_awvalid;
    logic w_eng_awready;
    logic [AXI_DATA_WIDTH-1:0] w_eng_wdata;
    logic [AXI_DATA_WIDTH/8-1:0] w_eng_wstrb;
    logic w_eng_wlast;
    logic [UW-1:0] w_eng_wuser;
    logic w_eng_wvalid;
    logic w_eng_wready;
    logic [IW-1:0] w_eng_bid;
    logic [2-1:0] w_eng_bresp;
    logic [UW-1:0] w_eng_buser;
    logic w_eng_bvalid;
    logic w_eng_bready;
    logic [IW-1:0] w_eng_arid;
    logic [32-1:0] w_eng_araddr;
    logic [8-1:0] w_eng_arlen;
    logic [3-1:0] w_eng_arsize;
    logic [2-1:0] w_eng_arburst;
    logic w_eng_arlock;
    logic [4-1:0] w_eng_arcache;
    logic [3-1:0] w_eng_arprot;
    logic [4-1:0] w_eng_arqos;
    logic [4-1:0] w_eng_arregion;
    logic [UW-1:0] w_eng_aruser;
    logic w_eng_arvalid;
    logic w_eng_arready;
    logic [IW-1:0] w_eng_rid;
    logic [AXI_DATA_WIDTH-1:0] w_eng_rdata;
    logic [2-1:0] w_eng_rresp;
    logic w_eng_rlast;
    logic [UW-1:0] w_eng_ruser;
    logic w_eng_rvalid;
    logic w_eng_rready;
    logic [IW-1:0] w_ext_awid;
    logic [32-1:0] w_ext_awaddr;
    logic [8-1:0] w_ext_awlen;
    logic [3-1:0] w_ext_awsize;
    logic [2-1:0] w_ext_awburst;
    logic w_ext_awlock;
    logic [4-1:0] w_ext_awcache;
    logic [3-1:0] w_ext_awprot;
    logic [4-1:0] w_ext_awqos;
    logic [4-1:0] w_ext_awregion;
    logic [UW-1:0] w_ext_awuser;
    logic w_ext_awvalid;
    logic w_ext_awready;
    logic [AXI_DATA_WIDTH-1:0] w_ext_wdata;
    logic [AXI_DATA_WIDTH/8-1:0] w_ext_wstrb;
    logic w_ext_wlast;
    logic [UW-1:0] w_ext_wuser;
    logic w_ext_wvalid;
    logic w_ext_wready;
    logic [IW-1:0] w_ext_bid;
    logic [2-1:0] w_ext_bresp;
    logic [UW-1:0] w_ext_buser;
    logic w_ext_bvalid;
    logic w_ext_bready;
    logic [IW-1:0] w_ext_arid;
    logic [32-1:0] w_ext_araddr;
    logic [8-1:0] w_ext_arlen;
    logic [3-1:0] w_ext_arsize;
    logic [2-1:0] w_ext_arburst;
    logic w_ext_arlock;
    logic [4-1:0] w_ext_arcache;
    logic [3-1:0] w_ext_arprot;
    logic [4-1:0] w_ext_arqos;
    logic [4-1:0] w_ext_arregion;
    logic [UW-1:0] w_ext_aruser;
    logic w_ext_arvalid;
    logic w_ext_arready;
    logic [IW-1:0] w_ext_rid;
    logic [AXI_DATA_WIDTH-1:0] w_ext_rdata;
    logic [2-1:0] w_ext_rresp;
    logic w_ext_rlast;
    logic [UW-1:0] w_ext_ruser;
    logic w_ext_rvalid;
    logic w_ext_rready;
    logic        w_obs_psel, w_obs_penable, w_obs_pwrite, w_obs_pready, w_obs_pslverr;
    logic [31:0] w_obs_paddr, w_obs_pwdata, w_obs_prdata;
    logic [3:0]  w_obs_pstrb;
    logic [2:0]  w_obs_pprot;

`ifdef GRANITE_EXT_CLIENT
    localparam bit EXT_CLIENT = 1'b1;
    granite_ext_client #(
        .AXI_DATA_WIDTH (AXI_DATA_WIDTH),
        .AXI_ID_WIDTH   (IW),
        .AXI_USER_WIDTH (UW)
    ) u_client (
        .aclk     (aclk),
        .aresetn  (aresetn),
        .s_eng_axi_awid      (w_eng_awid),
        .s_eng_axi_awaddr    (w_eng_awaddr),
        .s_eng_axi_awlen     (w_eng_awlen),
        .s_eng_axi_awsize    (w_eng_awsize),
        .s_eng_axi_awburst   (w_eng_awburst),
        .s_eng_axi_awlock    (w_eng_awlock),
        .s_eng_axi_awcache   (w_eng_awcache),
        .s_eng_axi_awprot    (w_eng_awprot),
        .s_eng_axi_awqos     (w_eng_awqos),
        .s_eng_axi_awregion  (w_eng_awregion),
        .s_eng_axi_awuser    (w_eng_awuser),
        .s_eng_axi_awvalid   (w_eng_awvalid),
        .s_eng_axi_awready   (w_eng_awready),
        .s_eng_axi_wdata    (w_eng_wdata),
        .s_eng_axi_wstrb    (w_eng_wstrb),
        .s_eng_axi_wlast    (w_eng_wlast),
        .s_eng_axi_wuser    (w_eng_wuser),
        .s_eng_axi_wvalid   (w_eng_wvalid),
        .s_eng_axi_wready   (w_eng_wready),
        .s_eng_axi_bid      (w_eng_bid),
        .s_eng_axi_bresp    (w_eng_bresp),
        .s_eng_axi_buser    (w_eng_buser),
        .s_eng_axi_bvalid   (w_eng_bvalid),
        .s_eng_axi_bready   (w_eng_bready),
        .s_eng_axi_arid      (w_eng_arid),
        .s_eng_axi_araddr    (w_eng_araddr),
        .s_eng_axi_arlen     (w_eng_arlen),
        .s_eng_axi_arsize    (w_eng_arsize),
        .s_eng_axi_arburst   (w_eng_arburst),
        .s_eng_axi_arlock    (w_eng_arlock),
        .s_eng_axi_arcache   (w_eng_arcache),
        .s_eng_axi_arprot    (w_eng_arprot),
        .s_eng_axi_arqos     (w_eng_arqos),
        .s_eng_axi_arregion  (w_eng_arregion),
        .s_eng_axi_aruser    (w_eng_aruser),
        .s_eng_axi_arvalid   (w_eng_arvalid),
        .s_eng_axi_arready   (w_eng_arready),
        .s_eng_axi_rid      (w_eng_rid),
        .s_eng_axi_rdata    (w_eng_rdata),
        .s_eng_axi_rresp    (w_eng_rresp),
        .s_eng_axi_rlast    (w_eng_rlast),
        .s_eng_axi_ruser    (w_eng_ruser),
        .s_eng_axi_rvalid   (w_eng_rvalid),
        .s_eng_axi_rready   (w_eng_rready),
        .m_ctl_axi_awid      (w_ext_awid),
        .m_ctl_axi_awaddr    (w_ext_awaddr),
        .m_ctl_axi_awlen     (w_ext_awlen),
        .m_ctl_axi_awsize    (w_ext_awsize),
        .m_ctl_axi_awburst   (w_ext_awburst),
        .m_ctl_axi_awlock    (w_ext_awlock),
        .m_ctl_axi_awcache   (w_ext_awcache),
        .m_ctl_axi_awprot    (w_ext_awprot),
        .m_ctl_axi_awqos     (w_ext_awqos),
        .m_ctl_axi_awregion  (w_ext_awregion),
        .m_ctl_axi_awuser    (w_ext_awuser),
        .m_ctl_axi_awvalid   (w_ext_awvalid),
        .m_ctl_axi_awready   (w_ext_awready),
        .m_ctl_axi_wdata    (w_ext_wdata),
        .m_ctl_axi_wstrb    (w_ext_wstrb),
        .m_ctl_axi_wlast    (w_ext_wlast),
        .m_ctl_axi_wuser    (w_ext_wuser),
        .m_ctl_axi_wvalid   (w_ext_wvalid),
        .m_ctl_axi_wready   (w_ext_wready),
        .m_ctl_axi_bid      (w_ext_bid),
        .m_ctl_axi_bresp    (w_ext_bresp),
        .m_ctl_axi_buser    (w_ext_buser),
        .m_ctl_axi_bvalid   (w_ext_bvalid),
        .m_ctl_axi_bready   (w_ext_bready),
        .m_ctl_axi_arid      (w_ext_arid),
        .m_ctl_axi_araddr    (w_ext_araddr),
        .m_ctl_axi_arlen     (w_ext_arlen),
        .m_ctl_axi_arsize    (w_ext_arsize),
        .m_ctl_axi_arburst   (w_ext_arburst),
        .m_ctl_axi_arlock    (w_ext_arlock),
        .m_ctl_axi_arcache   (w_ext_arcache),
        .m_ctl_axi_arprot    (w_ext_arprot),
        .m_ctl_axi_arqos     (w_ext_arqos),
        .m_ctl_axi_arregion  (w_ext_arregion),
        .m_ctl_axi_aruser    (w_ext_aruser),
        .m_ctl_axi_arvalid   (w_ext_arvalid),
        .m_ctl_axi_arready   (w_ext_arready),
        .m_ctl_axi_rid      (w_ext_rid),
        .m_ctl_axi_rdata    (w_ext_rdata),
        .m_ctl_axi_rresp    (w_ext_rresp),
        .m_ctl_axi_rlast    (w_ext_rlast),
        .m_ctl_axi_ruser    (w_ext_ruser),
        .m_ctl_axi_rvalid   (w_ext_rvalid),
        .m_ctl_axi_rready   (w_ext_rready),
        .s_apb_psel     (w_obs_psel),
        .s_apb_penable  (w_obs_penable),
        .s_apb_paddr    (w_obs_paddr),
        .s_apb_pwrite   (w_obs_pwrite),
        .s_apb_pwdata   (w_obs_pwdata),
        .s_apb_pstrb    (w_obs_pstrb),
        .s_apb_pprot    (w_obs_pprot),
        .s_apb_prdata   (w_obs_prdata),
        .s_apb_pready   (w_obs_pready),
        .s_apb_pslverr  (w_obs_pslverr)
    );
`else
    localparam bit EXT_CLIENT = 1'b0;
    assign w_ext_awid = '0;
    assign w_ext_awaddr = '0;
    assign w_ext_awlen = '0;
    assign w_ext_awsize = '0;
    assign w_ext_awburst = '0;
    assign w_ext_awlock = '0;
    assign w_ext_awcache = '0;
    assign w_ext_awprot = '0;
    assign w_ext_awqos = '0;
    assign w_ext_awregion = '0;
    assign w_ext_awuser = '0;
    assign w_ext_awvalid = '0;
    assign w_eng_awready = '0;
    assign w_ext_wdata = '0;
    assign w_ext_wstrb = '0;
    assign w_ext_wlast = '0;
    assign w_ext_wuser = '0;
    assign w_ext_wvalid = '0;
    assign w_eng_wready = '0;
    assign w_eng_bid = '0;
    assign w_eng_bresp = '0;
    assign w_eng_buser = '0;
    assign w_eng_bvalid = '0;
    assign w_ext_bready = '0;
    assign w_ext_arid = '0;
    assign w_ext_araddr = '0;
    assign w_ext_arlen = '0;
    assign w_ext_arsize = '0;
    assign w_ext_arburst = '0;
    assign w_ext_arlock = '0;
    assign w_ext_arcache = '0;
    assign w_ext_arprot = '0;
    assign w_ext_arqos = '0;
    assign w_ext_arregion = '0;
    assign w_ext_aruser = '0;
    assign w_ext_arvalid = '0;
    assign w_eng_arready = '0;
    assign w_eng_rid = '0;
    assign w_eng_rdata = '0;
    assign w_eng_rresp = '0;
    assign w_eng_rlast = '0;
    assign w_eng_ruser = '0;
    assign w_eng_rvalid = '0;
    assign w_ext_rready = '0;
    assign w_obs_prdata  = '0;
    assign w_obs_pready  = 1'b1;
    assign w_obs_pslverr = 1'b0;
`endif

    // Harness
    granite_char_harness #(
        .EXT_AXI            (EXT_CLIENT),
        .AXI_DATA_WIDTH     (AXI_DATA_WIDTH),
        .DRAM_BEAT_WIDTH    (DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH  (DRAM_DEVICE_WIDTH),
        .DFI_RATE           (DFI_RATE),
        .DRAM_BL            (DRAM_BL),
        .BURST_LEN_MULTIPLE (BURST_LEN_MULTIPLE),
        .HAS_LPDDR2         (1'b0),   // DDR2 board: LPDDR2 training plane compiled out (report 5.10)
`ifdef GRANITE_FIXED_TIMINGS
        .FIXED_TIMINGS      (`GRANITE_FIXED_TIMINGS),   // 1 = the constants, TIMINGS CSRs read-only (memory-controllers MC-051)
        .FIXED_T            (`GRANITE_FIXED_T),         // create_project.tcl derives the set for the build's clock
`endif
`ifdef GRANITE_NUM_ENTRIES
        .NUM_ENTRIES        (`GRANITE_NUM_ENTRIES),
`endif
`ifdef GRANITE_DIR_BATCH_MAX
        .DIR_BATCH_MAX      (`GRANITE_DIR_BATCH_MAX),   // the pick core's direction batch cap (memory-controllers MC-017; package 255)
`endif
`ifdef GRANITE_STORE_BACKEND
        .STORE_BACKEND      (`GRANITE_STORE_BACKEND),
`endif
`ifdef GRANITE_STORE_QUEUES
        .STORE_QUEUES       (`GRANITE_STORE_QUEUES),
`endif
`ifdef GRANITE_BANK_FIFO_DEPTH
        .BANK_FIFO_DEPTH    (`GRANITE_BANK_FIFO_DEPTH),
`endif
`ifdef GRANITE_HEAD2_EN
        .HEAD2_EN           (`GRANITE_HEAD2_EN),
`endif
`ifdef GRANITE_DFI_CDC_EN
        .DFI_CDC_EN         (`GRANITE_DFI_CDC_EN),
`endif
`ifdef GRANITE_HAS_SNARF
        .HAS_SNARF          (`GRANITE_HAS_SNARF),
`endif
`ifdef GRANITE_INTAKE_FIFO_DEPTH
        .INTAKE_FIFO_DEPTH  (`GRANITE_INTAKE_FIFO_DEPTH),
`endif
`ifdef GRANITE_AXI_SKID_DEPTH
        .AXI_SKID_DEPTH     (`GRANITE_AXI_SKID_DEPTH),
`endif
`ifdef GRANITE_SHARED_ADDR_MAP
        .SHARED_ADDR_MAP    (`GRANITE_SHARED_ADDR_MAP),
`endif
`ifdef GRANITE_HAS_PAGE_POLICY
        .HAS_PAGE_POLICY    (`GRANITE_HAS_PAGE_POLICY),
`endif
`ifdef GRANITE_BANK_TW
        .BANK_TW            (`GRANITE_BANK_TW),
`endif
`ifdef GRANITE_BANK_CAP_MIXED
        .BANK_CAP_MIXED     (`GRANITE_BANK_CAP_MIXED),
`endif
`ifdef GRANITE_HAS_AGE
        .HAS_AGE            (`GRANITE_HAS_AGE),
`endif
        // THE FPGA SKU IS THE CONFIGURATION (Micro Architect, 2026-11-08): the macro's
        // defaults are the SKU -- the FIFO-store combiner off (~1,420 LUT and a
        // cross-plane cone the board never shows a benefit for), the narrow
        // pack off (the board never issues a narrow burst); snarf was already
        // 0. The pool age is ON (HAS_AGE 1, memory-controllers MC-058,
        // 2026-12-25). GRANITE_RESEARCH_CFG (create_project.tcl env
        // GRANITE_RESEARCH_CFG=1) builds the research configuration: the
        // narrow pack on. The combiner is no longer buildable (the single
        // mc_axi4_plane builds none, Micro Architect 2026-12-27; granite_core
        // stops elaboration on STORE_MERGE_EN = 1).
        // GRANITE_FPGA_SKU=1 is accepted and does nothing.
`ifdef GRANITE_RESEARCH_CFG
        .NARROW_EN          (1'b1),
`elsif GRANITE_STORE_MERGE_EN
        .STORE_MERGE_EN     (`GRANITE_STORE_MERGE_EN),
`endif
`ifdef GRANITE_HAS_MON
        .HAS_MON            (`GRANITE_HAS_MON),
`endif
`ifdef GRANITE_PP_TIMEOUT_CLOSE
        .PP_TIMEOUT_CLOSE   (`GRANITE_PP_TIMEOUT_CLOSE),
`endif
`ifdef GRANITE_DFI_CMD_FIFO_DEPTH
        .DFI_CMD_FIFO_DEPTH (`GRANITE_DFI_CMD_FIFO_DEPTH),
`endif
`ifdef GRANITE_DFI_WD_FIFO_DEPTH
        .DFI_WD_FIFO_DEPTH  (`GRANITE_DFI_WD_FIFO_DEPTH),
`endif
`ifdef GRANITE_DFI_RD_FIFO_DEPTH
        .DFI_RD_FIFO_DEPTH  (`GRANITE_DFI_RD_FIFO_DEPTH),
`endif
`ifdef GRANITE_RD_RET_DEPTH
        .RD_RET_DEPTH       (`GRANITE_RD_RET_DEPTH),
`else
        .RD_RET_DEPTH       (64),
`endif
`ifdef GRANITE_RD_DBG_FIFO
        .RD_DBG_FIFO_DEPTH  (`GRANITE_RD_DBG_FIFO),
`else
        .RD_DBG_FIFO_DEPTH  (0),
`endif
        // The pick core's row lane (memory-controllers MC-014): `GRANITE_DUAL_ISSUE
        // builds it (create_project.tcl env GRANITE_DUAL_ISSUE=1); the runtime
        // enable is SCHED_POLICY.dual_issue with DFI_PHASE.row_phase = 1.
`ifdef GRANITE_DUAL_ISSUE
        .DUAL_ISSUE         (`GRANITE_DUAL_ISSUE),   // unset = the harness default (1, the FPGA SKU since 2026-11-16); GRANITE_DUAL_ISSUE=0 builds the lane out
`endif
        .ROW_WIDTH          (ROW_WIDTH),
`ifdef GRANITE_SYS_66
        .FPGA_CLK_HZ        (66_666_667)
`elsif GRANITE_SYS_100
        .FPGA_CLK_HZ        (100_000_000)
`else
        .FPGA_CLK_HZ        (75_000_000)
`endif
    ) u_harness (
        .aclk    (aclk),
        .aresetn (aresetn),

        .i_uart_rx (UART_TXD_IN),
        .o_uart_tx (UART_RXD_OUT),

        .o_led           (LED),
        .o_seven_seg_an  (AN),
        .o_seven_seg_seg (w_seg),
        .o_seven_seg_dp  (DP),

        .o_dfi_address          (w_dfi_address),
        .o_dfi_bank             (w_dfi_bank),
        .o_dfi_cas_n            (w_dfi_cas_n),
        .o_dfi_ras_n            (w_dfi_ras_n),
        .o_dfi_we_n             (w_dfi_we_n),
        .o_dfi_cs_n             (w_dfi_cs_n),
        .o_dfi_cke              (w_dfi_cke),
        .o_dfi_odt              (w_dfi_odt),
        .o_dfi_wrdata           (w_dfi_wrdata),
        .o_dfi_wrdata_mask      (w_dfi_wrdata_mask),
        .o_dfi_wrdata_en        (w_dfi_wrdata_en),
        .o_dfi_rddata_en        (w_dfi_rddata_en),
        .i_dfi_rddata           (w_dfi_rddata),
        .i_dfi_rddata_valid     (w_dfi_rddata_valid),
        .o_dfi_dram_clk_disable (w_dfi_dram_clk_disable),
        .o_dfi_init_start       (w_dfi_init_start),
        .i_dfi_init_complete    (w_dfi_init_complete),
        .o_dfi_ctrlupd_req      (w_dfi_ctrlupd_req),
        .i_dfi_ctrlupd_ack      (1'b0),
        .i_dfi_phyupd_req       (1'b0),
        .o_dfi_phyupd_ack       (w_dfi_phyupd_ack),
        .i_dfi_phyupd_type      (2'b00),

        .o_phy_csr_adr          (w_phy_csr_adr),
        .o_phy_csr_we           (w_phy_csr_we),
        .o_phy_csr_dat_w        (w_phy_csr_dat_w),
        .i_phy_csr_dat_r        (w_phy_csr_dat_r),

        .m_eng_axi_awid      (w_eng_awid),
        .m_eng_axi_awaddr    (w_eng_awaddr),
        .m_eng_axi_awlen     (w_eng_awlen),
        .m_eng_axi_awsize    (w_eng_awsize),
        .m_eng_axi_awburst   (w_eng_awburst),
        .m_eng_axi_awlock    (w_eng_awlock),
        .m_eng_axi_awcache   (w_eng_awcache),
        .m_eng_axi_awprot    (w_eng_awprot),
        .m_eng_axi_awqos     (w_eng_awqos),
        .m_eng_axi_awregion  (w_eng_awregion),
        .m_eng_axi_awuser    (w_eng_awuser),
        .m_eng_axi_awvalid   (w_eng_awvalid),
        .m_eng_axi_awready   (w_eng_awready),
        .m_eng_axi_wdata    (w_eng_wdata),
        .m_eng_axi_wstrb    (w_eng_wstrb),
        .m_eng_axi_wlast    (w_eng_wlast),
        .m_eng_axi_wuser    (w_eng_wuser),
        .m_eng_axi_wvalid   (w_eng_wvalid),
        .m_eng_axi_wready   (w_eng_wready),
        .m_eng_axi_bid      (w_eng_bid),
        .m_eng_axi_bresp    (w_eng_bresp),
        .m_eng_axi_buser    (w_eng_buser),
        .m_eng_axi_bvalid   (w_eng_bvalid),
        .m_eng_axi_bready   (w_eng_bready),
        .m_eng_axi_arid      (w_eng_arid),
        .m_eng_axi_araddr    (w_eng_araddr),
        .m_eng_axi_arlen     (w_eng_arlen),
        .m_eng_axi_arsize    (w_eng_arsize),
        .m_eng_axi_arburst   (w_eng_arburst),
        .m_eng_axi_arlock    (w_eng_arlock),
        .m_eng_axi_arcache   (w_eng_arcache),
        .m_eng_axi_arprot    (w_eng_arprot),
        .m_eng_axi_arqos     (w_eng_arqos),
        .m_eng_axi_arregion  (w_eng_arregion),
        .m_eng_axi_aruser    (w_eng_aruser),
        .m_eng_axi_arvalid   (w_eng_arvalid),
        .m_eng_axi_arready   (w_eng_arready),
        .m_eng_axi_rid      (w_eng_rid),
        .m_eng_axi_rdata    (w_eng_rdata),
        .m_eng_axi_rresp    (w_eng_rresp),
        .m_eng_axi_rlast    (w_eng_rlast),
        .m_eng_axi_ruser    (w_eng_ruser),
        .m_eng_axi_rvalid   (w_eng_rvalid),
        .m_eng_axi_rready   (w_eng_rready),
        .s_ext_axi_awid      (w_ext_awid),
        .s_ext_axi_awaddr    (w_ext_awaddr),
        .s_ext_axi_awlen     (w_ext_awlen),
        .s_ext_axi_awsize    (w_ext_awsize),
        .s_ext_axi_awburst   (w_ext_awburst),
        .s_ext_axi_awlock    (w_ext_awlock),
        .s_ext_axi_awcache   (w_ext_awcache),
        .s_ext_axi_awprot    (w_ext_awprot),
        .s_ext_axi_awqos     (w_ext_awqos),
        .s_ext_axi_awregion  (w_ext_awregion),
        .s_ext_axi_awuser    (w_ext_awuser),
        .s_ext_axi_awvalid   (w_ext_awvalid),
        .s_ext_axi_awready   (w_ext_awready),
        .s_ext_axi_wdata    (w_ext_wdata),
        .s_ext_axi_wstrb    (w_ext_wstrb),
        .s_ext_axi_wlast    (w_ext_wlast),
        .s_ext_axi_wuser    (w_ext_wuser),
        .s_ext_axi_wvalid   (w_ext_wvalid),
        .s_ext_axi_wready   (w_ext_wready),
        .s_ext_axi_bid      (w_ext_bid),
        .s_ext_axi_bresp    (w_ext_bresp),
        .s_ext_axi_buser    (w_ext_buser),
        .s_ext_axi_bvalid   (w_ext_bvalid),
        .s_ext_axi_bready   (w_ext_bready),
        .s_ext_axi_arid      (w_ext_arid),
        .s_ext_axi_araddr    (w_ext_araddr),
        .s_ext_axi_arlen     (w_ext_arlen),
        .s_ext_axi_arsize    (w_ext_arsize),
        .s_ext_axi_arburst   (w_ext_arburst),
        .s_ext_axi_arlock    (w_ext_arlock),
        .s_ext_axi_arcache   (w_ext_arcache),
        .s_ext_axi_arprot    (w_ext_arprot),
        .s_ext_axi_arqos     (w_ext_arqos),
        .s_ext_axi_arregion  (w_ext_arregion),
        .s_ext_axi_aruser    (w_ext_aruser),
        .s_ext_axi_arvalid   (w_ext_arvalid),
        .s_ext_axi_arready   (w_ext_arready),
        .s_ext_axi_rid      (w_ext_rid),
        .s_ext_axi_rdata    (w_ext_rdata),
        .s_ext_axi_rresp    (w_ext_rresp),
        .s_ext_axi_rlast    (w_ext_rlast),
        .s_ext_axi_ruser    (w_ext_ruser),
        .s_ext_axi_rvalid   (w_ext_rvalid),
        .s_ext_axi_rready   (w_ext_rready),
        .o_obs_apb_psel    (w_obs_psel),
        .o_obs_apb_penable (w_obs_penable),
        .o_obs_apb_paddr   (w_obs_paddr),
        .o_obs_apb_pwrite  (w_obs_pwrite),
        .o_obs_apb_pwdata  (w_obs_pwdata),
        .o_obs_apb_pstrb   (w_obs_pstrb),
        .o_obs_apb_pprot   (w_obs_pprot),
        .i_obs_apb_prdata  (w_obs_prdata),
        .i_obs_apb_pready  (w_obs_pready),
        .i_obs_apb_pslverr (w_obs_pslverr)
    );

    // Flat DFI -> per-phase DFI (into a7ddrphy). 4 phases (p0..p3).
    logic [ROW_WIDTH-1:0] w_p0_addr, w_p1_addr, w_p2_addr, w_p3_addr;
    logic [2:0]  w_p0_bank, w_p1_bank, w_p2_bank, w_p3_bank;
    logic        w_p0_ras_n, w_p1_ras_n, w_p2_ras_n, w_p3_ras_n;
    logic        w_p0_cas_n, w_p1_cas_n, w_p2_cas_n, w_p3_cas_n;
    logic        w_p0_we_n,  w_p1_we_n,  w_p2_we_n,  w_p3_we_n;
    logic        w_p0_cs_n,  w_p1_cs_n,  w_p2_cs_n,  w_p3_cs_n;
    logic        w_p0_cke,   w_p1_cke,   w_p2_cke,   w_p3_cke;
    logic        w_p0_odt,   w_p1_odt,   w_p2_odt,   w_p3_odt;
    logic        w_p0_rst_n, w_p1_rst_n, w_p2_rst_n, w_p3_rst_n;
    logic        w_p0_act_n, w_p1_act_n, w_p2_act_n, w_p3_act_n;
    logic        w_p0_wren,  w_p1_wren,  w_p2_wren,  w_p3_wren;
    logic [31:0] w_p0_wrd,   w_p1_wrd,   w_p2_wrd,   w_p3_wrd;
    logic [3:0]  w_p0_wrm,   w_p1_wrm,   w_p2_wrm,   w_p3_wrm;
    logic        w_p0_rden,  w_p1_rden,  w_p2_rden,  w_p3_rden;
    logic [31:0] w_p0_rdd,   w_p1_rdd,   w_p2_rdd,   w_p3_rdd;
    logic        w_p0_rdv,   w_p1_rdv,   w_p2_rdv,   w_p3_rdv;

    dfi_v21_flat_to_a7ddrphy #(
        .DFI_ADDR_W  (ROW_WIDTH),
        .DFI_BANK_W  (3),
        .PHASE_DATA  (DRAM_BEAT_WIDTH),
        .CTRL_PHASES (DFI_RATE)
    ) u_dfi_adapter (
        .dfi_address_flat      (w_dfi_address),
        .dfi_bank_flat         (w_dfi_bank),
        .dfi_cas_n_flat        (w_dfi_cas_n),
        .dfi_ras_n_flat        (w_dfi_ras_n),
        .dfi_we_n_flat         (w_dfi_we_n),
        .dfi_cs_n_flat         (w_dfi_cs_n),
        .dfi_cke_flat          (w_dfi_cke),
        .dfi_odt_flat          (w_dfi_odt),
        .dfi_wrdata_flat       (w_dfi_wrdata),
        .dfi_wrdata_mask_flat  (w_dfi_wrdata_mask),
        .dfi_wrdata_en_flat    (w_dfi_wrdata_en),
        .dfi_rddata_en_flat    (w_dfi_rddata_en),
        .dfi_rddata_flat       (w_dfi_rddata),
        .dfi_rddata_valid_flat (w_dfi_rddata_valid),

        .dfi_p0_address(w_p0_addr), .dfi_p1_address(w_p1_addr),
        .dfi_p2_address(w_p2_addr), .dfi_p3_address(w_p3_addr),
        .dfi_p0_bank(w_p0_bank), .dfi_p1_bank(w_p1_bank),
        .dfi_p2_bank(w_p2_bank), .dfi_p3_bank(w_p3_bank),
        .dfi_p0_ras_n(w_p0_ras_n), .dfi_p1_ras_n(w_p1_ras_n),
        .dfi_p2_ras_n(w_p2_ras_n), .dfi_p3_ras_n(w_p3_ras_n),
        .dfi_p0_cas_n(w_p0_cas_n), .dfi_p1_cas_n(w_p1_cas_n),
        .dfi_p2_cas_n(w_p2_cas_n), .dfi_p3_cas_n(w_p3_cas_n),
        .dfi_p0_we_n(w_p0_we_n), .dfi_p1_we_n(w_p1_we_n),
        .dfi_p2_we_n(w_p2_we_n), .dfi_p3_we_n(w_p3_we_n),
        .dfi_p0_cs_n(w_p0_cs_n), .dfi_p1_cs_n(w_p1_cs_n),
        .dfi_p2_cs_n(w_p2_cs_n), .dfi_p3_cs_n(w_p3_cs_n),
        .dfi_p0_cke(w_p0_cke), .dfi_p1_cke(w_p1_cke),
        .dfi_p2_cke(w_p2_cke), .dfi_p3_cke(w_p3_cke),
        .dfi_p0_odt(w_p0_odt), .dfi_p1_odt(w_p1_odt),
        .dfi_p2_odt(w_p2_odt), .dfi_p3_odt(w_p3_odt),
        .dfi_p0_reset_n(w_p0_rst_n), .dfi_p1_reset_n(w_p1_rst_n),
        .dfi_p2_reset_n(w_p2_rst_n), .dfi_p3_reset_n(w_p3_rst_n),
        .dfi_p0_act_n(w_p0_act_n), .dfi_p1_act_n(w_p1_act_n),
        .dfi_p2_act_n(w_p2_act_n), .dfi_p3_act_n(w_p3_act_n),
        .dfi_p0_wrdata_en(w_p0_wren), .dfi_p1_wrdata_en(w_p1_wren),
        .dfi_p2_wrdata_en(w_p2_wren), .dfi_p3_wrdata_en(w_p3_wren),
        .dfi_p0_wrdata(w_p0_wrd), .dfi_p1_wrdata(w_p1_wrd),
        .dfi_p2_wrdata(w_p2_wrd), .dfi_p3_wrdata(w_p3_wrd),
        .dfi_p0_wrdata_mask(w_p0_wrm), .dfi_p1_wrdata_mask(w_p1_wrm),
        .dfi_p2_wrdata_mask(w_p2_wrm), .dfi_p3_wrdata_mask(w_p3_wrm),
        .dfi_p0_rddata_en(w_p0_rden), .dfi_p1_rddata_en(w_p1_rden),
        .dfi_p2_rddata_en(w_p2_rden), .dfi_p3_rddata_en(w_p3_rden),
        .dfi_p0_rddata(w_p0_rdd), .dfi_p1_rddata(w_p1_rdd),
        .dfi_p2_rddata(w_p2_rdd), .dfi_p3_rddata(w_p3_rdd),
        .dfi_p0_rddata_valid(w_p0_rdv), .dfi_p1_rddata_valid(w_p1_rdv),
        .dfi_p2_rddata_valid(w_p2_rdv), .dfi_p3_rddata_valid(w_p3_rdv)
    );

    wire sys2x_clk       = w_sys2x;
    wire sys2x_dqs_clk   = w_sys2x_dqs;
    wire sys_rst_p       = ~aresetn;
    wire sys2x_rst_p     = ~aresetn;
    wire sys2x_dqs_rst_p = ~aresetn;

    a7ddrphy u_a7ddrphy (
        .sys_clk         (aclk),
        .sys_rst         (sys_rst_p),
        .sys2x_clk       (sys2x_clk),
        .sys2x_rst       (sys2x_rst_p),
`ifdef GRANITE_DFI4_ANY
        .sys4x_clk       (w_sys4x),
        .sys4x_rst       (sys2x_rst_p),
        .sys4x_dqs_clk   (w_sys4x_dqs),
        .sys4x_dqs_rst   (sys2x_dqs_rst_p),
`else
        .sys2x_clk_1     (sys2x_clk),
        .sys2x_rst_1     (sys2x_rst_p),
        .sys2x_dqs_clk   (sys2x_dqs_clk),
        .sys2x_dqs_rst   (sys2x_dqs_rst_p),
`endif

        .dfi_p0_address(w_p0_addr), .dfi_p0_bank(w_p0_bank),
        .dfi_p0_cas_n(w_p0_cas_n), .dfi_p0_cs_n(w_p0_cs_n),
        .dfi_p0_ras_n(w_p0_ras_n), .dfi_p0_we_n(w_p0_we_n),
        .dfi_p0_cke(w_p0_cke), .dfi_p0_odt(w_p0_odt),
        .dfi_p0_reset_n(w_p0_rst_n), .dfi_p0_act_n(w_p0_act_n),
        .dfi_p0_wrdata(w_p0_wrd), .dfi_p0_wrdata_en(w_p0_wren),
        .dfi_p0_wrdata_mask(w_p0_wrm), .dfi_p0_rddata_en(w_p0_rden),
        .dfi_p0_rddata(w_p0_rdd), .dfi_p0_rddata_valid(w_p0_rdv),

        .dfi_p1_address(w_p1_addr), .dfi_p1_bank(w_p1_bank),
        .dfi_p1_cas_n(w_p1_cas_n), .dfi_p1_cs_n(w_p1_cs_n),
        .dfi_p1_ras_n(w_p1_ras_n), .dfi_p1_we_n(w_p1_we_n),
        .dfi_p1_cke(w_p1_cke), .dfi_p1_odt(w_p1_odt),
        .dfi_p1_reset_n(w_p1_rst_n), .dfi_p1_act_n(w_p1_act_n),
        .dfi_p1_wrdata(w_p1_wrd), .dfi_p1_wrdata_en(w_p1_wren),
        .dfi_p1_wrdata_mask(w_p1_wrm), .dfi_p1_rddata_en(w_p1_rden),
        .dfi_p1_rddata(w_p1_rdd), .dfi_p1_rddata_valid(w_p1_rdv),

        .dfi_p2_address(w_p2_addr), .dfi_p2_bank(w_p2_bank),
        .dfi_p2_cas_n(w_p2_cas_n), .dfi_p2_cs_n(w_p2_cs_n),
        .dfi_p2_ras_n(w_p2_ras_n), .dfi_p2_we_n(w_p2_we_n),
        .dfi_p2_cke(w_p2_cke), .dfi_p2_odt(w_p2_odt),
        .dfi_p2_reset_n(w_p2_rst_n), .dfi_p2_act_n(w_p2_act_n),
        .dfi_p2_wrdata(w_p2_wrd), .dfi_p2_wrdata_en(w_p2_wren),
        .dfi_p2_wrdata_mask(w_p2_wrm), .dfi_p2_rddata_en(w_p2_rden),
        .dfi_p2_rddata(w_p2_rdd), .dfi_p2_rddata_valid(w_p2_rdv),

        .dfi_p3_address(w_p3_addr), .dfi_p3_bank(w_p3_bank),
        .dfi_p3_cas_n(w_p3_cas_n), .dfi_p3_cs_n(w_p3_cs_n),
        .dfi_p3_ras_n(w_p3_ras_n), .dfi_p3_we_n(w_p3_we_n),
        .dfi_p3_cke(w_p3_cke), .dfi_p3_odt(w_p3_odt),
        .dfi_p3_reset_n(w_p3_rst_n), .dfi_p3_act_n(w_p3_act_n),
        .dfi_p3_wrdata(w_p3_wrd), .dfi_p3_wrdata_en(w_p3_wren),
        .dfi_p3_wrdata_mask(w_p3_wrm), .dfi_p3_rddata_en(w_p3_rden),
        .dfi_p3_rddata(w_p3_rdd), .dfi_p3_rddata_valid(w_p3_rdv),

        .ddram_a(ddram_a), .ddram_ba(ddram_ba),
        .ddram_ras_n(ddram_ras_n), .ddram_cas_n(ddram_cas_n),
        .ddram_we_n(ddram_we_n), .ddram_dm(ddram_dm),
        .ddram_dq(ddram_dq), .ddram_dqs_p(ddram_dqs_p),
        .ddram_dqs_n(ddram_dqs_n), .ddram_clk_p(ddram_clk_p),
        .ddram_clk_n(ddram_clk_n), .ddram_cke(ddram_cke),
        .ddram_odt(ddram_odt), .ddram_cs_n(ddram_cs_n),

        .adr(w_phy_csr_adr), .we(w_phy_csr_we),
        .dat_w(w_phy_csr_dat_w), .dat_r(w_phy_csr_dat_r)
    );

    assign w_dfi_init_complete = 1'b1;

    /* verilator lint_off UNUSED */
    wire _unused_ok = &{1'b0,
        w_dfi_dram_clk_disable, w_dfi_init_start,
        w_dfi_ctrlupd_req, w_dfi_phyupd_ack,
        1'b0};
    /* verilator lint_on UNUSED */

endmodule : granite_char_top
