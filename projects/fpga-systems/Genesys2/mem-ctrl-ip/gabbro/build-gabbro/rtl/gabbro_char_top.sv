// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: gabbro_char_top
// Purpose: The Genesys 2 board top for the gabbro DDR3 product controller.
//          Clocking, the IDELAYCTRL, the DFI adapter, the LiteDRAM k7ddrphy and
//          the pads. Everything else -- the controller, the engines, the host
//          path and the board-side DFI alignment -- is gabbro_char_harness,
//          which the cocotb sim gate wraps unchanged.
//
// scoria_char_top with the harness swapped; the PHY, the pins and the IDELAY
// grouping are identical (same board, same PHY generator), and build-litedram
// is the board proof for all three. The clock plan follows CLK_HZ.
//
// Parameters:
//   - CLK_HZ: the controller / PHY sys clock. 100 MHz is the board point
//     (CK 400 MHz, DDR3-800); 80 MHz (CK 320 MHz) is the first-silicon point,
//     still built with SYS_CLK_HZ=80000000. Any value must divide the 800 MHz
//     VCO with sys4x = 4 x CLK_HZ on CLKOUT0's 0.125 grid. The build Makefile
//     passes SYS_CLK_HZ here as a generic and checks the generated PHY was
//     made for the same clock.
//   - CLKS_PER_BIT: UART divisor, CLK_HZ / 115200 rounded (868 at 100 MHz).
//   - geometry: the Genesys 2 (2 x MT41J256M16, 32-bit DQ, k7ddrphy nphases 4).
//   - AXI_DATA_WIDTH: engine / host AXI width into gabbro_top_geared (256 =
//     the DFI word; the width converters are bypassed). The basalt build
//     (GABBRO_EXT_CLIENT) sets 64: basalt elaborates only at BUS_WIDTH 64,
//     and gabbro_top_geared's converters gear 64 -> 256 on both A/B sides.
//   - NARROW_EN: mc_axi4_narrow_pack in the controller (harness default 1).
//   - GABBRO_PERF_CNT: the controller's PERF_* counters. 0 here; the gabbro
//     build sets 1 through its generic (build Makefile GABBRO_PERF_CNT,
//     create_project.tcl). basalt's build of this top sets its own generic
//     list, so it stays 0 there.
//   - GABBRO_EXT_CLIENT (define, default off): builds a module named
//     gabbro_ext_client, supplied by the client's own filelist, at the
//     harness's EXT_AXI insertion point with the bridge's obs_apb window
//     (0x0009_0000) for its registers -- granite_char_top's
//     GRANITE_EXT_CLIENT hook. basalt TASK-002 is the client
//     (projects/fpga-systems/Genesys2/cache-ip/basalt). Without the define
//     the build is the gabbro build, unchanged.
// Notes:
//   CLOCKING. 200 MHz differential in, MMCME2_BASE VCO 800 MHz:
//     CLKOUT0 /(200e6/CLK_HZ) -> sys4x (DDR3 CK; /2 = 400 MHz at the board
//                     point, /2.5 = 320 MHz at 80 -- the fractional divider is
//                     CLKOUT0's only), CLKOUT1 /(800e6/CLK_HZ) -> sys
//                     (controller, harness, PHY sys_clk: /8 = 100 MHz),
//                     CLKOUT2 /4 -> 200 MHz IDELAYCTRL reference.
//   Both points keep DDR3 in spec (tCK 2.5 / 3.125 ns, inside 3.3 ns tCK(AVG)
//   max) and both run CL6 / CWL5 (LiteDRAM's DDR3-800 row: tCK >= 2.5 ns);
//   gabbro's CSR resets are derived at 100 MHz and also safe at 80.
//   The k7ddrphy has no IDELAYCTRL; it lives here, and the IODELAY_GROUP the
//   migen conversion drops is set in fpga/constraints/idelay_group.xdc.
//   Resets are held until the MMCM locks and the IDELAYCTRL is ready.
//
// Documentation: projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/README.md

`timescale 1ns / 1ps

module gabbro_char_top #(
    parameter int CLK_HZ       = 100_000_000,
    // CLK_HZ / 115200 baud, rounded. The UART is the only host path, so a
    // wrong value here looks like dead hardware.
    parameter int CLKS_PER_BIT = (CLK_HZ + 57_600) / 115_200,
    parameter int ROW_WIDTH    = 15,
    parameter int NUM_BANKS    = 8,
    parameter int COL_WIDTH    = 10,
    parameter int DFI_RATE     = 4,
    parameter int DRAM_BL      = 8,
    parameter int DRAM_BEAT_WIDTH   = 64,   // DFI data per phase (2 x DQ)
    parameter int DRAM_DEVICE_WIDTH = 32,   // the DQ bus
    parameter int AXI_DATA_WIDTH = 256,
    // JEDEC timings built in (memory-controllers MC-051): create_project.tcl passes
    // both, with the set derived for CLK_HZ. 0 = the runtime TIMINGS registers.
    parameter bit FIXED_TIMINGS  = 1'b0,
    parameter logic [111:0] FIXED_T = 112'h010201010405050205010407011a, // the FIXED_TIMINGS set, host/gabbro_fixed_timings.py's order; default = 100 MHz board
    parameter bit NARROW_EN      = 1'b1,
    parameter bit GABBRO_PERF_CNT = 1'b0
) (
    // ---- board ------------------------------------------------------------
    input  wire        clk200_p,
    input  wire        clk200_n,
    input  wire        cpu_reset_n,
    input  wire        uart_rx,
    output wire        uart_tx,
    output wire [7:0]  led,

    // ---- DDR3 pads: names match the generated XDC and the LiteDRAM build ---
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

    localparam int DFI_DATA_WIDTH  = DRAM_BEAT_WIDTH * DFI_RATE;
    localparam int DFI_STRB_WIDTH  = DFI_DATA_WIDTH / 8;
    localparam int DFI_EN_WIDTH    = DFI_RATE;
    localparam int DFI_VALID_WIDTH = DFI_RATE;
    localparam int DFI_ADDR_BUS_W  = ROW_WIDTH * DFI_RATE;
    localparam int DFI_BANK_BUS_W  = $clog2(NUM_BANKS) * DFI_RATE;
    localparam int DFI_CTRL_BUS_W  = DFI_RATE;
    localparam int DFI_CS_BUS_W    = DFI_RATE;      // NUM_RANKS = 1

    // =====================================================================
    // Clocking
    // =====================================================================
    localparam int  VCO_HZ        = 800_000_000;
    localparam int  SYS_DIVIDE    = VCO_HZ / CLK_HZ;                      // CLKOUT1
    localparam real SYS4X_DIVIDE  = real'(VCO_HZ) / (4.0 * real'(CLK_HZ)); // CLKOUT0
    initial begin
        if (VCO_HZ % CLK_HZ != 0)
            $error("CLK_HZ=%0d does not divide the 800 MHz VCO (CLKOUT1)", CLK_HZ);
        if ((VCO_HZ % (CLK_HZ / 2)) != 0)
            $error("CLK_HZ=%0d: sys4x divider %0f is off CLKOUT0's 0.125 grid",
                   CLK_HZ, SYS4X_DIVIDE);
    end

    wire w_clk200;
    IBUFDS u_ibufds_clk200 (.I(clk200_p), .IB(clk200_n), .O(w_clk200));

    wire w_sys_i, w_sys4x_i, w_idelay_i, w_clkfb_i, w_clkfb, w_mmcm_locked;
    wire w_sys, w_sys4x, w_idelay_ref;

    MMCME2_BASE #(
        .BANDWIDTH        ("OPTIMIZED"),
        .CLKIN1_PERIOD    (5.000),        // 200 MHz
        .DIVCLK_DIVIDE    (1),
        .CLKFBOUT_MULT_F  (4.000),        // VCO = 800 MHz
        .CLKOUT0_DIVIDE_F (SYS4X_DIVIDE), // sys4x = 4 x CLK_HZ (2.0 -> 400 MHz)
        .CLKOUT1_DIVIDE   (SYS_DIVIDE),   // sys = CLK_HZ (8 -> 100 MHz)
        .CLKOUT2_DIVIDE   (4),            // 200 MHz idelay ref
        .CLKOUT0_PHASE    (0.000),
        .CLKOUT1_PHASE    (0.000),
        .CLKOUT2_PHASE    (0.000),
        .STARTUP_WAIT     ("FALSE")
    ) u_mmcm (
        .CLKIN1   (w_clk200),
        .CLKFBIN  (w_clkfb),
        .CLKFBOUT (w_clkfb_i),
        .CLKOUT0  (w_sys4x_i),
        .CLKOUT1  (w_sys_i),
        .CLKOUT2  (w_idelay_i),
        .CLKOUT0B (), .CLKOUT1B (), .CLKOUT2B (),
        .CLKOUT3  (), .CLKOUT3B (), .CLKOUT4 (), .CLKOUT5 (), .CLKOUT6 (),
        .CLKFBOUTB(),
        .LOCKED   (w_mmcm_locked),
        .PWRDWN   (1'b0),
        .RST      (~cpu_reset_n)
    );

    // Every MMCM output through a BUFG. A clock that reaches logic without one
    // routes on general fabric, and on this family that has produced an
    // invalid auto-inferred generated clock and a PHANTOM -23.5 ns WNS that
    // cost a day of hunting (project_ddr2_char_wsysi_invalid_genclock).
    BUFG u_bufg_fb     (.I(w_clkfb_i),  .O(w_clkfb));
    BUFG u_bufg_sys    (.I(w_sys_i),    .O(w_sys));
    BUFG u_bufg_sys4x  (.I(w_sys4x_i),  .O(w_sys4x));
    BUFG u_bufg_idelay (.I(w_idelay_i), .O(w_idelay_ref));

    // =====================================================================
    // Resets. Held until the MMCM locks AND the IDELAYCTRL reports ready --
    // releasing before IDELAYCTRL_RDY means every delay tap is uncalibrated
    // and the first read window is meaningless.
    // =====================================================================
    wire w_idelay_rdy;
    (* ASYNC_REG = "TRUE" *) reg [7:0] r_rst_sync;
    always @(posedge w_sys) begin
        if (!cpu_reset_n || !w_mmcm_locked || !w_idelay_rdy) r_rst_sync <= '0;
        else                                                 r_rst_sync <= {r_rst_sync[6:0], 1'b1};
    end
    wire w_aresetn = r_rst_sync[7];

    // The PHY takes active-HIGH resets, one per clock domain, because migen
    // generates them that way.
    (* ASYNC_REG = "TRUE" *) reg [3:0] r_rst4x_sync;
    always @(posedge w_sys4x) begin
        if (!cpu_reset_n || !w_mmcm_locked || !w_idelay_rdy) r_rst4x_sync <= '0;
        else                                                 r_rst4x_sync <= {r_rst4x_sync[2:0], 1'b1};
    end
    wire w_sys_rst   = ~w_aresetn;
    wire w_sys4x_rst = ~r_rst4x_sync[3];

    // =====================================================================
    // IDELAYCTRL -- calibrates the PHY's IDELAYE2/ODELAYE2. REFCLK must be
    // 200 MHz. The PHY does not contain one (33 IDELAYE2 + 67 ODELAYE2, zero
    // IDELAYCTRL), so it lives here.
    // =====================================================================
    IDELAYCTRL u_idelayctrl (
        .REFCLK (w_idelay_ref),
        .RST    (~w_mmcm_locked),
        .RDY    (w_idelay_rdy)
    );

    // =====================================================================
    // Client hook (default off). GABBRO_EXT_CLIENT builds gabbro_ext_client
    // (the client's own filelist supplies it) between the engines and the
    // controller, at the harness's EXT_AXI insertion point, with obs_apb for
    // its registers. Without the define these nets are tied off and the
    // harness connects the engines to the controller itself.
    // =====================================================================
    localparam int IW = 8;      // the harness's AXI_ID_WIDTH default
    localparam int UW = 8;      // the harness's AXI_USER_WIDTH default
    wire [IW-1:0]               w_eng_awid;
    wire [32-1:0]               w_eng_awaddr;
    wire [8-1:0]                w_eng_awlen;
    wire [3-1:0]                w_eng_awsize;
    wire [2-1:0]                w_eng_awburst;
    wire                        w_eng_awlock;
    wire [4-1:0]                w_eng_awcache;
    wire [3-1:0]                w_eng_awprot;
    wire [4-1:0]                w_eng_awqos;
    wire [4-1:0]                w_eng_awregion;
    wire [UW-1:0]               w_eng_awuser;
    wire                        w_eng_awvalid;
    wire                        w_eng_awready;
    wire [AXI_DATA_WIDTH-1:0]   w_eng_wdata;
    wire [AXI_DATA_WIDTH/8-1:0] w_eng_wstrb;
    wire                        w_eng_wlast;
    wire [UW-1:0]               w_eng_wuser;
    wire                        w_eng_wvalid;
    wire                        w_eng_wready;
    wire [IW-1:0]               w_eng_bid;
    wire [2-1:0]                w_eng_bresp;
    wire [UW-1:0]               w_eng_buser;
    wire                        w_eng_bvalid;
    wire                        w_eng_bready;
    wire [IW-1:0]               w_eng_arid;
    wire [32-1:0]               w_eng_araddr;
    wire [8-1:0]                w_eng_arlen;
    wire [3-1:0]                w_eng_arsize;
    wire [2-1:0]                w_eng_arburst;
    wire                        w_eng_arlock;
    wire [4-1:0]                w_eng_arcache;
    wire [3-1:0]                w_eng_arprot;
    wire [4-1:0]                w_eng_arqos;
    wire [4-1:0]                w_eng_arregion;
    wire [UW-1:0]               w_eng_aruser;
    wire                        w_eng_arvalid;
    wire                        w_eng_arready;
    wire [IW-1:0]               w_eng_rid;
    wire [AXI_DATA_WIDTH-1:0]   w_eng_rdata;
    wire [2-1:0]                w_eng_rresp;
    wire                        w_eng_rlast;
    wire [UW-1:0]               w_eng_ruser;
    wire                        w_eng_rvalid;
    wire                        w_eng_rready;
    wire [IW-1:0]               w_ext_awid;
    wire [32-1:0]               w_ext_awaddr;
    wire [8-1:0]                w_ext_awlen;
    wire [3-1:0]                w_ext_awsize;
    wire [2-1:0]                w_ext_awburst;
    wire                        w_ext_awlock;
    wire [4-1:0]                w_ext_awcache;
    wire [3-1:0]                w_ext_awprot;
    wire [4-1:0]                w_ext_awqos;
    wire [4-1:0]                w_ext_awregion;
    wire [UW-1:0]               w_ext_awuser;
    wire                        w_ext_awvalid;
    wire                        w_ext_awready;
    wire [AXI_DATA_WIDTH-1:0]   w_ext_wdata;
    wire [AXI_DATA_WIDTH/8-1:0] w_ext_wstrb;
    wire                        w_ext_wlast;
    wire [UW-1:0]               w_ext_wuser;
    wire                        w_ext_wvalid;
    wire                        w_ext_wready;
    wire [IW-1:0]               w_ext_bid;
    wire [2-1:0]                w_ext_bresp;
    wire [UW-1:0]               w_ext_buser;
    wire                        w_ext_bvalid;
    wire                        w_ext_bready;
    wire [IW-1:0]               w_ext_arid;
    wire [32-1:0]               w_ext_araddr;
    wire [8-1:0]                w_ext_arlen;
    wire [3-1:0]                w_ext_arsize;
    wire [2-1:0]                w_ext_arburst;
    wire                        w_ext_arlock;
    wire [4-1:0]                w_ext_arcache;
    wire [3-1:0]                w_ext_arprot;
    wire [4-1:0]                w_ext_arqos;
    wire [4-1:0]                w_ext_arregion;
    wire [UW-1:0]               w_ext_aruser;
    wire                        w_ext_arvalid;
    wire                        w_ext_arready;
    wire [IW-1:0]               w_ext_rid;
    wire [AXI_DATA_WIDTH-1:0]   w_ext_rdata;
    wire [2-1:0]                w_ext_rresp;
    wire                        w_ext_rlast;
    wire [UW-1:0]               w_ext_ruser;
    wire                        w_ext_rvalid;
    wire                        w_ext_rready;
    wire        w_obs_psel, w_obs_penable, w_obs_pwrite, w_obs_pready, w_obs_pslverr;
    wire [31:0] w_obs_paddr, w_obs_pwdata, w_obs_prdata;
    wire [3:0]  w_obs_pstrb;
    wire [2:0]  w_obs_pprot;

`ifdef GABBRO_EXT_CLIENT
    localparam bit EXT_CLIENT = 1'b1;
    gabbro_ext_client #(
        .AXI_DATA_WIDTH (AXI_DATA_WIDTH),
        .AXI_ID_WIDTH   (IW),
        .AXI_USER_WIDTH (UW)
    ) u_client (
        .aclk     (w_sys),
        .aresetn  (w_aresetn),
        .s_eng_axi_awid     (w_eng_awid),
        .s_eng_axi_awaddr   (w_eng_awaddr),
        .s_eng_axi_awlen    (w_eng_awlen),
        .s_eng_axi_awsize   (w_eng_awsize),
        .s_eng_axi_awburst  (w_eng_awburst),
        .s_eng_axi_awlock   (w_eng_awlock),
        .s_eng_axi_awcache  (w_eng_awcache),
        .s_eng_axi_awprot   (w_eng_awprot),
        .s_eng_axi_awqos    (w_eng_awqos),
        .s_eng_axi_awregion (w_eng_awregion),
        .s_eng_axi_awuser   (w_eng_awuser),
        .s_eng_axi_awvalid  (w_eng_awvalid),
        .s_eng_axi_awready  (w_eng_awready),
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
        .s_eng_axi_arid     (w_eng_arid),
        .s_eng_axi_araddr   (w_eng_araddr),
        .s_eng_axi_arlen    (w_eng_arlen),
        .s_eng_axi_arsize   (w_eng_arsize),
        .s_eng_axi_arburst  (w_eng_arburst),
        .s_eng_axi_arlock   (w_eng_arlock),
        .s_eng_axi_arcache  (w_eng_arcache),
        .s_eng_axi_arprot   (w_eng_arprot),
        .s_eng_axi_arqos    (w_eng_arqos),
        .s_eng_axi_arregion (w_eng_arregion),
        .s_eng_axi_aruser   (w_eng_aruser),
        .s_eng_axi_arvalid  (w_eng_arvalid),
        .s_eng_axi_arready  (w_eng_arready),
        .s_eng_axi_rid      (w_eng_rid),
        .s_eng_axi_rdata    (w_eng_rdata),
        .s_eng_axi_rresp    (w_eng_rresp),
        .s_eng_axi_rlast    (w_eng_rlast),
        .s_eng_axi_ruser    (w_eng_ruser),
        .s_eng_axi_rvalid   (w_eng_rvalid),
        .s_eng_axi_rready   (w_eng_rready),
        .m_ctl_axi_awid     (w_ext_awid),
        .m_ctl_axi_awaddr   (w_ext_awaddr),
        .m_ctl_axi_awlen    (w_ext_awlen),
        .m_ctl_axi_awsize   (w_ext_awsize),
        .m_ctl_axi_awburst  (w_ext_awburst),
        .m_ctl_axi_awlock   (w_ext_awlock),
        .m_ctl_axi_awcache  (w_ext_awcache),
        .m_ctl_axi_awprot   (w_ext_awprot),
        .m_ctl_axi_awqos    (w_ext_awqos),
        .m_ctl_axi_awregion (w_ext_awregion),
        .m_ctl_axi_awuser   (w_ext_awuser),
        .m_ctl_axi_awvalid  (w_ext_awvalid),
        .m_ctl_axi_awready  (w_ext_awready),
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
        .m_ctl_axi_arid     (w_ext_arid),
        .m_ctl_axi_araddr   (w_ext_araddr),
        .m_ctl_axi_arlen    (w_ext_arlen),
        .m_ctl_axi_arsize   (w_ext_arsize),
        .m_ctl_axi_arburst  (w_ext_arburst),
        .m_ctl_axi_arlock   (w_ext_arlock),
        .m_ctl_axi_arcache  (w_ext_arcache),
        .m_ctl_axi_arprot   (w_ext_arprot),
        .m_ctl_axi_arqos    (w_ext_arqos),
        .m_ctl_axi_arregion (w_ext_arregion),
        .m_ctl_axi_aruser   (w_ext_aruser),
        .m_ctl_axi_arvalid  (w_ext_arvalid),
        .m_ctl_axi_arready  (w_ext_arready),
        .m_ctl_axi_rid      (w_ext_rid),
        .m_ctl_axi_rdata    (w_ext_rdata),
        .m_ctl_axi_rresp    (w_ext_rresp),
        .m_ctl_axi_rlast    (w_ext_rlast),
        .m_ctl_axi_ruser    (w_ext_ruser),
        .m_ctl_axi_rvalid   (w_ext_rvalid),
        .m_ctl_axi_rready   (w_ext_rready),
        .s_apb_psel    (w_obs_psel),
        .s_apb_penable (w_obs_penable),
        .s_apb_paddr   (w_obs_paddr),
        .s_apb_pwrite  (w_obs_pwrite),
        .s_apb_pwdata  (w_obs_pwdata),
        .s_apb_pstrb   (w_obs_pstrb),
        .s_apb_pprot   (w_obs_pprot),
        .s_apb_prdata  (w_obs_prdata),
        .s_apb_pready  (w_obs_pready),
        .s_apb_pslverr (w_obs_pslverr)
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

    // =====================================================================
    // The harness
    // =====================================================================
    wire [DFI_ADDR_BUS_W-1:0]  w_dfi_address;
    wire [DFI_BANK_BUS_W-1:0]  w_dfi_bank;
    wire [DFI_CTRL_BUS_W-1:0]  w_dfi_cas_n, w_dfi_ras_n, w_dfi_we_n;
    wire [DFI_CS_BUS_W-1:0]    w_dfi_cs_n, w_dfi_cke, w_dfi_odt;
    wire                       w_dfi_reset_n;
    wire [DFI_DATA_WIDTH-1:0]  w_dfi_wrdata, w_dfi_rddata;
    wire [DFI_EN_WIDTH-1:0]    w_dfi_wrdata_en, w_dfi_rddata_en;
    wire [DFI_STRB_WIDTH-1:0]  w_dfi_wrdata_mask;
    wire [DFI_VALID_WIDTH-1:0] w_dfi_rddata_valid;
    wire [9:0]  w_phy_csr_adr;
    wire        w_phy_csr_we;
    wire [31:0] w_phy_csr_dat_w, w_phy_csr_dat_r;

    gabbro_char_harness #(
        .CLKS_PER_BIT      (CLKS_PER_BIT),
        .NUM_RANKS         (1),
        .NUM_BANKS         (NUM_BANKS),
        .ROW_WIDTH         (ROW_WIDTH),
        .COL_WIDTH         (COL_WIDTH),
        .DFI_RATE          (DFI_RATE),
        .DRAM_BL           (DRAM_BL),
        .DRAM_BEAT_WIDTH   (DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH (DRAM_DEVICE_WIDTH),
        .AXI_DATA_WIDTH    (AXI_DATA_WIDTH),
        .NARROW_EN         (NARROW_EN),
        .FIXED_TIMINGS     (FIXED_TIMINGS),
        .FIXED_T           (FIXED_T),
        .GABBRO_PERF_CNT   (GABBRO_PERF_CNT),
        .EXT_AXI           (EXT_CLIENT),
        .CLK_HZ            (CLK_HZ)
    ) u_harness (
        .aclk    (w_sys),
        .aresetn (w_aresetn),
        .i_uart_rx (uart_rx),
        .o_uart_tx (uart_tx),
        .o_led     (led),
        .o_dfi_address     (w_dfi_address),
        .o_dfi_bank        (w_dfi_bank),
        .o_dfi_cas_n       (w_dfi_cas_n),
        .o_dfi_ras_n       (w_dfi_ras_n),
        .o_dfi_we_n        (w_dfi_we_n),
        .o_dfi_cs_n        (w_dfi_cs_n),
        .o_dfi_cke         (w_dfi_cke),
        .o_dfi_odt         (w_dfi_odt),
        .o_dfi_reset_n     (w_dfi_reset_n),
        .o_dfi_wrdata      (w_dfi_wrdata),
        .o_dfi_wrdata_en   (w_dfi_wrdata_en),
        .o_dfi_wrdata_mask (w_dfi_wrdata_mask),
        .o_dfi_rddata_en   (w_dfi_rddata_en),
        .i_dfi_rddata      (w_dfi_rddata),
        .i_dfi_rddata_valid(w_dfi_rddata_valid),
        .o_phy_csr_adr   (w_phy_csr_adr),
        .o_phy_csr_we    (w_phy_csr_we),
        .o_phy_csr_dat_w (w_phy_csr_dat_w),
        .i_phy_csr_dat_r (w_phy_csr_dat_r),
        .m_eng_axi_awid     (w_eng_awid),
        .m_eng_axi_awaddr   (w_eng_awaddr),
        .m_eng_axi_awlen    (w_eng_awlen),
        .m_eng_axi_awsize   (w_eng_awsize),
        .m_eng_axi_awburst  (w_eng_awburst),
        .m_eng_axi_awlock   (w_eng_awlock),
        .m_eng_axi_awcache  (w_eng_awcache),
        .m_eng_axi_awprot   (w_eng_awprot),
        .m_eng_axi_awqos    (w_eng_awqos),
        .m_eng_axi_awregion (w_eng_awregion),
        .m_eng_axi_awuser   (w_eng_awuser),
        .m_eng_axi_awvalid  (w_eng_awvalid),
        .m_eng_axi_awready  (w_eng_awready),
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
        .m_eng_axi_arid     (w_eng_arid),
        .m_eng_axi_araddr   (w_eng_araddr),
        .m_eng_axi_arlen    (w_eng_arlen),
        .m_eng_axi_arsize   (w_eng_arsize),
        .m_eng_axi_arburst  (w_eng_arburst),
        .m_eng_axi_arlock   (w_eng_arlock),
        .m_eng_axi_arcache  (w_eng_arcache),
        .m_eng_axi_arprot   (w_eng_arprot),
        .m_eng_axi_arqos    (w_eng_arqos),
        .m_eng_axi_arregion (w_eng_arregion),
        .m_eng_axi_aruser   (w_eng_aruser),
        .m_eng_axi_arvalid  (w_eng_arvalid),
        .m_eng_axi_arready  (w_eng_arready),
        .m_eng_axi_rid      (w_eng_rid),
        .m_eng_axi_rdata    (w_eng_rdata),
        .m_eng_axi_rresp    (w_eng_rresp),
        .m_eng_axi_rlast    (w_eng_rlast),
        .m_eng_axi_ruser    (w_eng_ruser),
        .m_eng_axi_rvalid   (w_eng_rvalid),
        .m_eng_axi_rready   (w_eng_rready),
        .s_ext_axi_awid     (w_ext_awid),
        .s_ext_axi_awaddr   (w_ext_awaddr),
        .s_ext_axi_awlen    (w_ext_awlen),
        .s_ext_axi_awsize   (w_ext_awsize),
        .s_ext_axi_awburst  (w_ext_awburst),
        .s_ext_axi_awlock   (w_ext_awlock),
        .s_ext_axi_awcache  (w_ext_awcache),
        .s_ext_axi_awprot   (w_ext_awprot),
        .s_ext_axi_awqos    (w_ext_awqos),
        .s_ext_axi_awregion (w_ext_awregion),
        .s_ext_axi_awuser   (w_ext_awuser),
        .s_ext_axi_awvalid  (w_ext_awvalid),
        .s_ext_axi_awready  (w_ext_awready),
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
        .s_ext_axi_arid     (w_ext_arid),
        .s_ext_axi_araddr   (w_ext_araddr),
        .s_ext_axi_arlen    (w_ext_arlen),
        .s_ext_axi_arsize   (w_ext_arsize),
        .s_ext_axi_arburst  (w_ext_arburst),
        .s_ext_axi_arlock   (w_ext_arlock),
        .s_ext_axi_arcache  (w_ext_arcache),
        .s_ext_axi_arprot   (w_ext_arprot),
        .s_ext_axi_arqos    (w_ext_arqos),
        .s_ext_axi_arregion (w_ext_arregion),
        .s_ext_axi_aruser   (w_ext_aruser),
        .s_ext_axi_arvalid  (w_ext_arvalid),
        .s_ext_axi_arready  (w_ext_arready),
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

    // =====================================================================
    // Flat DFI -> per-phase DFI
    // =====================================================================
    wire [ROW_WIDTH-1:0] p0_address, p1_address, p2_address, p3_address;
    wire [2:0] p0_bank, p1_bank, p2_bank, p3_bank;
    wire p0_ras_n, p1_ras_n, p2_ras_n, p3_ras_n;
    wire p0_cas_n, p1_cas_n, p2_cas_n, p3_cas_n;
    wire p0_we_n,  p1_we_n,  p2_we_n,  p3_we_n;
    wire p0_cs_n,  p1_cs_n,  p2_cs_n,  p3_cs_n;
    wire p0_cke,   p1_cke,   p2_cke,   p3_cke;
    wire p0_odt,   p1_odt,   p2_odt,   p3_odt;
    wire p0_reset_n, p1_reset_n, p2_reset_n, p3_reset_n;
    wire p0_act_n, p1_act_n, p2_act_n, p3_act_n;
    wire p0_wrdata_en, p1_wrdata_en, p2_wrdata_en, p3_wrdata_en;
    wire [DRAM_BEAT_WIDTH-1:0] p0_wrdata, p1_wrdata, p2_wrdata, p3_wrdata;
    wire [DRAM_BEAT_WIDTH/8-1:0] p0_wrdata_mask, p1_wrdata_mask,
                                 p2_wrdata_mask, p3_wrdata_mask;
    wire p0_rddata_en, p1_rddata_en, p2_rddata_en, p3_rddata_en;
    wire [DRAM_BEAT_WIDTH-1:0] p0_rddata, p1_rddata, p2_rddata, p3_rddata;
    wire p0_rddata_valid, p1_rddata_valid, p2_rddata_valid, p3_rddata_valid;

    dfi_flat_to_k7ddrphy #(
        .DFI_ADDR_W (ROW_WIDTH),
        .DFI_BANK_W ($clog2(NUM_BANKS)),
        .NPHASES    (DFI_RATE),
        .PHASE_DATA (DRAM_BEAT_WIDTH)
    ) u_dfi_adapt (
        .dfi_address_flat     (w_dfi_address),
        .dfi_bank_flat        (w_dfi_bank),
        .dfi_cas_n_flat       (w_dfi_cas_n),
        .dfi_ras_n_flat       (w_dfi_ras_n),
        .dfi_we_n_flat        (w_dfi_we_n),
        .dfi_cs_n_flat        (w_dfi_cs_n),
        .dfi_cke_flat         (w_dfi_cke),
        .dfi_odt_flat         (w_dfi_odt),
        .dfi_reset_n          (w_dfi_reset_n),
        .dfi_wrdata_flat      (w_dfi_wrdata),
        .dfi_wrdata_mask_flat (w_dfi_wrdata_mask),
        .dfi_wrdata_en_flat   (w_dfi_wrdata_en),
        .dfi_rddata_en_flat   (w_dfi_rddata_en),
        .dfi_rddata_flat      (w_dfi_rddata),
        .dfi_rddata_valid_flat(w_dfi_rddata_valid),

        .dfi_p0_address(p0_address), .dfi_p1_address(p1_address),
        .dfi_p2_address(p2_address), .dfi_p3_address(p3_address),
        .dfi_p0_bank(p0_bank), .dfi_p1_bank(p1_bank),
        .dfi_p2_bank(p2_bank), .dfi_p3_bank(p3_bank),
        .dfi_p0_ras_n(p0_ras_n), .dfi_p1_ras_n(p1_ras_n),
        .dfi_p2_ras_n(p2_ras_n), .dfi_p3_ras_n(p3_ras_n),
        .dfi_p0_cas_n(p0_cas_n), .dfi_p1_cas_n(p1_cas_n),
        .dfi_p2_cas_n(p2_cas_n), .dfi_p3_cas_n(p3_cas_n),
        .dfi_p0_we_n(p0_we_n), .dfi_p1_we_n(p1_we_n),
        .dfi_p2_we_n(p2_we_n), .dfi_p3_we_n(p3_we_n),
        .dfi_p0_cs_n(p0_cs_n), .dfi_p1_cs_n(p1_cs_n),
        .dfi_p2_cs_n(p2_cs_n), .dfi_p3_cs_n(p3_cs_n),
        .dfi_p0_cke(p0_cke), .dfi_p1_cke(p1_cke),
        .dfi_p2_cke(p2_cke), .dfi_p3_cke(p3_cke),
        .dfi_p0_odt(p0_odt), .dfi_p1_odt(p1_odt),
        .dfi_p2_odt(p2_odt), .dfi_p3_odt(p3_odt),
        .dfi_p0_reset_n(p0_reset_n), .dfi_p1_reset_n(p1_reset_n),
        .dfi_p2_reset_n(p2_reset_n), .dfi_p3_reset_n(p3_reset_n),
        .dfi_p0_act_n(p0_act_n), .dfi_p1_act_n(p1_act_n),
        .dfi_p2_act_n(p2_act_n), .dfi_p3_act_n(p3_act_n),
        .dfi_p0_wrdata_en(p0_wrdata_en), .dfi_p1_wrdata_en(p1_wrdata_en),
        .dfi_p2_wrdata_en(p2_wrdata_en), .dfi_p3_wrdata_en(p3_wrdata_en),
        .dfi_p0_wrdata(p0_wrdata), .dfi_p1_wrdata(p1_wrdata),
        .dfi_p2_wrdata(p2_wrdata), .dfi_p3_wrdata(p3_wrdata),
        .dfi_p0_wrdata_mask(p0_wrdata_mask), .dfi_p1_wrdata_mask(p1_wrdata_mask),
        .dfi_p2_wrdata_mask(p2_wrdata_mask), .dfi_p3_wrdata_mask(p3_wrdata_mask),
        .dfi_p0_rddata_en(p0_rddata_en), .dfi_p1_rddata_en(p1_rddata_en),
        .dfi_p2_rddata_en(p2_rddata_en), .dfi_p3_rddata_en(p3_rddata_en),
        .dfi_p0_rddata(p0_rddata), .dfi_p1_rddata(p1_rddata),
        .dfi_p2_rddata(p2_rddata), .dfi_p3_rddata(p3_rddata),
        .dfi_p0_rddata_valid(p0_rddata_valid), .dfi_p1_rddata_valid(p1_rddata_valid),
        .dfi_p2_rddata_valid(p2_rddata_valid), .dfi_p3_rddata_valid(p3_rddata_valid)
    );

    // =====================================================================
    // The PHY. Generated by bin/gen_k7ddrphy.py from LiteDRAM -- the same
    // K7DDRPHY the board proof uses. Lint reads a blackbox stub derived FROM
    // the generated module, so the interface checked is the interface the PHY
    // has; Vivado reads the real 9110-line body.
    // =====================================================================
    k7ddrphy u_k7ddrphy (
        .sys_clk   (w_sys),
        .sys_rst   (w_sys_rst),
        .sys4x_clk (w_sys4x),
        .sys4x_rst (w_sys4x_rst),

        // Calibration CSRs: 32-bit data, 10-bit address, driven by
        // harness_csr's DFI_TUNING indirection. `re` is tied high because the
        // bank's read path is combinational here and the host only ever reads
        // after a write settles.
        .adr   (w_phy_csr_adr),
        .re    (1'b1),
        .we    (w_phy_csr_we),
        .dat_w (w_phy_csr_dat_w),
        .dat_r (w_phy_csr_dat_r),

        .dfi_p0_address(p0_address), .dfi_p0_bank(p0_bank),
        .dfi_p0_cas_n(p0_cas_n), .dfi_p0_cs_n(p0_cs_n),
        .dfi_p0_ras_n(p0_ras_n), .dfi_p0_we_n(p0_we_n),
        .dfi_p0_cke(p0_cke), .dfi_p0_odt(p0_odt),
        .dfi_p0_reset_n(p0_reset_n), .dfi_p0_act_n(p0_act_n),
        .dfi_p0_wrdata(p0_wrdata), .dfi_p0_wrdata_en(p0_wrdata_en),
        .dfi_p0_wrdata_mask(p0_wrdata_mask), .dfi_p0_rddata_en(p0_rddata_en),
        .dfi_p0_rddata(p0_rddata), .dfi_p0_rddata_valid(p0_rddata_valid),

        .dfi_p1_address(p1_address), .dfi_p1_bank(p1_bank),
        .dfi_p1_cas_n(p1_cas_n), .dfi_p1_cs_n(p1_cs_n),
        .dfi_p1_ras_n(p1_ras_n), .dfi_p1_we_n(p1_we_n),
        .dfi_p1_cke(p1_cke), .dfi_p1_odt(p1_odt),
        .dfi_p1_reset_n(p1_reset_n), .dfi_p1_act_n(p1_act_n),
        .dfi_p1_wrdata(p1_wrdata), .dfi_p1_wrdata_en(p1_wrdata_en),
        .dfi_p1_wrdata_mask(p1_wrdata_mask), .dfi_p1_rddata_en(p1_rddata_en),
        .dfi_p1_rddata(p1_rddata), .dfi_p1_rddata_valid(p1_rddata_valid),

        .dfi_p2_address(p2_address), .dfi_p2_bank(p2_bank),
        .dfi_p2_cas_n(p2_cas_n), .dfi_p2_cs_n(p2_cs_n),
        .dfi_p2_ras_n(p2_ras_n), .dfi_p2_we_n(p2_we_n),
        .dfi_p2_cke(p2_cke), .dfi_p2_odt(p2_odt),
        .dfi_p2_reset_n(p2_reset_n), .dfi_p2_act_n(p2_act_n),
        .dfi_p2_wrdata(p2_wrdata), .dfi_p2_wrdata_en(p2_wrdata_en),
        .dfi_p2_wrdata_mask(p2_wrdata_mask), .dfi_p2_rddata_en(p2_rddata_en),
        .dfi_p2_rddata(p2_rddata), .dfi_p2_rddata_valid(p2_rddata_valid),

        .dfi_p3_address(p3_address), .dfi_p3_bank(p3_bank),
        .dfi_p3_cas_n(p3_cas_n), .dfi_p3_cs_n(p3_cs_n),
        .dfi_p3_ras_n(p3_ras_n), .dfi_p3_we_n(p3_we_n),
        .dfi_p3_cke(p3_cke), .dfi_p3_odt(p3_odt),
        .dfi_p3_reset_n(p3_reset_n), .dfi_p3_act_n(p3_act_n),
        .dfi_p3_wrdata(p3_wrdata), .dfi_p3_wrdata_en(p3_wrdata_en),
        .dfi_p3_wrdata_mask(p3_wrdata_mask), .dfi_p3_rddata_en(p3_rddata_en),
        .dfi_p3_rddata(p3_rddata), .dfi_p3_rddata_valid(p3_rddata_valid),

        // Pads. ddram_reset_n is DRIVEN BY THE PHY, from the per-phase
        // dfi_reset_n the adapter fans out -- it is not a top-level tie.
        .ddram_a(ddram_a), .ddram_ba(ddram_ba),
        .ddram_ras_n(ddram_ras_n), .ddram_cas_n(ddram_cas_n),
        .ddram_we_n(ddram_we_n), .ddram_cs_n(ddram_cs_n),
        .ddram_dm(ddram_dm), .ddram_dq(ddram_dq),
        .ddram_dqs_p(ddram_dqs_p), .ddram_dqs_n(ddram_dqs_n),
        .ddram_clk_p(ddram_clk_p), .ddram_clk_n(ddram_clk_n),
        .ddram_cke(ddram_cke), .ddram_odt(ddram_odt),
        .ddram_reset_n(ddram_reset_n)
    );

endmodule
