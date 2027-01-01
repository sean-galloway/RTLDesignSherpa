// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: gabbro_char_harness
// Purpose: Everything between the Genesys 2 pins and the k7ddrphy's DFI for
//          the gabbro DDR3 product controller: the host UART path, the config
//          decode, harness_csr, the gabbro char macro, and the board-side DFI
//          alignment stages. The board top adds clocking, the PHY and the pads;
//          the cocotb TB (dv/tb/gabbro_char_uart_tb_top.sv) wraps THIS module,
//          so the sim gate and the bitstream run the same harness.
//
// scoria_char_harness's shape with the controller swapped. Shared pieces:
// uart_axil_bridge (converters), harness_csr / dfi_cmd_delay /
// dfi_rddata_delay / led_status_driver (mem_char_framework), the char engines
// inside the macro, and scoria's generated 1x3 config bridge
// (bridge_scoria_char_axil): the windows are controller-agnostic (controller
// CSR 0x0, harness_csr 0x10000, chargen 0xA0000), so gabbro's CSR answers on
// the slave the generator named `scoria_apb`. Since basalt TASK-002
// (2026-12-05) gabbro has its OWN generated 1x4 bridge, bridge_gabbro_char_axil
// (rtl/bridges/): scoria's three windows at the same bases plus obs_apb at
// 0x0009_0000, the EXT_AXI client's register window. scoria's bridge is
// unchanged.
//
// EXT_AXI (default 0) is the insertion point granite_char_harness has: with
// it, the engines leave on m_eng_axi_*, the controller is fed from
// s_ext_axi_*, and obs_apb is the client's (o_obs_apb_* / i_obs_apb_*).
// Without it the engines drive the controller directly, the insertion-point
// outputs are low, and obs_apb is answered here (PREADY 1, PRDATA 0,
// PSLVERR 0) so a stray host access to 0x90000 completes.
//
// Parameters:
//   - CLKS_PER_BIT: UART divisor (CLK_HZ / 115200: 868 at the 100 MHz board
//     point, 695 at 80 MHz; the sim TB runs 4).
//   - geometry: the Genesys2 board (gabbro_pkg).
//   - EXT_AXI: the engine -> controller insertion point (above); 0 = direct.
//   - AXI_USER_WIDTH: the engines' / controller's AXI user width (8).
// Notes:
//   THE WRITE-DATA OFFSET. The k7ddrphy's write contract is LiteDRAM's: the
//   controller asserts dfi_wrdata_en in the WRITE command's DFI cycle and
//   presents dfi_wrdata ONE cycle later (LiteDRAM settings.write_latency =
//   cwl_sys_latency - 1 = 1; the PHY's DQ/DQS output enable is wrdata_en
//   delayed cwl_sys_latency taps while the data path carries one bitslip
//   register, so data must trail the enable by exactly write_latency). That is
//   DFI 3.1 tphy_wrdata, and gabbro has it as a CSR: the host programs
//   gabbro_csr PHY_TIMING.t_phy_wrdata = 1 with PHY_TIMING.t_phy_wrlat = 0
//   (this harness carried it as a one-cycle register, WRDATA_LAG, until
//   2026-12-03). dfi_cmd_delay delays the commands but not the write path, so a
//   non-zero cmd_delay must be matched by t_phy_wrlat = cmd_delay.
//
//   ODT is gabbro's (PHY_TIMING.odt_static, reset 1: DFI ODT high on every
//   rank once init is done, LiteDRAM's DFII_CONTROL_ODT), which is what lets
//   MR1 RTT_nom / MR2 RTT_WR act. The harness only delays it with the command
//   (dfi_cmd_delay); it no longer forces it (STATIC_ODT, retired 2026-12-03).
//
//   No in-harness init: gabbro's mc_xddr3_init_sequencer runs JESD79-3F from
//   reset release (dfi_init_complete tied high -- the k7ddrphy has no
//   handshake), and harness STATUS.init_done reads the controller's init_done.

`timescale 1ns / 1ps

`include "reset_defs.svh"

module gabbro_char_harness
    import mem_char_pkg::*;
    import mc_common_pkg::*;   // Vivado: package export of family symbols is not honoured
    import gabbro_pkg::*;
#(
    // ---- host ------------------------------------------------------------
    parameter int CLKS_PER_BIT   = 868,     // 100 MHz / 115200 baud
    // ---- geometry: 2 x MT41J256M16 on the Genesys 2 ----------------------
    parameter int NUM_RANKS      = GABBRO_NUM_RANKS,
    parameter int NUM_BANKS      = GABBRO_NUM_BANKS,
    parameter int ROW_WIDTH      = GABBRO_ROW_WIDTH,
    parameter int COL_WIDTH      = GABBRO_COL_WIDTH,
    parameter int DFI_RATE       = GABBRO_DFI_RATE,     // = k7ddrphy nphases
    parameter int DRAM_BL        = GABBRO_DRAM_BL,
    parameter int DRAM_BEAT_WIDTH   = GABBRO_DRAM_BEAT_WIDTH,   // DFI data per phase (2 x DQ)
    parameter int DRAM_DEVICE_WIDTH = GABBRO_DRAM_DEVICE_WIDTH, // the DQ bus
    parameter int AXI_ADDR_WIDTH = 32,
    // engines -> gabbro host AXI. 256 = the DFI word (DRAM_BEAT_WIDTH *
    // DFI_RATE): gabbro_top_geared's width converters are generate-bypassed, as
    // on granite's board (64 = its DFI word), so same-ID reads are not
    // serialized by axi4_dwidth_converter_rd (one burst per ID in flight).
    // One beat = one DFI word = one BL8 burst on the 32-bit DQ.
    parameter int AXI_DATA_WIDTH = 256,
    // mc_axi4_narrow_pack at the controller's host edge. On: at 256 bits the
    // half-burst char families move 16-byte halves of the 32-byte burst as
    // single narrow (AxSIZE 4) beats. Full-width traffic passes through it
    // combinationally.
    parameter bit NARROW_EN      = 1'b1,
    parameter bit GABBRO_PERF_CNT = 1'b0,  // PERF_* counters (gabbro_char_macro)
    parameter bit DUAL_ISSUE     = 1'b1,   // the row lane (gabbro TASK-001), the FPGA SKU
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_USER_WIDTH = 8,
    // engine -> controller insertion point (basalt TASK-002); 0 = direct
    parameter bit EXT_AXI        = 1'b0,
    parameter int CLK_HZ         = 100_000_000,
    parameter int NUM_GEN        = 4,
    parameter bit FIXED_TIMINGS  = 1'b0,
    parameter logic [111:0] FIXED_T = 112'h010201010405050205010407011a, // the FIXED_TIMINGS set, host/gabbro_fixed_timings.py's order; default = 100 MHz board
    // ---- tuning ranges (as scoria / pumice: 8 keeps the clamp live) -------
    parameter int CMD_MAX_DELAY  = 8,
    parameter int RDDATA_MAX_DELAY = 8,
    // ---- derived DFI bus widths -- do not override -----------------------
    parameter int DFI_DATA_WIDTH = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int DFI_STRB_WIDTH = DFI_DATA_WIDTH / 8,
    parameter int DFI_EN_WIDTH   = DFI_RATE,
    parameter int DFI_VALID_WIDTH = DFI_RATE,
    parameter int DFI_ADDR_BUS_W = ROW_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W = $clog2(NUM_BANKS) * DFI_RATE,
    parameter int DFI_CTRL_BUS_W = 1 * DFI_RATE,
    parameter int DFI_CS_BUS_W   = NUM_RANKS * DFI_RATE
) (
    input  logic aclk,          // the controller clock (CLK_HZ)
    input  logic aresetn,

    // ---- board ------------------------------------------------------------
    input  logic        i_uart_rx,
    output logic        o_uart_tx,
    output logic [7:0]  o_led,

    // ---- DFI, flat and phase-packed, to dfi_flat_to_k7ddrphy -------------
    output logic [DFI_ADDR_BUS_W-1:0]  o_dfi_address,
    output logic [DFI_BANK_BUS_W-1:0]  o_dfi_bank,
    output logic [DFI_CTRL_BUS_W-1:0]  o_dfi_cas_n,
    output logic [DFI_CTRL_BUS_W-1:0]  o_dfi_ras_n,
    output logic [DFI_CTRL_BUS_W-1:0]  o_dfi_we_n,
    output logic [DFI_CS_BUS_W-1:0]    o_dfi_cs_n,
    output logic [DFI_CS_BUS_W-1:0]    o_dfi_cke,
    output logic [DFI_CS_BUS_W-1:0]    o_dfi_odt,
    output logic                       o_dfi_reset_n,
    output logic [DFI_DATA_WIDTH-1:0]  o_dfi_wrdata,
    output logic [DFI_EN_WIDTH-1:0]    o_dfi_wrdata_en,
    output logic [DFI_STRB_WIDTH-1:0]  o_dfi_wrdata_mask,
    output logic [DFI_EN_WIDTH-1:0]    o_dfi_rddata_en,
    input  logic [DFI_DATA_WIDTH-1:0]  i_dfi_rddata,
    input  logic [DFI_VALID_WIDTH-1:0] i_dfi_rddata_valid,

    // ---- PHY calibration CSRs: owned by harness_csr, PHY lives in the top -
    output logic [9:0]  o_phy_csr_adr,
    output logic        o_phy_csr_we,
    output logic [31:0] o_phy_csr_dat_w,
    input  logic [31:0] i_phy_csr_dat_r,

    // ---- insertion point (EXT_AXI = 1; outputs low, inputs ignored otherwise)
    output logic [AXI_ID_WIDTH-1:0]         m_eng_axi_awid,
    output logic [AXI_ADDR_WIDTH-1:0]       m_eng_axi_awaddr,
    output logic [8-1:0]                    m_eng_axi_awlen,
    output logic [3-1:0]                    m_eng_axi_awsize,
    output logic [2-1:0]                    m_eng_axi_awburst,
    output logic                            m_eng_axi_awlock,
    output logic [4-1:0]                    m_eng_axi_awcache,
    output logic [3-1:0]                    m_eng_axi_awprot,
    output logic [4-1:0]                    m_eng_axi_awqos,
    output logic [4-1:0]                    m_eng_axi_awregion,
    output logic [AXI_USER_WIDTH-1:0]       m_eng_axi_awuser,
    output logic                            m_eng_axi_awvalid,
    input  logic                            m_eng_axi_awready,
    output logic [AXI_DATA_WIDTH-1:0]       m_eng_axi_wdata,
    output logic [AXI_DATA_WIDTH/8-1:0]     m_eng_axi_wstrb,
    output logic                            m_eng_axi_wlast,
    output logic [AXI_USER_WIDTH-1:0]       m_eng_axi_wuser,
    output logic                            m_eng_axi_wvalid,
    input  logic                            m_eng_axi_wready,
    input  logic [AXI_ID_WIDTH-1:0]         m_eng_axi_bid,
    input  logic [2-1:0]                    m_eng_axi_bresp,
    input  logic [AXI_USER_WIDTH-1:0]       m_eng_axi_buser,
    input  logic                            m_eng_axi_bvalid,
    output logic                            m_eng_axi_bready,
    output logic [AXI_ID_WIDTH-1:0]         m_eng_axi_arid,
    output logic [AXI_ADDR_WIDTH-1:0]       m_eng_axi_araddr,
    output logic [8-1:0]                    m_eng_axi_arlen,
    output logic [3-1:0]                    m_eng_axi_arsize,
    output logic [2-1:0]                    m_eng_axi_arburst,
    output logic                            m_eng_axi_arlock,
    output logic [4-1:0]                    m_eng_axi_arcache,
    output logic [3-1:0]                    m_eng_axi_arprot,
    output logic [4-1:0]                    m_eng_axi_arqos,
    output logic [4-1:0]                    m_eng_axi_arregion,
    output logic [AXI_USER_WIDTH-1:0]       m_eng_axi_aruser,
    output logic                            m_eng_axi_arvalid,
    input  logic                            m_eng_axi_arready,
    input  logic [AXI_ID_WIDTH-1:0]         m_eng_axi_rid,
    input  logic [AXI_DATA_WIDTH-1:0]       m_eng_axi_rdata,
    input  logic [2-1:0]                    m_eng_axi_rresp,
    input  logic                            m_eng_axi_rlast,
    input  logic [AXI_USER_WIDTH-1:0]       m_eng_axi_ruser,
    input  logic                            m_eng_axi_rvalid,
    output logic                            m_eng_axi_rready,
    input  logic [AXI_ID_WIDTH-1:0]         s_ext_axi_awid,
    input  logic [AXI_ADDR_WIDTH-1:0]       s_ext_axi_awaddr,
    input  logic [8-1:0]                    s_ext_axi_awlen,
    input  logic [3-1:0]                    s_ext_axi_awsize,
    input  logic [2-1:0]                    s_ext_axi_awburst,
    input  logic                            s_ext_axi_awlock,
    input  logic [4-1:0]                    s_ext_axi_awcache,
    input  logic [3-1:0]                    s_ext_axi_awprot,
    input  logic [4-1:0]                    s_ext_axi_awqos,
    input  logic [4-1:0]                    s_ext_axi_awregion,
    input  logic [AXI_USER_WIDTH-1:0]       s_ext_axi_awuser,
    input  logic                            s_ext_axi_awvalid,
    output logic                            s_ext_axi_awready,
    input  logic [AXI_DATA_WIDTH-1:0]       s_ext_axi_wdata,
    input  logic [AXI_DATA_WIDTH/8-1:0]     s_ext_axi_wstrb,
    input  logic                            s_ext_axi_wlast,
    input  logic [AXI_USER_WIDTH-1:0]       s_ext_axi_wuser,
    input  logic                            s_ext_axi_wvalid,
    output logic                            s_ext_axi_wready,
    output logic [AXI_ID_WIDTH-1:0]         s_ext_axi_bid,
    output logic [2-1:0]                    s_ext_axi_bresp,
    output logic [AXI_USER_WIDTH-1:0]       s_ext_axi_buser,
    output logic                            s_ext_axi_bvalid,
    input  logic                            s_ext_axi_bready,
    input  logic [AXI_ID_WIDTH-1:0]         s_ext_axi_arid,
    input  logic [AXI_ADDR_WIDTH-1:0]       s_ext_axi_araddr,
    input  logic [8-1:0]                    s_ext_axi_arlen,
    input  logic [3-1:0]                    s_ext_axi_arsize,
    input  logic [2-1:0]                    s_ext_axi_arburst,
    input  logic                            s_ext_axi_arlock,
    input  logic [4-1:0]                    s_ext_axi_arcache,
    input  logic [3-1:0]                    s_ext_axi_arprot,
    input  logic [4-1:0]                    s_ext_axi_arqos,
    input  logic [4-1:0]                    s_ext_axi_arregion,
    input  logic [AXI_USER_WIDTH-1:0]       s_ext_axi_aruser,
    input  logic                            s_ext_axi_arvalid,
    output logic                            s_ext_axi_arready,
    output logic [AXI_ID_WIDTH-1:0]         s_ext_axi_rid,
    output logic [AXI_DATA_WIDTH-1:0]       s_ext_axi_rdata,
    output logic [2-1:0]                    s_ext_axi_rresp,
    output logic                            s_ext_axi_rlast,
    output logic [AXI_USER_WIDTH-1:0]       s_ext_axi_ruser,
    output logic                            s_ext_axi_rvalid,
    input  logic                            s_ext_axi_rready,
    // the client's register window (bridge obs_apb, 0x0009_0000, 4 KB)
    output logic                        o_obs_apb_psel,
    output logic                        o_obs_apb_penable,
    output logic [31:0]                 o_obs_apb_paddr,
    output logic                        o_obs_apb_pwrite,
    output logic [31:0]                 o_obs_apb_pwdata,
    output logic [3:0]                  o_obs_apb_pstrb,
    output logic [2:0]                  o_obs_apb_pprot,
    input  logic [31:0]                 i_obs_apb_prdata,
    input  logic                        i_obs_apb_pready,
    input  logic                        i_obs_apb_pslverr
);

    // =====================================================================
    // Soft reset: harness_csr pulses it; it takes down the controller, the
    // engines and the DFI delay lines, but not the UART, the config bridge or
    // harness_csr (the host must be able to complete the write that pulsed it
    // and read back why).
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
    // Config decode: 1 x 4 (controller APB, harness_csr AXIL, obs_apb APB,
    // chargen APB), gabbro's own generated bridge: see the module header.
    // =====================================================================
    logic         apb_psel, apb_penable, apb_pwrite, apb_pready, apb_pslverr;
    logic [31:0]  apb_paddr_full, apb_pwdata, apb_prdata;
    logic [3:0]   apb_pstrb;
    logic [2:0]   apb_pprot;

    logic         cg_psel, cg_penable, cg_pwrite, cg_pready, cg_pslverr;
    logic [31:0]  cg_paddr_full, cg_pwdata, cg_prdata;
    logic [3:0]   cg_pstrb;
    logic [2:0]   cg_pprot;

    // obs_apb: the EXT_AXI client's window, or answered here without one
    logic        obs_apb_PSEL, obs_apb_PENABLE, obs_apb_PWRITE;
    logic [31:0] obs_apb_PADDR, obs_apb_PWDATA;
    logic [3:0]  obs_apb_PSTRB;
    logic [2:0]  obs_apb_PPROT;

    assign o_obs_apb_psel    = EXT_AXI && obs_apb_PSEL;
    assign o_obs_apb_penable = EXT_AXI && obs_apb_PENABLE;
    assign o_obs_apb_paddr   = obs_apb_PADDR;
    assign o_obs_apb_pwrite  = obs_apb_PWRITE;
    assign o_obs_apb_pwdata  = obs_apb_PWDATA;
    assign o_obs_apb_pstrb   = obs_apb_PSTRB;
    assign o_obs_apb_pprot   = obs_apb_PPROT;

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

    // NOT unit_aresetn. The soft reset is itself a write through this bridge;
    // resetting the bridge under it drops that write's B and the host sees a
    // failed write (found by the sim gate; scoria_char_harness has the same
    // wiring, granite's harness keeps its bridge out of the soft reset).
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

        // The controller window (gabbro_csr).
        .gabbro_apb_PSEL   (apb_psel),    .gabbro_apb_PADDR  (apb_paddr_full),
        .gabbro_apb_PENABLE(apb_penable), .gabbro_apb_PWRITE (apb_pwrite),
        .gabbro_apb_PWDATA (apb_pwdata),  .gabbro_apb_PSTRB  (apb_pstrb),
        .gabbro_apb_PPROT  (apb_pprot),   .gabbro_apb_PRDATA (apb_prdata),
        .gabbro_apb_PREADY (apb_pready),  .gabbro_apb_PSLVERR(apb_pslverr),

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

        // The EXT_AXI client's window; tied off without a client.
        .obs_apb_PSEL     (obs_apb_PSEL),
        .obs_apb_PADDR    (obs_apb_PADDR),
        .obs_apb_PENABLE  (obs_apb_PENABLE),
        .obs_apb_PWRITE   (obs_apb_PWRITE),
        .obs_apb_PWDATA   (obs_apb_PWDATA),
        .obs_apb_PSTRB    (obs_apb_PSTRB),
        .obs_apb_PPROT    (obs_apb_PPROT),
        .obs_apb_PRDATA   (EXT_AXI ? i_obs_apb_prdata  : 32'h0),
        .obs_apb_PREADY   (EXT_AXI ? i_obs_apb_pready  : 1'b1),
        .obs_apb_PSLVERR  (EXT_AXI ? i_obs_apb_pslverr : 1'b0),

        .chargen_apb_PSEL   (cg_psel),    .chargen_apb_PADDR  (cg_paddr_full),
        .chargen_apb_PENABLE(cg_penable), .chargen_apb_PWRITE (cg_pwrite),
        .chargen_apb_PWDATA (cg_pwdata),  .chargen_apb_PSTRB  (cg_pstrb),
        .chargen_apb_PPROT  (cg_pprot),   .chargen_apb_PRDATA (cg_prdata),
        .chargen_apb_PREADY (cg_pready),  .chargen_apb_PSLVERR(cg_pslverr),

        // Sticky unmapped-access report -> LED 1 (see scoria_char_harness).
        .unmapped_irq   (w_unmapped_irq),
        .unmapped_addr  (w_unmapped_addr),
        .unmapped_count (w_unmapped_count),
        .unmapped_clear (w_soft_reset_pulse)
    );

    // =====================================================================
    // harness_csr -- board control, DFI tuning, PHY CSR indirection, perf
    // =====================================================================
    logic        w_perf_clear, w_perf_freeze;
    logic [3:0]  w_cmd_delay_sel, w_rddata_delay_sel;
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
    logic [AXI_DATA_WIDTH-1:0] w_rd_dbg_actual, w_rd_dbg_expected;
    logic        w_clear_stats_pulse, w_freeze_trace;
    logic        w_init_done;
    logic        w_timer_clear_pulse;
    logic        w_timer_done, w_timer_running, w_timer_pass;
    logic [63:0] w_timer_cycles;
    logic [63:0] w_timer_r_first, w_timer_r_last;
    logic [63:0] w_timer_w_first, w_timer_w_last;

    harness_csr #(
        .AW                (32),
        .DW                (32),
        .AXI_ID_WIDTH      (AXI_ID_WIDTH),
        // "DDR3", as scoria: the identity of the HARNESS. Which DDR3
        // controller sits behind it is the controller window's ID register
        // (gabbro_csr ID.module_id = 0xD3), which the host checks too.
        .BUILD_ID          (32'h4444_5233),
        .BUILD_VERSION     (1),
        .CFG_DFI_RATE      (DFI_RATE),
        .CFG_DRAM_BL       (DRAM_BL),
        .CFG_ROW_WIDTH     (ROW_WIDTH),
        .CFG_BANK_WIDTH    ($clog2(NUM_BANKS)),
        .CFG_AXI_DATA_W    (AXI_DATA_WIDTH),
        .CFG_DRAM_BEAT_W   (DRAM_BEAT_WIDTH),
        .CFG_DRAM_DEVICE_W (DRAM_DEVICE_WIDTH),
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
        .i_init_done         (w_init_done),
        .i_init_fail         (1'b0),       // gabbro_core reports no init failure
        .i_dbg_wr_ptr        (32'h0),      // no trace SRAM in this harness
        .i_dbg_overflow      (1'b0),
        .i_dbg_clear_busy    (1'b0),
        .i_crc_match         (w_gen_crc_match),

        // The characterization timer (below): the per-direction windows the
        // host's char profiles divide bytes by, as granite's harness has them.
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

        // CTRLR_CFG / CTRLR_CAP drive pumice-era controller ports; gabbro takes
        // its PHY timing, memtype and scheduler knobs from its own CSR block.
        .o_mem_variant       (),
        .o_t_phy_wrlat       (),
        .o_t_rddata_en       (),
        .o_rd_in_order       (),
        .o_cap_lookahead_max (),
        .o_cap_synth_mask    (),
        .o_cmd_delay         (w_cmd_delay_sel),
        .o_rddata_delay      (w_rddata_delay_sel),
        .o_phy_csr_adr       (o_phy_csr_adr),
        .o_phy_csr_we        (o_phy_csr_we),
        .o_phy_csr_dat_w     (o_phy_csr_dat_w),
        .i_phy_csr_dat_r     (i_phy_csr_dat_r)
    );

    // =====================================================================
    // The gabbro char macro: engines + APB shim + gabbro_top_geared
    // =====================================================================
    logic [DFI_ADDR_BUS_W-1:0]  w_c_dfi_address;
    logic [DFI_BANK_BUS_W-1:0]  w_c_dfi_bank;
    logic [DFI_CTRL_BUS_W-1:0]  w_c_dfi_cas_n, w_c_dfi_ras_n, w_c_dfi_we_n;
    logic [DFI_CS_BUS_W-1:0]    w_c_dfi_cs_n, w_c_dfi_cke, w_c_dfi_odt;
    logic [DFI_EN_WIDTH-1:0]    w_c_dfi_rddata_en;
    logic [DFI_DATA_WIDTH-1:0]  w_dfi_rddata_dly;

    gabbro_char_macro #(
        .AXI_ADDR_WIDTH    (AXI_ADDR_WIDTH),
        .AXI_DATA_WIDTH    (AXI_DATA_WIDTH),
        .AXI_ID_WIDTH      (AXI_ID_WIDTH),
        .AXI_USER_WIDTH    (AXI_USER_WIDTH),
        .NUM_RANKS         (NUM_RANKS),
        .NUM_BANKS         (NUM_BANKS),
        .ROW_WIDTH         (ROW_WIDTH),
        .COL_WIDTH         (COL_WIDTH),
        .DFI_RATE          (DFI_RATE),
        .DRAM_BEAT_WIDTH   (DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH (DRAM_DEVICE_WIDTH),
        .DRAM_BL           (DRAM_BL),
        .FIXED_TIMINGS     (FIXED_TIMINGS),
        .FIXED_T           (FIXED_T),
        .NARROW_EN         (NARROW_EN),
        .GABBRO_PERF_CNT   (GABBRO_PERF_CNT),
        .DUAL_ISSUE        (DUAL_ISSUE),
        .NUM_GEN           (NUM_GEN),
        .EXT_AXI           (EXT_AXI)
    ) u_macro (
        .mc_clk   (aclk),
        .mc_rst_n (unit_aresetn),
        .pclk     (aclk),
        .presetn  (unit_aresetn),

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

        .s_apb_PSEL   (apb_psel),
        .s_apb_PENABLE(apb_penable),
        .s_apb_PREADY (apb_pready),
        .s_apb_PADDR  (apb_paddr_full[11:0]),
        .s_apb_PWRITE (apb_pwrite),
        .s_apb_PWDATA (apb_pwdata),
        .s_apb_PSTRB  (apb_pstrb),
        .s_apb_PPROT  (apb_pprot),
        .s_apb_PRDATA (apb_prdata),
        .s_apb_PSLVERR(apb_pslverr),

        .init_done_o  (w_init_done),

        .dfi_address_o     (w_c_dfi_address),
        .dfi_bank_o        (w_c_dfi_bank),
        .dfi_cas_n_o       (w_c_dfi_cas_n),
        .dfi_ras_n_o       (w_c_dfi_ras_n),
        .dfi_we_n_o        (w_c_dfi_we_n),
        .dfi_cs_n_o        (w_c_dfi_cs_n),
        .dfi_cke_o         (w_c_dfi_cke),
        .dfi_odt_o         (w_c_dfi_odt),
        .dfi_reset_n_o     (o_dfi_reset_n),
        .dfi_wrdata_o      (o_dfi_wrdata),
        .dfi_wrdata_en_o   (o_dfi_wrdata_en),
        .dfi_wrdata_mask_o (o_dfi_wrdata_mask),
        .dfi_rddata_en_o   (w_c_dfi_rddata_en),
        .dfi_rddata_i      (w_dfi_rddata_dly),
        .dfi_rddata_valid_i(i_dfi_rddata_valid),
        .dfi_init_start_o  (),
        // The k7ddrphy has no init handshake: init starts at reset release.
        .dfi_init_complete_i (1'b1),

        .rd_dbg_valid    (w_rd_dbg_valid),
        .rd_dbg_ready    (1'b1),
        .rd_dbg_actual   (w_rd_dbg_actual),
        .rd_dbg_expected (w_rd_dbg_expected),
        .rd_dbg_mismatch (w_rd_dbg_mismatch),

        .perf_clear  (w_perf_clear),
        .perf_freeze (w_perf_freeze),
        .perf_wr_prod (w_perf_wr_prod), .perf_wr_bp    (w_perf_wr_bp),
        .perf_wr_starv(w_perf_wr_starv), .perf_wr_idle (w_perf_wr_idle),
        .perf_rd_prod (w_perf_rd_prod), .perf_rd_bp    (w_perf_rd_bp),
        .perf_rd_starv(w_perf_rd_starv), .perf_rd_idle (w_perf_rd_idle),
        .i_hist_metric       (w_obs_hist_metric),
        .i_hist_bin          (w_obs_hist_bin),
        .i_hist_stat         (w_obs_hist_stat),
        .perf_wr_hist_count  (w_wr_hist_count),
        .perf_wr_hist_total  (w_wr_hist_total),
        .perf_rd_hist_count  (w_rd_hist_count),
        .perf_rd_hist_total  (w_rd_hist_total),

        // the insertion point (EXT_AXI)
        .m_eng_axi_awid     (m_eng_axi_awid),
        .m_eng_axi_awaddr   (m_eng_axi_awaddr),
        .m_eng_axi_awlen    (m_eng_axi_awlen),
        .m_eng_axi_awsize   (m_eng_axi_awsize),
        .m_eng_axi_awburst  (m_eng_axi_awburst),
        .m_eng_axi_awlock   (m_eng_axi_awlock),
        .m_eng_axi_awcache  (m_eng_axi_awcache),
        .m_eng_axi_awprot   (m_eng_axi_awprot),
        .m_eng_axi_awqos    (m_eng_axi_awqos),
        .m_eng_axi_awregion (m_eng_axi_awregion),
        .m_eng_axi_awuser   (m_eng_axi_awuser),
        .m_eng_axi_awvalid  (m_eng_axi_awvalid),
        .m_eng_axi_awready  (m_eng_axi_awready),
        .m_eng_axi_wdata    (m_eng_axi_wdata),
        .m_eng_axi_wstrb    (m_eng_axi_wstrb),
        .m_eng_axi_wlast    (m_eng_axi_wlast),
        .m_eng_axi_wuser    (m_eng_axi_wuser),
        .m_eng_axi_wvalid   (m_eng_axi_wvalid),
        .m_eng_axi_wready   (m_eng_axi_wready),
        .m_eng_axi_bid      (m_eng_axi_bid),
        .m_eng_axi_bresp    (m_eng_axi_bresp),
        .m_eng_axi_buser    (m_eng_axi_buser),
        .m_eng_axi_bvalid   (m_eng_axi_bvalid),
        .m_eng_axi_bready   (m_eng_axi_bready),
        .m_eng_axi_arid     (m_eng_axi_arid),
        .m_eng_axi_araddr   (m_eng_axi_araddr),
        .m_eng_axi_arlen    (m_eng_axi_arlen),
        .m_eng_axi_arsize   (m_eng_axi_arsize),
        .m_eng_axi_arburst  (m_eng_axi_arburst),
        .m_eng_axi_arlock   (m_eng_axi_arlock),
        .m_eng_axi_arcache  (m_eng_axi_arcache),
        .m_eng_axi_arprot   (m_eng_axi_arprot),
        .m_eng_axi_arqos    (m_eng_axi_arqos),
        .m_eng_axi_arregion (m_eng_axi_arregion),
        .m_eng_axi_aruser   (m_eng_axi_aruser),
        .m_eng_axi_arvalid  (m_eng_axi_arvalid),
        .m_eng_axi_arready  (m_eng_axi_arready),
        .m_eng_axi_rid      (m_eng_axi_rid),
        .m_eng_axi_rdata    (m_eng_axi_rdata),
        .m_eng_axi_rresp    (m_eng_axi_rresp),
        .m_eng_axi_rlast    (m_eng_axi_rlast),
        .m_eng_axi_ruser    (m_eng_axi_ruser),
        .m_eng_axi_rvalid   (m_eng_axi_rvalid),
        .m_eng_axi_rready   (m_eng_axi_rready),
        .s_ext_axi_awid     (s_ext_axi_awid),
        .s_ext_axi_awaddr   (s_ext_axi_awaddr),
        .s_ext_axi_awlen    (s_ext_axi_awlen),
        .s_ext_axi_awsize   (s_ext_axi_awsize),
        .s_ext_axi_awburst  (s_ext_axi_awburst),
        .s_ext_axi_awlock   (s_ext_axi_awlock),
        .s_ext_axi_awcache  (s_ext_axi_awcache),
        .s_ext_axi_awprot   (s_ext_axi_awprot),
        .s_ext_axi_awqos    (s_ext_axi_awqos),
        .s_ext_axi_awregion (s_ext_axi_awregion),
        .s_ext_axi_awuser   (s_ext_axi_awuser),
        .s_ext_axi_awvalid  (s_ext_axi_awvalid),
        .s_ext_axi_awready  (s_ext_axi_awready),
        .s_ext_axi_wdata    (s_ext_axi_wdata),
        .s_ext_axi_wstrb    (s_ext_axi_wstrb),
        .s_ext_axi_wlast    (s_ext_axi_wlast),
        .s_ext_axi_wuser    (s_ext_axi_wuser),
        .s_ext_axi_wvalid   (s_ext_axi_wvalid),
        .s_ext_axi_wready   (s_ext_axi_wready),
        .s_ext_axi_bid      (s_ext_axi_bid),
        .s_ext_axi_bresp    (s_ext_axi_bresp),
        .s_ext_axi_buser    (s_ext_axi_buser),
        .s_ext_axi_bvalid   (s_ext_axi_bvalid),
        .s_ext_axi_bready   (s_ext_axi_bready),
        .s_ext_axi_arid     (s_ext_axi_arid),
        .s_ext_axi_araddr   (s_ext_axi_araddr),
        .s_ext_axi_arlen    (s_ext_axi_arlen),
        .s_ext_axi_arsize   (s_ext_axi_arsize),
        .s_ext_axi_arburst  (s_ext_axi_arburst),
        .s_ext_axi_arlock   (s_ext_axi_arlock),
        .s_ext_axi_arcache  (s_ext_axi_arcache),
        .s_ext_axi_arprot   (s_ext_axi_arprot),
        .s_ext_axi_arqos    (s_ext_axi_arqos),
        .s_ext_axi_arregion (s_ext_axi_arregion),
        .s_ext_axi_aruser   (s_ext_axi_aruser),
        .s_ext_axi_arvalid  (s_ext_axi_arvalid),
        .s_ext_axi_arready  (s_ext_axi_arready),
        .s_ext_axi_rid      (s_ext_axi_rid),
        .s_ext_axi_rdata    (s_ext_axi_rdata),
        .s_ext_axi_rresp    (s_ext_axi_rresp),
        .s_ext_axi_rlast    (s_ext_axi_rlast),
        .s_ext_axi_ruser    (s_ext_axi_ruser),
        .s_ext_axi_rvalid   (s_ext_axi_rvalid),
        .s_ext_axi_rready   (s_ext_axi_rready)
    );

    // =====================================================================
    // Command-side tuning delay. sel=0 is a passthrough. Carries the command,
    // CKE, ODT and rddata_en together; NOT the write path (wrdata_en /
    // wrdata), whose placement is t_phy_wrlat's and t_phy_wrdata's job.
    // =====================================================================
    dfi_cmd_delay #(
        .DFI_ADDR_BUS_W (DFI_ADDR_BUS_W),
        .DFI_BANK_BUS_W (DFI_BANK_BUS_W),
        .DFI_CTRL_BUS_W (DFI_CTRL_BUS_W),
        .DFI_CS_BUS_W   (DFI_CS_BUS_W),
        .DFI_RATE       (DFI_RATE),
        .MAX_DELAY      (CMD_MAX_DELAY)
    ) u_dfi_cmd_delay (
        .mc_clk      (aclk),
        .mc_rst_n    (unit_aresetn),
        .sel_i       (w_cmd_delay_sel[$clog2(CMD_MAX_DELAY+1)-1:0]),
        .i_address   (w_c_dfi_address),
        .i_bank      (w_c_dfi_bank),
        .i_cas_n     (w_c_dfi_cas_n),
        .i_ras_n     (w_c_dfi_ras_n),
        .i_we_n      (w_c_dfi_we_n),
        .i_cs_n      (w_c_dfi_cs_n),
        .i_cke       (w_c_dfi_cke),
        .i_odt       (w_c_dfi_odt),
        .i_rddata_en (w_c_dfi_rddata_en),
        .o_address   (o_dfi_address),
        .o_bank      (o_dfi_bank),
        .o_cas_n     (o_dfi_cas_n),
        .o_ras_n     (o_dfi_ras_n),
        .o_we_n      (o_dfi_we_n),
        .o_cs_n      (o_dfi_cs_n),
        .o_cke       (o_dfi_cke),
        .o_odt       (o_dfi_odt),
        .o_rddata_en (o_dfi_rddata_en)
    );

    // =====================================================================
    // Read-data tuning delay (sel=0 passthrough). On the k7ddrphy with
    // t_rddata_en = 0 the PHY's rddata_valid already marks its data (both
    // read_latency = 8 cycles after the command / enable), so the board point
    // is 0; the knob stays for bring-up, where a whole-cycle skew is found by
    // sweeping it.
    // =====================================================================
    dfi_rddata_delay #(
        .DFI_DATA_WIDTH (DFI_DATA_WIDTH),
        .MAX_DELAY      (RDDATA_MAX_DELAY)
    ) u_dfi_rddata_delay (
        .mc_clk   (aclk),
        .mc_rst_n (unit_aresetn),
        .sel_i    (w_rddata_delay_sel),
        .i_rddata (i_dfi_rddata),
        .o_rddata (w_dfi_rddata_dly)
    );

    // =====================================================================
    // Characterization timer -- granite_char_harness's block, unchanged, so
    // a gabbro window and a granite window are the same measurement. Free-
    // running cycle count from the first GO after TIMER_CTRL.clear until
    // every kicked direction is done; each direction stamps its own GO
    // (w/r_first) and DONE (w/r_last), and the host takes last - first per
    // direction (pumice_char.measure*). Without it the only window is the
    // bus meters', which includes the UART GO write and the last DONE poll.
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
    // Board status: 8 LEDs, read from across the room during bring-up.
    // =====================================================================
    logic [7:0] w_led_status;
    assign w_led_status = {
        w_gen_any_error | w_rd_dbg_mismatch | w_unmapped_irq,  // 7: wrong
        w_rd_dbg_mismatch,                    // 6: and it was read DATA
        w_gen_rd_done,                        // 5: read phase finished
        w_gen_wr_done,                        // 4: write phase finished
        w_gen_wr_started | w_gen_rd_started,  // 3: traffic running
        w_init_done,                          // 2: DDR3 init complete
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

    // Debug-only observability with no CSR port (the unmapped address /
    // count, the read-debug words) -- kept for an ILA, not read by the host.
    logic w_unused;
    assign w_unused = ^{w_unmapped_addr, w_unmapped_count, w_rd_dbg_valid,
                        w_rd_dbg_actual, w_rd_dbg_expected, w_obs_hist_bus_sel,
                        w_clear_stats_pulse, w_freeze_trace};

endmodule : gabbro_char_harness
