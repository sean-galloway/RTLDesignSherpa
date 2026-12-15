// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: ddr2_char_harness
// Purpose: Internal integration for the DDR2/LPDDR2 characterization harness.
//
// Instantiates:
//   - uart_axil_bridge                 (host interface)
//   - bridge_ddr2_char_axil            (1->5 generated bridge)
//   - harness_csr                      (ctrl / status / timer / engine cfg)
//   - dfi_mon_ram                      (placeholder AXIL SRAM)
//   - debug_sram                       (64b MonBus/DFI trace ring)
//   - ddr2_char_macro                  (WR pattern-gen + RD CRC-check + DDR2 controller top)
//   - characterization timer           (small inline block)
//   - led_status_driver, seven_seg     (Nexys A7 board display)
//
// The FPGA pin-level top (ddr2_char_top.sv) wraps this with I/O pads
// and clock synthesis, then attaches the a7ddrphy to this harness's
// exposed DFI signals.

`timescale 1ns / 1ps

`include "reset_defs.svh"

module ddr2_char_harness
    import pumice_pkg::*;
    import mc_common_pkg::*;  // memtype_e family encodings (Vivado: pumice_pkg's export is not honored)
    import mem_char_pkg::*;   // mem_variant_e, from harness_csr
#(
    // DV-only command-history scoreboards (off by default). CMD_HISTORY_EN arms
    // both the scheduler-side instance and the DFI-WIRE one; HIST_T_*_CORE are
    // the wire instance's windows. Threaded from the TB so the board gate can
    // watch spacing at the pins -- where TASK-007's defects lived, and where
    // the scheduler-side checker is structurally blind.
    parameter int CMD_HISTORY_EN  = 0,
    parameter int SCHED_CORE      = 1,    // pumice pick core: 1 = BANK_PICK, 0 = FRFCFS
    parameter bit HEAD_REC_STORE  = (SCHED_CORE == 1),  // pumice TASK-063: the head-record CAM store (pumice_core; forces BANK_PICK)
    parameter bit HEAD_REC_EXACT  = 1'b0,  // pumice TASK-063: exact (1) or lagged (0) records on the pooled store
    parameter int CAM_LOOKUP      = 1,     // pumice TASK-063: CAM lookup mask (mc_common_pkg MC_LU_*), read with the store on
    parameter int BANK_CAM_DEPTH  = 0,     // memory-controllers MC-034: > 0 = the per-bank CAM store (needs BANK_PICK)
    parameter bit CLOSE_ON_DRAIN  = 1'b1, // pumice: last same-row column carries auto-precharge (TASK-044; 0 = the BUG-027-era A/B)
    parameter bit DUAL_ISSUE      = 1'b1, // pumice: the scheduler's row lane (TASK-047); the FPGA SKU since 2026-11-27
    parameter int WR_CAM_DEPTH    = 16,   // pumice: CAM / store entries per direction (the pool; 16 since 2026-11-30, memory-controllers MC-031; MC-015 sized it)
    parameter int N_SRAM_SLOTS    = WR_CAM_DEPTH, // pumice: record store write-data slots (memory-controllers MC-043; records and data slots are separate sizes)
    // pumice FPGA SKU knobs (memory-controllers MC-006): combiners, snarf
    // forward, narrow pack. Default on (research configuration); the board
    // top sets all four off under PUMICE_FPGA_SKU, the sim under CHAR_FPGA_SKU.
    parameter bit WR_MERGE_EN     = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; PUMICE_RESEARCH_CFG=1 builds the research value (1)
    parameter bit RD_MERGE_EN     = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; PUMICE_RESEARCH_CFG=1 builds the research value (1)
    parameter bit HAS_SNARF       = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; PUMICE_RESEARCH_CFG=1 builds the research value (1)
    parameter bit NARROW_EN       = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; PUMICE_RESEARCH_CFG=1 builds the research value (1)
    parameter bit RUNTIME_PICK_MODES = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; PUMICE_RESEARCH_CFG=1 builds the research value (1)
    parameter bit HAS_LPDDR2     = 1'b1, // LPDDR2 training plane built (0 = DDR2-only build)
    parameter int NUM_GEN         = 4,    // injectors per direction in char_gen_unit (<= NUM_BANKS); the top sets it (CHAR_NUM_GEN build knob, TASK-043)
    parameter int HIST_T_RFC_CORE = 0,
    parameter int HIST_T_RTW_CORE = 0,
    parameter int HIST_T_WTR_CORE = 0,
    parameter int FPGA_CLK_HZ        = 100_000_000,
    parameter int UART_BAUD          = 115_200,
    parameter int LED_UPDATE_HZ      = 200,
    parameter int SEVEN_SEG_REFRESH  = 1_000,

    // SRAM sizing
    parameter int DEBUG_SRAM_WORDS   = 512,      // trace buffer unused on this build;
                                                 // shrunk 32768->512 (was 44K LUTRAM /
                                                 // 2.4x over the 100T's distributed-RAM
                                                 // sites, blocking place_design). MEM_DEPTH
                                                 // = 256 x 64b now — negligible LUTRAM.
    parameter int DFI_MON_RAM_WORDS  = 512,      // 2 KB @ 32b

    // AXI4 sizing (matches ddr2_char_macro defaults)
    parameter int AXI_ADDR_WIDTH     = 32,
    parameter int AXI_DATA_WIDTH     = 64,
    // AXI_ID_WIDTH must be 8 (pattern-gen engines slice cfg_axi_id[7:0]
    // for their internal ID-picker LFSR; narrower IW triggers a part-
    // select error at Vivado elaboration).
    parameter int AXI_ID_WIDTH       = 8,
    parameter int AXI_USER_WIDTH     = 8,
    parameter int AXI_STRB_WIDTH     = AXI_DATA_WIDTH / 8,

    // Controller sizing
    // ROW_WIDTH = DDR2 chip row-address bits (Nexys A7 MT47H64M16 = 13, A0-A12).
    // Propagated to ddr2_char_macro -> pumice_top and to the DFI/PHY
    // address width in ddr2_char_top (sizes ddram_a).
    parameter int ROW_WIDTH          = 13,
    parameter int APB_ADDR_WIDTH     = 12,
    parameter int APB_DATA_WIDTH     = 32,
    parameter int APB_STRB_WIDTH     = APB_DATA_WIDTH / 8,
    parameter int APB_PROT_WIDTH     = 3,

    // Engine cfg widths
    parameter int STRIDE_WIDTH       = 24,
    parameter int TXN_COUNT_WIDTH    = 16,
    parameter int BURST_LEN_WIDTH    = 8,

    // DFI sizing. TASK-GEAR: the DFI data width is DFI_RATE * DRAM_BEAT_WIDTH
    // (NOT * AXI_DATA_WIDTH) — with DRAM_BEAT_WIDTH < AXI (GEAR>1) the DFI is
    // narrower than the host bus. DRAM_BEAT_WIDTH defaults to AXI (GEAR=1);
    // ddr2_char_top overrides to 32 for the x16 a7ddrphy (AXI=64, rate=4).
    parameter int DRAM_BEAT_WIDTH     = AXI_DATA_WIDTH,
    parameter int DRAM_DEVICE_WIDTH   = DRAM_BEAT_WIDTH,  // physical DRAM x-width (x16=>16)
    parameter int DFI_RATE            = 2,
    // JEDEC burst length CEILING (device beats). The ACTIVE burst length is a
    // CONFIG WRITE, not this parameter: DFI_PHASE.bl feeds pumice_core, which
    // derives n_subcmd / sub_col_stride / sub_phase_stride at runtime and clamps
    // them to the compile MAX (pumice_core.sv:206-215). MR0 is likewise a CSR.
    // This parameter only sizes that ceiling, plus BURST_WORDS/BL_WORDS -- the
    // DFI capture-window width -- which is the one piece of the burst geometry
    // that is NOT yet runtime. At both geometries built so far (BL4/rate2 and
    // BL8/rate4) BURST_WORDS elaborates to 1, so it has never actually bound;
    // it would only bind if the host programmed a bl needing a wider window.
    // Threaded from ddr2_char_top rather than inherited from the
    // ddr2_char_macro default so the ceiling is at least visible at the top.
    parameter int DRAM_BL             = 4,
    // Bumped whenever a functional change ships. Readable at 0x1EC so a host
    // can tell WHICH build is on the board, not merely that it is a DDR2 one.
    parameter int BUILD_VERSION       = 1,
    // Legal-AxLEN quantum forwarded to the engines (= AXI beats per DRAM burst).
    // 1 = unconstrained (default); ddr2_char_top sets the board value.
    parameter int BURST_LEN_MULTIPLE  = 1,
    // Bus widths are phase-packed: width = per-phase-width * DFI_RATE. These
    // must track DFI_RATE (were hardcoded at the rate-2 values).
    parameter int DFI_ADDR_BUS_W      = ROW_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W      = 3 * DFI_RATE,
    parameter int DFI_CTRL_BUS_W      = DFI_RATE,
    parameter int DFI_CS_BUS_W        = DFI_RATE,
    parameter int DFI_DATA_WIDTH      = DFI_RATE * DRAM_BEAT_WIDTH,
    parameter int DFI_STRB_WIDTH      = DFI_DATA_WIDTH / 8,
    // Max runtime-selectable DFI command-bus delay (sys-cycles). The ACTUAL
    // delay is set at runtime via the DFI_TUNING.cmd_delay CSR (real-time
    // tuning, no rebuild) to align the WR command with write data for the
    // a7ddrphy's write_latency=0. See dfi_cmd_delay.
    parameter int CMD_MAX_DELAY       = 8,
    // Reads in flight through pumice_rd_return_ring. Sustained read rate is
    // bounded by RD_RET_DEPTH / (ticket alloc -> R drain), and this board's
    // PHY read latency is long enough for that to bind: with the read intake
    // fixed (pumice BUG-011 (was PUMICE-025)) reads sit at 78.5% of peak while writes reach 95%.
    parameter int RD_RET_DEPTH        = 32,
    parameter int AGG_DEPTH           = 0,    // MC-044 aggregation CAM entries per direction (0 = not built)
    parameter bit RD_ISS_PIPE         = 1'b0, // MC-048 registered read head-record lookup (0 = c31)
    parameter bit RD_PER_ID      = !HAS_SNARF, // read return released in order per AXI id (mc_axi4_plane; pumice TASK-063, the default since round 7). Needs HAS_SNARF = 0, so the research configuration (snarf) keeps the AR-order ring
    parameter bit RD_RET_BYPASS  = 1'b0,  // mc_rd_return_ring RET_BYPASS (pumice TASK-063 round 6; granite / gabbro run 1)
    parameter bit RD_RET_FALLTHRU = 1'b0, // mc_rd_return_ring RET_FALLTHRU (needs RD_RET_BYPASS)
    // Reader debug stream depth. 0 = NOT BUILT, which is the normal build:
    // the stream costs a FIFO and a pair of DW-wide buses and nothing reads it
    // on a production bitstream. Set > 0 for the ILA build, where
    // rd_dbg_mismatch is the only signal that can TRIGGER on the pumice BUG-014 (was PUMICE-037)
    // corruption at the moment it happens -- a free-running capture at a ~15%
    // beat error rate is a lottery, and one that tells you nothing about which
    // address lost.
    parameter int RD_DBG_FIFO_DEPTH  = 0
) (
    // Clock / reset (aclk = mc_clk = pclk = 100 MHz on the Nexys A7 board)
    input  logic                        aclk,
    input  logic                        aresetn,

    // UART pins (from FTDI on Nexys A7)
    input  logic                        i_uart_rx,
    output logic                        o_uart_tx,

    // Board LEDs / 7-seg (pinned out at top)
    output logic [15:0]                 o_led,
    output logic [7:0]                  o_seven_seg_an,
    output logic [6:0]                  o_seven_seg_seg,
    output logic                        o_seven_seg_dp,

    // DFI slave signals (routed to external a7ddrphy at top)
    output logic [DFI_ADDR_BUS_W-1:0]   o_dfi_address,
    output logic [DFI_BANK_BUS_W-1:0]   o_dfi_bank,
    output logic [DFI_CTRL_BUS_W-1:0]   o_dfi_cas_n,
    output logic [DFI_CTRL_BUS_W-1:0]   o_dfi_ras_n,
    output logic [DFI_CTRL_BUS_W-1:0]   o_dfi_we_n,
    output logic [DFI_CS_BUS_W-1:0]     o_dfi_cs_n,
    output logic [DFI_CS_BUS_W-1:0]     o_dfi_cke,
    output logic [DFI_CS_BUS_W-1:0]     o_dfi_odt,
    output logic [DFI_DATA_WIDTH-1:0]   o_dfi_wrdata,
    output logic [DFI_STRB_WIDTH-1:0]   o_dfi_wrdata_mask,
    output logic [DFI_RATE-1:0]         o_dfi_wrdata_en,
    output logic [DFI_RATE-1:0]         o_dfi_rddata_en,
    input  logic [DFI_DATA_WIDTH-1:0]   i_dfi_rddata,
    input  logic [DFI_RATE-1:0]         i_dfi_rddata_valid,
    output logic [DFI_CS_BUS_W-1:0]     o_dfi_dram_clk_disable,
    output logic                        o_dfi_init_start,
    input  logic                        i_dfi_init_complete,
    output logic                        o_dfi_ctrlupd_req,
    input  logic                        i_dfi_ctrlupd_ack,
    input  logic                        i_dfi_phyupd_req,
    output logic                        o_dfi_phyupd_ack,
    input  logic [1:0]                  i_dfi_phyupd_type,

    // a7ddrphy calibration CSR bus (from harness_csr; firmware leveling)
    output logic [9:0]                  o_phy_csr_adr,
    output logic                        o_phy_csr_we,
    output logic [31:0]                 o_phy_csr_dat_w,
    input  logic [31:0]                 i_phy_csr_dat_r
);

    // Baud divisor for uart_axil_bridge
    localparam int CLKS_PER_BIT = FPGA_CLK_HZ / UART_BAUD;

    // =========================================================================
    // Reset synchroniser for aresetn (async assert, sync deassert)
    // =========================================================================
    (* ASYNC_REG = "TRUE" *) logic r_rst_meta, r_rst_sync;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_rst_meta <= 1'b0;
            r_rst_sync <= 1'b0;
        end else begin
            r_rst_meta <= 1'b1;
            r_rst_sync <= r_rst_meta;
        end
    )

    logic unit_aresetn;
    assign unit_aresetn = r_rst_sync;

    // =========================================================================
    // UART <-> AXIL bridge
    // =========================================================================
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
        .aresetn  (unit_aresetn),
        .i_uart_rx(i_uart_rx),
        .o_uart_tx(o_uart_tx),

        .m_axil_awaddr (uart_awaddr),
        .m_axil_awprot (uart_awprot),
        .m_axil_awvalid(uart_awvalid),
        .m_axil_awready(uart_awready),
        .m_axil_wdata  (uart_wdata),
        .m_axil_wstrb  (uart_wstrb),
        .m_axil_wvalid (uart_wvalid),
        .m_axil_wready (uart_wready),
        .m_axil_bresp  (uart_bresp),
        .m_axil_bvalid (uart_bvalid),
        .m_axil_bready (uart_bready),
        .m_axil_araddr (uart_araddr),
        .m_axil_arprot (uart_arprot),
        .m_axil_arvalid(uart_arvalid),
        .m_axil_arready(uart_arready),
        .m_axil_rdata  (uart_rdata),
        .m_axil_rresp  (uart_rresp),
        .m_axil_rvalid (uart_rvalid),
        .m_axil_rready (uart_rready)
    );

    // =========================================================================
    // Slave-side signal declarations for each bridge output
    // =========================================================================
    // Slave 0 (ddr2_apb) — APB directly
    logic         apb_psel, apb_penable, apb_pwrite;
    logic [31:0]  apb_paddr_full;
    logic [31:0]  apb_pwdata, apb_prdata;
    logic [3:0]   apb_pstrb;
    logic [2:0]   apb_pprot;
    logic         apb_pready, apb_pslverr;

    // Slave 1 (harness_csr) — AXIL 32b
    logic [31:0] s1_awaddr, s1_wdata, s1_araddr, s1_rdata;
    logic [3:0]  s1_wstrb;
    logic [2:0]  s1_awprot, s1_arprot;
    logic [1:0]  s1_bresp, s1_rresp;
    logic s1_awvalid, s1_awready, s1_wvalid, s1_wready, s1_bvalid, s1_bready;
    logic s1_arvalid, s1_arready, s1_rvalid, s1_rready;

    // Slave 2 (debug_sram) — AXIL 64b
    logic [31:0] s2_awaddr, s2_araddr;
    logic [63:0] s2_wdata, s2_rdata;
    logic [7:0]  s2_wstrb;
    logic [2:0]  s2_awprot, s2_arprot;
    logic [1:0]  s2_bresp, s2_rresp;
    logic s2_awvalid, s2_awready, s2_wvalid, s2_wready, s2_bvalid, s2_bready;
    logic s2_arvalid, s2_arready, s2_rvalid, s2_rready;

    // Slave 3 (dfi_mon_ram) — AXIL 32b
    logic [31:0] s3_awaddr, s3_wdata, s3_araddr, s3_rdata;
    logic [3:0]  s3_wstrb;
    logic [2:0]  s3_awprot, s3_arprot;
    logic [1:0]  s3_bresp, s3_rresp;
    logic s3_awvalid, s3_awready, s3_wvalid, s3_wready, s3_bvalid, s3_bready;
    logic s3_arvalid, s3_arready, s3_rvalid, s3_rready;

    // Slave 4 (obs_apb) — APB 32b, EXPANSION SLOT, currently UNUSED.
    //
    // Reserved at 0x00090000 for axi4_intf_master_observer's obs_regs block
    // ([[pumice TASK-025 (was PUMICE-016)]]), whose APB slave has a 12-bit PADDR — so the bridge's
    // 4 KB window is exactly its size. Wiring the slot now means adopting the
    // observer is an instantiation, not a bridge regen on the DDR2 critical
    // path.
    //
    // It MUST be terminated, not left dangling: the bridge drives PSEL/PENABLE
    // at it on any access to 0x90000, and with PREADY tied low the host UART
    // transaction never completes and the bus wedges. So answer immediately
    // with zero data and no error -- a read of an empty slot returns 0 rather
    // than hanging the board.
    logic        obs_apb_PSEL, obs_apb_PENABLE, obs_apb_PWRITE;
    logic [31:0] obs_apb_PADDR, obs_apb_PWDATA;
    logic [3:0]  obs_apb_PSTRB;
    logic [2:0]  obs_apb_PPROT;

    // Slave 5 (chargen_apb) — APB 32b at 0x000A0000, the generator config
    // block. Routed straight into ddr2_char_macro, which owns chargen_regs and
    // the sixteen pattern generators behind it. Unlike obs_apb this slot is
    // live, so PREADY comes back from the block rather than from a tie-off.
    logic        chargen_apb_PSEL, chargen_apb_PENABLE, chargen_apb_PWRITE;
    logic [31:0] chargen_apb_PADDR, chargen_apb_PWDATA;
    logic [3:0]  chargen_apb_PSTRB;
    logic [2:0]  chargen_apb_PPROT;
    logic [31:0] chargen_apb_PRDATA;
    logic        chargen_apb_PREADY, chargen_apb_PSLVERR;

    // =========================================================================
    // Generated 1 -> 6 bridge
    // =========================================================================
    bridge_ddr2_char_axil u_bridge (
        .aclk    (aclk),
        .aresetn (unit_aresetn),

        // Host (AXIL 32b, RW)
        .host_axi_awaddr  (uart_awaddr),
        .host_axi_awprot  (uart_awprot),
        .host_axi_awvalid (uart_awvalid),
        .host_axi_awready (uart_awready),
        .host_axi_wdata   (uart_wdata),
        .host_axi_wstrb   (uart_wstrb),
        .host_axi_wvalid  (uart_wvalid),
        .host_axi_wready  (uart_wready),
        .host_axi_bresp   (uart_bresp),
        .host_axi_bvalid  (uart_bvalid),
        .host_axi_bready  (uart_bready),
        .host_axi_araddr  (uart_araddr),
        .host_axi_arprot  (uart_arprot),
        .host_axi_arvalid (uart_arvalid),
        .host_axi_arready (uart_arready),
        .host_axi_rdata   (uart_rdata),
        .host_axi_rresp   (uart_rresp),
        .host_axi_rvalid  (uart_rvalid),
        .host_axi_rready  (uart_rready),

        // Slave 0: ddr2_apb (APB)
        .ddr2_apb_PSEL    (apb_psel),
        .ddr2_apb_PADDR   (apb_paddr_full),
        .ddr2_apb_PENABLE (apb_penable),
        .ddr2_apb_PWRITE  (apb_pwrite),
        .ddr2_apb_PWDATA  (apb_pwdata),
        .ddr2_apb_PSTRB   (apb_pstrb),
        .ddr2_apb_PPROT   (apb_pprot),
        .ddr2_apb_PRDATA  (apb_prdata),
        .ddr2_apb_PREADY  (apb_pready),
        .ddr2_apb_PSLVERR (apb_pslverr),

        // Slave 1: harness_csr
        .harness_csr_axi_awaddr  (s1_awaddr),
        .harness_csr_axi_awprot  (s1_awprot),
        .harness_csr_axi_awvalid (s1_awvalid),
        .harness_csr_axi_awready (s1_awready),
        .harness_csr_axi_wdata   (s1_wdata),
        .harness_csr_axi_wstrb   (s1_wstrb),
        .harness_csr_axi_wvalid  (s1_wvalid),
        .harness_csr_axi_wready  (s1_wready),
        .harness_csr_axi_bresp   (s1_bresp),
        .harness_csr_axi_bvalid  (s1_bvalid),
        .harness_csr_axi_bready  (s1_bready),
        .harness_csr_axi_araddr  (s1_araddr),
        .harness_csr_axi_arprot  (s1_arprot),
        .harness_csr_axi_arvalid (s1_arvalid),
        .harness_csr_axi_arready (s1_arready),
        .harness_csr_axi_rdata   (s1_rdata),
        .harness_csr_axi_rresp   (s1_rresp),
        .harness_csr_axi_rvalid  (s1_rvalid),
        .harness_csr_axi_rready  (s1_rready),

        // Slave 2: debug_sram (64b)
        .debug_sram_axi_awaddr  (s2_awaddr),
        .debug_sram_axi_awprot  (s2_awprot),
        .debug_sram_axi_awvalid (s2_awvalid),
        .debug_sram_axi_awready (s2_awready),
        .debug_sram_axi_wdata   (s2_wdata),
        .debug_sram_axi_wstrb   (s2_wstrb),
        .debug_sram_axi_wvalid  (s2_wvalid),
        .debug_sram_axi_wready  (s2_wready),
        .debug_sram_axi_bresp   (s2_bresp),
        .debug_sram_axi_bvalid  (s2_bvalid),
        .debug_sram_axi_bready  (s2_bready),
        .debug_sram_axi_araddr  (s2_araddr),
        .debug_sram_axi_arprot  (s2_arprot),
        .debug_sram_axi_arvalid (s2_arvalid),
        .debug_sram_axi_arready (s2_arready),
        .debug_sram_axi_rdata   (s2_rdata),
        .debug_sram_axi_rresp   (s2_rresp),
        .debug_sram_axi_rvalid  (s2_rvalid),
        .debug_sram_axi_rready  (s2_rready),

        // Slave 3: dfi_mon_ram
        .dfi_mon_ram_axi_awaddr  (s3_awaddr),
        .dfi_mon_ram_axi_awprot  (s3_awprot),
        .dfi_mon_ram_axi_awvalid (s3_awvalid),
        .dfi_mon_ram_axi_awready (s3_awready),
        .dfi_mon_ram_axi_wdata   (s3_wdata),
        .dfi_mon_ram_axi_wstrb   (s3_wstrb),
        .dfi_mon_ram_axi_wvalid  (s3_wvalid),
        .dfi_mon_ram_axi_wready  (s3_wready),
        .dfi_mon_ram_axi_bresp   (s3_bresp),
        .dfi_mon_ram_axi_bvalid  (s3_bvalid),
        .dfi_mon_ram_axi_bready  (s3_bready),
        .dfi_mon_ram_axi_araddr  (s3_araddr),
        .dfi_mon_ram_axi_arprot  (s3_arprot),
        .dfi_mon_ram_axi_arvalid (s3_arvalid),
        .dfi_mon_ram_axi_arready (s3_arready),
        .dfi_mon_ram_axi_rdata   (s3_rdata),
        .dfi_mon_ram_axi_rresp   (s3_rresp),
        .dfi_mon_ram_axi_rvalid  (s3_rvalid),
        .dfi_mon_ram_axi_rready  (s3_rready),

        // Slave 4: obs_apb (APB) — expansion slot, terminated below
        .obs_apb_PSEL     (obs_apb_PSEL),
        .obs_apb_PADDR    (obs_apb_PADDR),
        .obs_apb_PENABLE  (obs_apb_PENABLE),
        .obs_apb_PWRITE   (obs_apb_PWRITE),
        .obs_apb_PWDATA   (obs_apb_PWDATA),
        .obs_apb_PSTRB    (obs_apb_PSTRB),
        .obs_apb_PPROT    (obs_apb_PPROT),
        .obs_apb_PRDATA   (32'h0),
        .obs_apb_PREADY   (1'b1),
        .obs_apb_PSLVERR  (1'b0),

        // Slave 5: chargen_apb (APB) — reserved slot, terminated below
        .chargen_apb_PSEL     (chargen_apb_PSEL),
        .chargen_apb_PADDR    (chargen_apb_PADDR),
        .chargen_apb_PENABLE  (chargen_apb_PENABLE),
        .chargen_apb_PWRITE   (chargen_apb_PWRITE),
        .chargen_apb_PWDATA   (chargen_apb_PWDATA),
        .chargen_apb_PSTRB    (chargen_apb_PSTRB),
        .chargen_apb_PPROT    (chargen_apb_PPROT),
        .chargen_apb_PRDATA   (chargen_apb_PRDATA),
        .chargen_apb_PREADY   (chargen_apb_PREADY),
        .chargen_apb_PSLVERR  (chargen_apb_PSLVERR)
    );

    // =========================================================================
    // harness_csr — all engine cfg fanout lives here
    // =========================================================================
    logic         w_start_wr_pulse, w_start_rd_pulse;
    logic         w_clear_stats_pulse, w_freeze_trace, w_soft_reset_pulse;
    logic         w_wr_done, w_rd_done;
    logic         w_wr_error, w_rd_error;
    logic         w_init_done, w_init_fail;
    logic [31:0]  w_dbg_wr_ptr;
    logic         w_dbg_overflow, w_dbg_clear_busy;

    // Run-level aggregates out of ddr2_char_macro. Per-generator CRCs, mismatch
    // counts and error flags are read from chargen_regs by the host; what the
    // harness needs is one integrity bit and one error bit.
    logic         w_gen_any_error, w_gen_crc_match;

    logic         w_timer_clear_pulse;
    logic [31:0]  w_timer_expected_beats;
    logic         w_timer_done, w_timer_running, w_timer_pass;
    logic [63:0]  w_timer_cycles;
    logic [63:0]  w_timer_r_first, w_timer_r_last;
    logic [63:0]  w_timer_w_first, w_timer_w_last;

    logic [15:0]  w_rd_resp_delay_cyc, w_wr_resp_delay_cyc;

    // Perf observability wires (harness_csr <-> ddr2_char_macro)
    logic         w_perf_clear, w_perf_freeze;
    logic [31:0]  w_obs_rd_prod, w_obs_rd_bp, w_obs_rd_starv, w_obs_rd_idle;
    logic [31:0]  w_obs_wr_prod, w_obs_wr_bp, w_obs_wr_starv, w_obs_wr_idle;
    logic         w_obs_hist_metric, w_obs_hist_bus_sel;
    logic [3:0]   w_obs_hist_bin;
    logic [2:0]   w_obs_hist_stat;
    logic [31:0]  w_obs_rd_hist_count, w_obs_rd_hist_total;
    logic [31:0]  w_obs_wr_hist_count, w_obs_wr_hist_total;

    // harness_csr speaks the framework's generation-neutral mem_variant_e; the
    // controller speaks the FAMILY memtype_e (mc_common_pkg, common-ip doc 01):
    // DDR2 vs LPDDR2 are no longer one bit apart (MEMTYPE_LPDDR2 = 3'b100), so
    // the legacy 1-bit cast is an explicit mapping. This is the single place
    // the DDR2 generation is named -- see mem_char_pkg's header.
    mem_variant_e w_mem_variant;
    memtype_e     w_memtype;
    always_comb w_memtype = (w_mem_variant == MEMVARIANT_LP) ? MEMTYPE_LPDDR2
                                                             : MEMTYPE_DDR2;
    logic [7:0]   w_t_phy_wrlat, w_t_rddata_en;
    logic         w_rd_in_order;
    logic [3:0]   w_cap_lookahead_max, w_cap_synth_mask;
    logic [3:0]   w_cmd_delay_sel;   // DFI_TUNING.cmd_delay (runtime, from CSR)
    logic [3:0]   w_rddata_delay_sel;// DFI_TUNING.rddata_delay (runtime, from CSR)
    (* mark_debug = "true" *) logic [DFI_DATA_WIDTH-1:0] w_dfi_rddata_dly; // PHY rddata realigned to valid (ILA-probed vs raw + valid)


    harness_csr #(
        .AW              (32),
        .DW              (32),
        .AXI_ID_WIDTH    (AXI_ID_WIDTH),
        .STRIDE_WIDTH    (STRIDE_WIDTH),
        .TXN_COUNT_WIDTH (TXN_COUNT_WIDTH),
        .BURST_LEN_WIDTH (BURST_LEN_WIDTH),

        // Build identity, readable at 0x1EC/0x1F0/0x1F4. Driven from THIS
        // module's parameters so what the host reads is what was compiled --
        // the value cannot drift from the hardware describing it.
        .BUILD_VERSION     (BUILD_VERSION),
        .CFG_CLK_HZ        (FPGA_CLK_HZ),
        .CFG_DFI_RATE      (DFI_RATE),
        .CFG_DRAM_BL       (DRAM_BL),
        .CFG_ROW_WIDTH     (ROW_WIDTH),
        .CFG_BANK_WIDTH    (DFI_BANK_BUS_W),
        .CFG_AXI_DATA_W    (AXI_DATA_WIDTH),
        .CFG_DRAM_BEAT_W   (DRAM_BEAT_WIDTH),
        .CFG_DRAM_DEVICE_W (DRAM_DEVICE_WIDTH)
    ) u_harness_csr (
        .aclk    (aclk),
        .aresetn (unit_aresetn),

        // AXIL slave
        .s_awaddr  (s1_awaddr),  .s_awprot (s1_awprot),
        .s_awvalid (s1_awvalid), .s_awready(s1_awready),
        .s_wdata   (s1_wdata),   .s_wstrb  (s1_wstrb),
        .s_wvalid  (s1_wvalid),  .s_wready (s1_wready),
        .s_bresp   (s1_bresp),   .s_bvalid (s1_bvalid),  .s_bready (s1_bready),
        .s_araddr  (s1_araddr),  .s_arprot (s1_arprot),
        .s_arvalid (s1_arvalid), .s_arready(s1_arready),
        .s_rdata   (s1_rdata),   .s_rresp  (s1_rresp),
        .s_rvalid  (s1_rvalid),  .s_rready (s1_rready),

        // Ctrl outputs
        // No start pulses: launch is chargen_regs.GO inside the macro, and
        // the macro reports back through gen_wr_started / gen_rd_started.
        .o_clear_stats_pulse (w_clear_stats_pulse),
        .o_freeze_trace      (w_freeze_trace),
        .o_soft_reset_pulse  (w_soft_reset_pulse),

        // Status
        .i_wr_done         (w_wr_done),
        .i_rd_done         (w_rd_done),
        .i_wr_error        (w_wr_error),
        .i_rd_error        (w_rd_error),
        .i_init_done       (w_init_done),
        .i_init_fail       (w_init_fail),
        .i_dbg_wr_ptr      (w_dbg_wr_ptr),
        .i_dbg_overflow    (w_dbg_overflow),
        .i_dbg_clear_busy  (w_dbg_clear_busy),

        .i_crc_match       (w_gen_crc_match),

        // Timer
        .o_timer_clear_pulse    (w_timer_clear_pulse),
        .o_timer_expected_beats (w_timer_expected_beats),
        .i_timer_done           (w_timer_done),
        .i_timer_running        (w_timer_running),
        .i_timer_pass           (w_timer_pass),
        .i_timer_cycles         (w_timer_cycles),
        .i_timer_r_first        (w_timer_r_first),
        .i_timer_r_last         (w_timer_r_last),
        .i_timer_w_first        (w_timer_w_first),
        .i_timer_w_last         (w_timer_w_last),

        // Response-delay knobs (currently unused — placeholder for future
        // axi_response_delay blocks on the DFI slave path).
        .o_rd_resp_delay_cyc (w_rd_resp_delay_cyc),
        .o_wr_resp_delay_cyc (w_wr_resp_delay_cyc),

        // Perf observability -- to/from ddr2_char_macro
        .o_perf_clear         (w_perf_clear),
        .o_perf_freeze        (w_perf_freeze),
        .i_obs_rd_prod        (w_obs_rd_prod),
        .i_obs_rd_bp          (w_obs_rd_bp),
        .i_obs_rd_starv       (w_obs_rd_starv),
        .i_obs_rd_idle        (w_obs_rd_idle),
        .i_obs_wr_prod        (w_obs_wr_prod),
        .i_obs_wr_bp          (w_obs_wr_bp),
        .i_obs_wr_starv       (w_obs_wr_starv),
        .i_obs_wr_idle        (w_obs_wr_idle),
        .o_obs_hist_metric    (w_obs_hist_metric),
        .o_obs_hist_bin       (w_obs_hist_bin),
        .o_obs_hist_stat      (w_obs_hist_stat),
        .o_obs_hist_bus_sel   (w_obs_hist_bus_sel),
        .i_obs_rd_hist_count  (w_obs_rd_hist_count),
        .i_obs_rd_hist_total  (w_obs_rd_hist_total),
        .i_obs_wr_hist_count  (w_obs_wr_hist_count),
        .i_obs_wr_hist_total  (w_obs_wr_hist_total),

        // Controller runtime cfg outputs
        .o_mem_variant       (w_mem_variant),
        .o_t_phy_wrlat       (w_t_phy_wrlat),
        .o_t_rddata_en       (w_t_rddata_en),
        .o_rd_in_order       (w_rd_in_order),
        .o_cap_lookahead_max (w_cap_lookahead_max),
        .o_cap_synth_mask    (w_cap_synth_mask),
        .o_cmd_delay         (w_cmd_delay_sel),
        .o_rddata_delay      (w_rddata_delay_sel),

        // a7ddrphy calibration CSR passthrough -> harness boundary -> top -> PHY
        .o_phy_csr_adr       (o_phy_csr_adr),
        .o_phy_csr_we        (o_phy_csr_we),
        .o_phy_csr_dat_w     (o_phy_csr_dat_w),
        .i_phy_csr_dat_r     (i_phy_csr_dat_r)
    );

    // =========================================================================
    // debug_sram — 64b AXIL SRAM for MonBus/DFI trace ring
    // =========================================================================
    logic w_debug_sram_dbg_bram_wr_pulse;
    logic w_debug_sram_dbg_busy_wr;
    sdpram_slave_axil_axil #(
        .ADDR_WIDTH (32),
        .DATA_WIDTH (64),
        .MEM_DEPTH  (DEBUG_SRAM_WORDS / 2),  // 32b->64b halves entries
        // block RAM, not LUTRAM (MC-044 option A): the byte-write template,
        // same behaviour; ~820 LUT back on the routed build
        .BYTE_WE_BRAM (1'b1)
    ) u_debug_sram (
        .aclk(aclk), .aresetn(unit_aresetn),
        .s_axil_awaddr (s2_awaddr), .s_axil_awprot(s2_awprot),
        .s_axil_awvalid(s2_awvalid), .s_axil_awready(s2_awready),
        .s_axil_wdata  (s2_wdata),  .s_axil_wstrb (s2_wstrb),
        .s_axil_wvalid (s2_wvalid), .s_axil_wready(s2_wready),
        .s_axil_bresp  (s2_bresp), .s_axil_bvalid(s2_bvalid), .s_axil_bready(s2_bready),
        .s_axil_araddr (s2_araddr), .s_axil_arprot(s2_arprot),
        .s_axil_arvalid(s2_arvalid), .s_axil_arready(s2_arready),
        .s_axil_rdata  (s2_rdata), .s_axil_rresp (s2_rresp),
        .s_axil_rvalid (s2_rvalid), .s_axil_rready(s2_rready),
        .i_cfg_start_clear (w_clear_stats_pulse & ~w_freeze_trace),
        .o_cfg_done_clear  (),
        .o_dbg_vr(), .o_dbg_fub_vr(),
        .o_dbg_bram_wr(w_debug_sram_dbg_bram_wr_pulse),
        .o_dbg_bram_rd(),
        .o_dbg_busy_wr(w_debug_sram_dbg_busy_wr),
        .o_dbg_busy_rd()
    );

    // Wire debug_sram observability into harness_csr status/counters
    logic [31:0] r_dbg_wr_ptr;
    logic        r_dbg_overflow;
    `ALWAYS_FF_RST(aclk, unit_aresetn,
        if (`RST_ASSERTED(unit_aresetn)) begin
            r_dbg_wr_ptr   <= '0;
            r_dbg_overflow <= 1'b0;
        end else if (w_clear_stats_pulse) begin
            r_dbg_wr_ptr   <= '0;
            r_dbg_overflow <= 1'b0;
        end else if (w_debug_sram_dbg_bram_wr_pulse && !w_freeze_trace) begin
            if (r_dbg_wr_ptr == 32'hFFFF_FFFF) r_dbg_overflow <= 1'b1;
            else                                r_dbg_wr_ptr <= r_dbg_wr_ptr + 32'd1;
        end
    )
    assign w_dbg_wr_ptr     = r_dbg_wr_ptr;
    assign w_dbg_overflow   = r_dbg_overflow;
    assign w_dbg_clear_busy = w_debug_sram_dbg_busy_wr;

    // =========================================================================
    // dfi_mon_ram — AXIL 32b SRAM (placeholder)
    // =========================================================================
    sdpram_slave_axil_axil #(
        .ADDR_WIDTH (32),
        .DATA_WIDTH (32),
        .MEM_DEPTH  (DFI_MON_RAM_WORDS),
        .BYTE_WE_BRAM (1'b1)                 // block RAM (MC-044 option A)
    ) u_dfi_mon_ram (
        .aclk(aclk), .aresetn(unit_aresetn),
        .s_axil_awaddr (s3_awaddr), .s_axil_awprot(s3_awprot),
        .s_axil_awvalid(s3_awvalid), .s_axil_awready(s3_awready),
        .s_axil_wdata  (s3_wdata),  .s_axil_wstrb (s3_wstrb),
        .s_axil_wvalid (s3_wvalid), .s_axil_wready(s3_wready),
        .s_axil_bresp  (s3_bresp), .s_axil_bvalid(s3_bvalid), .s_axil_bready(s3_bready),
        .s_axil_araddr (s3_araddr), .s_axil_arprot(s3_arprot),
        .s_axil_arvalid(s3_arvalid), .s_axil_arready(s3_arready),
        .s_axil_rdata  (s3_rdata), .s_axil_rresp (s3_rresp),
        .s_axil_rvalid (s3_rvalid), .s_axil_rready(s3_rready),
        .i_cfg_start_clear (1'b0),
        .o_cfg_done_clear  (),
        .o_dbg_vr(), .o_dbg_fub_vr(), .o_dbg_bram_wr(), .o_dbg_bram_rd(),
        .o_dbg_busy_wr(), .o_dbg_busy_rd()
    );

    // =========================================================================
    // Datapath soft-reset (CTRL.soft_reset). harness_csr emits a 1-cycle
    // pulse; stretch it into a short synchronous reset window that re-resets
    // the pumice controller + pattern engines (mc domain) so a wedged / stuck
    // read can be recovered over UART WITHOUT reprogramming. The control plane
    // (UART bridge + 1->N bridge + harness_csr + trace SRAMs) stays on
    // unit_aresetn, so the very transaction that issues soft_reset survives and
    // the engine/controller cfg registers (held in harness_csr) persist.
    // Previously w_soft_reset_pulse was unconnected — soft_reset was a no-op.
    // =========================================================================
    logic [3:0] r_soft_rst_cnt;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (!aresetn)                    r_soft_rst_cnt <= 4'd0;
        else if (w_soft_reset_pulse)     r_soft_rst_cnt <= 4'd15;   // stretch
        else if (r_soft_rst_cnt != 4'd0) r_soft_rst_cnt <= r_soft_rst_cnt - 4'd1;
    )

    logic dp_aresetn;   // datapath reset: power-on reset OR soft-reset window
    assign dp_aresetn = unit_aresetn & (r_soft_rst_cnt == 4'd0);

    // =========================================================================
    // ddr2_char_macro — the DUT (writer + reader + controller top)
    // =========================================================================
    // (* mark_debug *) so the ILA build can TRIGGER on the corruption itself.
    // w_rd_dbg_mismatch pulses on the exact beat whose data did not match, and
    // actual/expected carry what came back and what should have. Paired with
    // the DFI-boundary probes in ddr2_char_top, one capture answers the
    // question the sim could not: was the data already wrong when the PHY
    // returned it, or correct at the DFI boundary and mangled on the way back
    // to AXI? These cost nothing when RD_DBG_FIFO_DEPTH = 0 -- the stream is
    // not built and the nets are tied off.
    (* mark_debug = "true" *) logic w_rd_dbg_valid;
    (* mark_debug = "true" *) logic w_rd_dbg_mismatch;
    logic w_rd_dbg_ready;
    (* mark_debug = "true" *) logic [AXI_DATA_WIDTH-1:0] w_rd_dbg_actual;
    (* mark_debug = "true" *) logic [AXI_DATA_WIDTH-1:0] w_rd_dbg_expected;

    // Controller DFI command outputs (pre-delay). The command bus is delayed by
    // CMD_DELAY (in dfi_cmd_delay below) to land concurrent with the undelayed
    // write data, satisfying the a7ddrphy write_latency=0 contract.
    logic [DFI_ADDR_BUS_W-1:0] w_c_dfi_address;
    logic [DFI_BANK_BUS_W-1:0] w_c_dfi_bank;
    logic [DFI_CTRL_BUS_W-1:0] w_c_dfi_cas_n, w_c_dfi_ras_n, w_c_dfi_we_n;
    logic [DFI_CS_BUS_W-1:0]   w_c_dfi_cs_n, w_c_dfi_cke, w_c_dfi_odt;
    logic [DFI_RATE-1:0]       w_c_dfi_rddata_en;

    ddr2_char_macro #(
        .CMD_HISTORY_EN   (CMD_HISTORY_EN),
        .SCHED_CORE       (SCHED_CORE),
        .HEAD_REC_STORE   (HEAD_REC_STORE),
        .HEAD_REC_EXACT   (HEAD_REC_EXACT),
        .CAM_LOOKUP       (CAM_LOOKUP),
        .BANK_CAM_DEPTH   (BANK_CAM_DEPTH),
        .CLOSE_ON_DRAIN   (CLOSE_ON_DRAIN),
        .DUAL_ISSUE       (DUAL_ISSUE),
        .WR_MERGE_EN      (WR_MERGE_EN),
        .RD_MERGE_EN      (RD_MERGE_EN),
        .HAS_SNARF        (HAS_SNARF),
        .NARROW_EN        (NARROW_EN),
        .RUNTIME_PICK_MODES(RUNTIME_PICK_MODES),
        .HAS_LPDDR2       (HAS_LPDDR2),
        .NUM_GEN          (NUM_GEN),
        .HIST_T_RFC_CORE  (HIST_T_RFC_CORE),
        .HIST_T_RTW_CORE  (HIST_T_RTW_CORE),
        .HIST_T_WTR_CORE  (HIST_T_WTR_CORE),
        .AXI_ADDR_WIDTH   (AXI_ADDR_WIDTH),
        .AXI_DATA_WIDTH   (AXI_DATA_WIDTH),
        .DRAM_BEAT_WIDTH  (DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH(DRAM_DEVICE_WIDTH),
        .DFI_RATE         (DFI_RATE),
        .DRAM_BL          (DRAM_BL),
        .BURST_LEN_MULTIPLE(BURST_LEN_MULTIPLE),
        .AXI_ID_WIDTH     (AXI_ID_WIDTH),
        .AXI_USER_WIDTH   (AXI_USER_WIDTH),
        .ROW_WIDTH        (ROW_WIDTH),
        // Lean board reorder depth. The macro defaults to 16, but the command
        // arbiter's pick is an O(N^2) argmax over the CAM entries, so 16 = a
        // 256-way compare and the dominant route-bound timing path. 4 entries
        // (16-way) shrinks that ~16x. The board is DRAM-bandwidth-limited, not
        // reorder-depth-limited, so shallow reorder is the right lean-tier point;
        // deep reorder belongs to an enhanced variant.
        .WR_CAM_DEPTH     (WR_CAM_DEPTH),
        .N_SRAM_SLOTS     (N_SRAM_SLOTS),
        .RD_RET_DEPTH     (RD_RET_DEPTH),
        .AGG_DEPTH        (AGG_DEPTH),
        .RD_ISS_PIPE      (RD_ISS_PIPE),
        .RD_PER_ID        (RD_PER_ID),
        .RD_RET_BYPASS    (RD_RET_BYPASS),
        .RD_RET_FALLTHRU  (RD_RET_FALLTHRU),
        .RD_DBG_FIFO_DEPTH(RD_DBG_FIFO_DEPTH),
        .APB_ADDR_WIDTH   (APB_ADDR_WIDTH),
        .APB_DATA_WIDTH   (APB_DATA_WIDTH)
    ) u_dut (
        // clocks / resets (single-domain: aclk drives everything).
        // mc side takes the datapath reset so CTRL.soft_reset clears a wedged
        // read + re-runs DRAM init; presetn/config stays up (host re-programs).
        .mc_clk   (aclk),
        .mc_rst_n (dp_aresetn),
        .pclk     (aclk),
        .presetn  (unit_aresetn),

        // WR engine cfg
        // ---------------------------------------------------------------
        // Generator config: one APB window, not ~600 cfg wires
        // ---------------------------------------------------------------
        // The engines' cfg_* ports are gone. There are sixteen engines now and
        // their config lives in chargen_regs inside the macro, reached through
        // the bridge's chargen_apb slave at 0x000A0000. The harness routes the
        // window and knows nothing about what is behind it.
        .s_chargen_apb_PSEL    (chargen_apb_PSEL),
        .s_chargen_apb_PENABLE (chargen_apb_PENABLE),
        .s_chargen_apb_PREADY  (chargen_apb_PREADY),
        .s_chargen_apb_PADDR   (chargen_apb_PADDR[APB_ADDR_WIDTH-1:0]),
        .s_chargen_apb_PWRITE  (chargen_apb_PWRITE),
        .s_chargen_apb_PWDATA  (chargen_apb_PWDATA),
        .s_chargen_apb_PSTRB   (chargen_apb_PSTRB[APB_STRB_WIDTH-1:0]),
        .s_chargen_apb_PPROT   (chargen_apb_PPROT[APB_PROT_WIDTH-1:0]),
        .s_chargen_apb_PRDATA  (chargen_apb_PRDATA),
        .s_chargen_apb_PSLVERR (chargen_apb_PSLVERR),

        // ---------------------------------------------------------------
        // Run-level aggregates -- what the timer and the LEDs need
        // ---------------------------------------------------------------
        // Per-generator detail is read from chargen_regs by the host. These
        // five are the whole of what the harness itself has to know.
        .gen_wr_started        (w_start_wr_pulse),
        .gen_rd_started        (w_start_rd_pulse),
        .gen_wr_done           (w_wr_done),
        .gen_rd_done           (w_rd_done),
        .gen_any_error         (w_gen_any_error),
        .gen_crc_match         (w_gen_crc_match),

        // APB CSR (from bridge). ddr2_char_macro takes APB_ADDR_WIDTH bits;
        // slice apb_paddr_full down to that width.
        .s_apb_PSEL    (apb_psel),
        .s_apb_PENABLE (apb_penable),
        .s_apb_PREADY  (apb_pready),
        .s_apb_PADDR   (apb_paddr_full[APB_ADDR_WIDTH-1:0]),
        .s_apb_PWRITE  (apb_pwrite),
        .s_apb_PWDATA  (apb_pwdata),
        .s_apb_PSTRB   (apb_pstrb[APB_STRB_WIDTH-1:0]),
        .s_apb_PPROT   (apb_pprot[APB_PROT_WIDTH-1:0]),
        .s_apb_PRDATA  (apb_prdata),
        .s_apb_PSLVERR (apb_pslverr),

        // DFI — command bus goes through dfi_cmd_delay (below) to align with
        // write data (write_latency=0); wrdata path is undelayed.
        .dfi_address_o          (w_c_dfi_address),
        .dfi_bank_o             (w_c_dfi_bank),
        .dfi_cas_n_o            (w_c_dfi_cas_n),
        .dfi_ras_n_o            (w_c_dfi_ras_n),
        .dfi_we_n_o             (w_c_dfi_we_n),
        .dfi_cs_n_o             (w_c_dfi_cs_n),
        .dfi_cke_o              (w_c_dfi_cke),
        .dfi_odt_o              (w_c_dfi_odt),
        .dfi_wrdata_o           (o_dfi_wrdata),
        .dfi_wrdata_mask_o      (o_dfi_wrdata_mask),
        .dfi_wrdata_en_o        (o_dfi_wrdata_en),
        .dfi_rddata_en_o        (w_c_dfi_rddata_en),
        // rddata realigned to the late a7ddrphy rddata_valid via dfi_rddata_delay.
        .dfi_rddata_i           (w_dfi_rddata_dly),
        .dfi_rddata_valid_i     (i_dfi_rddata_valid),
        .dfi_dram_clk_disable_o (o_dfi_dram_clk_disable),
        .dfi_init_start_o       (o_dfi_init_start),
        .dfi_init_complete_i    (i_dfi_init_complete),
        .dfi_ctrlupd_req_o      (o_dfi_ctrlupd_req),
        .dfi_ctrlupd_ack_i      (i_dfi_ctrlupd_ack),
        .dfi_phyupd_req_i       (i_dfi_phyupd_req),
        .dfi_phyupd_ack_o       (o_dfi_phyupd_ack),
        .dfi_phyupd_type_i      (i_dfi_phyupd_type),

        // Runtime cfg
        .memtype_i             (w_memtype),
        .t_phy_wrlat_i         (w_t_phy_wrlat),
        .t_rddata_en_i         (w_t_rddata_en),
        .rd_in_order_i         (w_rd_in_order),
        .cap_lookahead_max_i   (w_cap_lookahead_max),
        .cap_synth_mask_i      (w_cap_synth_mask),

        // Optional debug
        .rd_dbg_valid    (w_rd_dbg_valid),
        .rd_dbg_ready    (w_rd_dbg_ready),
        .rd_dbg_actual   (w_rd_dbg_actual),
        .rd_dbg_expected (w_rd_dbg_expected),
        .rd_dbg_mismatch (w_rd_dbg_mismatch),

        // Perf observability (bus meters + latency histograms tapped
        // inside the macro on the internal AXI wires)
        .perf_clear       (w_perf_clear),
        .perf_freeze      (w_perf_freeze),
        .perf_wr_prod     (w_obs_wr_prod),
        .perf_wr_bp       (w_obs_wr_bp),
        .perf_wr_starv    (w_obs_wr_starv),
        .perf_wr_idle     (w_obs_wr_idle),
        .perf_rd_prod     (w_obs_rd_prod),
        .perf_rd_bp       (w_obs_rd_bp),
        .perf_rd_starv    (w_obs_rd_starv),
        .perf_rd_idle     (w_obs_rd_idle),
        .i_hist_metric        (w_obs_hist_metric),
        .i_hist_bin           (w_obs_hist_bin),
        .i_hist_stat          (w_obs_hist_stat),
        .perf_wr_hist_count   (w_obs_wr_hist_count),
        .perf_wr_hist_total   (w_obs_wr_hist_total),
        .perf_rd_hist_count   (w_obs_rd_hist_count),
        .perf_rd_hist_total   (w_obs_rd_hist_total)
    );

    dfi_cmd_delay #(
        .DFI_ADDR_BUS_W (DFI_ADDR_BUS_W),
        .DFI_BANK_BUS_W (DFI_BANK_BUS_W),
        .DFI_CTRL_BUS_W (DFI_CTRL_BUS_W),
        .DFI_CS_BUS_W   (DFI_CS_BUS_W),
        .DFI_RATE       (DFI_RATE),
        .MAX_DELAY      (CMD_MAX_DELAY)
    ) u_dfi_cmd_delay (
        .mc_clk      (aclk),
        .mc_rst_n    (aresetn),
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

    // Read-side mirror of dfi_cmd_delay: realign the a7ddrphy read DATA (which
    // the on-silicon ILA showed leads its rddata_valid by ~read_latency cycles)
    // with the late valid, so pumice's valid-gated rd_cl_aligner captures the
    // right beats. sel=0 -> passthrough. See project_ddr2_ila_read_valid_skew.
    dfi_rddata_delay #(
        .DFI_DATA_WIDTH (DFI_DATA_WIDTH),
        .MAX_DELAY      (15)
    ) u_dfi_rddata_delay (
        .mc_clk   (aclk),
        .mc_rst_n (aresetn),
        .sel_i    (w_rddata_delay_sel),
        .i_rddata (i_dfi_rddata),
        .o_rddata (w_dfi_rddata_dly)
    );

    assign w_rd_dbg_ready = 1'b1;   // always accept
    // The macro rolls up all sixteen engines into one error bit. The old split
    // into wr_error / rd_error is kept because STATUS reports both, but with an
    // array the interesting question is WHICH generator failed, and that is a
    // per-generator STATUS read from chargen_regs -- not something two bits
    // here can answer. 1:1 accounting (too few beats from data/rresp/mismatch,
    // too many from stray/late/duplicate R beats) is inside gen_any_error.
    assign w_wr_error     = w_gen_any_error;
    // The debug stream's mismatch is a FIFO payload field: a LEVEL that is
    // meaningful only under rd_dbg_valid and otherwise holds whatever the last
    // entry carried (1 on an idle bus after any mismatch, and after reset the
    // compare of a zero actual against a stale expected). Unqualified it kept
    // rd_error latched on every PUMICE_RD_DBG_FIFO build, so the host's
    // leveling write-wait failed and every (bitslip, tap) read "no eye" while
    // the plain build on the same board levelled clean (pumice BUG-033 ILA
    // builds 1 and 2, 2026-11-06).
    assign w_rd_error     = w_gen_any_error | (w_rd_dbg_valid & w_rd_dbg_mismatch);
    // Placeholder: no in-harness init sequencer yet — surface CSR-side sticky.
    assign w_init_done    = 1'b1;
    assign w_init_fail    = 1'b0;

    // =========================================================================
    // Characterization timer — free-running cycle counter with per-engine
    // first/last stamps. Cleared by TIMER_CTRL.clear; expected-beats stop
    // (deferred: needs downstream axi4_beat_counter — placeholder tied off).
    // =========================================================================
    logic [63:0] r_cycles;
    logic        r_running, r_done;
    logic [63:0] r_w_first, r_w_last, r_r_first, r_r_last;
    logic        r_w_first_valid, r_r_first_valid;
    logic        r_w_last_valid, r_r_last_valid;
    // Which engines were kicked in the CURRENT window (level, until clear). The
    // timer stops when every KICKED engine is done, so a single-engine scenario
    // (write-only or read-only) bounds correctly instead of free-running while
    // it waits on an engine that never ran this window (or is stale-done from a
    // prior scenario). Both-engine scenarios still stop only when both are done.
    logic        r_wr_kicked, r_rd_kicked;

    logic run_start;
    assign run_start = w_start_wr_pulse | w_start_rd_pulse;

    logic w_all_kicked_done;
    assign w_all_kicked_done = (r_wr_kicked | r_rd_kicked)          // >=1 kicked
                             & (~r_wr_kicked | w_wr_done)           // wr: n/a or done
                             & (~r_rd_kicked | w_rd_done);          // rd: n/a or done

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
            // Track which engines were kicked this window.
            if (w_start_wr_pulse) r_wr_kicked <= 1'b1;
            if (w_start_rd_pulse) r_rd_kicked <= 1'b1;

            // Start on first kick; run until all kicked engines are done.
            if (run_start && !r_running) r_running <= 1'b1;

            // First-cycle stamps on the kick (r_cycles is 0 just after clear).
            // Latched OUTSIDE the r_running guard so the kick cycle (when
            // r_running is still being set) is not missed.
            if (w_start_wr_pulse && !r_w_first_valid) begin
                r_w_first       <= r_cycles;
                r_w_first_valid <= 1'b1;
            end
            if (w_start_rd_pulse && !r_r_first_valid) begin
                r_r_first       <= r_cycles;
                r_r_first_valid <= 1'b1;
            end

            if (r_running) begin
                r_cycles <= r_cycles + 64'd1;

                // Last stamp on the FIRST done edge of each engine (done is a
                // held level; capturing once ends the window at completion, not
                // wherever the other engine happens to finish).
                if (w_wr_done && !r_w_last_valid) begin
                    r_w_last       <= r_cycles;
                    r_w_last_valid <= 1'b1;
                end
                if (w_rd_done && !r_r_last_valid) begin
                    r_r_last       <= r_cycles;
                    r_r_last_valid <= 1'b1;
                end

                // Done when every engine that was kicked reports done.
                if (w_all_kicked_done) begin
                    r_running <= 1'b0;
                    r_done    <= 1'b1;
                end
            end
        end
    )

    assign w_timer_cycles   = r_cycles;
    assign w_timer_running  = r_running;
    assign w_timer_done     = r_done;
    // pass = done AND no errors AND CRC match latched (checked by host).
    assign w_timer_pass     = r_done
                             & ~w_wr_error & ~w_rd_error
                             & w_gen_crc_match;
    assign w_timer_w_first  = r_w_first;
    assign w_timer_w_last   = r_w_last;
    assign w_timer_r_first  = r_r_first;
    assign w_timer_r_last   = r_r_last;

    // =========================================================================
    // LED status + 7-segment display
    // =========================================================================
    logic [15:0] w_led_status;
    always_comb begin
        w_led_status        = '0;
        w_led_status[0]     = w_init_done;
        w_led_status[1]     = w_wr_error | w_rd_error;      // sticky any_error
        w_led_status[2]     = w_dbg_overflow;
        w_led_status[3]     = w_timer_done;
        w_led_status[4]     = w_timer_pass;
        w_led_status[5]     = w_timer_running;
        w_led_status[6]     = w_wr_done;
        w_led_status[7]     = w_rd_done;
        // Was exp_valid / act_valid for the single engine pair. Now: every
        // launched pair's CRC agreed, and any generator reported an error.
        w_led_status[8]     = w_gen_crc_match;
        w_led_status[9]     = w_gen_any_error;
        w_led_status[10]    = w_dbg_clear_busy;
        // 15:11 reserved
    end

    led_status_driver #(
        .FPGA_CLK_HZ   (FPGA_CLK_HZ),
        .LED_UPDATE_HZ (LED_UPDATE_HZ),
        .NUM_LEDS      (16)
    ) u_led_status_driver (
        .aclk    (aclk),
        .aresetn (unit_aresetn),
        .i_status(w_led_status),
        .o_led   (o_led)
    );

    // 7-segment: show low 16 b of the run cycle counter for quick eyeball
    seven_seg_4digit #(
        .FPGA_CLK_HZ (FPGA_CLK_HZ),
        .REFRESH_HZ  (SEVEN_SEG_REFRESH)
    ) u_seven_seg (
        .aclk    (aclk),
        .aresetn (unit_aresetn),
        .i_hex   (r_cycles[15:0]),
        .i_enable(1'b1),
        .o_an    (o_seven_seg_an),
        .o_seg   (o_seven_seg_seg),
        .o_dp    (o_seven_seg_dp)
    );

    // =========================================================================
    // Tie-offs / unused hooks
    // =========================================================================
    // soft_reset_pulse / freeze_trace / response-delay knobs / TIMER_EXP_BEATS
    // are wired but not yet consumed by downstream blocks — surface via a
    // lint bypass to keep them observable in trace.
    /* verilator lint_off UNUSED */
    // The char_macro consumes the full width of apb_pstrb + apb_pprot;
    // only apb_paddr_full has genuinely unused upper bits. Keep that
    // slice conditional so an APB_ADDR_WIDTH change to 32 doesn't produce
    // a reversed [31:32] slice (Vivado strict-rejects; verilator silently
    // treats as zero-width). The staged generate handles both cases.
    generate
        if (APB_ADDR_WIDTH < 32) begin : g_apb_addr_unused
            /* verilator lint_off UNUSED */
            wire _unused_apb_addr = &{1'b0, apb_paddr_full[31:APB_ADDR_WIDTH]};
            /* verilator lint_on UNUSED */
        end
    endgenerate
    wire _unused_ok = &{1'b0,
        w_timer_expected_beats,
        w_rd_resp_delay_cyc, w_wr_resp_delay_cyc,
        w_rd_dbg_valid, w_rd_dbg_actual, w_rd_dbg_expected,
        1'b0};
    /* verilator lint_on UNUSED */

endmodule : ddr2_char_harness
