// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: granite_char_macro
// Purpose: Single instantiation point binding the master-side AXI4
//          characterization engines to the granite memory controller.
//          Mirrors ddr2_char_macro.sv (pumice) with the controller swapped
//          for granite_top_geared. Command-history scoreboard parameters
//          are absent because Granite's lite SKU core does not export them.
//          EXT_AXI = 1 (default 0) is an insertion point between the engines
//          and the controller: the engines' AXI4 master leaves on
//          m_eng_axi_* and the controller's slave is fed from s_ext_axi_*,
//          so a client can sit in the path (basalt TASK-001 rig (b): basalt,
//          with its own bypass). EXT_AXI = 0 connects them directly.
//
// Documentation: projects/fpga-systems/NexysA7/shared/README.md

`timescale 1ns / 1ps

`include "reset_defs.svh"

module granite_char_macro
    import granite_pkg::*;
    import mc_common_pkg::*;
#(
    // ---- AXI4 ----
    parameter int AXI_ADDR_WIDTH   = 32,
    parameter int AXI_DATA_WIDTH   = 64,
    parameter int AXI_ID_WIDTH     = 8,
    parameter int AXI_USER_WIDTH   = 8,
    parameter int AXI_STRB_WIDTH   = AXI_DATA_WIDTH / 8,
    parameter int BURST_LEN_WIDTH  = 8,

    // ---- APB CSR ----
    parameter int APB_ADDR_WIDTH   = 12,
    parameter int APB_DATA_WIDTH   = 32,
    parameter int APB_STRB_WIDTH   = APB_DATA_WIDTH / 8,
    parameter int APB_PROT_WIDTH   = 3,

    // ---- DRAM topology ----
    parameter int NUM_RANKS        = 1,
    parameter int NUM_BANKS        = 8,
    parameter int ROW_WIDTH        = 13,
    parameter int COL_WIDTH        = 10,

    // ---- Controller depths ----
    parameter int WR_CAM_DEPTH     = 16,
    parameter bit HAS_LPDDR2     = 1'b1, // LPDDR2 training plane built (0 = DDR2-only build)
    parameter bit DFI_CDC_EN     = 1'b0, // this macro ties dfi_clk to mc_clk (below): no DFI crossing by default
    // AXI-plane lean knobs (pumice TASK-054), granite defaults = the measured lean form:
    parameter bit HAS_SNARF        = 1'b0, // 1 = snarf probe / staged admit / source arbiter in the read intake (pumice's CAM store); granite's FIFO store has no snarf
    parameter int INTAKE_FIFO_DEPTH = 0,   // rd-data and wr-data FIFOs in the intakes; 0 = none (the skids feed the ring / store directly; cycle-identical, measured)
    parameter int AXI_SKID_DEPTH   = 2,    // R and W skid depth in the AXI slave shells (2..8); 2 measured cycle-identical to 4
    parameter bit SHARED_ADDR_MAP  = 1'b0, // 1 = one address mapper for both intakes with an alternating grant: -23 percent on the mixed family, so OFF
    // Scheduler / DFI knobs (pumice TASK-055), granite defaults = the measured form:
    parameter bit HAS_PAGE_POLICY   = 1'b1, // 0 = no runtime page-policy engine (close-on-drain alone): measured -8 percent on 8-thread streams, so ON
    parameter int BANK_CAP_MIXED    = 6,    // FIFO store per-bank cap while the other direction holds entries (0 = off)
    parameter bit HAS_AGE           = 1'b1, // store pool age: oldest-first across the bank queues as the pick's tie-break (CSR SCHED_POLICY.age_thresh, reset 4; MC-058, the Micro Architect 2026-12-25); 0 compiles the ages out
    parameter bit GRANITE_PERF_CNT  = 1'b0, // the controller's PERF_* / PERF_AGE_* counters (mc_perf_counters, mc_age_perf_counters); 0 = the board build, 1 = the perf proxy reads them per cell (MC-058)
    parameter bit STORE_MERGE_EN    = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; GRANITE_RESEARCH_CFG=1 builds the research value (1) // FIFO-store combining (granite TASK-006, default ON); 0 = none
    parameter bit NARROW_EN         = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; GRANITE_RESEARCH_CFG=1 builds the research value (1) // 0 on the FPGA SKU (GRANITE_FPGA_SKU)
    parameter bit PP_TIMEOUT_CLOSE  = 1'b1, // page-policy idle-timeout close; 0 compiles the timers out (inert at tr_init 0, the default)
    parameter bit HAS_MON           = 1'b0, // Ocelus plane in the controller (granite TASK-008); its packet writer lands on a write-ack sink here
    parameter int MON_ACLK_MHZ      = 100,  // mc_clk in MHz: scales the plane's microsecond timeout tick
    parameter int BANK_TW           = 5,    // per-bank timer width (pumice TASK-056): 5 covers DDR2 at <= 100 MHz (tRC 6), measured cycle-identical; 8 = the CSR field width; a CSR value above the range arms mc_bank_timers' out-of-range guard (never enforced short, memory-controllers ISSUE-010)
    parameter int DFI_CMD_FIFO_DEPTH = 4,   // DFI plane command FIFO (8 before; 4 measured cycle-identical on every cell)
    parameter int DFI_WD_FIFO_DEPTH  = 16,  // DFI plane write-data FIFO (32 before; 16 measured cycle-identical)
    parameter int DFI_RD_FIFO_DEPTH  = 4,   // DFI plane read-return FIFO (0 = RD_RET_DEPTH x BURST_WORDS, the whole window, before); 4 holds the
                                            // return in the same-clock form where the ring is always ready; 2 loses beats where dfi_clk runs at 2x aclk
    parameter int STORE_BACKEND   = 1,    // granite_core storage backend (1 = per-bank FIFO store, 0 = entry store)
    parameter int STORE_QUEUES    = 0,    // mc_bank_fifo_store NUM_QUEUES: 0 = one queue per bank, N = N tag-bound queues per direction
    parameter bit DUAL_ISSUE      = 1'b1, // the pick core's row lane (memory-controllers MC-014); the FPGA SKU since 2026-11-16; the proxy drives it from TEST_DUAL
    parameter int DIR_BATCH_MAX   = 255,  // the pick core's direction batch cap (memory-controllers MC-017); the proxy drives it from TEST_DIR_BATCH_MAX
    parameter int BANK_FIFO_DEPTH = 0,    // 0 = NUM_ENTRIES (pool-only admission)
    parameter bit HEAD2_EN        = 1'b1, // 0 = one head record per bank (FIFO store)
    parameter bit FIXED_TIMINGS   = 1'b0, // 1 = granite_core T_* constants replace the TIMINGS CSRs
    parameter logic [111:0] FIXED_T = 112'h020201020405030104010315010a, // the FIXED_TIMINGS set, build-perf/host/granite_fixed_timings.py's order; default = 75 MHz board
    parameter int RD_CAM_DEPTH     = 16,
    parameter int RD_RET_DEPTH     = 32,
    parameter int W_BUF_DEPTH      = 128,

    // ---- DFI ----
    parameter int DFI_RATE         = 2,
    parameter int DRAM_BEAT_WIDTH  = AXI_DATA_WIDTH,
    parameter int DRAM_DEVICE_WIDTH = DRAM_BEAT_WIDTH,
    parameter int DRAM_STRB_WIDTH  = DRAM_BEAT_WIDTH / 8,
    parameter int DFI_DATA_WIDTH   = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int DFI_STRB_WIDTH   = DRAM_STRB_WIDTH * DFI_RATE,
    parameter int DFI_EN_WIDTH     = DFI_RATE,
    parameter int DFI_VALID_WIDTH  = DFI_RATE,
    parameter int DFI_ADDR_BUS_W   = ROW_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W   = $clog2(NUM_BANKS) * DFI_RATE,
    parameter int DFI_CTRL_BUS_W   = 1 * DFI_RATE,
    parameter int DFI_CS_BUS_W     = NUM_RANKS * DFI_RATE,

    // ---- Controller policy ----
    parameter int PAGE_POLICY      = 32'(PAGE_POLICY_CLOSE),
    parameter int DRAM_BL          = 8,
    parameter int BURST_LEN_MULTIPLE = 1,

    // ---- Generator array ----
    parameter int NUM_GEN          = 4,
    parameter int GEN_MAX_OUTSTANDING = 32,

    // ---- Engine workload ranges ----
    parameter int TXN_COUNT_WIDTH  = 16,
    parameter int INDEX_WIDTH      = 16,
    parameter int STRIDE_WIDTH     = 24,

    // ---- Reader-engine debug FIFO depth (0 = elide) ----
    parameter int RD_DBG_FIFO_DEPTH = 0,

    // ---- Insertion point (0 = the engines drive the controller directly) ----
    parameter bit EXT_AXI           = 1'b0,

    // ---- Aliases ----
    parameter int IW = AXI_ID_WIDTH,
    parameter int PIW = AXI_ID_WIDTH,
    parameter int AW = AXI_ADDR_WIDTH,
    parameter int DW = AXI_DATA_WIDTH,
    parameter int UW = AXI_USER_WIDTH,
    parameter int SW = AXI_STRB_WIDTH
) (
    input  logic                       mc_clk,
    input  logic                       mc_rst_n,
    input  logic                       pclk,
    input  logic                       presetn,

    // APB CSR -> generator config block (chargen_regs)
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

    // Run-level aggregate status
    output logic                       gen_wr_started,
    output logic                       gen_rd_started,
    output logic                       gen_wr_done,
    output logic                       gen_rd_done,
    output logic                       gen_any_error,
    output logic                       gen_crc_match,

    // APB CSR -> controller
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

    // DFI passthrough
    output logic [DFI_ADDR_BUS_W-1:0]  dfi_address_o,
    output logic [DFI_BANK_BUS_W-1:0]  dfi_bank_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_cas_n_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_ras_n_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_we_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_cs_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_cke_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_odt_o,
    output logic [DFI_DATA_WIDTH-1:0]  dfi_wrdata_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_wrdata_en_o,
    output logic [DFI_STRB_WIDTH-1:0]  dfi_wrdata_mask_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_rddata_en_o,
    input  logic [DFI_DATA_WIDTH-1:0]  dfi_rddata_i,
    input  logic [DFI_VALID_WIDTH-1:0] dfi_rddata_valid_i,
    output logic [DFI_CS_BUS_W-1:0]    dfi_dram_clk_disable_o,
    output logic                       dfi_init_start_o,
    input  logic                       dfi_init_complete_i,
    output logic                       dfi_ctrlupd_req_o,
    input  logic                       dfi_ctrlupd_ack_i,
    input  logic                       dfi_phyupd_req_i,
    output logic                       dfi_phyupd_ack_o,
    input  logic [1:0]                 dfi_phyupd_type_i,

    // Runtime controls
    input  memtype_e                   memtype_i,
    input  logic [7:0]                 t_phy_wrlat_i,
    input  logic [7:0]                 t_rddata_en_i,
    input  logic                       rd_in_order_i,
    input  logic [3:0]                 cap_lookahead_max_i,
    input  logic [3:0]                 cap_synth_mask_i,

    // Reader-engine debug FIFO drain port
    output logic                       rd_dbg_valid,
    input  logic                       rd_dbg_ready,
    output logic [DW-1:0]              rd_dbg_actual,
    output logic [DW-1:0]              rd_dbg_expected,
    output logic                       rd_dbg_mismatch,

    // Perf observability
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
    input  logic [2:0]                 i_hist_stat,   // 0 = bin count, 1..4 = exact sum lo/hi, min, max
    output logic [31:0]                perf_wr_hist_count,
    output logic [31:0]                perf_wr_hist_total,
    output logic [31:0]                perf_rd_hist_count,
    output logic [31:0]                perf_rd_hist_total,

    // Insertion point (EXT_AXI = 1): the engines' master out, the
    // controller's slave in. Outputs low and inputs ignored when 0.
    output logic [IW-1:0]   m_eng_axi_awid,
    output logic [AW-1:0]   m_eng_axi_awaddr,
    output logic [8-1:0]    m_eng_axi_awlen,
    output logic [3-1:0]    m_eng_axi_awsize,
    output logic [2-1:0]    m_eng_axi_awburst,
    output logic            m_eng_axi_awlock,
    output logic [4-1:0]    m_eng_axi_awcache,
    output logic [3-1:0]    m_eng_axi_awprot,
    output logic [4-1:0]    m_eng_axi_awqos,
    output logic [4-1:0]    m_eng_axi_awregion,
    output logic [UW-1:0]   m_eng_axi_awuser,
    output logic            m_eng_axi_awvalid,
    input  logic            m_eng_axi_awready,
    output logic [DW-1:0]   m_eng_axi_wdata,
    output logic [SW-1:0]   m_eng_axi_wstrb,
    output logic            m_eng_axi_wlast,
    output logic [UW-1:0]   m_eng_axi_wuser,
    output logic            m_eng_axi_wvalid,
    input  logic            m_eng_axi_wready,
    input  logic [IW-1:0]   m_eng_axi_bid,
    input  logic [2-1:0]    m_eng_axi_bresp,
    input  logic [UW-1:0]   m_eng_axi_buser,
    input  logic            m_eng_axi_bvalid,
    output logic            m_eng_axi_bready,
    output logic [IW-1:0]   m_eng_axi_arid,
    output logic [AW-1:0]   m_eng_axi_araddr,
    output logic [8-1:0]    m_eng_axi_arlen,
    output logic [3-1:0]    m_eng_axi_arsize,
    output logic [2-1:0]    m_eng_axi_arburst,
    output logic            m_eng_axi_arlock,
    output logic [4-1:0]    m_eng_axi_arcache,
    output logic [3-1:0]    m_eng_axi_arprot,
    output logic [4-1:0]    m_eng_axi_arqos,
    output logic [4-1:0]    m_eng_axi_arregion,
    output logic [UW-1:0]   m_eng_axi_aruser,
    output logic            m_eng_axi_arvalid,
    input  logic            m_eng_axi_arready,
    input  logic [IW-1:0]   m_eng_axi_rid,
    input  logic [DW-1:0]   m_eng_axi_rdata,
    input  logic [2-1:0]    m_eng_axi_rresp,
    input  logic            m_eng_axi_rlast,
    input  logic [UW-1:0]   m_eng_axi_ruser,
    input  logic            m_eng_axi_rvalid,
    output logic            m_eng_axi_rready,
    input  logic [IW-1:0]   s_ext_axi_awid,
    input  logic [AW-1:0]   s_ext_axi_awaddr,
    input  logic [8-1:0]    s_ext_axi_awlen,
    input  logic [3-1:0]    s_ext_axi_awsize,
    input  logic [2-1:0]    s_ext_axi_awburst,
    input  logic            s_ext_axi_awlock,
    input  logic [4-1:0]    s_ext_axi_awcache,
    input  logic [3-1:0]    s_ext_axi_awprot,
    input  logic [4-1:0]    s_ext_axi_awqos,
    input  logic [4-1:0]    s_ext_axi_awregion,
    input  logic [UW-1:0]   s_ext_axi_awuser,
    input  logic            s_ext_axi_awvalid,
    output logic            s_ext_axi_awready,
    input  logic [DW-1:0]   s_ext_axi_wdata,
    input  logic [SW-1:0]   s_ext_axi_wstrb,
    input  logic            s_ext_axi_wlast,
    input  logic [UW-1:0]   s_ext_axi_wuser,
    input  logic            s_ext_axi_wvalid,
    output logic            s_ext_axi_wready,
    output logic [IW-1:0]   s_ext_axi_bid,
    output logic [2-1:0]    s_ext_axi_bresp,
    output logic [UW-1:0]   s_ext_axi_buser,
    output logic            s_ext_axi_bvalid,
    input  logic            s_ext_axi_bready,
    input  logic [IW-1:0]   s_ext_axi_arid,
    input  logic [AW-1:0]   s_ext_axi_araddr,
    input  logic [8-1:0]    s_ext_axi_arlen,
    input  logic [3-1:0]    s_ext_axi_arsize,
    input  logic [2-1:0]    s_ext_axi_arburst,
    input  logic            s_ext_axi_arlock,
    input  logic [4-1:0]    s_ext_axi_arcache,
    input  logic [3-1:0]    s_ext_axi_arprot,
    input  logic [4-1:0]    s_ext_axi_arqos,
    input  logic [4-1:0]    s_ext_axi_arregion,
    input  logic [UW-1:0]   s_ext_axi_aruser,
    input  logic            s_ext_axi_arvalid,
    output logic            s_ext_axi_arready,
    output logic [IW-1:0]   s_ext_axi_rid,
    output logic [DW-1:0]   s_ext_axi_rdata,
    output logic [2-1:0]    s_ext_axi_rresp,
    output logic            s_ext_axi_rlast,
    output logic [UW-1:0]   s_ext_axi_ruser,
    output logic            s_ext_axi_rvalid,
    input  logic            s_ext_axi_rready
);

    // Engines, generator config and perf -- the DUT-agnostic half.
    logic [PIW-1:0] wr_awid;   logic [AW-1:0] wr_awaddr;
    logic [7:0]    wr_awlen;   logic [2:0]    wr_awsize;
    logic [1:0]    wr_awburst; logic          wr_awlock;
    logic [3:0]    wr_awcache, wr_awqos, wr_awregion;
    logic [2:0]    wr_awprot;  logic [UW-1:0] wr_awuser, wr_wuser;
    logic          wr_awvalid, wr_awready;
    logic [DW-1:0] wr_wdata;   logic [SW-1:0] wr_wstrb;
    logic          wr_wlast, wr_wvalid, wr_wready;
    logic [PIW-1:0] wr_bid;     logic [1:0]    wr_bresp;
    logic [UW-1:0] wr_buser;   logic          wr_bvalid, wr_bready;

    logic [PIW-1:0] rd_arid;   logic [AW-1:0] rd_araddr;
    logic [7:0]    rd_arlen;   logic [2:0]    rd_arsize;
    logic [1:0]    rd_arburst; logic          rd_arlock;
    logic [3:0]    rd_arcache, rd_arqos, rd_arregion;
    logic [2:0]    rd_arprot;  logic [UW-1:0] rd_aruser, rd_ruser;
    logic          rd_arvalid, rd_arready;
    logic [PIW-1:0] rd_rid;     logic [DW-1:0] rd_rdata;
    logic [1:0]    rd_rresp;   logic          rd_rlast, rd_rvalid, rd_rready;

    logic w_refi_reload;   // char_engine_block -> granite_top_geared (MC-025 refresh alignment)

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
        .refi_reload_o  (w_refi_reload),   // MC-025: REF_ALIGN, launch-aligned tREFI reload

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

    // The controller's AXI4 slave port (c_*): the engines (wr_* / rd_*)
    // directly, or, with EXT_AXI, whatever the client returns on s_ext_axi_*
    // while the engines leave on m_eng_axi_*.
    logic [PIW-1:0] c_awid;   logic [AW-1:0] c_awaddr;
    logic [7:0]    c_awlen;   logic [2:0]    c_awsize;
    logic [1:0]    c_awburst; logic          c_awlock;
    logic [3:0]    c_awcache, c_awqos, c_awregion;
    logic [2:0]    c_awprot;  logic [UW-1:0] c_awuser, c_wuser;
    logic          c_awvalid, c_awready;
    logic [DW-1:0] c_wdata;   logic [SW-1:0] c_wstrb;
    logic          c_wlast, c_wvalid, c_wready;
    logic [PIW-1:0] c_bid;     logic [1:0]    c_bresp;
    logic [UW-1:0] c_buser;   logic          c_bvalid, c_bready;
    logic [PIW-1:0] c_arid;   logic [AW-1:0] c_araddr;
    logic [7:0]    c_arlen;   logic [2:0]    c_arsize;
    logic [1:0]    c_arburst; logic          c_arlock;
    logic [3:0]    c_arcache, c_arqos, c_arregion;
    logic [2:0]    c_arprot;  logic [UW-1:0] c_aruser, c_ruser;
    logic          c_arvalid, c_arready;
    logic [PIW-1:0] c_rid;     logic [DW-1:0] c_rdata;
    logic [1:0]    c_rresp;   logic          c_rlast, c_rvalid, c_rready;

    generate
        if (EXT_AXI) begin : gen_ext_axi
            assign m_eng_axi_awid = wr_awid;
            assign c_awid = s_ext_axi_awid;
            assign m_eng_axi_awaddr = wr_awaddr;
            assign c_awaddr = s_ext_axi_awaddr;
            assign m_eng_axi_awlen = wr_awlen;
            assign c_awlen = s_ext_axi_awlen;
            assign m_eng_axi_awsize = wr_awsize;
            assign c_awsize = s_ext_axi_awsize;
            assign m_eng_axi_awburst = wr_awburst;
            assign c_awburst = s_ext_axi_awburst;
            assign m_eng_axi_awlock = wr_awlock;
            assign c_awlock = s_ext_axi_awlock;
            assign m_eng_axi_awcache = wr_awcache;
            assign c_awcache = s_ext_axi_awcache;
            assign m_eng_axi_awprot = wr_awprot;
            assign c_awprot = s_ext_axi_awprot;
            assign m_eng_axi_awqos = wr_awqos;
            assign c_awqos = s_ext_axi_awqos;
            assign m_eng_axi_awregion = wr_awregion;
            assign c_awregion = s_ext_axi_awregion;
            assign m_eng_axi_awuser = wr_awuser;
            assign c_awuser = s_ext_axi_awuser;
            assign m_eng_axi_awvalid = wr_awvalid;
            assign c_awvalid = s_ext_axi_awvalid;
            assign wr_awready = m_eng_axi_awready;
            assign s_ext_axi_awready = c_awready;
            assign m_eng_axi_wdata = wr_wdata;
            assign c_wdata = s_ext_axi_wdata;
            assign m_eng_axi_wstrb = wr_wstrb;
            assign c_wstrb = s_ext_axi_wstrb;
            assign m_eng_axi_wlast = wr_wlast;
            assign c_wlast = s_ext_axi_wlast;
            assign m_eng_axi_wuser = wr_wuser;
            assign c_wuser = s_ext_axi_wuser;
            assign m_eng_axi_wvalid = wr_wvalid;
            assign c_wvalid = s_ext_axi_wvalid;
            assign wr_wready = m_eng_axi_wready;
            assign s_ext_axi_wready = c_wready;
            assign wr_bid = m_eng_axi_bid;
            assign s_ext_axi_bid = c_bid;
            assign wr_bresp = m_eng_axi_bresp;
            assign s_ext_axi_bresp = c_bresp;
            assign wr_buser = m_eng_axi_buser;
            assign s_ext_axi_buser = c_buser;
            assign wr_bvalid = m_eng_axi_bvalid;
            assign s_ext_axi_bvalid = c_bvalid;
            assign m_eng_axi_bready = wr_bready;
            assign c_bready = s_ext_axi_bready;
            assign m_eng_axi_arid = rd_arid;
            assign c_arid = s_ext_axi_arid;
            assign m_eng_axi_araddr = rd_araddr;
            assign c_araddr = s_ext_axi_araddr;
            assign m_eng_axi_arlen = rd_arlen;
            assign c_arlen = s_ext_axi_arlen;
            assign m_eng_axi_arsize = rd_arsize;
            assign c_arsize = s_ext_axi_arsize;
            assign m_eng_axi_arburst = rd_arburst;
            assign c_arburst = s_ext_axi_arburst;
            assign m_eng_axi_arlock = rd_arlock;
            assign c_arlock = s_ext_axi_arlock;
            assign m_eng_axi_arcache = rd_arcache;
            assign c_arcache = s_ext_axi_arcache;
            assign m_eng_axi_arprot = rd_arprot;
            assign c_arprot = s_ext_axi_arprot;
            assign m_eng_axi_arqos = rd_arqos;
            assign c_arqos = s_ext_axi_arqos;
            assign m_eng_axi_arregion = rd_arregion;
            assign c_arregion = s_ext_axi_arregion;
            assign m_eng_axi_aruser = rd_aruser;
            assign c_aruser = s_ext_axi_aruser;
            assign m_eng_axi_arvalid = rd_arvalid;
            assign c_arvalid = s_ext_axi_arvalid;
            assign rd_arready = m_eng_axi_arready;
            assign s_ext_axi_arready = c_arready;
            assign rd_rid = m_eng_axi_rid;
            assign s_ext_axi_rid = c_rid;
            assign rd_rdata = m_eng_axi_rdata;
            assign s_ext_axi_rdata = c_rdata;
            assign rd_rresp = m_eng_axi_rresp;
            assign s_ext_axi_rresp = c_rresp;
            assign rd_rlast = m_eng_axi_rlast;
            assign s_ext_axi_rlast = c_rlast;
            assign rd_ruser = m_eng_axi_ruser;
            assign s_ext_axi_ruser = c_ruser;
            assign rd_rvalid = m_eng_axi_rvalid;
            assign s_ext_axi_rvalid = c_rvalid;
            assign m_eng_axi_rready = rd_rready;
            assign c_rready = s_ext_axi_rready;
        end else begin : gen_direct
            assign c_awid = wr_awid;
            assign m_eng_axi_awid = '0;
            assign c_awaddr = wr_awaddr;
            assign m_eng_axi_awaddr = '0;
            assign c_awlen = wr_awlen;
            assign m_eng_axi_awlen = '0;
            assign c_awsize = wr_awsize;
            assign m_eng_axi_awsize = '0;
            assign c_awburst = wr_awburst;
            assign m_eng_axi_awburst = '0;
            assign c_awlock = wr_awlock;
            assign m_eng_axi_awlock = '0;
            assign c_awcache = wr_awcache;
            assign m_eng_axi_awcache = '0;
            assign c_awprot = wr_awprot;
            assign m_eng_axi_awprot = '0;
            assign c_awqos = wr_awqos;
            assign m_eng_axi_awqos = '0;
            assign c_awregion = wr_awregion;
            assign m_eng_axi_awregion = '0;
            assign c_awuser = wr_awuser;
            assign m_eng_axi_awuser = '0;
            assign c_awvalid = wr_awvalid;
            assign m_eng_axi_awvalid = '0;
            assign wr_awready = c_awready;
            assign s_ext_axi_awready = '0;
            assign c_wdata = wr_wdata;
            assign m_eng_axi_wdata = '0;
            assign c_wstrb = wr_wstrb;
            assign m_eng_axi_wstrb = '0;
            assign c_wlast = wr_wlast;
            assign m_eng_axi_wlast = '0;
            assign c_wuser = wr_wuser;
            assign m_eng_axi_wuser = '0;
            assign c_wvalid = wr_wvalid;
            assign m_eng_axi_wvalid = '0;
            assign wr_wready = c_wready;
            assign s_ext_axi_wready = '0;
            assign wr_bid = c_bid;
            assign s_ext_axi_bid = '0;
            assign wr_bresp = c_bresp;
            assign s_ext_axi_bresp = '0;
            assign wr_buser = c_buser;
            assign s_ext_axi_buser = '0;
            assign wr_bvalid = c_bvalid;
            assign s_ext_axi_bvalid = '0;
            assign c_bready = wr_bready;
            assign m_eng_axi_bready = '0;
            assign c_arid = rd_arid;
            assign m_eng_axi_arid = '0;
            assign c_araddr = rd_araddr;
            assign m_eng_axi_araddr = '0;
            assign c_arlen = rd_arlen;
            assign m_eng_axi_arlen = '0;
            assign c_arsize = rd_arsize;
            assign m_eng_axi_arsize = '0;
            assign c_arburst = rd_arburst;
            assign m_eng_axi_arburst = '0;
            assign c_arlock = rd_arlock;
            assign m_eng_axi_arlock = '0;
            assign c_arcache = rd_arcache;
            assign m_eng_axi_arcache = '0;
            assign c_arprot = rd_arprot;
            assign m_eng_axi_arprot = '0;
            assign c_arqos = rd_arqos;
            assign m_eng_axi_arqos = '0;
            assign c_arregion = rd_arregion;
            assign m_eng_axi_arregion = '0;
            assign c_aruser = rd_aruser;
            assign m_eng_axi_aruser = '0;
            assign c_arvalid = rd_arvalid;
            assign m_eng_axi_arvalid = '0;
            assign rd_arready = c_arready;
            assign s_ext_axi_arready = '0;
            assign rd_rid = c_rid;
            assign s_ext_axi_rid = '0;
            assign rd_rdata = c_rdata;
            assign s_ext_axi_rdata = '0;
            assign rd_rresp = c_rresp;
            assign s_ext_axi_rresp = '0;
            assign rd_rlast = c_rlast;
            assign s_ext_axi_rlast = '0;
            assign rd_ruser = c_ruser;
            assign s_ext_axi_ruser = '0;
            assign rd_rvalid = c_rvalid;
            assign s_ext_axi_rvalid = '0;
            assign c_rready = rd_rready;
            assign m_eng_axi_rready = '0;
        end
    endgenerate

    // Config path: APB CSR -> PeakRDL cpuif shim.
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

    // Retired DFI sideband pins — Granite core does not drive these.
    assign dfi_cke_o              = '1;
    assign dfi_dram_clk_disable_o = '0;
    assign dfi_ctrlupd_req_o      = 1'b0;
    assign dfi_phyupd_ack_o       = 1'b0;

    // Ocelus write-ack sink. The board keeps no packet memory: every write the
    // plane's AXI-Lite packet writer issues is accepted and answered OKAY, so the
    // writer drains and the host checks the plane through the MON_* status CSRs
    // (completion / error counts, error-record count, drops). One write in
    // flight: AW and W are taken independently, then B, then the next pair.
    // With HAS_MON = 0 the writer never raises a valid and this is idle.
    logic w_mon_awvalid, w_mon_awready, w_mon_wvalid, w_mon_wready, w_mon_bready;
    logic r_mon_aw_seen, r_mon_w_seen, r_mon_bvalid;
    logic w_mon_aw_hs, w_mon_w_hs;
    assign w_mon_awready = !r_mon_aw_seen && !r_mon_bvalid;
    assign w_mon_wready  = !r_mon_w_seen  && !r_mon_bvalid;
    assign w_mon_aw_hs   = w_mon_awvalid && w_mon_awready;
    assign w_mon_w_hs    = w_mon_wvalid  && w_mon_wready;

    `ALWAYS_FF_RST(mc_clk, mc_rst_n,
        if (`RST_ASSERTED(mc_rst_n)) begin
            r_mon_aw_seen <= 1'b0;
            r_mon_w_seen  <= 1'b0;
            r_mon_bvalid  <= 1'b0;
        end else begin
            if (r_mon_bvalid) begin
                if (w_mon_bready) r_mon_bvalid <= 1'b0;
            end else if ((r_mon_aw_seen || w_mon_aw_hs) && (r_mon_w_seen || w_mon_w_hs)) begin
                r_mon_aw_seen <= 1'b0;
                r_mon_w_seen  <= 1'b0;
                r_mon_bvalid  <= 1'b1;
            end else begin
                if (w_mon_aw_hs) r_mon_aw_seen <= 1'b1;
                if (w_mon_w_hs)  r_mon_w_seen  <= 1'b1;
            end
        end
    )

    // Host AXI is AXI_DATA_WIDTH; controller core + DFI run at DRAM_BEAT_WIDTH*DFI_RATE.
    // granite_top_geared bridges host<->core widths with the formal converters.
`ifdef APLITE
    // the aplite target (memory-controllers MC-051): aplite fixes its own build
    // options, so only geometry and the timing set go in
    aplite_top_geared #(
        .HOST_AXI_DATA_WIDTH (AXI_DATA_WIDTH),
        .AXI_ID_WIDTH    (AXI_ID_WIDTH),
        .AXI_ADDR_WIDTH  (AXI_ADDR_WIDTH),
        .NUM_RANKS       (NUM_RANKS),
        .NUM_BANKS       (NUM_BANKS),
        .ROW_WIDTH       (ROW_WIDTH),
        .COL_WIDTH       (COL_WIDTH),
        .DFI_RATE        (DFI_RATE),
        .DRAM_BEAT_WIDTH (DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH (DRAM_DEVICE_WIDTH),
        .DRAM_BL         (DRAM_BL),
        .CSR_ADDR_W      (APB_ADDR_WIDTH),
        .HAS_LPDDR2      (HAS_LPDDR2),
        .DFI_CDC_EN      (DFI_CDC_EN),
        .APLITE_PERF_CNT (GRANITE_PERF_CNT),
        .FIXED_TIMINGS   (FIXED_TIMINGS),
        .T_RCD      (int'(FIXED_T[111:104])), .T_RP       (int'(FIXED_T[103:96])),
        .T_RP_AP_RD (int'(FIXED_T[95:88])),   .T_RP_AP_WR (int'(FIXED_T[87:80])),
        .T_RAS      (int'(FIXED_T[79:72])),   .T_RC       (int'(FIXED_T[71:64])),
        .T_WR       (int'(FIXED_T[63:56])),   .T_RTP      (int'(FIXED_T[55:48])),
        .T_FAW      (int'(FIXED_T[47:40])),   .T_RRD      (int'(FIXED_T[39:32])),
        .T_WTR      (int'(FIXED_T[31:24])),   .T_RTW      (int'(FIXED_T[23:16])),
        .T_CCD      (int'(FIXED_T[15:8])),    .T_RFC      (int'(FIXED_T[7:0]))
`else
    granite_top_geared #(
        .HOST_AXI_DATA_WIDTH (AXI_DATA_WIDTH),
        .AXI_ID_WIDTH    (AXI_ID_WIDTH),
        .AXI_ADDR_WIDTH  (AXI_ADDR_WIDTH),
        .NUM_RANKS       (NUM_RANKS),
        .NUM_BANKS       (NUM_BANKS),
        .ROW_WIDTH       (ROW_WIDTH),
        .COL_WIDTH       (COL_WIDTH),
        .DFI_RATE        (DFI_RATE),
        .DRAM_BEAT_WIDTH (DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH (DRAM_DEVICE_WIDTH),
        .DRAM_BL         (DRAM_BL),
        .NUM_ENTRIES     (WR_CAM_DEPTH),
        .RD_RET_DEPTH    (RD_RET_DEPTH),
        .CSR_ADDR_W      (APB_ADDR_WIDTH),
        .HAS_LPDDR2      (HAS_LPDDR2),
        .DFI_CDC_EN      (DFI_CDC_EN),
        .HAS_SNARF        (HAS_SNARF),
        .INTAKE_FIFO_DEPTH(INTAKE_FIFO_DEPTH),
        .AXI_SKID_DEPTH   (AXI_SKID_DEPTH),
        .SHARED_ADDR_MAP  (SHARED_ADDR_MAP),
        .HAS_PAGE_POLICY   (HAS_PAGE_POLICY),
        .BANK_TW           (BANK_TW),
        .BANK_CAP_MIXED    (BANK_CAP_MIXED),
        .HAS_AGE           (HAS_AGE),
        .GRANITE_PERF_CNT  (GRANITE_PERF_CNT),
        .STORE_MERGE_EN    (STORE_MERGE_EN),
        .NARROW_EN         (NARROW_EN),
        .PP_TIMEOUT_CLOSE  (PP_TIMEOUT_CLOSE),
        .HAS_MON           (HAS_MON),
        .MON_ACLK_MHZ      (MON_ACLK_MHZ),
        .DFI_CMD_FIFO_DEPTH(DFI_CMD_FIFO_DEPTH),
        .DFI_WD_FIFO_DEPTH (DFI_WD_FIFO_DEPTH),
        .DFI_RD_FIFO_DEPTH (DFI_RD_FIFO_DEPTH),
        .STORE_BACKEND   (STORE_BACKEND),
        .STORE_QUEUES    (STORE_QUEUES),
        .DUAL_ISSUE      (DUAL_ISSUE),
        .DIR_BATCH_MAX   (DIR_BATCH_MAX),
        .BANK_FIFO_DEPTH (BANK_FIFO_DEPTH),
        .HEAD2_EN        (HEAD2_EN),
        .FIXED_TIMINGS   (FIXED_TIMINGS),
        .T_RCD      (int'(FIXED_T[111:104])), .T_RP       (int'(FIXED_T[103:96])),
        .T_RP_AP_RD (int'(FIXED_T[95:88])),   .T_RP_AP_WR (int'(FIXED_T[87:80])),
        .T_RAS      (int'(FIXED_T[79:72])),   .T_RC       (int'(FIXED_T[71:64])),
        .T_WR       (int'(FIXED_T[63:56])),   .T_RTP      (int'(FIXED_T[55:48])),
        .T_FAW      (int'(FIXED_T[47:40])),   .T_RRD      (int'(FIXED_T[39:32])),
        .T_WTR      (int'(FIXED_T[31:24])),   .T_RTW      (int'(FIXED_T[23:16])),
        .T_CCD      (int'(FIXED_T[15:8])),    .T_RFC      (int'(FIXED_T[7:0]))
`endif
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
        .init_done_o           (),
        .refi_reload_i         (w_refi_reload),
        // Ocelus packet writer -> the write-ack sink below (HAS_MON = 1)
        .mon_irq_o          (),
        .m_axil_mon_awvalid (w_mon_awvalid),
        .m_axil_mon_awready (w_mon_awready),
        .m_axil_mon_awaddr  (),
        .m_axil_mon_awprot  (),
        .m_axil_mon_wvalid  (w_mon_wvalid),
        .m_axil_mon_wready  (w_mon_wready),
        .m_axil_mon_wdata   (),
        .m_axil_mon_wstrb   (),
        .m_axil_mon_bvalid  (r_mon_bvalid),
        .m_axil_mon_bready  (w_mon_bready),
        .m_axil_mon_bresp   (2'b00),
        .s_axi_awid            (c_awid),
        .s_axi_awaddr          (c_awaddr),
        .s_axi_awlen           (c_awlen),
        .s_axi_awsize          (c_awsize),
        .s_axi_awburst         (c_awburst),
        .s_axi_awlock          (c_awlock),
        .s_axi_awcache         (c_awcache),
        .s_axi_awprot          (c_awprot),
        .s_axi_awqos           (c_awqos),
        .s_axi_awregion        (c_awregion),
        .s_axi_awuser          (c_awuser),
        .s_axi_awvalid         (c_awvalid),
        .s_axi_awready         (c_awready),
        .s_axi_wdata           (c_wdata),
        .s_axi_wstrb           (c_wstrb),
        .s_axi_wlast           (c_wlast),
        .s_axi_wuser           (c_wuser),
        .s_axi_wvalid          (c_wvalid),
        .s_axi_wready          (c_wready),
        .s_axi_bid             (c_bid),
        .s_axi_bresp           (c_bresp),
        .s_axi_buser           (c_buser),
        .s_axi_bvalid          (c_bvalid),
        .s_axi_bready          (c_bready),
        .s_axi_arid            (c_arid),
        .s_axi_araddr          (c_araddr),
        .s_axi_arlen           (c_arlen),
        .s_axi_arsize          (c_arsize),
        .s_axi_arburst         (c_arburst),
        .s_axi_arlock          (c_arlock),
        .s_axi_arcache         (c_arcache),
        .s_axi_arprot          (c_arprot),
        .s_axi_arqos           (c_arqos),
        .s_axi_arregion        (c_arregion),
        .s_axi_aruser          (c_aruser),
        .s_axi_arvalid         (c_arvalid),
        .s_axi_arready         (c_arready),
        .s_axi_rid             (c_rid),
        .s_axi_rdata           (c_rdata),
        .s_axi_rresp           (c_rresp),
        .s_axi_rlast           (c_rlast),
        .s_axi_ruser           (c_ruser),
        .s_axi_rvalid          (c_rvalid),
        .s_axi_rready          (c_rready),
        .dfi_address_o         (dfi_address_o),
        .dfi_bank_o            (dfi_bank_o),
        .dfi_cas_n_o           (dfi_cas_n_o),
        .dfi_ras_n_o           (dfi_ras_n_o),
        .dfi_we_n_o            (dfi_we_n_o),
        .dfi_cs_n_o            (dfi_cs_n_o),
        .dfi_odt_o             (dfi_odt_o),
        .dfi_wrdata_o          (dfi_wrdata_o),
        .dfi_wrdata_en_o       (dfi_wrdata_en_o),
        .dfi_wrdata_mask_o     (dfi_wrdata_mask_o),
        .dfi_rddata_en_o       (dfi_rddata_en_o),
        .dfi_rddata_i          (dfi_rddata_i),
        .dfi_rddata_valid_i    (dfi_rddata_valid_i),
        .dfi_init_start_o      (dfi_init_start_o),
        .dfi_init_complete_i   (dfi_init_complete_i)
    );
endmodule : granite_char_macro
