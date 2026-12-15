// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: granite_core
// Purpose: Granite (DDR2/LPDDR2 v2 product) controller core.  Composes the
//          common-ip stack per config/product_config.md:
//            1. mc_axi4_rec_plane      (the record store: host AXI -> one CAM
//                                      record per page chunk of an AR / AW,
//                                      exact head records, FIFO read return;
//                                      memory-controllers MC-043 / MC-045)
//            2. mc_init_plane          (JEDEC init + MR shadow + PHY handshake)
//            3. mc_scheduler_plane     (BANK_PICK with the record lock, the
//                                      adaptive direction switch and the
//                                      MC-037 streak cap; external-init mode)
//            4. mc_training_plane      (LPDDR2 ZQ + DQ cal)
//            5. mc_dfi_2p1_plane       (common single async CDC + DFI datapath)
//          No mc_storage_plane, no mc_ras_plane.  The configuration is
//          pumice_core's record store (the Micro Architect, 2026-12-09: "this
//          won't be a parameter. All IP will move to this uarch once proven
//          out"); granite keeps its product reductions (refresh option set,
//          FIXED_TIMINGS, HAS_LPDDR2, the same-clock DFI FIFOs).
//
//          Retired by MC-045 (kept on the parameter list so instantiations
//          elaborate; a value that asks for the retired path is an
//          elaboration $error): STORE_BACKEND, BANK_FIFO_DEPTH, HEAD2_EN,
//          BANK_CAP_MIXED, HAS_AGE, STORE_MERGE_EN, HAS_SNARF, NARROW_EN,
//          INTAKE_FIFO_DEPTH, AXI_SKID_DEPTH, SHARED_ADDR_MAP, SCHED_CORE.
//
// Documentation: product-ip/granite-ddr2-lpddr2/config/product_config.md
`timescale 1ns / 1ps

`include "reset_defs.svh"

module granite_core
    import mc_common_pkg::*;
    import granite_pkg::*;
#(
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int NUM_RANKS      = 1,
    parameter int NUM_BANKS      = 8,
    parameter int ROW_WIDTH      = 14,
    parameter int COL_WIDTH      = 10,
    parameter int DFI_RATE       = 2,
    parameter int DRAM_BEAT_WIDTH = 64,
    parameter int DRAM_DEVICE_WIDTH = DRAM_BEAT_WIDTH,
    parameter int DRAM_BL             = 8,
    parameter int NUM_ENTRIES    = GRANITE_SEAM_N,  // records per direction (MC-043 Q3: 16)
    parameter int N_SRAM_SLOTS   = NUM_ENTRIES,     // write-data burst slots (MC-043 NQ5: 16)
    // Bursts one record may hold (the read same-id gate's counter width;
    // a longer AXI burst splits at the intake). pumice_core's value.
    parameter int REC_MAX_BURSTS = 255,
    // The streak cap's age gate: a batch starts only when another id's
    // non-gated record has waited this many cycles (pumice_core's value).
    parameter int REC_FAIR_AGE   = 2048,
    parameter int RD_RET_DEPTH   = 32,    // read bursts in flight, issue to R (the return FIFO), power of 2
    parameter int CMD_DELAY      = 0,
    parameter int AGE_WIDTH      = 16,
    // Scheduler pick core (mc_common_pkg MC_SCHED_*). BANK_PICK is the product
    // core on the per-bank head records (mem-ctrl recovery Phase 2); FRFCFS
    // is the research arbiter the product shipped on until then.
    // Micro Architect, 2026-10-22: granite (the product) carries the BANK_PICK core;
    // pumice (research) carries FR-FCFS. Both stay selectable.
    // MC-045: the record store's core is BANK_PICK, nothing else.
    parameter int SCHED_CORE     = mc_common_pkg::MC_SCHED_BANK_PICK,
    parameter bit FAST_REARM_SPAN = GRANITE_FAST_REARM_SPAN, // the fast release's span re-arm (BUG-009; granite's default 1 = the span rule, 0 = the idle-run rule)
    // Storage backend (recovery plan 2.4, Phase 4 -- pumice TASK-050):
    //   1 = mc_bank_fifo_store: per-bank FIFOs of slots, records read off the
    //       FIFO fronts; linear in NUM_ENTRIES, and the same-row-behind flag
    //       is one stored bit per queue position (compared once, at push),
    //       so there is no match matrix anywhere in this backend (report
    //       5.10 items 1 and 4). Pairs with BANK_PICK only.
    //   0 = mc_xddr2_entry_store + mc_bank_head_records: the flat pool with
    //       the N x N age matrix (4 785 LUT at N = 8 in context, report 5.10).
    parameter int STORE_BACKEND  = 1,
    // DUAL_ISSUE (memory-controllers MC-014): the pick core's row lane -- a
    // demand ACT / PRE in the same DFI word as a column, on DFI_PHASE.row_phase.
    // Runtime enable SCHED_POLICY.dual_issue; the lane runs only on DDR2 with
    // row_phase off both column phases and one column command per DFI word
    // (the same gate as pumice_core). 0 = single issue, bit-identical.
    // 1 since 2026-11-16 (the FPGA SKU: measured on the board, MC-014 / MC-017).
    parameter bit DUAL_ISSUE     = 1'b1,
    parameter int BANK_FIFO_DEPTH = 0,   // FIFO store queue depth per (direction, bank); 0 = NUM_ENTRIES (pool-only admission, the measured default)
    parameter bit HEAD2_EN        = 1'b1,// FIFO store: 0 = one head record per bank (no pop-shadow record; measured trade, mc_bank_fifo_store)
    // LPDDR2 training plane (ZQ calibration, DQ calibration) built in. 1 =
    // the research default; a DDR2-only build sets 0 and the plane's generate
    // branches tie the LPDDR2 machinery off (231 LUT / 518 FF on the board,
    // mem-ctrl recovery Phase 3 report 5.10).
    parameter bit HAS_LPDDR2     = 1'b1,
    parameter bit DFI_CDC_EN     = 1'b1, // 0 = aclk and dfi_clk are one clock (the DDR2 boards): no DFI crossing, synchronous FIFOs
    // AXI-plane lean knobs (pumice TASK-054), granite defaults = the measured lean form:
    parameter bit HAS_SNARF        = 1'b0, // 1 = snarf probe / staged admit / source arbiter in the read intake (pumice's CAM store); granite's FIFO store has no snarf
    parameter int INTAKE_FIFO_DEPTH = 0,   // rd-data and wr-data FIFOs in the intakes; 0 = none (the skids feed the ring / store directly; cycle-identical, measured)
    parameter int AXI_SKID_DEPTH   = 2,    // R and W skid depth in the AXI slave shells (2..8); 2 measured cycle-identical to 4
    parameter bit SHARED_ADDR_MAP  = 1'b0, // 1 = one address mapper for both intakes with an alternating grant: -23 percent on the mixed family, so OFF
    // Scheduler / DFI knobs (pumice TASK-055), granite defaults = the measured form:
    parameter bit HAS_PAGE_POLICY   = 1'b1, // 0 = no runtime page-policy engine (close-on-drain alone): measured -8 percent on 8-thread streams, so ON
    parameter int BANK_CAP_MIXED    = 6,    // FIFO store: per-bank cap while the other direction holds entries (pumice TASK-058; 0 = off)
    parameter bit HAS_AGE           = 1'b0, // store age promotion (CSR age_thresh -> aged-first pick); 0 compiles the ages out (pumice TASK-059)
    parameter bit PP_TIMEOUT_CLOSE  = 1'b1, // page-policy idle-timeout close; 0 compiles the timers out (inert at tr_init 0, the default)
    parameter int BANK_TW           = 5,    // per-bank timer width (pumice TASK-056): 5 covers DDR2 at <= 100 MHz (tRC 6), measured cycle-identical; 8 = the CSR field width; a CSR value above the range arms mc_bank_timers' out-of-range guard (never enforced short, memory-controllers ISSUE-010)
    parameter bit BANK_EVT_REG      = 1'b1, // bank timer counters load one register after the pick's fire strobe (TASK-003 100 MHz; readiness exact); 0 = the live load
    parameter bit STORE_MERGE_EN    = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; GRANITE_RESEARCH_CFG=1 builds the research value (1) // FIFO-store combining (TASK-006, default ON since 2026-10-29): a write into a live uncommitted same-{bank,row,col} write entry, a read as a shadow of a live unissued same-key read ticket; 0 = every access its own entry
    parameter bit NARROW_EN         = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; GRANITE_RESEARCH_CFG=1 builds the research value (1) // mc_axi4_plane narrow-transfer pack behind the host edge; 0 on the FPGA SKU (GRANITE_FPGA_SKU), where the board never issues a narrow burst
    // Performance counters (mc_perf_counters; Micro Architect 2026-12-09):
    // 1 builds them and drives perf_stat_o, the PERF_* CSRs. 0 (default) = no
    // counter logic, perf_stat_o reads 0, the core bit-identical to before.
    parameter bit GRANITE_PERF_CNT  = 1'b0,
    // Ocelus observability (mc_ocelus_plane): lite monitors on the AXI port,
    // mc_monlite on internal events, one AXI-Lite master writing packets to
    // memory (m_axil_mon_*). 0 = not built: the m_axil port idles, status 0.
    parameter bit HAS_MON           = 1'b0,
    parameter int MON_ACLK_MHZ      = 100,      // the monitors' microsecond timeout tick
    parameter logic [7:0]  MON_UNIT_ID   = 8'h20,
    parameter logic [15:0] MON_AGENT_RD  = 16'h0010,
    parameter logic [15:0] MON_AGENT_WR  = 16'h0011,
    parameter logic [15:0] MON_AGENT_CORE = 16'h0012,
    parameter int DFI_CMD_FIFO_DEPTH = 4,   // DFI plane command FIFO (8 before; 4 measured cycle-identical on every cell)
    parameter int DFI_WD_FIFO_DEPTH  = 16,  // DFI plane write-data FIFO (32 before; 16 measured cycle-identical)
    parameter int DFI_RD_FIFO_DEPTH  = 4,   // DFI plane read-return FIFO, SAME-CLOCK builds only (DFI_CDC_EN = 0): 4 holds the return where the
                                            // ring is always ready. With the crossing on, or 0, it is RD_RET_DEPTH x BURST_WORDS (the whole window):
                                            // the aligner cannot back-pressure, and across the CDC a read stream arrives faster than aclk drains it
                                            // (pumice ISSUE-026: 4 lost a beat on two back-to-back reads at dfi_clk = 2 x aclk; 8 held two reads)
    // Compile-time JEDEC timings (mem-ctrl recovery Phase 3 report 5.10,
    // item 3). 1 = the scheduler plane's timers compare against the T_*
    // constants below and the TIMINGS CSRs are ignored -- a one-part product
    // does not retune at runtime, and a comparator against a constant is a
    // fraction of one against a register. 0 = the CSR inputs (research
    // default; every TB programs its own set). The defaults are the Nexys A7
    // DDR2 part at the 75 MHz board clock, pumice_device.ddr2_timings_
    // mc_cycles(75e6) with the board read-path alignment (t_rddata_en 6,
    // rddata_delay 7, t_phy_wrlat 1); tRTW carries the PHY DQ-occupancy floor.
    parameter bit FIXED_TIMINGS  = 1'b0,
    parameter int T_RCD  = 2,   parameter int T_RP  = 2,  parameter int T_RAS = 4,
    parameter int T_RC   = 5,   parameter int T_WR  = 4,  parameter int T_RTP = 2,
    parameter int T_FAW  = 4,   parameter int T_RRD = 2,  parameter int T_WTR = 4,
    parameter int T_RTW  = 20,  parameter int T_CCD = 1,
    parameter int T_REFI = 585, parameter int T_RFC = 11,


    parameter int BYTE_OFFSET_WIDTH = $clog2(DRAM_DEVICE_WIDTH / 8),
    parameter int BL_SHIFT   = (DRAM_BEAT_WIDTH > DRAM_DEVICE_WIDTH)
                             ? $clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH) : 0,
    parameter int BL_PUMICE  = DRAM_BL >> BL_SHIFT,

    parameter int BURST_WORDS = (BL_PUMICE >= DFI_RATE) ? (BL_PUMICE / DFI_RATE) : 1,
    parameter int N_SUBCMD    = (DFI_RATE > BL_PUMICE) ? (DFI_RATE / BL_PUMICE) : 1,
    parameter int SUB_COL_STRIDE = DRAM_BL,
    parameter int SUB_PHASE_STRIDE = (N_SUBCMD > 1) ? (DFI_RATE / N_SUBCMD) : 1,

    parameter int DFI_DATA_WIDTH = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int DW  = DFI_DATA_WIDTH,
    parameter int SW  = DW / 8,
    parameter int IW  = AXI_ID_WIDTH,
    parameter int AW  = AXI_ADDR_WIDTH,
    parameter int UW  = 1,
    parameter int RKW = (NUM_RANKS > 1) ? $clog2(NUM_RANKS) : 1,
    parameter int BKW = $clog2(NUM_BANKS),
    parameter int PHW = (DFI_RATE > 1) ? $clog2(DFI_RATE) : 1,
    parameter int N_LU = NUM_BANKS,
    parameter int DFI_STRB_WIDTH = DW / 8,
    parameter int DFI_EN_WIDTH   = DFI_RATE,
    parameter int DFI_VALID_WIDTH = DFI_RATE,
    parameter int DFI_ADDR_BUS_W = ROW_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W = BKW * DFI_RATE,
    parameter int DFI_CTRL_BUS_W = 1 * DFI_RATE,
    parameter int DFI_CS_BUS_W   = NUM_RANKS * DFI_RATE
) (
    input  logic                       aclk,
    input  logic                       aresetn,
    input  logic                       dfi_clk,
    input  logic                       dfi_rstn,

    // ---- config (ports; CSR rebuild is a follow-up) ----
    input  memtype_e                   memtype_i,
    input  page_policy_e               page_policy_i,

    input  logic [2:0]                 page_mode_i,
    input  logic [7:0]                 page_tr_init_i,
    input  logic [1:0]                 sched_order_mode_i,
    input  logic [1:0]                 sched_row_sel_i,
    input  logic [1:0]                 sched_col_sel_i,
    input  logic [1:0]                 sched_access_pref_i,
    input  logic [7:0]                 sched_wr_high_wm_i,
    input  logic [7:0]                 sched_wr_batch_max_i,
    input  logic [7:0]                 sched_wr_low_wm_i,
    input  logic                       sched_rd_prio_en_i,  // SCHED_POLICY.dir_mode (MC-024)
    input  logic [11:0]                sched_wr_starve_i,   // SCHED_DIR_RP.wr_starve
    input  logic [7:0]                 sched_wr_burst_i,    // SCHED_DIR_RP.wr_burst
    input  logic [1:0]                 sched_prio_sub_i,
    input  logic                       sched_qos_en_i,
    input  logic [7:0]                 sched_age_thresh_i,
    // MC-037 streak cap (SCHED_FAIR_CFG; always built on records, ruled Q6)
    input  wire logic                  fair_en_i      = 1'b1,
    input  wire logic [7:0]            fair_cap_i     = 8'd32,
    // the adaptive read / write switch (SCHED_DIR_ADAPT / SCHED_DIR_STARVE,
    // pumice TASK-063); defaults = the CSR resets, pumice's measured values
    input  wire logic                  dir_adapt_en_i = 1'b1,
    input  wire logic [5:0]            dir_wr_hi_i    = 6'd0,
    input  wire logic [5:0]            dir_wr_lo_i    = 6'd4,
    input  wire logic [7:0]            dir_idle_i     = 8'd32,
    input  wire logic [11:0]           dir_starve_i   = 12'd512,
    input  wire logic [3:0]            dir_close_i    = 4'd0,
    input  wire logic                  dir_close_excl_i = 1'b0,

    input  logic [4:0]                 bank_lsb_i,
    input  logic                       hash_en_i,
    input  logic [7:0]                 hash_seed_i,
    input  logic [7:0]                 t_rcd_i, t_rp_i, t_ras_i, t_rc_i, t_wr_i, t_rtp_i,
    input  logic [7:0]                 t_rp_ap_rd_i, t_rp_ap_wr_i,   // the self-close's tRP per path (TIMINGS_RP_AP, MC-020)
    input  logic [7:0]                 t_faw_i, t_rrd_i, t_wtr_i, t_rtw_i, t_ccd_i,
    input  logic [15:0]                t_refi_i,
    input  logic                       refi_reload_i,
    input  logic [15:0]                t_rfc_i,
    input  logic [3:0]                 refresh_burst_i,
    input  logic [15:0]                ref_trefi_pb_i,
    input  logic [7:0]                 ref_trfc_pb_i,
    input  logic [15:0]                t_init_wait_i, t_dll_wait_i,
    input  logic [7:0]                 t_mrd_wait_i, t_rp_wait_i, t_rfc_wait_i,
    input  logic [15:0]                mr0_i, mr1_i, mr2_i, mr3_i,
    input  logic [7:0]                 lp_mr1_op_i, lp_mr2_op_i, lp_mr3_op_i,
    input  logic                       init_restart_i,
    input  logic [PHW-1:0]             rd_phase_i, wr_phase_i,
    input  logic [PHW-1:0]             row_phase_i,     // DFI_PHASE.row_phase: every non-column command (the row lane rides it)
    input  logic                       dual_issue_en_i, // SCHED_POLICY.dual_issue (DUAL_ISSUE builds)
    input  logic [7:0]                 t_phy_wrlat_i, t_rddata_en_i,
    input  logic [1:0]                 gear_i,
    input  logic [3:0]                 bl_i,
    output logic [3:0]                 cl_o, cwl_o, bl_o,
    output logic                       init_done_o,

    // ---- training plane controls / status ----
    input  logic                       zq_en_i,
    input  logic                       zq_defer_en_i,
    input  logic [31:0]                zq_interval_i,
    input  logic [15:0]                t_zqcs_i,
    input  logic [15:0]                t_zqcl_i,
    input  logic [12:0]                zq_overdue_max_i,
    input  logic                       cal_start_i,
    input  logic                       cal_abort_i,
    input  logic [15:0]                t_mrr_i,
    input  logic [15:0]                t_readout_i,
    output logic [DFI_DATA_WIDTH-1:0]  mrr32_data_o,
    output logic [DFI_DATA_WIDTH-1:0]  mrr40_data_o,
    output logic                       cal_busy_o,
    output logic                       cal_done_o,
    output logic                       cal_err_o,
    output logic                       zq_busy_o,
    output logic                       zq_overdue_o,
    output logic [15:0]                zqcs_total_o,
    // performance counters (GRANITE_PERF_CNT; '0 and snap unread otherwise)
    input  logic                       perf_snap_i,     // PERF_CTRL.snap
    output mc_perf_stat_t              perf_stat_o,
    // store combining telemetry (STORE_MERGE_EN; constant 0 otherwise)
    output logic [31:0]                stat_wr_merge_o,
    output logic [31:0]                stat_rd_merge_o,

    // ---- Ocelus observability (HAS_MON) ----
    input  mc_mon_cfg_t    mon_cfg_i,
    output mc_mon_stat_t   mon_stat_o,
    output logic           mon_irq_o,          // one pulse per error record landed
    output logic           m_axil_mon_awvalid,
    input  logic           m_axil_mon_awready,
    output logic [31:0]    m_axil_mon_awaddr,
    output logic [2:0]     m_axil_mon_awprot,
    output logic           m_axil_mon_wvalid,
    input  logic           m_axil_mon_wready,
    output logic [63:0]    m_axil_mon_wdata,
    output logic [7:0]     m_axil_mon_wstrb,
    input  logic           m_axil_mon_bvalid,
    output logic           m_axil_mon_bready,
    input  logic [1:0]     m_axil_mon_bresp,
    // ---- host AXI4 ----
    input  logic [IW-1:0]  s_axi_awid,   input logic [AW-1:0] s_axi_awaddr,
    input  logic [7:0]     s_axi_awlen,  input logic [2:0]    s_axi_awsize,
    input  logic [1:0]     s_axi_awburst,input logic          s_axi_awlock,
    input  logic [3:0]     s_axi_awcache,input logic [2:0]    s_axi_awprot,
    input  logic [3:0]     s_axi_awqos,  input logic [3:0]    s_axi_awregion,
    input  logic [UW-1:0]  s_axi_awuser, input logic          s_axi_awvalid,
    output logic           s_axi_awready,
    input  logic [DW-1:0]  s_axi_wdata,  input logic [SW-1:0] s_axi_wstrb,
    input  logic           s_axi_wlast,  input logic [UW-1:0] s_axi_wuser,
    input  logic           s_axi_wvalid, output logic         s_axi_wready,
    output logic [IW-1:0]  s_axi_bid,    output logic [1:0]   s_axi_bresp,
    output logic [UW-1:0]  s_axi_buser,  output logic         s_axi_bvalid,
    input  logic           s_axi_bready,
    input  logic [IW-1:0]  s_axi_arid,   input logic [AW-1:0] s_axi_araddr,
    input  logic [7:0]     s_axi_arlen,  input logic [2:0]    s_axi_arsize,
    input  logic [1:0]     s_axi_arburst,input logic          s_axi_arlock,
    input  logic [3:0]     s_axi_arcache,input logic [2:0]    s_axi_arprot,
    input  logic [3:0]     s_axi_arqos,  input logic [3:0]    s_axi_arregion,
    input  logic [UW-1:0]  s_axi_aruser, input logic          s_axi_arvalid,
    output logic           s_axi_arready,
    output logic [IW-1:0]  s_axi_rid,    output logic [DW-1:0] s_axi_rdata,
    output logic [1:0]     s_axi_rresp,  output logic          s_axi_rlast,
    output logic [UW-1:0]  s_axi_ruser,  output logic          s_axi_rvalid,
    input  logic           s_axi_rready,

    // ---- DFI 2.1 pin bus ----
    output logic [DFI_ADDR_BUS_W-1:0]  dfi_address_o,
    output logic [DFI_BANK_BUS_W-1:0]  dfi_bank_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_cas_n_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_ras_n_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_we_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_cs_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_odt_o,
    output logic [DFI_DATA_WIDTH-1:0]  dfi_wrdata_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_wrdata_en_o,
    output logic [DFI_STRB_WIDTH-1:0]  dfi_wrdata_mask_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_rddata_en_o,
    input  logic [DFI_DATA_WIDTH-1:0]  dfi_rddata_i,
    input  logic [DFI_VALID_WIDTH-1:0] dfi_rddata_valid_i,
    output logic                       dfi_init_start_o,
    input  logic                       dfi_init_complete_i
);

    localparam int PTRW = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1;

    // ======================================================================
    // MC-045 elaboration guards: granite is on the record store outright.
    // The retired knobs keep their old SKU values legal (so every harness
    // and tb top elaborates unchanged) and refuse anything else.
    // ======================================================================
    generate
        if (SCHED_CORE != mc_common_pkg::MC_SCHED_BANK_PICK) begin : g_bad_core
            $error("granite_core: SCHED_CORE must be BANK_PICK (1): granite is on the record store (MC-045)");
        end
        if ((STORE_BACKEND != 1) || (BANK_FIFO_DEPTH != 0) || !HEAD2_EN || HAS_AGE) begin : g_bad_store
            $error("granite_core: the per-bank FIFO store and the entry store are retired (MC-045): STORE_BACKEND 1, BANK_FIFO_DEPTH 0, HEAD2_EN 1, HAS_AGE 0 are the only legal values (unread)");
        end
        if (STORE_MERGE_EN) begin : g_bad_merge
            $error("granite_core: STORE_MERGE_EN is not carried into the record store (MC-043 spec section 8)");
        end
        if (HAS_SNARF || NARROW_EN) begin : g_bad_snarf
            $error("granite_core: HAS_SNARF / NARROW_EN are not built on the record store (MC-043)");
        end
        if ((INTAKE_FIFO_DEPTH != 0) || (AXI_SKID_DEPTH != 2) || SHARED_ADDR_MAP) begin : g_bad_axi
            $error("granite_core: the mc_axi4_plane knobs are retired with it (MC-045): INTAKE_FIFO_DEPTH 0, AXI_SKID_DEPTH 2, SHARED_ADDR_MAP 0 (unread)");
        end
    endgenerate
    wire _unused_retired = &{1'b0, 32'(BANK_CAP_MIXED)};
    // The record store's lookup lanes: the row-hit lane (pumice_core's CAM_LOOKUP)
    localparam logic [MC_LU_N-1:0] REC_LOOKUP = MC_LU_N'(1) << MC_LU_ROW_HIT;
    localparam int CMD_DW = $bits(dram_op_e) + RKW + BKW + ROW_WIDTH + COL_WIDTH + 1 + 1
                          + (DUAL_ISSUE ? (2 + BKW + ROW_WIDTH) : 0);
    localparam int WD_DW  = 1 + DFI_STRB_WIDTH + DFI_DATA_WIDTH;
    localparam int RD_DW  = 1 + 2 + DFI_DATA_WIDTH;

    localparam int SUBW_MAX = $clog2(N_SUBCMD + 1);
    localparam int CMD_DELAY_EFF = (CMD_DELAY == 0) ? (5 + 2 * BURST_WORDS) : CMD_DELAY;

    // JEDEC timings as the scheduler plane sees them: the CSR inputs, or the
    // T_* constants under FIXED_TIMINGS. The CSR ports stay either way so the
    // top's wiring is identical; synthesis folds the constant comparators.
    logic [7:0]  w_t_rcd, w_t_rp, w_t_ras, w_t_rc, w_t_wr, w_t_rtp, w_t_faw, w_t_rp_ap_rd, w_t_rp_ap_wr;
    logic [7:0]  w_t_rrd, w_t_wtr, w_t_rtw, w_t_ccd_raw;
    logic [15:0] w_t_refi, w_t_rfc;
    assign w_t_rcd     = FIXED_TIMINGS ? 8'(T_RCD)   : t_rcd_i;
    assign w_t_rp      = FIXED_TIMINGS ? 8'(T_RP)    : t_rp_i;
    assign w_t_rp_ap_rd = FIXED_TIMINGS ? 8'(T_RP)   : t_rp_ap_rd_i;   // fixed: the shared tRP
    assign w_t_rp_ap_wr = FIXED_TIMINGS ? 8'(T_RP)   : t_rp_ap_wr_i;
    assign w_t_ras     = FIXED_TIMINGS ? 8'(T_RAS)   : t_ras_i;
    assign w_t_rc      = FIXED_TIMINGS ? 8'(T_RC)    : t_rc_i;
    assign w_t_wr      = FIXED_TIMINGS ? 8'(T_WR)    : t_wr_i;
    assign w_t_rtp     = FIXED_TIMINGS ? 8'(T_RTP)   : t_rtp_i;
    assign w_t_faw     = FIXED_TIMINGS ? 8'(T_FAW)   : t_faw_i;
    assign w_t_rrd     = FIXED_TIMINGS ? 8'(T_RRD)   : t_rrd_i;
    assign w_t_wtr     = FIXED_TIMINGS ? 8'(T_WTR)   : t_wtr_i;
    assign w_t_rtw     = FIXED_TIMINGS ? 8'(T_RTW)   : t_rtw_i;
    assign w_t_ccd_raw = FIXED_TIMINGS ? 8'(T_CCD)   : t_ccd_i;
    assign w_t_refi    = FIXED_TIMINGS ? 16'(T_REFI) : t_refi_i;
    assign w_t_rfc     = FIXED_TIMINGS ? 16'(T_RFC)  : t_rfc_i;

    logic [7:0] w_t_ccd_eff;
    assign w_t_ccd_eff = (w_t_ccd_raw < 8'(BURST_WORDS)) ? 8'(BURST_WORDS) : w_t_ccd_raw;

    logic [3:0]          w_bl_pumice;
    logic [4:0]          w_active_rate;
    logic [SUBW_MAX-1:0] w_n_subcmd;
    logic [COL_WIDTH-1:0] w_sub_col_stride;
    logic [PHW-1:0]      w_sub_phase_stride;
    always_comb begin
        w_bl_pumice   = bl_i >> BL_SHIFT;
        w_active_rate = 5'(1) << gear_i;
        if ((w_bl_pumice != '0) && (w_active_rate > 5'(w_bl_pumice)))
            w_n_subcmd = SUBW_MAX'(w_active_rate / 5'(w_bl_pumice));
        else
            w_n_subcmd = SUBW_MAX'(1);
        w_sub_col_stride = COL_WIDTH'(bl_i);
        w_sub_phase_stride = PHW'(w_bl_pumice);
    end

    // ---- record store <-> scheduler per-slot vectors (the record CAMs) ----
    localparam int CNTW = $clog2(NUM_ENTRIES + 1);
    // a record's column step per DRAM burst, in mapper column units (as
    // pumice_core: one CAM burst is BURST_WORDS DFI words)
    localparam int REC_COL_STRIDE = (BURST_WORDS * (DW / 8)) >> BYTE_OFFSET_WIDTH;
    logic [NUM_ENTRIES-1:0]             w_wr_sch_v,     w_rd_sch_v;
    logic [NUM_ENTRIES*BKW-1:0]         w_wr_sch_bank,  w_rd_sch_bank;
    logic [NUM_ENTRIES*ROW_WIDTH-1:0]   w_wr_sch_row,   w_rd_sch_row;
    logic [NUM_ENTRIES*COL_WIDTH-1:0]   w_wr_sch_col,   w_rd_sch_col;
    logic [NUM_ENTRIES*NUM_ENTRIES-1:0] w_wr_sch_older, w_rd_sch_older;
    logic [NUM_ENTRIES-1:0]             w_wr_sch_pend;  // allocated, data not landed
    logic [NUM_ENTRIES-1:0]             w_wr_sch_agex,  w_rd_sch_agex;
    logic [NUM_ENTRIES-1:0]             w_wr_sch_old,   w_rd_sch_old;    // MC-043 age gate
    logic [NUM_ENTRIES*4-1:0]           w_wr_sch_qos,   w_rd_sch_qos;
    // the record lock's per-slot facts and the per-record ids for the streak cap
    logic [NUM_ENTRIES-1:0][MC_HX_W-1:0] w_rd_slot_x, w_wr_slot_x;
    logic [IW-1:0]                      w_rd_push_id, w_wr_push_id;
    // per-bank head records (storage -> scheduler contract), the lookup
    // lanes and per-bank counts; the scheduler's registered row image back
    mc_head_rec_t [NUM_BANKS-1:0]       w_wr_head, w_wr_head2, w_rd_head, w_rd_head2;
    mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] w_wr_lu, w_rd_lu;
    logic [NUM_BANKS-1:0][CNTW-1:0]     w_wr_bcnt, w_rd_bcnt;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                w_bank_row_active;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0][ROW_WIDTH-1:0] w_bank_open_row;
    // the plane's MC-037 streak-block mask, the hop bubble, the winner bank
    logic [NUM_ENTRIES-1:0]             w_wr_sch_blk, w_rd_sch_blk;
    logic                               w_sch_blk_act, w_sch_blk_chg;
    logic [NUM_BANKS-1:0]               w_sch_blk_chg_rd_bank, w_sch_blk_chg_wr_bank, w_ins_hold;
    logic [NUM_ENTRIES-1:0]             w_rd_opening;
    logic [BKW-1:0]                     w_cand_bank;
    logic                      w_wr_commit_v, w_wr_commit_rdy;
    logic                      w_wr_commit_rdy_now;
    logic [PTRW-1:0]           w_wr_commit_slot;
    logic                      w_rd_issue_v, w_rd_issue_rdy;
    logic [PTRW-1:0]           w_rd_issue_slot;

    // ---- record store wr commit-data -> DFI wrdata ----
    logic                      w_cm_v, w_cm_rdy, w_cm_last;
    logic [DW-1:0]             w_cm_data;
    logic [SW-1:0]             w_cm_strb;

    // ---- DFI rddata -> the record store's read return ----
    logic                      w_ret_v, w_ret_rdy, w_ret_last;
    logic [DW-1:0]             w_ret_data;
    logic [1:0]                w_ret_resp;
    logic                      w_rd_ret_busy;

    // ---- scheduler cmd stream -> DFI cmd ----
    logic                      w_cmd_v, w_cmd_rdy;
    dram_op_e                  w_cmd_op;
    logic [RKW-1:0]            w_cmd_rank;
    logic [BKW-1:0]            w_cmd_bank;
    logic [ROW_WIDTH-1:0]      w_cmd_row;
    logic [COL_WIDTH-1:0]      w_cmd_col;
    logic                      w_cmd_ap, w_cmd_mrr;
    logic [CMD_DW-1:0]         w_cmd_data;
    // DUAL_ISSUE row lane, valid with w_cmd_v (the word's top bits)
    logic                      w_cmd2_act, w_cmd2_pre;
    logic [BKW-1:0]            w_cmd2_bank;
    logic [ROW_WIDTH-1:0]      w_cmd2_row;
    // the scheduler's fired command AT THE PICK (mc_scheduler_plane
    // pick_evt_o): the perf counters' row outcome reads it, not w_cmd_*,
    // which trail the pick by the release delay (MC-042)
    mc_pick_evt_t              w_pick_evt;
    generate if (DUAL_ISSUE) begin : g_cmd2_word
        assign w_cmd_data = {w_cmd2_act, w_cmd2_pre, w_cmd2_bank, w_cmd2_row,
                             w_cmd_mrr, w_cmd_ap, w_cmd_col, w_cmd_row, w_cmd_bank, w_cmd_rank, w_cmd_op};
    end else begin : g_cmd1_word
        assign w_cmd_data = {w_cmd_mrr, w_cmd_ap, w_cmd_col, w_cmd_row, w_cmd_bank, w_cmd_rank, w_cmd_op};
        wire _unused_cmd2 = &{1'b0, w_cmd2_act, w_cmd2_pre, w_cmd2_bank, w_cmd2_row, row_phase_i, dual_issue_en_i};
    end endgenerate
    // DUAL_ISSUE effective enable (pumice_core's gate): DDR2 only (an LPDDR2
    // command fills the CA word), the row phase clear of both column phases,
    // one column command per DFI word. Static CSRs.
    logic w_dual_en;
    assign w_dual_en = DUAL_ISSUE && dual_issue_en_i && (memtype_i == MEMTYPE_DDR2)
                    && (row_phase_i != rd_phase_i) && (row_phase_i != wr_phase_i)
                    && (w_n_subcmd == SUBW_MAX'(1));

    // ---- scheduler <-> training plane ----
    logic                      w_trn_req, w_trn_grant;
    dram_op_e                  w_trn_op;
    logic [BKW-1:0]            w_trn_bank;
    logic [ROW_WIDTH-1:0]      w_trn_row;
    logic                      w_trn_mrr;
    logic                      w_cal_busy;

    // ---- DFI plane <-> training plane calibration sideband ----
    logic                      w_cal_expect;
    logic [DFI_DATA_WIDTH-1:0] w_cal_data;
    logic                      w_cal_valid;

    // ---- init handshake init plane <-> DFI ----
    logic                      w_init_start, w_init_complete;
    // ---- internal-event taps for mc_ocelus_plane (pruned at HAS_MON 0) ----
    logic                      w_ev_aw_ragged, w_ev_ret_orphan, w_ev_rd_beat_lost;
    logic                      w_ev_aw_stall, w_ev_ar_stall, w_ev_ring_full;
    logic [4:0]                w_ev_init_state;
    logic                      w_ev_accept, w_ev_to_pre;
    dram_op_e                  w_ev_accept_op;
    logic                      w_ev_dir_flip, w_ev_dir;
    logic [1:0]                w_ev_dir_cause;
    logic [7:0]                w_ev_dir_batch;
    logic [3:0]                w_ev_ref_pending;

    // ---- init plane -> scheduler plane init command injection ----
    logic                      w_init_cmd_v;
    dram_op_e                  w_init_cmd_op;
    logic [BKW-1:0]            w_init_cmd_bank;
    logic [ROW_WIDTH-1:0]      w_init_cmd_row;

    // No combining in the record store (spec section 8): the two merge
    // counters (STORE_STATS_MERGE / STORE_STATS_RD_MERGE) read 0.
    assign stat_wr_merge_o = '0;
    assign stat_rd_merge_o = '0;

    // ======================================================================
    // Plane 1: the record store (memory-controllers MC-043, MC-045): host AXI
    // -> record intakes -> record CAMs -> exact head records; the read return
    // a FIFO in issue order (R interleaves ids), one B per AW in AW order per
    // id. Replaces mc_axi4_plane + mc_bank_fifo_store (the splitter / chopper
    // per-burst path and the per-bank FIFO queues) outright -- the same
    // common-ip plane pumice_core builds.
    // ======================================================================
    mc_axi4_rec_plane #(
        .AXI_ID_WIDTH       (IW),
        .AXI_ADDR_WIDTH     (AW),
        .AXI_DATA_WIDTH     (DW),
        .AXI_USER_WIDTH     (UW),
        .NUM_RANKS          (NUM_RANKS),
        .NUM_BANKS          (NUM_BANKS),
        .ROW_WIDTH          (ROW_WIDTH),
        .COL_WIDTH          (COL_WIDTH),
        .BYTE_OFFSET_WIDTH  (BYTE_OFFSET_WIDTH),
        .AXI_BEATS_PER_BURST(BURST_WORDS),
        .COL_STRIDE         (REC_COL_STRIDE),
        .NUM_ENTRIES        (NUM_ENTRIES),
        .REC_MAX_BURSTS     (REC_MAX_BURSTS),
        .FAIR_OLD_AGE       (REC_FAIR_AGE),
        .N_SRAM_SLOTS       (N_SRAM_SLOTS),
        .RD_RET_DEPTH       (RD_RET_DEPTH),
        .AGE_WIDTH          (AGE_WIDTH),
        .CAM_LOOKUP         (REC_LOOKUP),
        .BANK_CNT           (1'b1),
        .ISS_FROM_BANK      (1'b1),               // BANK_PICK REC_LOCK drives iss_bank_i
        .AGG_DEPTH          (0)
    ) u_rec_plane (
        .aclk               (aclk),
        .aresetn            (aresetn),
        .bank_lsb_i         (bank_lsb_i),
        .hash_en_i          (hash_en_i),
        .hash_seed_i        (hash_seed_i),
        .s_axi_awid    (s_axi_awid),    .s_axi_awaddr  (s_axi_awaddr),  .s_axi_awlen   (s_axi_awlen),
        .s_axi_awsize  (s_axi_awsize),  .s_axi_awburst (s_axi_awburst), .s_axi_awlock  (s_axi_awlock),
        .s_axi_awcache (s_axi_awcache), .s_axi_awprot  (s_axi_awprot),  .s_axi_awqos   (s_axi_awqos),
        .s_axi_awregion(s_axi_awregion),.s_axi_awuser  (s_axi_awuser),  .s_axi_awvalid (s_axi_awvalid),
        .s_axi_awready (s_axi_awready),
        .s_axi_wdata   (s_axi_wdata),   .s_axi_wstrb   (s_axi_wstrb),   .s_axi_wlast   (s_axi_wlast),
        .s_axi_wuser   (s_axi_wuser),   .s_axi_wvalid  (s_axi_wvalid),  .s_axi_wready  (s_axi_wready),
        .s_axi_bid     (s_axi_bid),     .s_axi_bresp   (s_axi_bresp),   .s_axi_buser   (s_axi_buser),
        .s_axi_bvalid  (s_axi_bvalid),  .s_axi_bready  (s_axi_bready),
        .s_axi_arid    (s_axi_arid),    .s_axi_araddr  (s_axi_araddr),  .s_axi_arlen   (s_axi_arlen),
        .s_axi_arsize  (s_axi_arsize),  .s_axi_arburst (s_axi_arburst), .s_axi_arlock  (s_axi_arlock),
        .s_axi_arcache (s_axi_arcache), .s_axi_arprot  (s_axi_arprot),  .s_axi_arqos   (s_axi_arqos),
        .s_axi_arregion(s_axi_arregion),.s_axi_aruser  (s_axi_aruser),  .s_axi_arvalid (s_axi_arvalid),
        .s_axi_arready (s_axi_arready),
        .s_axi_rid     (s_axi_rid),     .s_axi_rdata   (s_axi_rdata),   .s_axi_rresp   (s_axi_rresp),
        .s_axi_rlast   (s_axi_rlast),   .s_axi_ruser   (s_axi_ruser),   .s_axi_rvalid  (s_axi_rvalid),
        .s_axi_rready  (s_axi_rready),
        // scheduler vectors
        .sched_age_thresh_i (sched_age_thresh_i),
        .wr_sch_valid_o     (w_wr_sch_v),
        .wr_sch_pend_o      (w_wr_sch_pend),
        .wr_sch_bank_o      (w_wr_sch_bank),
        .wr_sch_row_o       (w_wr_sch_row),
        .wr_sch_col_o       (w_wr_sch_col),
        .wr_sch_older_o     (w_wr_sch_older),
        .wr_sch_age_exceed_o(w_wr_sch_agex),
        .wr_sch_old_o       (w_wr_sch_old),
        .wr_sch_qos_o       (w_wr_sch_qos),
        .rd_sch_valid_o     (w_rd_sch_v),
        .rd_sch_bank_o      (w_rd_sch_bank),
        .rd_sch_row_o       (w_rd_sch_row),
        .rd_sch_col_o       (w_rd_sch_col),
        .rd_sch_older_o     (w_rd_sch_older),
        .rd_sch_age_exceed_o(w_rd_sch_agex),
        .rd_sch_old_o       (w_rd_sch_old),
        .rd_sch_qos_o       (w_rd_sch_qos),
        .rd_slot_x_o        (w_rd_slot_x),
        .wr_slot_x_o        (w_wr_slot_x),
        .rd_push_id_o       (w_rd_push_id),
        .wr_push_id_o       (w_wr_push_id),
        // per-bank head records
        .bank_row_active_i  (w_bank_row_active[0]),
        .bank_open_row_i    (w_bank_open_row[0]),
        .wr_head_o          (w_wr_head),
        .wr_head2_o         (w_wr_head2),
        .rd_head_o          (w_rd_head),
        .rd_head2_o         (w_rd_head2),
        .wr_lu_o            (w_wr_lu),
        .rd_lu_o            (w_rd_lu),
        .wr_bank_cnt_o      (w_wr_bcnt),
        .rd_bank_cnt_o      (w_rd_bcnt),
        .wr_sch_blk_i       (w_wr_sch_blk),   // MC-037 streak block, applied by the exact records
        .rd_sch_blk_i       (w_rd_sch_blk),
        .sch_blk_act_i      (w_sch_blk_act),
        .sch_blk_chg_i      (w_sch_blk_chg),
        .rd_opening_i       (w_rd_opening),
        .sch_blk_chg_rd_bank_i (w_sch_blk_chg_rd_bank),
        .sch_blk_chg_wr_bank_i (w_sch_blk_chg_wr_bank),
        .ins_hold_o         (w_ins_hold),
        .iss_bank_i         (w_cand_bank),        // the pick core's winner bank
        // scheduler -> CAMs
        .wr_commit_valid_i  (w_wr_commit_v),
        .wr_commit_slot_i   (w_wr_commit_slot),
        .wr_commit_ready_o  (w_wr_commit_rdy),
        .wr_commit_ready_now_o(w_wr_commit_rdy_now),
        .rd_issue_valid_i   (w_rd_issue_v),
        .rd_issue_slot_i    (w_rd_issue_slot),
        .rd_issue_ready_o   (w_rd_issue_rdy),
        // DFI data
        .wr_cm_rd_valid_o   (w_cm_v),
        .wr_cm_rd_ready_i   (w_cm_rdy),
        .wr_cm_rd_data_o    (w_cm_data),
        .wr_cm_rd_strb_o    (w_cm_strb),
        .wr_cm_rd_last_o    (w_cm_last),
        .rd_dfi_ret_valid_i (w_ret_v),
        .rd_dfi_ret_ready_o (w_ret_rdy),
        .rd_dfi_ret_data_i  (w_ret_data),
        .rd_dfi_ret_resp_i  (w_ret_resp),
        .rd_dfi_ret_last_i  (w_ret_last),
        // observability
        .ev_aw_stall_o      (w_ev_aw_stall),
        .ev_ar_stall_o      (w_ev_ar_stall),
        .ev_ring_full_o     (w_ev_ring_full),
        .dbg_aw_slverr_o    (w_ev_aw_ragged),  // the ragged-AW event now means "an AW answered SLVERR" (FIXED / WRAP)
        .dbg_ar_slverr_o    (),
        .dbg_ret_orphan_o   (w_ev_ret_orphan),
        .busy_o             (),
        .agg_enable_i       (1'b0),            // no aggregation CAM on granite (AGG_DEPTH 0)
        .agg_age_i          ('0),
        .agg_bypass_thresh_i('0),
        .agg_idle_i         ('0),
        .agg_wr_merge_o     (),
        .agg_rd_merge_o     ()
    );
    wire _unused_rec = &{1'b0, w_wr_bcnt, w_rd_bcnt};

    // ======================================================================
    // Plane 2a: init plane (JEDEC sequencing + MR shadow + PHY handshake)
    // ======================================================================
    mc_init_plane #(
        .NUM_RANKS (NUM_RANKS),
        .NUM_BANKS (NUM_BANKS),
        .ROW_WIDTH (ROW_WIDTH)
    ) u_init_plane (
        .mc_clk             (aclk),
        .mc_rst_n           (aresetn),
        .memtype_i          (memtype_i),
        .t_init_wait_i      (t_init_wait_i),
        .t_dll_wait_i       (t_dll_wait_i),
        .t_mrd_wait_i       (t_mrd_wait_i),
        .t_rp_wait_i        (t_rp_wait_i),
        .t_rfc_wait_i       (t_rfc_wait_i),
        .mr0_i              (mr0_i),
        .mr1_i              (mr1_i),
        .mr2_i              (mr2_i),
        .mr3_i              (mr3_i),
        .lp_mr1_op_i        (lp_mr1_op_i),
        .lp_mr2_op_i        (lp_mr2_op_i),
        .lp_mr3_op_i        (lp_mr3_op_i),
        .init_restart_i     (init_restart_i),
        .dfi_init_start_o   (w_init_start),
        .dfi_init_complete_i(w_init_complete),
        .init_cmd_valid_o   (w_init_cmd_v),
        .init_cmd_op_o      (w_init_cmd_op),
        .init_cmd_bank_o    (w_init_cmd_bank),
        .init_cmd_row_o     (w_init_cmd_row),
        .init_busy_o        (),
        .init_done_o        (init_done_o),
        .init_state_o       (w_ev_init_state),
        .cl_o               (cl_o),
        .cwl_o              (cwl_o),
        .bl_o               (bl_o)
    );

    // ======================================================================
    // Plane 2: command scheduler (external-init mode; init lives in u_init_plane).
    // pumice_core's record configuration (MC-043 c31): BANK_PICK on exact
    // records, the record lock, the streak cap, the adaptive direction switch,
    // the row-hit lookup lane, the MC-034 head-record knobs. Granite keeps its
    // read-priority register (SCHED_POLICY.dir_mode, runtime, reset 0), its
    // reduced refresh options and its lean telemetry.
    // ======================================================================
    mc_scheduler_plane #(
        .HAS_PAGE_POLICY    (HAS_PAGE_POLICY),
        .PP_TIMEOUT_CLOSE   (PP_TIMEOUT_CLOSE),
        .PP_TELEMETRY       (1'b0),   // granite wires no *_STATS CSRs (the stat_* outputs below are open)
        .BANK_TW            (BANK_TW),
        .BANK_EVT_REG       (BANK_EVT_REG),
        .HAS_STALL_STATS    (1'b0),   // granite wires no STALL_* CSRs (the outputs below are open)
        .NUM_RANKS     (NUM_RANKS),
        .NUM_BANKS     (NUM_BANKS),
        .ROW_WIDTH     (ROW_WIDTH),
        .COL_WIDTH     (COL_WIDTH),
        .AXI_ID_WIDTH  (IW),
        .NUM_ENTRIES   (NUM_ENTRIES),
        .AGE_WIDTH     (AGE_WIDTH),
        .CMD_DELAY     (CMD_DELAY_EFF),
        .FAST_RD_RELEASE(GRANITE_FAST_RD_RELEASE),
        .FAST_REARM_SPAN(FAST_REARM_SPAN),
        .HAS_RD_PRIO   (GRANITE_SCHED_RD_PRIO),
        .BANK_AP_DRAIN_ARMED   (1'b1),
        // pumice_core's pair (MC-045): a drained bank auto-precharges only
        // where the page policy's predictor has armed it, and the predictor
        // also arms in page mode 0 (PP_OPEN_DRAIN_ARM below; the host's
        // open_page preset): a col_major walk's short rows close on drain,
        // a stream keeps its row. Measured on records against the FIFO-store
        // build, open_page: armed alone (no mode-0 arming) col_major_bl8
        // -8.0%, bl4 -10.9%; unarmed (granite's old 0) half_burst8 sweeps
        // -1.26% (a drained row closed under the next half burst).
        .BANK_DRAIN_CLOSE_ARMED(1'b1),
        .PP_OPEN_DRAIN_ARM     (1'b1),
        .BANK_AP_SIBLING_HOLD  (1'b1),
        .BANK_ROW_FIRE_STALE   (1'b1),
        .DIR_ADAPT     (1'b1),
        .DEMAND_PIPE   (1'b1),
        .HEAD_EXACT    (1'b1),
        .HAS_STREAK_CAP(1'b1),
        .REC_LOCK      (1'b1),
        .CAM_LOOKUP    (REC_LOOKUP),
        .RUNTIME_PICK_MODES(1'b0),
        .HAS_ZQ        (1'b0),
        // Init is owned by u_init_plane; the scheduler plane takes its
        // external-init mode (the same mode scoria's wrapper uses).
        .HAS_INIT_SEQUENCER(1'b0),
        .HAS_MODE_REGISTER (1'b0),
        .MAINT_EXTRA_WIDTH(1),
        .CLOSE_ON_DRAIN(1'b1),
        .DUAL_ISSUE    (DUAL_ISSUE),
        .SCHED_CORE    (mc_common_pkg::MC_SCHED_BANK_PICK),
        .HAS_CMD_HISTORY(1'b0),
        .REF_HAS_POSTPONE(1'b0),
        .REF_HAS_PULLIN  (1'b0),
        .REF_HAS_REFPB   (1'b0),
        .REF_HAS_DRAIN_BURST(1'b0)
    ) u_sched_plane (
        .rd_opening_o       (w_rd_opening),   // MC-043 hop bubble
        .aclk               (aclk),
        .fair_en_i          (fair_en_i),
        .fair_cap_i         (fair_cap_i),
        .rd_push_id_i       (w_rd_push_id),
        .wr_push_id_i       (w_wr_push_id),
        .restart_quiesce_en_i(1'b0),          // RESTART_QUIESCE 0 on granite
        .aresetn            (aresetn),
        .page_policy_i      (page_policy_i),
        .dual_issue_en_i    (w_dual_en),      // the pick core's row lane (MC-014)
        .fast_rd_en_i       (1'b1),           // FAST_RD_RELEASE always on when built (GRANITE_FAST_RD_RELEASE)
        .fast_rearm_span_i  (1'b1),           // selected whenever FAST_REARM_SPAN builds it
        .memtype_i          (memtype_i),
        .page_mode_i        (page_mode_i),
        .page_tr_init_i     (page_tr_init_i),
        .stall_bp_o         (),
        .stall_refresh_o    (),
        .stall_turnaround_o (),
        .stall_tccd_o       (),
        .stall_actlimit_o   (),
        .stall_banktimer_o  (),
        .stall_noreq_o      (),
        .stall_zq_o         (),
        .stat_page_hit_o    (),
        .stat_row_hit_o     (),
        .stat_page_miss_o   (),
        .stat_page_empty_o  (),
        .stat_act_o         (),
        .stat_pre_o         (),
        .stat_ref_o         (),
        .stat_ref_busy_o    (),
        .t_rcd_i            (w_t_rcd),
        .t_rp_i             (w_t_rp),
        .t_rp_ap_rd_i       (w_t_rp_ap_rd),
        .t_rp_ap_wr_i       (w_t_rp_ap_wr),
        .t_ras_i            (w_t_ras),
        .t_rc_i             (w_t_rc),
        .t_wr_i             (w_t_wr),
        .t_rtp_i            (w_t_rtp),
        .t_faw_i            (w_t_faw),
        .t_rrd_i            (w_t_rrd),
        .t_wtr_i            (w_t_wtr),
        .t_rtw_i            (w_t_rtw),
        .t_ccd_i            (w_t_ccd_eff),
        .t_ccd_l_i          (8'd0),
        .t_ccd_s_i          (8'd0),
        .t_rrd_l_i          (8'd0),
        .t_rrd_s_i          (8'd0),
        .t_refi_i           (w_t_refi),
        .refi_reload_i      (refi_reload_i),
        .t_rfc_i            (w_t_rfc),
        .refresh_burst_i    (refresh_burst_i),
        .ref_postpone_i     (4'd0),
        .ref_pullin_i       (4'd0),
        .ref_mode_i         (2'd0),
        .ref_trefi_pb_i     (ref_trefi_pb_i),
        .ref_trfc_pb_i      (ref_trfc_pb_i),
        .t_init_wait_i      (t_init_wait_i),
        .t_dll_wait_i       (t_dll_wait_i),
        .t_mrd_wait_i       (t_mrd_wait_i),
        .t_rp_wait_i        (t_rp_wait_i),
        .t_rfc_wait_i       (t_rfc_wait_i),
        .mr0_i              (mr0_i),
        .mr1_i              (mr1_i),
        .mr2_i              (mr2_i),
        .mr3_i              (mr3_i),
        .init_restart_i     (init_restart_i),
        .dfi_init_start_o   (),
        .dfi_init_complete_i(1'b0),
        .init_done_o        (),
        .cl_o               (),
        .cwl_o              (),
        .bl_o               (),
        .refresh_grant_o    (),
        .init_done_i        (init_done_o),
        .init_cmd_valid_i   (w_init_cmd_v),
        .init_cmd_op_i      (w_init_cmd_op),
        .init_cmd_bank_i    (w_init_cmd_bank),
        .init_cmd_row_i     (w_init_cmd_row),
        .refresh_req_i      (1'b0),
        .refresh_drain_i    (1'b0),
        .refresh_kind_i     (1'b0),
        .refresh_bank_i     ('0),
        .ap_mode_en_i       (1'b0),
        .ap_close_i         ('0),
        .timeout_pre_req_i  (1'b0),
        .timeout_pre_bank_i ('0),
        .wr_sch_valid_i     (w_wr_sch_v),
        .wr_sch_bank_i      (w_wr_sch_bank),
        .wr_sch_row_i       (w_wr_sch_row),
        .wr_sch_col_i       (w_wr_sch_col),
        .wr_sch_older_i     (w_wr_sch_older),
        .wr_sch_pend_i      (w_wr_sch_pend),
        .rd_sch_pend_i      ('0),
        .wr_sch_age_exceed_i(w_wr_sch_agex),
        .wr_sch_old_i       (w_wr_sch_old),
        .wr_sch_qos_i       (w_wr_sch_qos),
        .wr_sch_head_rel_i  (16'd0),           // the FR-FCFS core's input; unread on BANK_PICK
        .wr_head_i          (w_wr_head),
        .wr_head2_i         (w_wr_head2),
        .wr_commit_ready_i  (w_wr_commit_rdy),
        .wr_commit_ready_now_i  (w_wr_commit_rdy_now),
        .wr_commit_valid_o  (w_wr_commit_v),
        .wr_commit_slot_o   (w_wr_commit_slot),
        .rd_sch_valid_i     (w_rd_sch_v),
        .rd_sch_bank_i      (w_rd_sch_bank),
        .rd_sch_row_i       (w_rd_sch_row),
        .rd_sch_col_i       (w_rd_sch_col),
        .rd_sch_older_i     (w_rd_sch_older),
        .rd_sch_age_exceed_i(w_rd_sch_agex),
        .rd_sch_old_i       (w_rd_sch_old),
        .rd_sch_qos_i       (w_rd_sch_qos),
        .rd_sch_head_rel_i  (16'd0),
        .rd_push_bank_i     ('0),              // ROW_HIT_HELD (FR-FCFS only): unread
        .rd_push_row_i      ('0),
        .wr_push_bank_i     ('0),
        .wr_push_row_i      ('0),
        .rd_slot_x_i        (w_rd_slot_x),     // MC-043 record lock: the CAMs' per-slot facts
        .wr_slot_x_i        (w_wr_slot_x),
        .rd_head_i          (w_rd_head),
        .rd_head2_i         (w_rd_head2),
        .wr_lu_i            (w_wr_lu),
        .rd_lu_i            (w_rd_lu),
        .dir_adapt_en_i     (dir_adapt_en_i),
        .dir_wr_hi_i        (dir_wr_hi_i),
        .dir_wr_lo_i        (dir_wr_lo_i),
        .dir_idle_i         (dir_idle_i),
        .dir_starve_i       (dir_starve_i),
        .dir_close_i        (dir_close_i),
        .dir_close_excl_i   (dir_close_excl_i),
        .wr_sch_blk_o       (w_wr_sch_blk),   // MC-037 streak-block export to the exact records
        .rd_sch_blk_o       (w_rd_sch_blk),
        .sch_blk_act_o      (w_sch_blk_act),
        .sch_blk_chg_o      (w_sch_blk_chg),
        .sch_blk_chg_rd_bank_o (w_sch_blk_chg_rd_bank),
        .sch_blk_chg_wr_bank_o (w_sch_blk_chg_wr_bank),
        .ins_hold_i         (w_ins_hold),
        .rd_issue_ready_i   (w_rd_issue_rdy),
        .rd_issue_valid_o   (w_rd_issue_v),
        .rd_issue_slot_o    (w_rd_issue_slot),
        .wr_commit_cand_o   (),
        .rd_issue_cand_o    (),
        .cand_bank_o        (w_cand_bank),
        .cand_second_o      (),
        .rd_ret_busy_i      (w_rd_ret_busy),
        .sched_order_mode_i (sched_order_mode_i),
        .sched_row_sel_i    (sched_row_sel_i),
        .sched_col_sel_i    (sched_col_sel_i),
        .sched_access_pref_i(sched_access_pref_i),
        .sched_wr_high_wm_i (sched_wr_high_wm_i),
        .sched_wr_batch_max_i(sched_wr_batch_max_i),
        .sched_wr_low_wm_i  (sched_wr_low_wm_i),
        .sched_rd_prio_en_i (sched_rd_prio_en_i),
        .sched_wr_starve_i  (sched_wr_starve_i),
        .sched_wr_burst_i   (sched_wr_burst_i),
        .sched_prio_sub_i   (sched_prio_sub_i),
        .sched_qos_en_i     (sched_qos_en_i),
        .cmd_valid_o        (w_cmd_v),
        .cmd_ready_i        (w_cmd_rdy),
        .cmd_op_o           (w_cmd_op),
        .cmd_rank_o         (w_cmd_rank),
        .cmd_bank_o         (w_cmd_bank),
        .cmd_row_o          (w_cmd_row),
        .cmd_col_o          (w_cmd_col),
        .cmd_ap_o           (w_cmd_ap),
        .cmd_extra_o        (w_cmd_mrr),
        .cmd2_act_o         (w_cmd2_act),
        .cmd2_pre_o         (w_cmd2_pre),
        .cmd2_bank_o        (w_cmd2_bank),
        .cmd2_row_o         (w_cmd2_row),
        .maint_req_i        (w_trn_req),
        .maint_grant_o      (w_trn_grant),
        .maint_op_i         (w_trn_op),
        .maint_bank_i       (w_trn_bank),
        .maint_row_i        (w_trn_row),
        .maint_col_i        ('0),
        .maint_extra_i      (w_trn_mrr),
        .maint_busy_i       (w_cal_busy),
        .bank_row_active_o  (w_bank_row_active),
        .bank_open_row_o    (w_bank_open_row),
        .busy_o             (),
        .cmd_accept_o       (w_ev_accept),
        .pick_evt_o         (w_pick_evt),     // the pick (PERF row outcome)
        .cmd_accept_op_o    (w_ev_accept_op),
        .dbg_dir_flip_o     (w_ev_dir_flip),
        .dbg_dir_o          (w_ev_dir),
        .dbg_dir_cause_o    (w_ev_dir_cause),
        .dbg_dir_batch_o    (w_ev_dir_batch),
        .dbg_ref_pending_o  (w_ev_ref_pending),
        .dbg_accept_to_pre_o(w_ev_to_pre),
        .cmd_bg_o           (),
        .zq_req_i           (1'b0),
        .zq_grant_o         (),
        .t_zqcs_i           (16'd0)
    );

    // ======================================================================
    // Plane 2b: training plane (LPDDR2 ZQ + DQ cal)
    // ======================================================================
    mc_training_plane #(
        .NUM_SLOTS      (2),
        .BKW            (BKW),
        .ROW_WIDTH      (ROW_WIDTH),
        .EXTRA_WIDTH    (1),
        .CAL_DATA_WIDTH (DFI_DATA_WIDTH),
        .HAS_LP_ZQ      (HAS_LPDDR2),
        .HAS_LP_DQ_CAL  (HAS_LPDDR2)
    ) u_train_plane (
        .mc_clk          (aclk),
        .mc_rst_n        (aresetn),
        .init_done_i     (init_done_o),
        .memtype_i       (memtype_i),
        .demand_i        ((|w_wr_sch_v) || (|w_rd_sch_v)),
        .zq_en_i         (zq_en_i),
        .zq_defer_en_i   (zq_defer_en_i),
        .zq_interval_i   (zq_interval_i),
        .t_zqcs_i        (t_zqcs_i),
        .t_zqcl_i        (t_zqcl_i),
        .zq_overdue_max_i(zq_overdue_max_i),
        .cal_start_i     (cal_start_i),
        .cal_abort_i     (cal_abort_i),
        .t_mrr_i         (t_mrr_i),
        .t_readout_i     (t_readout_i),
        .trn_cmd_req_o   (w_trn_req),
        .trn_cmd_grant_i (w_trn_grant),
        .trn_cmd_op_o    (w_trn_op),
        .trn_cmd_bank_o  (w_trn_bank),
        .trn_cmd_row_o   (w_trn_row),
        .trn_cmd_mrr_o   (w_trn_mrr),
        .dfi_clk         (dfi_clk),
        .dfi_rstn        (dfi_rstn),
        .cal_expect_o    (w_cal_expect),
        .cal_data_i      (w_cal_data),
        .cal_valid_i     (w_cal_valid),
        .cal_busy_o      (w_cal_busy),
        .cal_done_o      (cal_done_o),
        .cal_err_o       (cal_err_o),
        .mrr32_data_o    (mrr32_data_o),
        .mrr40_data_o    (mrr40_data_o),
        .zq_busy_o       (zq_busy_o),
        .zq_overdue_o    (zq_overdue_o),
        .zqcs_total_o    (zqcs_total_o)
    );

    // ======================================================================
    // Plane 3: DFI plane
    // ======================================================================
    // Read-return FIFO depth. mc_dfi_rd_aligner has no back-pressure on
    // dfi_rddata_valid, so its FIFO must hold every beat the ring cannot take
    // yet. On one clock the ring takes a beat per cycle and DFI_RD_FIFO_DEPTH
    // (4) is enough; across the CDC the drain runs at aclk behind a pointer
    // synchroniser, so the bound is the reads the ring holds in flight.
    localparam int DFI_RD_FIFO_EFF = ((DFI_RD_FIFO_DEPTH > 0) && !DFI_CDC_EN)
                                   ? DFI_RD_FIFO_DEPTH : (RD_RET_DEPTH * BURST_WORDS);
    // Write-data FIFO depth. The drain stages a burst CMD_DELAY_EFF cycles
    // ahead of its WR; across the CDC the staged token follows the last word
    // by one more cycle (mc_dfi_cdc, memory-controllers BUG-002). A FIFO that
    // cannot hold that lead plus a burst settles at its full depth, and from
    // then on the drain's last word -- and so the token -- lands only as the
    // serializer pops, after the WR is already at the head: 4 held cycles on
    // a 24-write stream at depth 16, 0 at 32 (2026-11-06). Same clock: as
    // given (16 measured cycle-identical to 32 there).
    localparam int DFI_WD_FIFO_NEED = CMD_DELAY_EFF + 1 + BURST_WORDS;
    localparam int DFI_WD_FIFO_EFF  = (!DFI_CDC_EN || (DFI_WD_FIFO_DEPTH >= DFI_WD_FIFO_NEED))
                                    ? DFI_WD_FIFO_DEPTH : (1 << $clog2(DFI_WD_FIFO_NEED));
    // Command FIFO depth. Same clock: as given (4 measured cycle-identical).
    // Across the CDC a 4-deep async FIFO streams at ~0.58 commands per cycle
    // (handbook cdc.md, measured), and a stall here sits BEHIND the
    // scheduler's fire where the arbiter's JEDEC counters cannot see it, so
    // the stream drains compressed (the TASK-007 class). 32 for any crossing
    // build; the formal LINERATE task on mc_dfi_cdc proves 8 already streams,
    // 32 is margin. (pumice BUG-033, 2026-11-07, cleared this FIFO as the
    // cause but found the hazard.)
    localparam int DFI_CMD_FIFO_EFF = (!DFI_CDC_EN || (DFI_CMD_FIFO_DEPTH >= 32))
                                    ? DFI_CMD_FIFO_DEPTH : 32;

    mc_dfi_2p1_plane #(
        .NUM_RANKS       (NUM_RANKS),
        .NUM_BANKS       (NUM_BANKS),
        .ROW_WIDTH       (ROW_WIDTH),
        .COL_WIDTH       (COL_WIDTH),
        .DFI_RATE        (DFI_RATE),
        .DRAM_BEAT_WIDTH (DRAM_BEAT_WIDTH),
        .DFI_BEATS_PER_BURST  (BL_PUMICE),
        .N_SUBCMD        (N_SUBCMD),
        .SUB_COL_STRIDE  (SUB_COL_STRIDE),
        .SUB_PHASE_STRIDE(SUB_PHASE_STRIDE),
        .SUBW_MAX        (SUBW_MAX),
        .BURST_WORDS     (BURST_WORDS),
        .RD_MAX_OUTSTANDING(RD_RET_DEPTH),
        .RD_FIFO_DEPTH   (DFI_RD_FIFO_EFF),
        .WD_FIFO_DEPTH   (DFI_WD_FIFO_EFF),
        .CMD_FIFO_DEPTH  (DFI_CMD_FIFO_EFF),
        .DFI_CDC_EN      (DFI_CDC_EN),
        .CMD_FALLTHRU    (GRANITE_DFI_CMD_FALLTHRU),
        .CMD_HISTORY_EN  (0),
        .HIST_T_RFC      (0),
        .HIST_T_RTW      (0),
        .HIST_T_WTR      (0),
        .DUAL_ISSUE      (DUAL_ISSUE)
    ) u_dfi_plane (
        .ctl_clk            (aclk),
        .ctl_rstn           (aresetn),
        .cmd_valid_i        (w_cmd_v),
        .cmd_ready_o        (w_cmd_rdy),
        .cmd_data_i         (w_cmd_data),
        .wd_valid_i         (w_cm_v),
        .wd_ready_o         (w_cm_rdy),
        .wd_data_i          ({w_cm_last, w_cm_strb, w_cm_data}),
        .rd_valid_o         (w_ret_v),
        .rd_ready_i         (w_ret_rdy),
        .rd_data_o          ({w_ret_last, w_ret_resp, w_ret_data}),
        .rd_ret_busy_o      (w_rd_ret_busy),
        .init_start_i       (w_init_start),
        .init_complete_o    (w_init_complete),
        .rd_beat_lost_o     (w_ev_rd_beat_lost),
        .dfi_clk            (dfi_clk),
        .dfi_rstn           (dfi_rstn),
        .memtype_i          (memtype_i),
        .rd_phase_i         (rd_phase_i),
        .wr_phase_i         (wr_phase_i),
        .row_phase_i        (row_phase_i),    // every non-column command; the row lane rides it
        .t_phy_wrlat_i      (t_phy_wrlat_i),
        .t_rddata_en_i      (t_rddata_en_i),
        .gear_i             (gear_i),
        .n_subcmd_i         (w_n_subcmd),
        .sub_col_stride_i   (w_sub_col_stride),
        .sub_phase_stride_i (w_sub_phase_stride),
        .dfi_address_o      (dfi_address_o),
        .dfi_bank_o         (dfi_bank_o),
        .dfi_cas_n_o        (dfi_cas_n_o),
        .dfi_ras_n_o        (dfi_ras_n_o),
        .dfi_we_n_o         (dfi_we_n_o),
        .dfi_cs_n_o         (dfi_cs_n_o),
        .dfi_odt_o          (dfi_odt_o),
        .dfi_wrdata_o       (dfi_wrdata_o),
        .dfi_wrdata_en_o    (dfi_wrdata_en_o),
        .dfi_wrdata_mask_o  (dfi_wrdata_mask_o),
        .dfi_rddata_en_o    (dfi_rddata_en_o),
        .dfi_rddata_i       (dfi_rddata_i),
        .dfi_rddata_valid_i (dfi_rddata_valid_i),
        .cal_expect_i       (w_cal_expect),
        .cal_data_o         (w_cal_data),
        .cal_valid_o        (w_cal_valid),
        .dfi_init_start_o   (dfi_init_start_o),
        .dfi_init_complete_i(dfi_init_complete_i)
    );

    // ======================================================================
    // Performance counters (GRANITE_PERF_CNT): mc_perf_counters
    // ======================================================================
    // Taps, as gabbro_core's (all aclk, all already nets of this core):
    //   commands   the scheduler's command stream at its accept into the DFI
    //              plane (w_cmd_v && w_cmd_rdy), plus the row lane (w_cmd2_*)
    //              that rides the same word. Counted before the DDR2 / LPDDR2
    //              formatter, so the same count holds for both memtypes, and
    //              in aclk whatever DFI_CDC_EN is.
    //   row class  at the PICK: the plane's pick_evt_o (the command as the
    //              pick core fires it, before the release delay), the
    //              read issue (w_rd_issue_v / slot), the bank image, the exact
    //              head records (w_rd_head) and the record CAM's rows (w_rd_sch_row)
    //   AXI read   s_axi_ar* / s_axi_r* at the core. R interleaves across ids
    //              on the record store (its return FIFO answers in issue
    //              order): R_PER_ID = 1, as pumice_core.
    generate if (GRANITE_PERF_CNT) begin : g_perf
        mc_perf_counters #(
            .NUM_BANKS    (NUM_BANKS),
            .ROW_WIDTH    (ROW_WIDTH),
            .NUM_ENTRIES  (NUM_ENTRIES),
            .AXI_ID_WIDTH (IW),
            .HEAD_LAG     (1'b0),             // the record store's head records are exact
            .R_PER_ID     (1'b1),             // R interleaves ids (the record return FIFO)
            .ROW_CLASS_EN (1'b1)
        ) u_perf (
            .aclk          (aclk),
            .aresetn       (aresetn),
            .snap_i        (perf_snap_i),
            .cmd_fire_i    (w_cmd_v && w_cmd_rdy),
            .cmd_op_i      (w_cmd_op),
            .cmd_ap_i      (w_cmd_ap),
            .cmd2_act_i    (DUAL_ISSUE && w_cmd2_act),
            .cmd2_pre_i    (DUAL_ISSUE && w_cmd2_pre),
            .pick_i        (w_pick_evt),
            .rd_head_i     (w_rd_head),
            .rd_head2_i    (w_rd_head2),
            .rd_slot_row_i (w_rd_sch_row),
            .rd_issue_i    (w_rd_issue_v && w_rd_issue_rdy),
            .rd_issue_slot_i(w_rd_issue_slot),
            .bank_open_i   (w_bank_row_active[0]),
            .arvalid_i     (s_axi_arvalid),
            .arready_i     (s_axi_arready),
            .rvalid_i      (s_axi_rvalid),
            .rready_i      (s_axi_rready),
            .rlast_i       (s_axi_rlast),
            .rid_i         (s_axi_rid),
            .cycles_o      (perf_stat_o.cycles),
            .cmd_rd_o      (perf_stat_o.cmd_rd),
            .cmd_rda_o     (perf_stat_o.cmd_rda),
            .cmd_wr_o      (perf_stat_o.cmd_wr),
            .cmd_wra_o     (perf_stat_o.cmd_wra),
            .cmd_act_o     (perf_stat_o.cmd_act),
            .cmd_pre_o     (perf_stat_o.cmd_pre),
            .row_hit_o     (perf_stat_o.row_hit),
            .row_empty_o   (perf_stat_o.row_empty),
            .row_conflict_o(perf_stat_o.row_conflict),
            .ar_stall_o    (perf_stat_o.ar_stall),
            .rdq_occ_sum_o (perf_stat_o.rdq_occ_sum),
            .rdq_occ_max_o (perf_stat_o.rdq_occ_max),
            .rd_lat_sum_o  (perf_stat_o.rd_lat_sum),
            .rd_lat_cnt_o  (perf_stat_o.rd_lat_cnt)
        );
    end else begin : g_no_perf
        assign perf_stat_o = '0;
        wire _unused_perf = &{1'b0, perf_snap_i, w_pick_evt};
    end endgenerate

    // ======================================================================
    // Ocelus observability plane (HAS_MON): port monitors on s_axi_*, the
    // internal events above, everything out on m_axil_mon_*
    // ======================================================================
    mc_ocelus_plane #(
        .HAS_MON         (HAS_MON),
        .AXI_ID_WIDTH    (IW),
        .AXI_ADDR_WIDTH  (AW),
        .MON_ADDR_WIDTH  (32),
        .ACLK_MHZ        (MON_ACLK_MHZ),
        .UNIT_ID         (MON_UNIT_ID),
        .AGENT_RD        (MON_AGENT_RD),
        .AGENT_WR        (MON_AGENT_WR),
        .AGENT_CORE      (MON_AGENT_CORE)
    ) u_ocelus_plane (
        .aclk                    (aclk),
        .aresetn                 (aresetn),
        .tap_arid                (s_axi_arid),
        .tap_araddr              (s_axi_araddr),
        .tap_arlen               (s_axi_arlen),
        .tap_arvalid             (s_axi_arvalid),
        .tap_arready             (s_axi_arready),
        .tap_rid                 (s_axi_rid),
        .tap_rresp               (s_axi_rresp),
        .tap_rlast               (s_axi_rlast),
        .tap_rvalid              (s_axi_rvalid),
        .tap_rready              (s_axi_rready),
        .tap_awid                (s_axi_awid),
        .tap_awaddr              (s_axi_awaddr),
        .tap_awlen               (s_axi_awlen),
        .tap_awvalid             (s_axi_awvalid),
        .tap_awready             (s_axi_awready),
        .tap_wlast               (s_axi_wlast),
        .tap_wvalid              (s_axi_wvalid),
        .tap_wready              (s_axi_wready),
        .tap_bid                 (s_axi_bid),
        .tap_bresp               (s_axi_bresp),
        .tap_bvalid              (s_axi_bvalid),
        .tap_bready              (s_axi_bready),
        .ev_cal_err_i            (cal_err_o),
        .ev_zq_overdue_i         (zq_overdue_o),
        .ev_ref_pending_i        (w_ev_ref_pending),
        .ev_aw_ragged_i          (w_ev_aw_ragged),
        .ev_rd_beat_lost_i       (w_ev_rd_beat_lost),
        .ev_ret_orphan_i         (w_ev_ret_orphan),
        .ev_init_done_i          (init_done_o),
        .ev_init_state_i         (w_ev_init_state),
        .ev_dir_flip_i           (w_ev_dir_flip),
        .ev_dir_i                (w_ev_dir),
        .ev_dir_cause_i          (w_ev_dir_cause),
        .ev_dir_batch_i          (w_ev_dir_batch),
        .ev_cmd_accept_i         (w_ev_accept),
        .ev_cmd_accept_op_i      (w_ev_accept_op),
        .ev_accept_to_pre_i      (w_ev_to_pre),
        .ev_store_wr_full_i      (w_ev_aw_stall),
        .ev_store_rd_full_i      (w_ev_ar_stall),
        .ev_ring_full_i          (w_ev_ring_full),
        .cfg_rd_enable           (mon_cfg_i.rd_enable),
        .cfg_wr_enable           (mon_cfg_i.wr_enable),
        .cfg_core_enable         (mon_cfg_i.core_enable),
        .cfg_error_enable        (mon_cfg_i.error_enable),
        .cfg_compl_enable        (mon_cfg_i.compl_enable),
        .cfg_timeout_enable      (mon_cfg_i.timeout_enable),
        .cfg_threshold_enable    (mon_cfg_i.threshold_enable),
        .cfg_timeout_us          (mon_cfg_i.timeout_us),
        .cfg_freq_sel            (mon_cfg_i.freq_sel),
        .cfg_active_threshold    (mon_cfg_i.active_threshold),
        .cfg_latency_threshold   (mon_cfg_i.latency_threshold),
        .cfg_axi_pkt_mask        (mon_cfg_i.axi_pkt_mask),
        .cfg_core_ev_en          (mon_cfg_i.core_ev_en),
        .cfg_err_select          (mon_cfg_i.err_select),
        .cfg_base_addr           (mon_cfg_i.base_addr),
        .cfg_limit_addr          (mon_cfg_i.limit_addr),
        .cfg_flush_watermark     (mon_cfg_i.flush_watermark),
        .cfg_err_base_addr       (mon_cfg_i.err_base_addr),
        .cfg_err_limit_addr      (mon_cfg_i.err_limit_addr),
        .cfg_err_flush_watermark (mon_cfg_i.err_flush_watermark),
        .m_axil_awvalid          (m_axil_mon_awvalid),
        .m_axil_awready          (m_axil_mon_awready),
        .m_axil_awaddr           (m_axil_mon_awaddr),
        .m_axil_awprot           (m_axil_mon_awprot),
        .m_axil_wvalid           (m_axil_mon_wvalid),
        .m_axil_wready           (m_axil_mon_wready),
        .m_axil_wdata            (m_axil_mon_wdata),
        .m_axil_wstrb            (m_axil_mon_wstrb),
        .m_axil_bvalid           (m_axil_mon_bvalid),
        .m_axil_bready           (m_axil_mon_bready),
        .m_axil_bresp            (m_axil_mon_bresp),
        .irq_o                   (mon_irq_o),
        .err_rec_count           (mon_stat_o.err_rec_count),
        .rd_error_count          (mon_stat_o.rd_error_count),
        .wr_error_count          (mon_stat_o.wr_error_count),
        .rd_compl_count          (mon_stat_o.rd_compl_count),
        .wr_compl_count          (mon_stat_o.wr_compl_count),
        .core_error_count        (mon_stat_o.core_error_count),
        .dropped_count           (mon_stat_o.dropped_count)
    );

endmodule : granite_core
