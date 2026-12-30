// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: diorite_core
// Purpose: diorite (perf-efficient class, DDR4 / LPDDR4) controller core.
//          gabbro_core's composition (granite's, on the per-bank FIFO store)
//          on the DDR4 stack; the reference wiring for every DDR4 piece is
//          andesite (andesite_core / andesite_scheduler_plane):
//            1. mc_axi4_plane            (the single axi4-plane: record intakes,
//               write padder, read return ring)                   = gabbro
//            2. mc_store_bank_fifo       (the per-bank FIFO store)  = gabbro
//            3. mc_xddr4_init_sequencer  (JESD79-4 power-up: RESET#, CKE,
//               + mc_xddr4_mode_register  MR3, MR6, MR5, MR4, MR2, MR1, MR0,
//                                         ZQCL, tDLLK / tZQinit; MR shadow)
//            4. mc_xddr4_refresh_ctrl    (elastic refresh + fine-granularity
//                                         tRFC select, outside the scheduler)
//            5. mc_xddr4_zq_ctrl         (periodic ZQCS -> the scheduler's ZQ port)
//            6. mc_scheduler_plane       (BANK_PICK core, external init and
//                                         refresh, HAS_ZQ = 1, NUM_BG = 4:
//                                         the bank-group stand-in)    = granite knobs
//            7. mc_xddr4_training_plane  (write leveling live; read leveling
//                                         and CA training built, held off)
//            8. mc_dfi_4p0_plane         (DFI 4.0 datapath + the crossing)
//            9. mc_ocelus_plane          (Ocelus port monitors + events) = gabbro
//          No mc_storage_plane, no mc_ras_plane. CSR / timer ports are simple
//          inputs, driven by diorite_csr in diorite_top_geared.
//
//          BANK GROUPS. NUM_BANKS is the flat bank index {BG, BA}: bank[3:2] is
//          the bank group, bank[1:0] the bank in it (16 = 4 x 4, a x8 DDR4).
//          The axi4-plane maps 4 bank bits with HAS_BG = 0. Its own bank-group
//          field (HAS_BG = 1) is not used: mc_rec_wr_intake / mc_rec_rd_intake
//          leave the mapper's bg_o unconnected, so a BG address field would be
//          dropped and addresses that differ only in BG would alias onto one
//          {bank, row, col} (memory-controllers MC-066). Folding the group
//          into the bank index keeps every address distinct, and it is the
//          layout mc_scheduler_plane's stand-in assumes: cmd_bg_o =
//          cmd_bank_o[BKW-1 -: BGW]. dfi_bank_o carries the 4-bit flat index
//          and dfi_bg_o the group; a PHY takes BA = dfi_bank_o[1:0].
//          Mapping, checked at a non-symmetric input: flat bank 4'b1001 ->
//          BG 2'b10, BA 2'b01 (not BG 01 / BA 10, which a reversed slice
//          would give). The init MRS index i (0..6, mc_xddr4_init_sequencer
//          cmd_bank) rides the flat bank as {1'b0, i}: MR4 = 3'b100 -> flat
//          4'b0100 -> BG 2'b01, BA 2'b00, which is JESD79-4's MR4 address
//          (BG0 = 1, BA1:BA0 = 00); MR3 = 3'b011 -> BG 00, BA 11.
//
// Parameters (defaults = diorite_pkg, the sim design point):
//   - AXI_ID_WIDTH / AXI_ADDR_WIDTH: host AXI id / address widths (8 / 32)
//   - NUM_RANKS 1, NUM_CS = NUM_RANKS, NUM_BANKS 16 (flat {BG, BA}), NUM_BG 4,
//     ROW_WIDTH 15, COL_WIDTH 10, ADDR_WIDTH 18 (the DFI address)
//   - DFI_RATE 4 (must equal the PHY's nphases), DRAM_BEAT_WIDTH 64 (DFI data
//     per phase), DRAM_DEVICE_WIDTH 32 (the DQ bus), DRAM_BL 8
//   - store, scheduler, DFI and Ocelus knobs: as gabbro_core, values in
//     diorite_pkg / diorite_sched_cfg.svh
//   - FIXED_TIMINGS + T_*: compile-time JEDEC timings in mc_clk cycles
// Notes:
//   - dfi_reset_n_o and dfi_cke_o are aclk-domain levels (the init
//     sequencer's latches); dfi_cke_o is registered onto dfi_clk inside
//     mc_dfi_4p0_plane, dfi_reset_n_o is not. A split-clock integration must
//     treat RESET# as a quasi-static level (as gabbro_core).
//   - aresetn / dfi_rstn are used as given (gabbro_core's convention); the
//     top synchronizes them.
//   - Gaps in the shared DDR4 blocks, each wired as the block allows and
//     named MC-066 where it sits below: the init sequencer starts out of
//     reset without waiting for dfi_init_complete and has no restart
//     quiesce; mc_dfi_4p0_plane has no row lane, no read-return busy and no
//     lost-beat event; the training plane's MPC opcode has no slot in the
//     DFI 4.0 command word.
//
// Documentation: perf-efficient-ip/diorite-ddr4-lpddr4/config/product_config.md
`timescale 1ns / 1ps

`include "reset_defs.svh"

module diorite_core
    import mc_common_pkg::*;
    import diorite_pkg::*;
#(
    // the scheduler settings (CFG_*): one file per controller, see its header
`include "diorite_sched_cfg.svh"
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int NUM_RANKS      = DIORITE_NUM_RANKS,
    parameter int NUM_CS         = NUM_RANKS,
    parameter int NUM_BANKS      = DIORITE_NUM_BANKS,
    parameter int NUM_BG         = DIORITE_NUM_BG,
    parameter int ROW_WIDTH      = DIORITE_ROW_WIDTH,
    parameter int COL_WIDTH      = DIORITE_COL_WIDTH,
    parameter int ADDR_WIDTH     = DIORITE_ADDR_WIDTH,
    parameter int DFI_RATE       = DIORITE_DFI_RATE,
    parameter int DRAM_BEAT_WIDTH   = DIORITE_DRAM_BEAT_WIDTH,
    parameter int DRAM_DEVICE_WIDTH = DIORITE_DRAM_DEVICE_WIDTH,
    parameter int DRAM_BL           = DIORITE_DRAM_BL,
    parameter int NUM_ENTRIES    = CFG_NUM_ENTRIES,
    parameter int RD_RET_DEPTH   = 32,
    parameter int CMD_DELAY      = 0,
    parameter int AGE_WIDTH      = 16,
    // The fast release's span re-arm (BUG-009), as gabbro.
    parameter bit FAST_REARM_SPAN = CFG_FAST_REARM_SPAN,
    // Storage backend, as gabbro: 1 = mc_store_bank_fifo (BANK_PICK only),
    // 0 = archived; an elaboration error.
    parameter int STORE_BACKEND  = 1,
    // STORE_QUEUES: mc_store_bank_fifo NUM_QUEUES. 0 (default) = one queue per
    // bank and direction (16 per direction here); N > 0 = N tag-bound queues.
    parameter int STORE_QUEUES   = 0,
    // FIFO store queue depth per (direction, bank); 0 = NUM_ENTRIES. 8 =
    // gabbro's MC-065 point, not measured on DDR4.
    parameter int BANK_FIFO_DEPTH = 8,
    parameter bit HEAD2_EN        = 1'b1,// FIFO store: 0 = one head record per bank
    // 0 = aclk and dfi_clk are one clock: no DFI crossing, synchronous FIFOs
    parameter bit DFI_CDC_EN     = 1'b1,
    // AXI-plane knobs, gabbro defaults:
    parameter int AXI_SKID_DEPTH   = 2,
    parameter bit NARROW_EN        = 1'b0, // the FPGA SKU value (granite)
    // Scheduler knobs, gabbro defaults:
    parameter bit HAS_PAGE_POLICY   = CFG_HAS_PAGE_POLICY,
    parameter int BANK_CAP_MIXED    = 6,
    // Store pool age (granite MC-058, as gabbro): oldest-first across the bank
    // queues as the pick's tie-break (SCHED_POLICY.age_thresh, reset 4).
    parameter bit HAS_AGE           = 1'b1,
    parameter bit PP_TIMEOUT_CLOSE  = CFG_PP_TIMEOUT_CLOSE,
    // per-bank timer width: 5 covers the T_* below (tRC 10, tWR 7 at 200 MHz);
    // a CSR value above 31 arms mc_bank_timers' out-of-range guard (ISSUE-010)
    parameter int BANK_TW           = CFG_BANK_TW,
    parameter bit BANK_EVT_REG      = CFG_BANK_EVT_REG,
    // Performance counters (mc_perf_counters), as gabbro: 0 = not built.
    parameter bit DIORITE_PERF_CNT  = 1'b0,
    // Ocelus observability (mc_ocelus_plane)
    parameter bit HAS_MON           = 1'b0,
    parameter int MON_ACLK_MHZ      = DIORITE_ACLK_MHZ,
    parameter logic [7:0]  MON_UNIT_ID   = 8'h20,
    parameter logic [15:0] MON_AGENT_RD  = 16'h0010,
    parameter logic [15:0] MON_AGENT_WR  = 16'h0011,
    parameter logic [15:0] MON_AGENT_CORE = 16'h0012,
    // mc_dfi_4p0_plane's default (crossing builds raise it to 32 below)
    parameter int DFI_CMD_FIFO_DEPTH = 8,
    // as gabbro (crossing builds raise it to the lead + a burst below)
    parameter int DFI_WD_FIFO_DEPTH  = 16,
    // same-clock builds only; with the crossing on it is RD_RET_DEPTH x BURST_WORDS
    parameter int DFI_RD_FIFO_DEPTH  = 4,
    // Compile-time JEDEC timings (granite_core's FIXED_TIMINGS mux). 1 = the
    // scheduler compares against the T_* constants and the TIMINGS CSRs are
    // ignored; 0 = the CSR inputs (default). The T_* defaults are the sim
    // design point: DDR4-1600 (x8, 4 Gb, 1 KB page) at a 200 MHz mc_clk, 4 CK
    // per mc cycle, each ns minimum rounded UP to mc cycles; tWR / tWTR
    // command to command (CWL 9 + BL/2 4 + the JEDEC term, nCK): tWR 15 ns ->
    // 25 nCK = 31.25 ns -> 7; tWTR_L 7.5 ns -> 19 nCK = 23.75 ns -> 5. T_FAW
    // 25 ns -> 5; T_RRD / T_CCD the different-group values (1), the
    // same-group values are T_RRD_L / T_CCD_L (2, 2). T_RTW = (RL + BL/2 + 2
    // - WL) nCK = 8 nCK = 10 ns -> 2. NOT board-validated: FIXED_TIMINGS stays
    // 0 until a diorite board point measures them.
    parameter bit FIXED_TIMINGS  = 1'b0,
    parameter int T_RCD  = 3,    parameter int T_RP  = 3,  parameter int T_RAS = 7,
    parameter int T_RC   = 10,   parameter int T_WR  = 7,  parameter int T_RTP = 2,
    parameter int T_FAW  = 5,    parameter int T_RRD = 1,  parameter int T_WTR = 5,
    parameter int T_RTW  = 2,    parameter int T_CCD = 1,
    parameter int T_RRD_L = 2,   parameter int T_CCD_L = 2,
    parameter int T_REFI = 1560, parameter int T_RFC = 52,

    parameter int BYTE_OFFSET_WIDTH = $clog2(DRAM_DEVICE_WIDTH / 8),
    parameter int BL_SHIFT   = (DRAM_BEAT_WIDTH > DRAM_DEVICE_WIDTH)
                             ? $clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH) : 0,
    parameter int BL_PUMICE  = DRAM_BL >> BL_SHIFT,
    parameter int BURST_WORDS = (BL_PUMICE >= DFI_RATE) ? (BL_PUMICE / DFI_RATE) : 1,
    // Read-enable window in DFI cycles = one read's DQ occupancy (gabbro_core's
    // RD_EN_CYC_CORE): BL8 over 4 phases of 64 b on a 32-bit DQ is ONE cycle.
    parameter int RD_EN_CYC_CORE = (BL_PUMICE + DFI_RATE - 1) / DFI_RATE,

    parameter int DFI_DATA_WIDTH = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int DW  = DFI_DATA_WIDTH,
    parameter int SW  = DW / 8,
    parameter int IW  = AXI_ID_WIDTH,
    parameter int AW  = AXI_ADDR_WIDTH,
    parameter int UW  = 1,
    parameter int RKW = (NUM_RANKS > 1) ? $clog2(NUM_RANKS) : 1,
    parameter int BKW = $clog2(NUM_BANKS),
    parameter int BGW = (NUM_BG > 1) ? $clog2(NUM_BG) : 1,
    parameter int PHW = (DFI_RATE > 1) ? $clog2(DFI_RATE) : 1,
    parameter int DFI_STRB_WIDTH = DW / 8,
    parameter int DFI_EN_WIDTH   = DFI_RATE,
    parameter int DFI_VALID_WIDTH = DFI_RATE
) (
    input  logic                       aclk,
    input  logic                       aresetn,
    input  logic                       dfi_clk,
    input  logic                       dfi_rstn,

    // ---- memory type (carried as andesite; only the DDR4 branch is built) ----
    input  memtype_e                   memtype_i,

    // ---- scheduler / page policy config (ports; diorite_csr drives them) ----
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

    // ---- address map ----
    input  logic [4:0]                 bank_lsb_i,
    input  logic                       hash_en_i,
    input  logic [7:0]                 hash_seed_i,

    // ---- JEDEC timings (mc_clk cycles; FIXED_TIMINGS overrides) ----
    input  logic [7:0]                 t_rcd_i, t_rp_i, t_ras_i, t_rc_i, t_wr_i, t_rtp_i,
    // the self-close's tRP per path (TIMINGS_RP_AP, MC-020)
    input  logic [7:0]                 t_rp_ap_rd_i, t_rp_ap_wr_i,
    input  logic [7:0]                 t_faw_i, t_rrd_i, t_wtr_i, t_rtw_i, t_ccd_i,
    // DDR4 same / different bank-group spacing (TIMINGS_BG_LS)
    input  logic [7:0]                 t_ccd_l_i, t_ccd_s_i, t_rrd_l_i, t_rrd_s_i,

    // ---- refresh: mc_xddr4_refresh_ctrl (elastic + FGR, outside the scheduler) ----
    input  logic [15:0]                t_refi_i,
    input  logic                       refi_reload_i,
    input  logic [15:0]                t_rfc_i,             // tRFC1 (1x)
    input  logic [1:0]                 fgr_factor_i,        // REF_FGR_CFG: 0 = 1x, 1 = 2x, 2 = 4x
    input  logic [15:0]                t_rfc_2x_i,          // tRFC2
    input  logic [15:0]                t_rfc_4x_i,          // tRFC4
    input  logic [3:0]                 refresh_burst_i,
    input  logic [3:0]                 ref_postpone_i,      // postpone credit limit (0 = strict)
    input  logic [3:0]                 ref_pullin_i,        // pull-in credit limit (0 = off)
    input  logic                       ref_elastic_en_i,    // Mode A: demand-aware elastic refresh
    input  logic [7:0]                 ref_pullin_idle_streak_i,
    input  logic [6:0]                 ref_postpone_demand_streak_i,
    input  logic                       ref_tcr_en_i,        // Mode B: tREFI derate
    input  logic [1:0]                 ref_trefi_derate_i,
    output logic [3:0]                 ref_pending_o,
    output logic [15:0]                obs_ref_refi_cnt_o,
    output logic [3:0]                 obs_ref_drain_remaining_o,
    output logic [15:0]                obs_ref_grants_total_o,
    output logic [3:0]                 obs_ref_pullin_credit_o,
    output logic [15:0]                obs_ref_postpone_events_o,
    output logic [15:0]                obs_ref_pullin_events_o,

    // ---- init: mc_xddr4_init_sequencer + mc_xddr4_mode_register ----
    // RESET# low (tINIT1) = t_init_wait; RESET# high to CKE (tINIT3) =
    // 2 x t_init_wait (a 16-bit field cannot hold 500 us at 200 MHz)
    input  logic [15:0]                t_init_wait_i,
    input  logic [15:0]                t_dll_wait_i,        // tDLLK
    input  logic [7:0]                 t_mrd_wait_i,        // tMRD, MRS to MRS
    input  logic [15:0]                t_cke_wait_i,        // tINIT4 / tXPR, CKE high -> first MRS
    input  logic [15:0]                t_mod_wait_i,        // tMOD, MR0 -> ZQCL
    input  logic [15:0]                t_zqinit_wait_i,     // tZQinit
    input  logic [15:0]                mr0_i, mr1_i, mr2_i, mr3_i, mr4_i, mr5_i, mr6_i,
    input  logic                       init_restart_i,
    output logic                       wrlvl_en_o,          // MR1[7]
    output logic                       init_done_o,
    output logic                       init_err_o,  // a memtype the sequencer does not build
    // the mode-register shadow's policy decode (MR_DECODE)
    output logic [2:0]                 rtt_nom_o, rtt_wr_o, rtt_park_o,
    output logic                       rd_dbi_en_o, wr_dbi_en_o, parity_enable_o,

    // ---- DFI framing / PHY alignment ----
    input  logic [PHW-1:0]             rd_phase_i, wr_phase_i,
    // SCHED_POLICY.fast_rd_release (MC-063)
    input  wire logic                  fast_rd_en_i      = CFG_FAST_RD_RELEASE,
    // SCHED_POLICY.fast_rearm_span (BUG-009, MC-063)
    input  wire logic                  fast_rearm_span_i = CFG_FAST_REARM_SPAN,
    input  logic [7:0]                 t_phy_wrlat_i, t_rddata_en_i,
    // DFI tphy_wrdata: dfi_wrdata / dfi_wrdata_mask trail dfi_wrdata_en by
    // this many DFI cycles (0..3), the gabbro_core stage. 0 = data with its enable.
    input  logic [1:0]                 t_phy_wrdata_i,
    // 1 = DFI ODT high on every rank once init is done (gabbro's static ODT)
    input  logic                       odt_static_i,
    input  logic [1:0]                 gear_i,

    // ---- ZQ calibration: mc_xddr4_zq_ctrl -> scheduler ZQ port ----
    input  logic                       zq_en_i,
    input  logic [31:0]                zq_interval_i,
    input  logic [15:0]                t_zqcs_i,
    input  logic [1:0]                 zq_placement_i,
    input  logic [12:0]                zq_overdue_max_i,
    input  logic [15:0]                t_zq_i,              // LPDDR4 MPC ZQ latch (carried)
    input  logic [5:0]                 zq_mpc_opcode_i,     // LPDDR4 MPC opcode (carried)
    output logic                       zq_busy_o,
    output logic [15:0]                zq_total_o,
    output logic [31:0]                zq_interval_cnt_o,
    output logic                       zq_overdue_o,

    // ---- write leveling: mc_xddr4_training_plane ----
    input  logic                       wrlvl_strobe_i,
    input  logic [3:0]                 wrlvl_cs_sel_i,
    input  logic [15:0]                t_wldqsen_i,
    input  logic [15:0]                t_wlmrd_i,
    input  logic [15:0]                t_wlmrd_max_i,
    input  logic [15:0]                t_wlo_i,
    input  logic [15:0]                t_wloe_i,
    output logic                       wrlvl_result_valid_o,
    output logic                       wrlvl_result_o,
    output logic [15:0]                wrlvl_attempts_o,
    output logic [15:0]                wrlvl_flips_o,
    output logic                       wrlvl_timeout_o,
    output logic                       wrlvl_ever_done_o,
    output logic [2:0]                 wrlvl_state_o,

    // ---- performance counters (DIORITE_PERF_CNT; '0 and snap unread otherwise) ----
    input  logic                       perf_snap_i,
    input  logic [7:0]                 perf_qd_wr_thresh_i,
    input  logic [7:0]                 perf_qd_rd_thresh_i,
    output mc_perf_stat_t              perf_stat_o,
    output mc_age_perf_stat_t          perf_age_stat_o,

    // ---- store combining telemetry (no combining on the single axi4-plane: 0) ----
    output logic [31:0]                stat_wr_merge_o,
    output logic [31:0]                stat_rd_merge_o,

    // ---- Ocelus observability (HAS_MON) ----
    input  mc_mon_cfg_t    mon_cfg_i,
    output mc_mon_stat_t   mon_stat_o,
    output logic           mon_irq_o,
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

    // ---- host AXI4 (data width = the DFI word) ----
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

    // ---- DFI 4.0 pin bus (one command per DFI cycle) ----
    output logic [ADDR_WIDTH-1:0]      dfi_address_o,
    output logic [BKW-1:0]             dfi_bank_o,       // flat {BG, BA}; BA = [1:0]
    output logic [1:0]                 dfi_bg_o,
    output logic                       dfi_act_n_o,
    output logic                       dfi_ras_n_o,
    output logic                       dfi_cas_n_o,
    output logic                       dfi_we_n_o,
    output logic [NUM_RANKS-1:0]       dfi_cs_o,         // active low (CS_n)
    output logic                       dfi_cke_o,
    output logic [NUM_RANKS-1:0]       dfi_odt_o,
    output logic                       dfi_reset_n_o,    // DDR4 RESET_n (aclk-domain level)
    output logic                       dfi_parity_in_o,
    output logic [DFI_DATA_WIDTH-1:0]  dfi_wrdata_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_wrdata_en_o,
    output logic [DFI_STRB_WIDTH-1:0]  dfi_wrdata_mask_o,
    output logic [NUM_RANKS-1:0]       dfi_wrdata_cs_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_rddata_en_o,
    input  logic [DFI_DATA_WIDTH-1:0]  dfi_rddata_i,
    input  logic [DFI_VALID_WIDTH-1:0] dfi_rddata_valid_i,
    input  logic [DFI_STRB_WIDTH-1:0]  dfi_rddata_dbi_i,
    output logic [NUM_RANKS-1:0]       dfi_rddata_cs_o,
    output logic                       dfi_init_start_o,
    input  logic                       dfi_init_complete_i,
    // write-leveling handshake (per CS; dfi_clk side of mc_xddr4_training_plane)
    output logic [NUM_CS-1:0]          dfi_phylvl_req_cs_n_o,
    input  logic [NUM_CS-1:0]          dfi_phylvl_ack_cs_n_i,
    output logic [NUM_CS-1:0]          dfi_phy_wrlvl_cs_n_o,
    output logic                       dfi_wrlvl_strobe_o,
    input  logic                       dfi_prime_dq_i      // dfi_clk domain
);

    localparam int PTRW = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1;
    // mc_dfi_4p0_plane command word {ap, col, row, bg, bank, rank, op}
    localparam int CMD_DW = $bits(dram_op_e) + RKW + BKW + BGW + ROW_WIDTH + COL_WIDTH + 1;
    localparam int CMD_DELAY_EFF = (CMD_DELAY == 0) ? (5 + 2 * BURST_WORDS) : CMD_DELAY;
    // the init sequencer's counters: 17 bits hold tINIT3 = 2 x t_init_wait
    localparam int TINIT_W = 17;

    generate if ((NUM_BANKS != 16) || (NUM_BG != 4) || (BKW != 4) || (BGW != 2)) begin : g_bad_geo
        $error("diorite_core: the bank-group fold needs NUM_BANKS 16 (flat {BG, BA}) and NUM_BG 4");
    end endgenerate

    // JEDEC timings as the scheduler plane sees them: the CSR inputs, or the
    // T_* constants under FIXED_TIMINGS (granite_core's mux).
    logic [7:0]  w_t_rcd, w_t_rp, w_t_ras, w_t_rc, w_t_wr, w_t_rtp, w_t_faw;
    logic [7:0]  w_t_rp_ap_rd, w_t_rp_ap_wr;
    logic [7:0]  w_t_rrd, w_t_wtr, w_t_rtw, w_t_ccd_raw;
    logic [7:0]  w_t_ccd_l, w_t_ccd_s, w_t_rrd_l, w_t_rrd_s;
    logic [15:0] w_t_refi, w_t_rfc;
    assign w_t_rcd      = FIXED_TIMINGS ? 8'(T_RCD)   : t_rcd_i;
    assign w_t_rp       = FIXED_TIMINGS ? 8'(T_RP)    : t_rp_i;
    assign w_t_rp_ap_rd = FIXED_TIMINGS ? 8'(T_RP)    : t_rp_ap_rd_i;   // fixed: the shared tRP
    assign w_t_rp_ap_wr = FIXED_TIMINGS ? 8'(T_RP)    : t_rp_ap_wr_i;
    assign w_t_ras      = FIXED_TIMINGS ? 8'(T_RAS)   : t_ras_i;
    assign w_t_rc       = FIXED_TIMINGS ? 8'(T_RC)    : t_rc_i;
    assign w_t_wr       = FIXED_TIMINGS ? 8'(T_WR)    : t_wr_i;
    assign w_t_rtp      = FIXED_TIMINGS ? 8'(T_RTP)   : t_rtp_i;
    assign w_t_faw      = FIXED_TIMINGS ? 8'(T_FAW)   : t_faw_i;
    assign w_t_rrd      = FIXED_TIMINGS ? 8'(T_RRD)   : t_rrd_i;
    assign w_t_wtr      = FIXED_TIMINGS ? 8'(T_WTR)   : t_wtr_i;
    assign w_t_rtw      = FIXED_TIMINGS ? 8'(T_RTW)   : t_rtw_i;
    assign w_t_ccd_raw  = FIXED_TIMINGS ? 8'(T_CCD)   : t_ccd_i;
    assign w_t_ccd_l    = FIXED_TIMINGS ? 8'(T_CCD_L) : t_ccd_l_i;
    assign w_t_ccd_s    = FIXED_TIMINGS ? 8'(T_CCD)   : t_ccd_s_i;
    assign w_t_rrd_l    = FIXED_TIMINGS ? 8'(T_RRD_L) : t_rrd_l_i;
    assign w_t_rrd_s    = FIXED_TIMINGS ? 8'(T_RRD)   : t_rrd_s_i;
    assign w_t_refi     = FIXED_TIMINGS ? 16'(T_REFI) : t_refi_i;
    assign w_t_rfc      = FIXED_TIMINGS ? 16'(T_RFC)  : t_rfc_i;

    // tCCD never below a column's DQ occupancy (load-bearing: the DFI command
    // path does not pace columns; gabbro_core / andesite_core)
    logic [7:0] w_t_ccd_eff;
    assign w_t_ccd_eff = (w_t_ccd_raw < 8'(BURST_WORDS)) ? 8'(BURST_WORDS) : w_t_ccd_raw;

    // ---- scheduler <-> store per-entry vectors (FR-FCFS core only: '0 here) ----
    logic [NUM_ENTRIES-1:0]             w_wr_sch_v,     w_rd_sch_v;
    logic [NUM_ENTRIES*BKW-1:0]         w_wr_sch_bank,  w_rd_sch_bank;
    logic [NUM_ENTRIES*ROW_WIDTH-1:0]   w_wr_sch_row,   w_rd_sch_row;
    logic [NUM_ENTRIES*COL_WIDTH-1:0]   w_wr_sch_col,   w_rd_sch_col;
    logic [NUM_ENTRIES*NUM_ENTRIES-1:0] w_wr_sch_older, w_rd_sch_older;
    logic [NUM_ENTRIES-1:0]             w_wr_sch_agex,  w_rd_sch_agex;
    logic [NUM_ENTRIES*4-1:0]           w_wr_sch_qos,   w_rd_sch_qos;
    logic [15:0]                        w_wr_sch_hrel,  w_rd_sch_hrel;
    logic [NUM_ENTRIES-1:0]             w_wr_sch_pend;
    mc_head_rec_t [NUM_BANKS-1:0]       w_wr_head, w_wr_head2, w_rd_head, w_rd_head2;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                w_bank_row_active;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0][ROW_WIDTH-1:0] w_bank_open_row;
    logic                      w_wr_commit_v, w_wr_commit_rdy;
    logic                      w_wr_commit_rdy_now;
    logic [PTRW-1:0]           w_wr_commit_slot;
    logic                      w_rd_issue_v, w_rd_issue_rdy;
    logic [PTRW-1:0]           w_rd_issue_slot;
    logic                      w_wr_cmt_cand, w_rd_iss_cand;
    logic [BKW-1:0]            w_cand_bank;
    logic                      w_cand_second;

    // ---- store wr commit-data -> DFI wrdata ----
    logic                      w_cm_v, w_cm_rdy, w_cm_last;
    logic [DW-1:0]             w_cm_data;
    logic [SW-1:0]             w_cm_strb;

    // ---- DFI rddata -> AXI4 return ring ----
    logic                      w_ret_v, w_ret_rdy, w_ret_last;
    logic [DW-1:0]             w_ret_data;
    logic [1:0]                w_ret_resp;

    // ---- scheduler cmd stream -> DFI cmd ----
    logic                      w_cmd_v, w_cmd_rdy;
    dram_op_e                  w_cmd_op;
    logic [RKW-1:0]            w_cmd_rank;
    logic [BKW-1:0]            w_cmd_bank;
    logic [BGW-1:0]            w_cmd_bg;
    logic [ROW_WIDTH-1:0]      w_cmd_row;
    logic [COL_WIDTH-1:0]      w_cmd_col;
    logic                      w_cmd_ap;
    logic [5:0]                w_cmd_extra;
    logic [CMD_DW-1:0]         w_cmd_data;
    // the scheduler's fired command AT THE PICK (MC-042, the perf row outcome)
    mc_pick_evt_t              w_pick_evt;
    // the FIFO store's pool-age and queue-depth events
    mc_age_evt_t               w_age_evt;
    assign w_cmd_data = {w_cmd_ap, w_cmd_col, w_cmd_row, w_cmd_bg, w_cmd_bank, w_cmd_rank,
                         w_cmd_op};

    // ---- init sequencer <-> mode register / scheduler / DFI ----
    logic                      w_init_cmd_v;
    dram_op_e                  w_init_cmd_op;
    logic [2:0]                w_init_cmd_idx;   // the MR index (0..6), or 0 for ZQCL
    logic [17:0]               w_init_cmd_addr;
    logic [BKW-1:0]            w_init_cmd_bank;
    logic [ROW_WIDTH-1:0]      w_init_cmd_row;
    logic                      w_init_cmd_ack;
    logic                      w_mr_load;
    logic [15:0]               w_mr_image;
    logic [5:0]                w_mr_wr_addr;
    logic                      w_cke;
    logic                      w_wrlvl_en;
    logic                      w_parity_en;
    logic [TINIT_W-1:0]        w_tinit3;
    assign wrlvl_en_o      = w_wrlvl_en;
    assign parity_enable_o = w_parity_en;
    assign w_tinit3        = {t_init_wait_i, 1'b0};   // 2 x t_init_wait

    // ---- refresh ctrl <-> scheduler ----
    logic                      w_ref_req, w_ref_drain, w_ref_kind, w_ref_grant;
    logic [BKW-1:0]            w_ref_bank;
    logic [3:0]                w_ref_pending;
    logic [15:0]               w_ref_trfc;       // tRFC(fgr), the scheduler's REF recovery
    logic                      w_demand;
    assign ref_pending_o = w_ref_pending;

    // ---- ZQ ctrl <-> scheduler ZQ port ----
    logic                      w_zq_req, w_zq_grant, w_zq_run;

    // ---- training plane <-> scheduler maintenance port ----
    logic                      w_trn_cmd_req, w_trn_cmd_ack;
    dram_op_e                  w_trn_cmd_op;
    logic [2:0]                w_trn_cmd_bank;
    logic [17:0]               w_trn_cmd_addr;
    logic [5:0]                w_trn_cmd_mpc;

    // ---- internal-event taps for mc_ocelus_plane (pruned at HAS_MON 0) ----
    logic                      w_ev_aw_ragged, w_ev_ret_orphan;
    logic                      w_ev_accept, w_ev_to_pre;
    dram_op_e                  w_ev_accept_op;
    logic                      w_ev_dir_flip, w_ev_dir;
    logic [1:0]                w_ev_dir_cause;
    logic [7:0]                w_ev_dir_batch;

    // ======================================================================
    // Plane 1: the single axi4-plane -> the per-bank FIFO storage-plane
    // (gabbro_core's wiring; RD_RETURN_RING = 1: the queues issue one id's
    // reads out of AR order across banks). HAS_BG = 0: see the header.
    // ======================================================================
    localparam int REC_COL_STRIDE = (BURST_WORDS * (DW / 8)) >> BYTE_OFFSET_WIDTH;
    localparam int REC_BCW        = (BURST_WORDS > 1) ? $clog2(BURST_WORDS) : 1;
    logic                   w_aw_rec_v, w_aw_rec_rdy, w_ar_rec_v, w_ar_rec_rdy;
    mc_rec_pkg::mc_rec_wr_t w_aw_rec;
    mc_rec_pkg::mc_rec_rd_t w_ar_rec;
    logic                   wd_valid, wd_ready, wd_last;
    logic [DW-1:0]          wd_data;
    logic [SW-1:0]          wd_strb;
    logic                   wr_done_valid, wr_done_ready;
    logic [IW-1:0]          wr_done_id;
    logic                   w_rda_v, w_rda_rdy, w_rda_last;
    logic [IW-1:0]          w_rda_id;
    logic [REC_BCW-1:0]     w_rda_skip, w_rda_keep;
    logic [$clog2(RD_RET_DEPTH)-1:0] rt_alloc_ticket, rd_iss_ticket;
    logic                   rd_iss_valid, rd_iss_ready;
    logic                   w_ev_aw_stall, w_ev_ar_stall, w_ev_ring_full;

    mc_axi4_plane #(
        .AXI_ID_WIDTH       (IW),
        .AXI_ADDR_WIDTH     (AW),
        .AXI_DATA_WIDTH     (DW),
        .AXI_USER_WIDTH     (UW),
        .NUM_RANKS          (NUM_RANKS),
        .NUM_BANKS          (NUM_BANKS),
        .ROW_WIDTH          (ROW_WIDTH),
        .COL_WIDTH          (COL_WIDTH),
        .BYTE_OFFSET_WIDTH  (BYTE_OFFSET_WIDTH),
        .HAS_BG             (0),          // the group is folded into the bank index (header)
        .AXI_BEATS_PER_BURST(BURST_WORDS),
        .NUM_ENTRIES        (NUM_ENTRIES),
        .RD_RET_DEPTH       (RD_RET_DEPTH),
        .RD_RETURN_RING     (1'b1),
        .RD_RET_BYPASS      (DIORITE_RD_RET_BYPASS),
        .RD_RET_FALLTHRU    (DIORITE_RD_RET_FALLTHRU),
        .AGG_DEPTH          (0),
        .NARROW_EN          (NARROW_EN),
        .SKID_DEPTH_R       (AXI_SKID_DEPTH),
        .SKID_DEPTH_W       (AXI_SKID_DEPTH)
    ) u_axi_plane (
        .aclk               (aclk),
        .aresetn            (aresetn),
        .bank_lsb_i         (bank_lsb_i),
        .hash_en_i          (hash_en_i),
        .hash_seed_i        (hash_seed_i),
        .s_axi_awid    (s_axi_awid),
        .s_axi_awaddr  (s_axi_awaddr),
        .s_axi_awlen   (s_axi_awlen),
        .s_axi_awsize  (s_axi_awsize),
        .s_axi_awburst (s_axi_awburst),
        .s_axi_awlock  (s_axi_awlock),
        .s_axi_awcache (s_axi_awcache),
        .s_axi_awprot  (s_axi_awprot),
        .s_axi_awqos   (s_axi_awqos),
        .s_axi_awregion(s_axi_awregion),
        .s_axi_awuser  (s_axi_awuser),
        .s_axi_awvalid (s_axi_awvalid),
        .s_axi_awready (s_axi_awready),
        .s_axi_wdata   (s_axi_wdata),
        .s_axi_wstrb   (s_axi_wstrb),
        .s_axi_wlast   (s_axi_wlast),
        .s_axi_wuser   (s_axi_wuser),
        .s_axi_wvalid  (s_axi_wvalid),
        .s_axi_wready  (s_axi_wready),
        .s_axi_bid     (s_axi_bid),
        .s_axi_bresp   (s_axi_bresp),
        .s_axi_buser   (s_axi_buser),
        .s_axi_bvalid  (s_axi_bvalid),
        .s_axi_bready  (s_axi_bready),
        .s_axi_arid    (s_axi_arid),
        .s_axi_araddr  (s_axi_araddr),
        .s_axi_arlen   (s_axi_arlen),
        .s_axi_arsize  (s_axi_arsize),
        .s_axi_arburst (s_axi_arburst),
        .s_axi_arlock  (s_axi_arlock),
        .s_axi_arcache (s_axi_arcache),
        .s_axi_arprot  (s_axi_arprot),
        .s_axi_arqos   (s_axi_arqos),
        .s_axi_arregion(s_axi_arregion),
        .s_axi_aruser  (s_axi_aruser),
        .s_axi_arvalid (s_axi_arvalid),
        .s_axi_arready (s_axi_arready),
        .s_axi_rid     (s_axi_rid),
        .s_axi_rdata   (s_axi_rdata),
        .s_axi_rresp   (s_axi_rresp),
        .s_axi_rlast   (s_axi_rlast),
        .s_axi_ruser   (s_axi_ruser),
        .s_axi_rvalid  (s_axi_rvalid),
        .s_axi_rready  (s_axi_rready),
        .aw_rec_valid_o     (w_aw_rec_v),
        .aw_rec_ready_i     (w_aw_rec_rdy),
        .aw_rec_o           (w_aw_rec),
        .wd_valid_o         (wd_valid),
        .wd_ready_i         (wd_ready),
        .wd_data_o          (wd_data),
        .wd_strb_o          (wd_strb),
        .wd_last_o          (wd_last),
        .wr_done_valid_i    (wr_done_valid),
        .wr_done_ready_o    (wr_done_ready),
        .wr_done_id_i       (wr_done_id),
        .ar_rec_valid_o     (w_ar_rec_v),
        .ar_rec_ready_i     (w_ar_rec_rdy),
        .ar_rec_o           (w_ar_rec),
        .ar_rec_mlast_o     (),
        .rd_alloc_valid_i   (w_rda_v),
        .rd_alloc_ready_o   (w_rda_rdy),
        .rd_alloc_id_i      (w_rda_id),
        .rd_alloc_skip_i    (w_rda_skip),
        .rd_alloc_keep_i    (w_rda_keep),
        .rd_alloc_last_i    (w_rda_last),
        .rd_alloc_mlast_i   ('0),
        .rd_alloc_ticket_o  (rt_alloc_ticket),
        .rd_iss_valid_i     (rd_iss_valid),
        .rd_iss_ready_o     (rd_iss_ready),
        .rd_iss_ticket_i    (rd_iss_ticket),
        .agg_wr_live_i      ('0),
        .agg_rd_live_i      ('0),
        .rd_dfi_ret_valid_i (w_ret_v),
        .rd_dfi_ret_ready_o (w_ret_rdy),
        .rd_dfi_ret_data_i  (w_ret_data),
        .rd_dfi_ret_resp_i  (w_ret_resp),
        .rd_dfi_ret_last_i  (w_ret_last),
        .ev_ring_full_o     (w_ev_ring_full),
        .dbg_aw_slverr_o    (w_ev_aw_ragged),   // "an AW answered SLVERR" (FIXED / WRAP)
        .dbg_ar_slverr_o    (),
        .dbg_ret_orphan_o   (w_ev_ret_orphan),
        .agg_enable_i       (1'b0),
        .agg_age_i          ('0),
        .agg_bypass_thresh_i('0),
        .agg_idle_i         ('0),
        .agg_wr_merge_o     (),
        .agg_rd_merge_o     (),
        .busy_o             ()
    );

    // ======================================================================
    // Plane 1b: storage backend, mc_store_bank_fifo (gabbro_core's wiring)
    // ======================================================================
    generate if (STORE_BACKEND != 0) begin : g_fifo_store
        if (CFG_SCHED_CORE != mc_common_pkg::MC_SCHED_BANK_PICK) begin : g_bad_core
            $error({"diorite_core: STORE_BACKEND=1 (mc_store_bank_fifo) produces head records ",
                    "only -- CFG_SCHED_CORE must be BANK_PICK"});
        end
        mc_store_bank_fifo #(
            .NUM_ENTRIES        (NUM_ENTRIES),
            .BANK_FIFO_DEPTH    (BANK_FIFO_DEPTH),
            .NUM_QUEUES         (STORE_QUEUES),
            .HEAD2_EN           (HEAD2_EN),
            .BANK_CAP_MIXED     (BANK_CAP_MIXED),
            .HAS_AGE            (HAS_AGE),
            .COL_STRIDE         (REC_COL_STRIDE),
            .AXI_ID_WIDTH       (IW),
            .AXI_DATA_WIDTH     (DW),
            .NUM_RANKS          (NUM_RANKS),
            .NUM_BANKS          (NUM_BANKS),
            .ROW_WIDTH          (ROW_WIDTH),
            .COL_WIDTH          (COL_WIDTH),
            .AXI_BEATS_PER_BURST(BURST_WORDS),
            .RD_RET_DEPTH       (RD_RET_DEPTH),
            .WR_DATA_BUF_WORDS  (DIORITE_WR_DATA_BUF_WORDS),
            .HEAD_BYPASS        (DIORITE_STORE_HEAD_BYPASS),
            .AR_DIRECT          (DIORITE_STORE_AR_DIRECT),
            .POP_REG            (DIORITE_STORE_POP_REG)
        ) u_fifo_store (
            .aw_rec_valid_i     (w_aw_rec_v),
            .aw_rec_ready_o     (w_aw_rec_rdy),
            .aw_rec_i           (w_aw_rec),
            .wd_valid_i         (wd_valid),
            .wd_ready_o         (wd_ready),
            .wd_data_i          (wd_data),
            .wd_strb_i          (wd_strb),
            .wd_last_i          (wd_last),
            .wr_done_valid_o    (wr_done_valid),
            .wr_done_ready_i    (wr_done_ready),
            .wr_done_id_o       (wr_done_id),
            .ar_rec_valid_i     (w_ar_rec_v),
            .ar_rec_ready_o     (w_ar_rec_rdy),
            .ar_rec_i           (w_ar_rec),
            .rd_alloc_valid_o   (w_rda_v),
            .rd_alloc_ready_i   (w_rda_rdy),
            .rd_alloc_id_o      (w_rda_id),
            .rd_alloc_skip_o    (w_rda_skip),
            .rd_alloc_keep_o    (w_rda_keep),
            .rd_alloc_last_o    (w_rda_last),
            .rd_alloc_ticket_i  (rt_alloc_ticket),
            .rd_iss_valid_o     (rd_iss_valid),
            .rd_iss_ready_i     (rd_iss_ready),
            .rd_iss_ticket_o    (rd_iss_ticket),
            .ev_aw_stall_o      (w_ev_aw_stall),
            .ev_ar_stall_o      (w_ev_ar_stall),
            .aclk               (aclk),
            .aresetn            (aresetn),
            .sched_age_thresh_i (sched_age_thresh_i),
            .wr_commit_valid_i  (w_wr_commit_v),
            .wr_commit_ready_o  (w_wr_commit_rdy),
            .wr_commit_ready_now_o (w_wr_commit_rdy_now),
            .wr_commit_slot_i   (w_wr_commit_slot),
            .rd_issue_valid_i   (w_rd_issue_v),
            .rd_issue_ready_o   (w_rd_issue_rdy),
            .rd_issue_slot_i    (w_rd_issue_slot),
            .wr_commit_cand_i   (w_wr_cmt_cand),
            .rd_issue_cand_i    (w_rd_iss_cand),
            .cand_bank_i        (w_cand_bank),
            .cand_second_i      (w_cand_second),
            .bank_row_active_i  (w_bank_row_active[0]),
            .bank_open_row_i    (w_bank_open_row[0]),
            .wr_head_o          (w_wr_head),
            .wr_head2_o         (w_wr_head2),
            .rd_head_o          (w_rd_head),
            .rd_head2_o         (w_rd_head2),
            .wr_sch_row_o       (w_wr_sch_row),
            .wr_sch_col_o       (w_wr_sch_col),
            .rd_sch_row_o       (w_rd_sch_row),
            .rd_sch_col_o       (w_rd_sch_col),
            .wr_cm_rd_valid_o   (w_cm_v),
            .wr_cm_rd_ready_i   (w_cm_rdy),
            .wr_cm_rd_data_o    (w_cm_data),
            .wr_cm_rd_strb_o    (w_cm_strb),
            .wr_cm_rd_last_o    (w_cm_last),
            .busy_o             (),
            .age_evt_o          (w_age_evt)
        );
        assign stat_wr_merge_o = '0;   // no combining on the single axi4-plane
        assign stat_rd_merge_o = '0;
        // The FR-FCFS core's N-wide vectors do not exist on this backend; the
        // scheduler plane's BANK_PICK branch sinks them.
        assign w_wr_sch_v     = '0;
        assign w_wr_sch_pend  = '0;
        assign w_wr_sch_bank  = '0;
        assign w_wr_sch_older = '0;
        assign w_wr_sch_agex  = '0;
        assign w_wr_sch_qos   = '0;
        assign w_wr_sch_hrel  = '0;
        assign w_rd_sch_v     = '0;
        assign w_rd_sch_bank  = '0;
        assign w_rd_sch_older = '0;
        assign w_rd_sch_agex  = '0;
        assign w_rd_sch_qos   = '0;
        assign w_rd_sch_hrel  = '0;
    end else begin : g_no_store
        $error({"diorite_core: STORE_BACKEND=0 (mc_xddr2_entry_store) is archived -- ",
                "use 1 (mc_store_bank_fifo)"});
    end endgenerate

    // ======================================================================
    // Plane 2a: DDR4 init (JESD79-4 power-up) + MR shadow, wired as
    // andesite_scheduler_plane wires them. The sequencer owns RESET_n and
    // CKE; its MRS / ZQCL inject through the scheduler plane's external-init
    // port.
    //   MC-066: the sequencer starts out of reset (ST_POR -> ST_RESET_ASSERT)
    //   without waiting for dfi_init_complete, and a runtime restart
    //   (init_restart_i) drops RESET_n at once, with no quiesce: banks may be
    //   open and reads in flight. CFG_RESTART_QUIESCE stays 0 (granite's):
    //   the plane's quiesce is useless without a sequencer that waits for it.
    // ======================================================================
    // The MR images as the init MRS chain sends them.
    //  * MR0: A8 (DLL reset) is ORed in. JESD79-4 requires it in the init MR0
    //    and the device clears it; the register image does not carry it
    //    (gabbro's DDR3 convention; memory-controllers BUG-029).
    //  * MR5: A12 (read DBI) and A11 (write DBI) are forced to 0. DBI is not
    //    supported -- no write DBI is computed and read data is never
    //    re-inverted -- so a device must never be told to use it, whatever the
    //    register holds (memory-controllers BUG-028).
    localparam logic [15:0] MR0_DLL_RESET = 16'h0100;
    localparam logic [15:0] MR5_DBI_BITS  = 16'h1800;
    logic [15:0] w_mr0_init, w_mr5_init;
    assign w_mr0_init = mr0_i | MR0_DLL_RESET;
    assign w_mr5_init = mr5_i & ~MR5_DBI_BITS;

    mc_xddr4_init_sequencer #(
        .TINIT_WIDTH(TINIT_W),
        .ADDR_WIDTH (18),
        .DATA_WIDTH (16)
    ) u_init (
        .clk                (aclk),
        .reset_n            (aresetn),
        .csr_memtype        (3'(memtype_i)),
        .csr_init_trigger   (init_restart_i),
        .csr_geardown_en    (1'b0),        // gear-down: not on this SKU
        .csr_parity_en      (1'b0),        // CA parity: not on this SKU
        .tinit1_csr         (TINIT_W'(t_init_wait_i)),
        .tinit3_csr         (w_tinit3),
        .tinit4_csr         (TINIT_W'(t_cke_wait_i)),
        .tdllk_csr          (TINIT_W'(t_dll_wait_i)),
        .tzqinit_csr        (TINIT_W'(t_zqinit_wait_i)),
        .tmrd_csr           (TINIT_W'(t_mrd_wait_i)),
        .tmod_csr           (TINIT_W'(t_mod_wait_i)),
        .csr_mr0_image      (w_mr0_init),      // + A8 DLL reset
        .csr_mr1_image      (mr1_i),
        .csr_mr2_image      (mr2_i),
        .csr_mr3_image      (mr3_i),
        .csr_mr4_image      (mr4_i),
        .csr_mr5_image      (w_mr5_init),      // DBI bits forced to 0
        .csr_mr6_image      (mr6_i),
        .cmd_ack            (w_init_cmd_ack),
        .parity_alert_i     (1'b0),
        .recovery_interval_i(16'd0),
        .csr_telem_clear_i  (1'b0),
        .retract_ack_i      (1'b0),
        .retract_req_o      (),
        .obs_recovery_state_o(),
        .obs_alerts_seen_o  (),
        .obs_cmds_dropped_o (),
        .obs_cmds_resent_o  (),
        .mr_image_out       (w_mr_image),
        .mr_load            (w_mr_load),
        .reset_n_out        (dfi_reset_n_o),
        .cke_out            (w_cke),
        .cmd_req            (w_init_cmd_v),
        .cmd_op             (w_init_cmd_op),
        .cmd_bank           (w_init_cmd_idx),
        .cmd_addr           (w_init_cmd_addr),
        .zq_cal_start       (),
        .gear_down_entry    (),
        .parity_enable_out  (w_parity_en),
        .ca_train_start     (),
        .init_done          (init_done_o),
        .init_err           (init_err_o)
    );

    // The init ack (andesite_scheduler_plane): MRS / ZQCL are the only ops the
    // sequencer issues, so the scheduler's accept of one IS the ack. Under
    // BANK_PICK the init command fires in the cycle it is presented, so the
    // request goes in ungated. The training plane also issues MRS, but only
    // with wrlvl / rdlvl enabled after init_done, when the sequencer is idle.
    assign w_init_cmd_ack  = w_ev_accept
                          && ((w_ev_accept_op == OP_MRS) || (w_ev_accept_op == OP_ZQCL));
    // the MR index on the flat bank: {1'b0, idx} (header: BG = {0, idx[2]})
    assign w_init_cmd_bank = BKW'(w_init_cmd_idx);
    assign w_init_cmd_row  = w_init_cmd_addr[ROW_WIDTH-1:0];
    assign w_mr_wr_addr    = {3'b000, w_init_cmd_idx};

    mc_xddr4_mode_register #(
        .DATA_WIDTH(16),
        .RANKS     (NUM_RANKS)
    ) u_mode_reg (
        .clk            (aclk),
        .rst_n          (aresetn),
        .memtype_i      (memtype_i),
        .rank_i         ('0),
        .wr_en_i        (w_mr_load),
        .wr_addr_i      (w_mr_wr_addr),
        .wr_data_i      (w_mr_image),
        .rd_en_i        (1'b0),
        .rd_addr_i      ('0),
        .rd_data_o      (),
        .mr_sel_o       (),
        .mr_data_o      (),
        .mpr_page_o     (),
        .fgr_factor_o   (),               // the refresh FGR mode is REF_FGR_CFG (andesite)
        .rtt_nom_o      (rtt_nom_o),
        .rtt_wr_o       (rtt_wr_o),
        .rtt_park_o     (rtt_park_o),
        .rd_dbi_en_o    (rd_dbi_en_o),
        .wr_dbi_en_o    (wr_dbi_en_o),
        .ca_parity_lat_o(),
        .wrlvl_en_o     (w_wrlvl_en),
        .lpddr4_odt_o   ()
    );

    // ======================================================================
    // Plane 2b: elastic DDR4 refresh + FGR, outside the scheduler plane
    // (HAS_REFRESH_CTRL = 0 below). Demand = any queued head record.
    // ======================================================================
    always_comb begin
        w_demand = (|w_wr_sch_v) || (|w_rd_sch_v);
        for (int b = 0; b < NUM_BANKS; b++) begin
            if (w_wr_head[b].vld || w_rd_head[b].vld) w_demand = 1'b1;
        end
    end

    mc_xddr4_refresh_ctrl #(
        .NUM_BANKS(NUM_BANKS)
    ) u_refresh (
        .mc_clk          (aclk),
        .mc_rst_n        (aresetn),
        .t_refi_i        (w_t_refi),
        .trefi_pb_i      (16'd0),      // REFpb: not DDR4
        .refresh_burst_i (refresh_burst_i),
        .refpb_mode_i    (1'b0),       // DDR4 is all-bank refresh
        .refi_reload_i   (refi_reload_i),
        .enable_i        (init_done_o),
        .postpone_limit_i(ref_postpone_i),
        .pullin_limit_i  (ref_pullin_i),
        .demand_i        (w_demand),
        .elastic_en_i            (ref_elastic_en_i),
        .pullin_idle_streak_i    (ref_pullin_idle_streak_i),
        .postpone_demand_streak_i(ref_postpone_demand_streak_i),
        .tcr_en_i                (ref_tcr_en_i),
        .trefi_derate_i          (ref_trefi_derate_i),
        .fgr_factor_i            (fgr_factor_i),
        .t_rfc_1x_i              (w_t_rfc),
        .t_rfc_2x_i              (t_rfc_2x_i),
        .t_rfc_4x_i              (t_rfc_4x_i),
        .refresh_trfc_o          (w_ref_trfc),
        .refresh_req_o   (w_ref_req),
        .refresh_grant_i (w_ref_grant),
        .grant_was_pb_i        (1'b0),  // REFpb never issues (refpb_mode_i = 0)
        .pending_refreshes_o   (w_ref_pending),
        .refresh_drain_active_o(w_ref_drain),
        .refresh_kind_o        (w_ref_kind),
        .refresh_bank_o        (w_ref_bank),
        .obs_refi_cnt_o        (obs_ref_refi_cnt_o),
        .obs_drain_remaining_o (obs_ref_drain_remaining_o),
        .obs_bank_rotor_o      (),
        .obs_grants_total_o    (obs_ref_grants_total_o),
        .obs_pullin_credit_o   (obs_ref_pullin_credit_o),
        .obs_postpone_events_o (obs_ref_postpone_events_o),
        .obs_pullin_events_o   (obs_ref_pullin_events_o)
    );

    // ======================================================================
    // Plane 2c: periodic ZQCS (andesite's mc_xddr4_zq_ctrl wiring)
    // ======================================================================
    assign w_zq_run = zq_en_i && init_done_o
                   && ((memtype_i == MEMTYPE_DDR4) || (memtype_i == MEMTYPE_LPDDR4));

    mc_xddr4_zq_ctrl u_zq (
        .mc_clk             (aclk),
        .mc_rst_n           (aresetn),
        .enable_i           (w_zq_run),
        .t_zqcs_interval_i  (zq_interval_i),
        .t_zqcs_i           (t_zqcs_i),
        .demand_i           (w_demand),
        .placement_i        (zq_placement_i),
        .overdue_max_i      (zq_overdue_max_i),
        .zq_req_o           (w_zq_req),
        .zq_grant_i         (w_zq_grant),
        .memtype_i          (memtype_i),
        .t_zq_i             (t_zq_i),
        .mpc_opcode_i       (zq_mpc_opcode_i),
        .mpc_issuing_o      (),
        .mpc_op_o           (),
        .obs_busy_o         (zq_busy_o),
        .obs_zqcs_total_o   (zq_total_o),
        .obs_interval_cnt_o (zq_interval_cnt_o),
        .obs_overdue_o      (zq_overdue_o)
    );

    // ======================================================================
    // Plane 2: command scheduler (external init and refresh; ZQ port on;
    // the maintenance port carries the training plane's commands)
    // ======================================================================
    mc_scheduler_plane #(
        // geometry and wiring (bound by the core)
        .NUM_RANKS     (NUM_RANKS),
        .NUM_BANKS     (NUM_BANKS),
        .NUM_BG        (NUM_BG),
        .ROW_WIDTH     (ROW_WIDTH),
        .COL_WIDTH     (COL_WIDTH),
        .AXI_ID_WIDTH  (IW),
        .AGE_WIDTH     (AGE_WIDTH),
        .CMD_DELAY     (CMD_DELAY_EFF),
        .HAS_ZQ        (1'b1),        // ZQCS from u_zq
        .HAS_INIT_SEQUENCER(1'b0),    // u_init / u_mode_reg above
        .HAS_MODE_REGISTER (1'b0),
        .HAS_REFRESH_CTRL  (1'b0),    // u_refresh above
        .MAINT_EXTRA_WIDTH(6),        // the training plane's MPC opcode
        .HAS_CMD_HISTORY(1'b0),
        // policy: one CFG_* setting per parameter, in the settings file's order
        // (MC-063; common-ip dv test_mc_sched_cfg_alignment holds the form)
        // ---- store contract and pick core ----
        .NUM_ENTRIES            (NUM_ENTRIES),
        .SCHED_CORE             (CFG_SCHED_CORE),
        .HEAD_EXACT             (CFG_HEAD_EXACT),
        .CAM_LOOKUP             (CFG_CAM_LOOKUP),
        .REC_LOCK               (CFG_REC_LOCK),
        .GATED_ROW              (CFG_GATED_ROW),
        // ---- row lane and command release ----
        .DUAL_ISSUE             (CFG_DUAL_ISSUE),
        .FAST_RD_RELEASE        (CFG_FAST_RD_RELEASE),
        .FAST_REARM_SPAN        (FAST_REARM_SPAN),
        // ---- pick core, BANK_PICK ----
        .CLOSE_ON_DRAIN         (CFG_CLOSE_ON_DRAIN),
        .BANK_AP_DRAIN_ARMED    (CFG_BANK_AP_DRAIN_ARMED),
        .BANK_DRAIN_CLOSE_ARMED (CFG_BANK_DRAIN_CLOSE_ARMED),
        .BANK_AP_SIBLING_HOLD   (CFG_BANK_AP_SIBLING_HOLD),
        .BANK_ROW_FIRE_STALE    (CFG_BANK_ROW_FIRE_STALE),
        .LANE_AGED              (CFG_LANE_AGED),
        .PRE_COURTESY_AGED      (CFG_PRE_COURTESY_AGED),
        .RESTART_QUIESCE        (CFG_RESTART_QUIESCE),
        // ---- bus direction, BANK_PICK ----
        .HAS_RD_PRIO            (CFG_HAS_RD_PRIO),
        .RD_PRIO_EN             (CFG_RD_PRIO_EN),
        .WR_STARVE              (CFG_WR_STARVE),
        .WR_BURST               (CFG_WR_BURST),
        .DIR_OWNS_ROWS          (CFG_DIR_OWNS_ROWS),
        .DIR_HOLD_IDLE          (CFG_DIR_HOLD_IDLE),
        .DIR_ADAPT              (CFG_DIR_ADAPT),
        // ---- streak cap and record fairness ----
        .HAS_STREAK_CAP         (CFG_HAS_STREAK_CAP),
        .STREAK_COL_N           (CFG_STREAK_COL_N),
        // ---- page policy ----
        .HAS_PAGE_POLICY        (HAS_PAGE_POLICY),
        .PP_TIMEOUT_CLOSE       (PP_TIMEOUT_CLOSE),
        .PP_TELEMETRY           (CFG_PP_TELEMETRY),
        .PP_OPEN_DRAIN_ARM      (CFG_PP_OPEN_DRAIN_ARM),
        .DEMAND_PIPE            (CFG_DEMAND_PIPE),
        // ---- timers and statistics ----
        .BANK_TW                (BANK_TW),
        .BANK_EVT_REG           (BANK_EVT_REG),
        .HAS_STALL_STATS        (CFG_HAS_STALL_STATS),
        // ---- run-time knob latch ----
        .RUNTIME_POLICY_KNOBS   (CFG_RUNTIME_POLICY_KNOBS),
        // ---- per-entry core only (not built at SCHED_CORE = BANK_PICK) ----
        .RUNTIME_PICK_MODES     (CFG_RUNTIME_PICK_MODES),
        .PREPICK_AP_LAST        (CFG_PREPICK_AP_LAST),
        .AP_NEXT_ROW_EARLY      (CFG_AP_NEXT_ROW_EARLY),
        .AP_GUARD_SAME_ROW      (CFG_AP_GUARD_SAME_ROW),
        .PRE_EARLY              (CFG_PRE_EARLY),
        .AP_ON_CONFLICT         (CFG_AP_ON_CONFLICT),
        .FR_AP_DRAIN_OPEN       (CFG_FR_AP_DRAIN_OPEN),
        .FR_ANRE_LANE           (CFG_FR_ANRE_LANE),
        .FR_REF_EARLY           (CFG_FR_REF_EARLY),
        .FR_PRE_HOLD_HIT        (CFG_FR_PRE_HOLD_HIT),
        .FR_FAST_CLASSIFY       (CFG_FR_FAST_CLASSIFY),
        .FR_RD_PRIO             (CFG_FR_RD_PRIO),
        .FR_WR_STARVE           (CFG_FR_WR_STARVE),
        .FR_WR_BURST            (CFG_FR_WR_BURST),
        .FR_DIR_IDLE            (CFG_FR_DIR_IDLE),
        .ROW_HIT_HELD           (CFG_ROW_HIT_HELD)
    ) u_sched_plane (
        .rd_opening_o       (),
        .aclk               (aclk),
        .aresetn            (aresetn),
        .page_policy_i      (page_policy_i),
        .dual_issue_en_i    (CFG_DUAL_ISSUE),   // no row lane (CFG_DUAL_ISSUE 0, MC-066)
        // the adaptive switch's thresholds (unread while CFG_DIR_ADAPT is 0)
        .dir_adapt_en_i     (CFG_DIR_ADAPT),
        .dir_wr_hi_i        (6'(CFG_DIR_WR_HI)),
        .dir_wr_lo_i        (6'(CFG_DIR_WR_LO)),
        .dir_idle_i         (8'(CFG_DIR_IDLE)),
        .dir_starve_i       (12'(CFG_DIR_STARVE)),
        .fast_rd_en_i       (fast_rd_en_i),
        .fast_rearm_span_i  (fast_rearm_span_i),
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
        // the bank-group stand-in spaces every pair at max(plain, _L)
        .t_ccd_l_i          (w_t_ccd_l),
        .t_ccd_s_i          (w_t_ccd_s),
        .t_rrd_l_i          (w_t_rrd_l),
        .t_rrd_s_i          (w_t_rrd_s),
        // refresh CSRs: consumed by u_refresh; the plane's REF recovery is
        // tRFC(fgr) from u_refresh
        .t_refi_i           (w_t_refi),
        .refi_reload_i      (refi_reload_i),
        .t_rfc_i            (w_ref_trfc),
        .refresh_burst_i    (refresh_burst_i),
        .ref_postpone_i     (4'd0),
        .ref_pullin_i       (4'd0),
        .ref_mode_i         (2'd0),
        .ref_trefi_pb_i     (16'd0),
        .ref_trfc_pb_i      (8'd0),
        // init CSRs: unused in external-init mode
        .t_init_wait_i      (t_init_wait_i),
        .t_dll_wait_i       (t_dll_wait_i),
        .t_mrd_wait_i       (t_mrd_wait_i),
        .t_rp_wait_i        (8'd0),
        .t_rfc_wait_i       (8'd0),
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
        .init_done_i        (init_done_o),
        .init_cmd_valid_i   (w_init_cmd_v),
        .init_cmd_op_i      (w_init_cmd_op),
        .init_cmd_bank_i    (w_init_cmd_bank),
        .init_cmd_row_i     (w_init_cmd_row),
        .refresh_req_i      (w_ref_req),
        .refresh_drain_i    (w_ref_drain),
        .refresh_kind_i     (w_ref_kind),
        .refresh_bank_i     (w_ref_bank),
        .refresh_grant_o    (w_ref_grant),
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
        .wr_sch_qos_i       (w_wr_sch_qos),
        .wr_sch_head_rel_i  (w_wr_sch_hrel),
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
        .rd_sch_qos_i       (w_rd_sch_qos),
        .rd_sch_head_rel_i  (w_rd_sch_hrel),
        .rd_head_i          (w_rd_head),
        .rd_head2_i         (w_rd_head2),
        .wr_sch_blk_o       (),
        .rd_sch_blk_o       (),
        .sch_blk_act_o      (),
        .sch_blk_chg_o      (),
        .sch_blk_chg_rd_bank_o (),
        .sch_blk_chg_wr_bank_o (),
        .rd_issue_ready_i   (w_rd_issue_rdy),
        .rd_issue_valid_o   (w_rd_issue_v),
        .rd_issue_slot_o    (w_rd_issue_slot),
        .wr_commit_cand_o   (w_wr_cmt_cand),
        .rd_issue_cand_o    (w_rd_iss_cand),
        .cand_bank_o        (w_cand_bank),
        .cand_second_o      (w_cand_second),
        // MC-066: mc_dfi_4p0_plane exports no read-aligner busy. BANK_PICK
        // reads this only under REF_WAIT_RD_RETURN, which is off (as andesite).
        .rd_ret_busy_i      (1'b0),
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
        // MC-066: the MPC opcode has no slot in the DFI 4.0 command word
        // (LPDDR4 only; andesite drops it the same way)
        .cmd_extra_o        (w_cmd_extra),
        .cmd2_act_o         (),
        .cmd2_pre_o         (),
        .cmd2_bank_o        (),
        .cmd2_row_o         (),
        // TRAINING (MRS / MPC) through the maintenance port: the plane closes
        // the banks first, then issues and grants (andesite_scheduler_plane)
        .maint_req_i        (w_trn_cmd_req),
        .maint_grant_o      (w_trn_cmd_ack),
        .maint_op_i         (w_trn_cmd_op),
        .maint_bank_i       (BKW'(w_trn_cmd_bank)),   // the MR index on the flat bank, as init
        .maint_row_i        (w_trn_cmd_addr[ROW_WIDTH-1:0]),
        .maint_col_i        (w_trn_cmd_addr[COL_WIDTH-1:0]),
        .maint_extra_i      (w_trn_cmd_mpc),
        .maint_busy_i       (1'b0),
        .maint_hold_i       (1'b0),
        .bank_row_active_o  (w_bank_row_active),
        .bank_open_row_o    (w_bank_open_row),
        .busy_o             (),
        .cmd_accept_o       (w_ev_accept),
        .pick_evt_o         (w_pick_evt),
        .cmd_accept_op_o    (w_ev_accept_op),
        .dbg_dir_flip_o     (w_ev_dir_flip),
        .dbg_dir_o          (w_ev_dir),
        .dbg_dir_cause_o    (w_ev_dir_cause),
        .dbg_dir_batch_o    (w_ev_dir_batch),
        .dbg_ref_pending_o  (),
        .dbg_accept_to_pre_o(w_ev_to_pre),
        // the stand-in's bank group: cmd_bank_o[BKW-1 -: BGW] (bank[3:2])
        .cmd_bg_o           (w_cmd_bg),
        .zq_req_i           (w_zq_req),
        .zq_grant_o         (w_zq_grant),
        .t_zqcs_i           (t_zqcs_i)
    );

    // ======================================================================
    // Plane 3: DDR4 training. Write leveling is live (the WRLVL_* CSRs). Read
    // leveling and CA / WDQ training are built and held off: no CSR on this
    // SKU yet (MC-066), the rdlvl request from the PHY is not a core pin, and
    // mpr_pattern / ca_sample / wdq_sample (unsynchronized inside the plane)
    // are tied 0.
    // ======================================================================
    mc_xddr4_training_plane #(
        .NUM_CS(NUM_CS)
    ) u_train_plane (
        .mc_clk             (aclk),
        .mc_rst_n           (aresetn),
        .wrlvl_en_i         (w_wrlvl_en),
        .wrlvl_strobe_i     (wrlvl_strobe_i),
        .wrlvl_cs_sel_i     (wrlvl_cs_sel_i),
        .t_wldqsen_i        (t_wldqsen_i),
        .t_wlmrd_i          (t_wlmrd_i),
        .t_wlmrd_max_i      (t_wlmrd_max_i),
        .t_wlo_i            (t_wlo_i),
        .t_wloe_i           (t_wloe_i),
        .rdlvl_en_i         (1'b0),
        .rdlvl_cs_sel_i     (4'd0),
        .csr_mr3_mpr_enter_i(16'd0),
        .csr_mr3_mpr_exit_i (16'd0),
        .t_mpr_enter_i      (16'd0),
        .t_mpr_exit_i       (16'd0),
        .t_mpr_readout_i    (16'd0),
        .tmod_i             (t_mod_wait_i),
        .t_rdlvl_timeout_i  (16'd0),
        .ca_train_en_i      (1'b0),
        .wdq_cal_en_i       (1'b0),
        .chan_sel_i         (1'b0),
        .csr_mpc_ca_enter_i (16'd0),
        .csr_mpc_ca_exit_i  (16'd0),
        .csr_mpc_wdq_enter_i(16'd0),
        .csr_mpc_wdq_exit_i (16'd0),
        .t_ca_train_i       (16'd0),
        .t_wdq_cal_i        (16'd0),
        .t_ca_timeout_i     (16'd0),
        .dfi_clk            (dfi_clk),
        .dfi_rstn           (dfi_rstn),
        .dfi_phylvl_req_cs_n_o(dfi_phylvl_req_cs_n_o),
        .dfi_phylvl_ack_cs_n_i(dfi_phylvl_ack_cs_n_i),
        .dfi_phy_wrlvl_cs_n_o (dfi_phy_wrlvl_cs_n_o),
        .dfi_wrlvl_strobe_o   (dfi_wrlvl_strobe_o),
        .dfi_phylvl_ack_cs_n_o(),
        .dfi_phylvl_req_cs_n_i({NUM_CS{1'b1}}),   // no rdlvl request (inactive high)
        .dfi_phy_rdlvl_cs_n_o (),
        .wrlvl_prime_dq_i     (dfi_prime_dq_i),
        .mpr_pattern_i        (1'b0),
        .ca_sample_i          (1'b0),
        .wdq_sample_i         (1'b0),
        .trn_cmd_req_o        (w_trn_cmd_req),
        .trn_cmd_ack_i        (w_trn_cmd_ack),
        .trn_cmd_op_o         (w_trn_cmd_op),
        .trn_cmd_bank_o       (w_trn_cmd_bank),
        .trn_cmd_addr_o       (w_trn_cmd_addr),
        .trn_cmd_mpc_o        (w_trn_cmd_mpc),
        .wrlvl_result_valid_o (wrlvl_result_valid_o),
        .wrlvl_result_o       (wrlvl_result_o),
        .wrlvl_attempts_o     (wrlvl_attempts_o),
        .wrlvl_flips_o        (wrlvl_flips_o),
        .wrlvl_timeout_o      (wrlvl_timeout_o),
        .wrlvl_ever_done_o    (wrlvl_ever_done_o),
        .wrlvl_state_o        (wrlvl_state_o),
        .rdlvl_result_valid_o (),
        .rdlvl_result_o       (),
        .rdlvl_status_o       (),
        .rdlvl_attempts_o     (),
        .rdlvl_results_o      (),
        .rdlvl_timeouts_o     (),
        .rdlvl_state_o        (),
        .ca_train_result_valid_o(),
        .ca_train_result_o    (),
        .ca_train_status_o    (),
        .ca_train_attempts_o  (),
        .ca_train_results_o   (),
        .ca_train_timeouts_o  (),
        .ca_train_state_o     ()
    );

    // ======================================================================
    // Plane 4: DFI 4.0 plane
    // ======================================================================
    // FIFO depths: gabbro_core's derivations (see granite_core for the
    // measurements behind each).
    localparam int DFI_RD_FIFO_EFF = ((DFI_RD_FIFO_DEPTH > 0) && !DFI_CDC_EN)
                                   ? DFI_RD_FIFO_DEPTH : (RD_RET_DEPTH * BURST_WORDS);
    localparam int DFI_WD_FIFO_NEED = CMD_DELAY_EFF + 1 + BURST_WORDS;
    localparam int DFI_WD_FIFO_EFF  = (!DFI_CDC_EN || (DFI_WD_FIFO_DEPTH >= DFI_WD_FIFO_NEED))
                                    ? DFI_WD_FIFO_DEPTH : (1 << $clog2(DFI_WD_FIFO_NEED));
    localparam int DFI_CMD_FIFO_EFF = (!DFI_CDC_EN || (DFI_CMD_FIFO_DEPTH >= 32))
                                    ? DFI_CMD_FIFO_DEPTH : 32;

    // the plane's write data, before the diorite DFI-side stage below
    logic [DFI_DATA_WIDTH-1:0] w_plane_dfi_wrdata;
    logic [DFI_STRB_WIDTH-1:0] w_plane_dfi_wrdata_mask;

    mc_dfi_4p0_plane #(
        .NUM_RANKS       (NUM_RANKS),
        .NUM_BANKS       (NUM_BANKS),
        .NUM_BG          (NUM_BG),
        .ROW_WIDTH       (ROW_WIDTH),
        .COL_WIDTH       (COL_WIDTH),
        .ADDR_WIDTH      (ADDR_WIDTH),
        .DFI_RATE        (DFI_RATE),
        .DRAM_BEAT_WIDTH (DRAM_BEAT_WIDTH),
        .DFI_DATA_WIDTH  (DFI_DATA_WIDTH),
        .CMD_FIFO_DEPTH  (DFI_CMD_FIFO_EFF),
        .WD_FIFO_DEPTH   (DFI_WD_FIFO_EFF),
        .RD_FIFO_DEPTH   (DFI_RD_FIFO_EFF),
        .RD_MAX_OUTSTANDING(RD_RET_DEPTH),
        .RD_EN_CYC       (RD_EN_CYC_CORE),
        .BL_WORDS        (RD_EN_CYC_CORE),
        .DFI_CDC_EN      (DFI_CDC_EN)
    ) u_dfi_plane (
        .ctl_clk            (aclk),
        .ctl_rstn           (aresetn),
        .cmd_valid_i        (w_cmd_v),
        .cmd_ready_o        (w_cmd_rdy),
        .cmd_data_i         (w_cmd_data),
        .wd_valid_i         (w_cm_v),
        .wd_ready_o         (w_cm_rdy),
        .wd_data_i          (w_cm_data),
        .wd_strb_i          (w_cm_strb),
        .wd_dbi_i           ('0),              // write DBI: not computed (DBI is not supported)
        .wd_last_i          (w_cm_last),
        .rd_valid_o         (w_ret_v),
        .rd_ready_i         (w_ret_rdy),
        .rd_data_o          (w_ret_data),
        .rd_dbi_o           (),
        .rd_resp_o          (w_ret_resp),
        .rd_last_o          (w_ret_last),
        .init_busy_i        (~init_done_o),
        .init_done_i        (init_done_o),
        // DBI is not supported (wd_dbi_i tied 0, rd_dbi_o open above): the
        // plane's enables are 0 whatever MR5 holds (memory-controllers BUG-028)
        .rd_dbi_en_i        (1'b0),
        .wr_dbi_en_i        (1'b0),
        .memtype_i          (memtype_i),
        .parity_en_i        (w_parity_en),
        .gear_i             (gear_i),
        .rd_phase_i         (rd_phase_i),
        .wr_phase_i         (wr_phase_i),
        .t_phy_wrlat_i      (t_phy_wrlat_i),
        .t_rddata_en_i      (t_rddata_en_i),
        .cke_i              (w_cke),
        .dfi_clk            (dfi_clk),
        .dfi_rstn           (dfi_rstn),
        .dfi_address_o      (dfi_address_o),
        .dfi_bank_o         (dfi_bank_o),
        .dfi_bg_o           (dfi_bg_o),
        .dfi_act_n_o        (dfi_act_n_o),
        .dfi_ras_n_o        (dfi_ras_n_o),
        .dfi_cas_n_o        (dfi_cas_n_o),
        .dfi_we_n_o         (dfi_we_n_o),
        .dfi_cs_o           (dfi_cs_o),
        .dfi_cke_o          (dfi_cke_o),
        .dfi_parity_in_o    (dfi_parity_in_o),
        .dfi_wrdata_o       (w_plane_dfi_wrdata),
        .dfi_wrdata_en_o    (dfi_wrdata_en_o),
        .dfi_wrdata_mask_o  (w_plane_dfi_wrdata_mask),
        .dfi_wrdata_cs_o    (dfi_wrdata_cs_o),
        .dfi_rddata_en_o    (dfi_rddata_en_o),
        .dfi_rddata_i       (dfi_rddata_i),
        .dfi_rddata_valid_i (dfi_rddata_valid_i),
        .dfi_rddata_dbi_i   (dfi_rddata_dbi_i),
        .dfi_rddata_cs_o    (dfi_rddata_cs_o),
        .dfi_init_start_o   (dfi_init_start_o),
        // MC-066: unused inside the plane, and the DDR4 sequencer does not
        // wait for it
        .dfi_init_complete_i(dfi_init_complete_i)
    );

    // ======================================================================
    // DFI-side stages (dfi_clk): static ODT and the write-data offset, as
    // gabbro_core (mc_dfi_4p0_plane drives neither)
    // ======================================================================
    // STATIC ODT: odt_static_i gated by init_done -- low through power-up and
    // the init MRS chain, high from init done, low again the cycle a restart
    // drops init_done. Synchronized on a crossing build, one register on a
    // one-clock build.
    logic w_odt_on_src, w_odt_on;
    assign w_odt_on_src = odt_static_i & init_done_o;
    generate if (DFI_CDC_EN) begin : g_odt_sync
        cdc_synchronizer #(.WIDTH(1), .FLOP_COUNT(3)) u_odt_sync (
            .clk      (dfi_clk),
            .rst_n    (dfi_rstn),
            .async_in (w_odt_on_src),
            .sync_out (w_odt_on)
        );
    end else begin : g_odt_reg
        logic r_odt_on;
        `ALWAYS_FF_RST(dfi_clk, dfi_rstn,
            if (`RST_ASSERTED(dfi_rstn)) r_odt_on <= 1'b0;
            else                         r_odt_on <= w_odt_on_src;
        )
        assign w_odt_on = r_odt_on;
    end endgenerate
    assign dfi_odt_o = {NUM_RANKS{w_odt_on}};

    // WRITE-DATA OFFSET (DFI tphy_wrdata): dfi_wrdata / dfi_wrdata_mask from a
    // T_PHY_WRDATA_MAX-deep delay line, tap t_phy_wrdata_i (0..3); the enable
    // is not delayed. Data-path flops with no reset (only cycles an enable
    // marked are consumed). Tap 0 is the plane's output unregistered.
    localparam int T_PHY_WRDATA_MAX = 3;
    logic [DFI_DATA_WIDTH-1:0] r_wrdata_dly [T_PHY_WRDATA_MAX];
    logic [DFI_STRB_WIDTH-1:0] r_wrmask_dly [T_PHY_WRDATA_MAX];
    always_ff @(posedge dfi_clk) begin
        r_wrdata_dly[0] <= w_plane_dfi_wrdata;
        r_wrmask_dly[0] <= w_plane_dfi_wrdata_mask;
        for (int i = 1; i < T_PHY_WRDATA_MAX; i++) begin
            r_wrdata_dly[i] <= r_wrdata_dly[i-1];
            r_wrmask_dly[i] <= r_wrmask_dly[i-1];
        end
    end
    always_comb begin
        if (t_phy_wrdata_i == 2'd0) begin
            dfi_wrdata_o      = w_plane_dfi_wrdata;
            dfi_wrdata_mask_o = w_plane_dfi_wrdata_mask;
        end else begin
            dfi_wrdata_o      = r_wrdata_dly[int'(t_phy_wrdata_i) - 1];
            dfi_wrdata_mask_o = r_wrmask_dly[int'(t_phy_wrdata_i) - 1];
        end
    end

    // ======================================================================
    // Performance counters (DIORITE_PERF_CNT): mc_perf_counters, gabbro's taps
    // ======================================================================
    generate if (DIORITE_PERF_CNT) begin : g_perf
        mc_perf_counters #(
            .NUM_BANKS    (NUM_BANKS),
            .ROW_WIDTH    (ROW_WIDTH),
            .NUM_ENTRIES  (NUM_ENTRIES),
            .AXI_ID_WIDTH (IW),
            .HEAD_LAG     (1'b1),
            .R_PER_ID     (1'b0)
        ) u_perf (
            .aclk          (aclk),
            .aresetn       (aresetn),
            .snap_i        (perf_snap_i),
            .cmd_fire_i    (w_cmd_v && w_cmd_rdy),
            .cmd_op_i      (w_cmd_op),
            .cmd_ap_i      (w_cmd_ap),
            .cmd2_act_i    (1'b0),             // no row lane
            .cmd2_pre_i    (1'b0),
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
        mc_age_perf_counters u_age_perf (
            .aclk        (aclk),
            .aresetn     (aresetn),
            .snap_i      (perf_snap_i),
            .wr_thresh_i (perf_qd_wr_thresh_i),
            .rd_thresh_i (perf_qd_rd_thresh_i),
            .evt_i       (w_age_evt),
            .stat_o      (perf_age_stat_o)
        );
    end else begin : g_no_perf
        assign perf_stat_o     = '0;
        assign perf_age_stat_o = '0;
        wire _unused_perf = &{1'b0, perf_snap_i, w_pick_evt, w_age_evt,
                              perf_qd_wr_thresh_i, perf_qd_rd_thresh_i};
    end endgenerate

    // ======================================================================
    // Ocelus observability plane (HAS_MON), gabbro's wiring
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
        .ev_cal_err_i            (1'b0),               // no LPDDR2 DQ calibration
        .ev_zq_overdue_i         (zq_overdue_o),
        .ev_ref_pending_i        (w_ref_pending),
        .ev_aw_ragged_i          (w_ev_aw_ragged),
        // MC-066: mc_dfi_4p0_plane exports no lost-beat event
        .ev_rd_beat_lost_i       (1'b0),
        .ev_ret_orphan_i         (w_ev_ret_orphan),
        .ev_init_done_i          (init_done_o),
        .ev_init_state_i         (5'd0),               // the DDR4 init sequencer exports no state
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

    // unread: the MPC opcode (MC-066 above), the init MRS address bits above
    // the row, the training plane's address bits above row / column
    wire _unused_core = &{1'b0, w_cmd_extra, w_init_cmd_addr[17:ROW_WIDTH],
                          w_trn_cmd_addr[17:ROW_WIDTH]};

endmodule : diorite_core
