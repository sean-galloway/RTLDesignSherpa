// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: andesite_core
// Purpose: The andesite DDR4/LPDDR4 controller core. Wires the planes:
//            1. mc_axi4_plane      (the single axi4-plane: host AXI4 -> one
//                                   record per AR / AW page chunk, write
//                                   padding, the issue-order read return)
//            1b. mc_store_cam      (the record CAM storage-plane: both record
//                                   CAMs + the exact per-bank head records)
//            2. andesite_scheduler_plane (the common mc_scheduler_plane on
//                                   the record contract -- BANK_PICK with the
//                                   record lock -- wrapped with the DDR4 init
//                                   sequencer, mode registers, refresh, ZQ
//                                   and page policy)
//            3. mc_xddr4_training_plane  (DFI training pins + maintenance cmds)
//            4. mc_dfi_4p0_plane       (async CDC + DFI 4.0 datapath)
//
//          memory-controllers MC-060 (Micro Architect 2026-12-27: one
//          axi4-plane for every controller, mc_store_cam for the research
//          class). The per-burst plane and the pooled per-burst CAM store
//          (snarf, the return ring's tickets, the per-entry FR-FCFS pick) are
//          not built here any more. The record contract's pick core
//          (mc_cmd_arb_bank) has no bank-group view: see the L/S note in
//          andesite_scheduler_plane.
//
//          BANK GROUPS (memory-controllers BUG-026). NUM_BANKS is the flat
//          bank index {BG, BA}: bank[3:2] is the bank group, bank[1:0] the
//          bank in it (16 = 4 x 4, a x8 DDR4 part), exactly as diorite_core.
//          The axi4-plane maps 4 bank bits with HAS_BG = 0: its own bank-group
//          field (HAS_BG = 1) is dropped by the record intakes, so addresses
//          that differ only in BG would alias. mc_scheduler_plane's stand-in
//          takes cmd_bg_o = cmd_bank_o[BKW-1 -: BGW]; dfi_bank_o carries the
//          4-bit flat index and dfi_bg_o the group, and a PHY takes
//          BA = dfi_bank_o[1:0]. The init MRS index i (0..6) rides the flat
//          bank as {1'b0, i}: MR4 = 3'b100 -> BG 2'b01, BA 2'b00, JESD79-4's
//          MR4 address (BG0 = 1, BA1:BA0 = 00). Until BUG-026 the default was
//          NUM_BANKS 8 with NUM_BG 4, which no DDR4 part has: the group came
//          out as bank[2:1] and the init images landed on the wrong mode
//          registers (MR3 -> MR7, MR5 -> MR1, MR4 -> MR0, MR2 -> MR6). The
//          g_bad_geo guard below refuses any other geometry.
//
//          Host AXI + scheduler + CAMs run on aclk; the DFI phase-packer + PHY
//          run on dfi_clk; the clock crossings live in mc_dfi_4p0_plane's
//          CDC and mc_xddr4_training_plane's training-pin synchronizers.
//          Internal data unit = the DFI word (DFI_DATA_WIDTH); the host AXI
//          data width is the DFI word too (an external dwidth shim is a
//          separate edge concern).
//
//          Config (timings / phases / policy) is delivered on ports here;
//          andesite_top puts the register block (regs/andesite_csr.rdl) in
//          front of them. The run-time scheduler knob inputs default to the
//          CFG_* settings, so a bench that leaves them unconnected (the core
//          suite's andesite_core_tb, through .*) runs the settings, as the
//          register block's reset values do.
//
// Documentation: docs/shared_mas/ch_dfi_4p0_plane/01_dfi_4p0_plane.md (+ the HAS / scheduler specs)
`timescale 1ns / 1ps

`include "reset_defs.svh"

module andesite_core
    import andesite_pkg::*;
    import mc_common_pkg::*;   // Vivado: pkg export of the family symbols is not honored; import explicitly
#(
    // the scheduler settings (CFG_*): one file per controller, see its header
`include "andesite_sched_cfg.svh"
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int NUM_RANKS      = 1,
    parameter int NUM_CS         = NUM_RANKS,
    parameter int NUM_BANKS      = 16,   // flat {BG, BA}: 4 bank groups x 4 banks (header)
    parameter int NUM_BG         = 4,
    parameter int ROW_WIDTH      = 14,
    parameter int COL_WIDTH      = 10,
    parameter int ADDR_WIDTH     = 18,
    parameter int DFI_RATE       = 2,
    parameter int DRAM_BEAT_WIDTH = 64,
    parameter int DRAM_DEVICE_WIDTH = DRAM_BEAT_WIDTH,
    parameter int DRAM_BL        = 8,
    parameter int NUM_ENTRIES    = CFG_NUM_ENTRIES,    // records per direction (mc_store_cam)
    // a record's burst-count cap and the record lock's age gate (mc_store_cam
    // REC_MAX_BURSTS / FAIR_OLD_AGE), pumice's values
    parameter int REC_MAX_BURSTS = 255,
    parameter int REC_FAIR_AGE   = CFG_REC_FAIR_AGE,
    parameter int N_SRAM_SLOTS   = NUM_ENTRIES,
    parameter int RD_RET_DEPTH   = 32,   // read bursts in flight, issue to R (the return FIFO), power of 2
    parameter int CMD_DELAY      = 0,
    parameter int AGE_WIDTH      = 16,
    parameter int CMD_HISTORY_EN = 0,
    parameter int HIST_T_RFC_CORE = 0,
    parameter int HIST_T_RTW_CORE = 0,
    parameter int HIST_T_WTR_CORE = 0,

    parameter int BYTE_OFFSET_WIDTH = $clog2(DRAM_DEVICE_WIDTH / 8),
    parameter int BL_SHIFT   = (DRAM_BEAT_WIDTH > DRAM_DEVICE_WIDTH)
                             ? $clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH) : 0,
    parameter int BL_PUMICE  = DRAM_BL >> BL_SHIFT,
    parameter int BURST_WORDS = (BL_PUMICE >= DFI_RATE) ? (BL_PUMICE / DFI_RATE) : 1,
    parameter int N_SUBCMD    = (DFI_RATE > BL_PUMICE) ? (DFI_RATE / BL_PUMICE) : 1,
    parameter int SUB_COL_STRIDE = DRAM_BL,
    parameter int SUB_PHASE_STRIDE = (N_SUBCMD > 1) ? (DFI_RATE / N_SUBCMD) : 1,
    parameter int RD_EN_CYC_CORE = (DRAM_BL + DFI_RATE - 1) / DFI_RATE,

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
    parameter int N_LU = NUM_BANKS,
    parameter int DFI_STRB_WIDTH  = DW / 8,
    parameter int DFI_EN_WIDTH    = DFI_RATE,
    parameter int DFI_VALID_WIDTH = DFI_RATE,
    parameter int DFI_CS_BUS_W    = NUM_RANKS * DFI_RATE
) (
    // ---- controller clock (host AXI + scheduler + CAMs) ----
    input  logic                       aclk,
    input  logic                       aresetn,
    // ---- DFI/PHY clock ----
    input  logic                       dfi_clk,
    input  logic                       dfi_rstn,

    // ---- config (ports; CSR rebuild is a follow-up) ----
    input  memtype_e                   memtype_i,
    input  page_policy_e               page_policy_i,

    // ---- runtime page-policy CSR fields + telemetry ----
    input  logic [2:0]                 page_mode_i,
    input  logic [7:0]                 page_tr_init_i,
    input  logic [1:0]                 sched_order_mode_i,
    input  logic [1:0]                 sched_row_sel_i,
    input  logic [1:0]                 sched_col_sel_i,
    input  logic [1:0]                 sched_access_pref_i,
    input  logic [7:0]                 sched_wr_high_wm_i,
    input  logic [7:0]                 sched_wr_batch_max_i,
    input  logic [7:0]                 sched_wr_low_wm_i,
    input  logic [1:0]                 sched_prio_sub_i,
    input  logic                       sched_qos_en_i,
    input  logic [7:0]                 sched_age_thresh_i,

    // ---- run-time scheduler knobs (andesite_top: the scheduler register
    // block, common-ip/regs/mc_sched_csr.rdl; scoria_core's port names).
    // Each defaults to its CFG_* setting (= the register's reset value). ----
    // SCHED_POLICY (dual_issue is inert: no row lane, MC-066)
    input  wire logic        dual_issue_en_i        = CFG_DUAL_ISSUE,
    input  wire logic        fast_rd_en_i           = CFG_FAST_RD_RELEASE,
    input  wire logic        fast_rearm_span_i      = CFG_FAST_REARM_SPAN,
    // SCHED_KNOBS
    input  wire logic        close_on_drain_i       = CFG_CLOSE_ON_DRAIN,
    input  wire logic        fr_prepick_ap_last_i   = CFG_PREPICK_AP_LAST,
    input  wire logic        fr_ap_next_row_early_i = CFG_AP_NEXT_ROW_EARLY,
    input  wire logic        fr_ap_guard_same_row_i = CFG_AP_GUARD_SAME_ROW,
    input  wire logic        fr_pre_early_i         = CFG_PRE_EARLY,
    input  wire logic        fr_ap_on_conflict_i    = CFG_AP_ON_CONFLICT,
    input  wire logic        fr_ap_drain_open_i     = CFG_FR_AP_DRAIN_OPEN,
    input  wire logic        fr_anre_lane_i         = CFG_FR_ANRE_LANE,
    input  wire logic        fr_ref_early_i         = CFG_FR_REF_EARLY,
    input  wire logic        fr_pre_hold_hit_i      = CFG_FR_PRE_HOLD_HIT,
    input  wire logic        fr_rd_prio_i           = CFG_FR_RD_PRIO,
    input  wire logic        pp_open_drain_arm_i    = CFG_PP_OPEN_DRAIN_ARM,
    input  wire logic        bank_ap_drain_armed_i  = CFG_BANK_AP_DRAIN_ARMED,
    input  wire logic        bank_ap_sibling_hold_i = CFG_BANK_AP_SIBLING_HOLD,
    input  wire logic        bank_row_fire_stale_i  = CFG_BANK_ROW_FIRE_STALE,
    input  wire logic        bank_dir_owns_rows_i   = CFG_DIR_OWNS_ROWS,
    input  wire logic [7:0]  bank_dir_hold_idle_i   = 8'(CFG_DIR_HOLD_IDLE),
    // SCHED_FR_DIR
    input  wire logic [11:0] fr_wr_starve_i         = 12'(CFG_FR_WR_STARVE),
    input  wire logic [7:0]  fr_wr_burst_i          = 8'(CFG_FR_WR_BURST),
    input  wire logic [7:0]  fr_dir_idle_i          = 8'(CFG_FR_DIR_IDLE),
    // SCHED_POLICY.dir_mode, SCHED_DIR_RP
    input  wire logic        sched_rd_prio_en_i     = CFG_RD_PRIO_EN,
    input  wire logic [11:0] sched_wr_starve_i      = 12'(CFG_WR_STARVE),
    input  wire logic [7:0]  sched_wr_burst_i       = 8'(CFG_WR_BURST),
    // SCHED_DIR_ADAPT, SCHED_DIR_STARVE
    input  wire logic        dir_adapt_en_i         = CFG_DIR_ADAPT,
    input  wire logic [5:0]  dir_wr_hi_i            = 6'(CFG_DIR_WR_HI),
    input  wire logic [5:0]  dir_wr_lo_i            = 6'(CFG_DIR_WR_LO),
    input  wire logic [7:0]  dir_idle_i             = 8'(CFG_DIR_IDLE),
    input  wire logic [3:0]  dir_close_i            = 4'd0,
    input  wire logic        dir_close_excl_i       = 1'b0,
    input  wire logic [11:0] dir_starve_i           = 12'(CFG_DIR_STARVE),
    // SCHED_FAIR_CFG
    input  wire logic        fair_en_i              = CFG_HAS_STREAK_CAP,
    input  wire logic [7:0]  fair_cap_i             = 8'(CFG_FAIR_CAP),
    // TIMINGS_RP_AP (default = the register reset = tRP at the sim point)
    input  wire logic [7:0]  t_rp_ap_rd_i           = 8'd3,
    input  wire logic [7:0]  t_rp_ap_wr_i           = 8'd3,

    // stall-cause attribution
    output logic [31:0]                stall_bp_o,
    output logic [31:0]                stall_refresh_o,
    output logic [31:0]                stall_turnaround_o,
    output logic [31:0]                stall_tccd_o,
    output logic [31:0]                stall_actlimit_o,
    output logic [31:0]                stall_banktimer_o,
    output logic [31:0]                stall_noreq_o,
    output logic [31:0]                stall_zq_o,
    output logic [31:0]                stat_page_hit_o,
    output logic [31:0]                stat_row_hit_o [NUM_BANKS],
    output logic [31:0]                stat_page_miss_o,
    output logic [31:0]                stat_page_empty_o,
    output logic [31:0]                stat_act_o,
    output logic [31:0]                stat_pre_o,
    output logic [31:0]                stat_ref_o,
    output logic [31:0]                stat_ref_busy_o,

    input  logic [4:0]                 bank_lsb_i,
    input  logic                       hash_en_i,
    input  logic [7:0]                 hash_seed_i,
    input  logic [7:0]                 t_rcd_i, t_rp_i, t_ras_i, t_rc_i, t_wr_i, t_rtp_i,
    input  logic [7:0]                 t_faw_i, t_rrd_i, t_wtr_i, t_rtw_i, t_ccd_i,
    // ANDESITE L/S DELTA
    input  logic [7:0]                 t_ccd_l_i,
    input  logic [7:0]                 t_ccd_s_i,
    input  logic [7:0]                 t_rrd_l_i,
    input  logic [7:0]                 t_rrd_s_i,
    input  logic [15:0]                t_refi_i,
    input  logic                       refi_reload_i,
    input  logic [15:0]                t_rfc_i,
    // ANDESITE FGR DELTA
    input  logic [1:0]                 fgr_factor_i,
    input  logic [15:0]                t_rfc_2x_i,
    input  logic [15:0]                t_rfc_4x_i,
    input  logic [3:0]                 refresh_burst_i,
    input  logic [3:0]                 ref_postpone_i,
    input  logic [3:0]                 ref_pullin_i,
    input  logic [1:0]                 ref_mode_i,
    input  logic [15:0]                ref_trefi_pb_i,
    input  logic [7:0]                 ref_trfc_pb_i,
    // init timing. RESET# low (tINIT1) = t_init_wait; RESET# high to CKE
    // (tINIT3) = 2 x t_init_wait, as diorite_core (memory-controllers BUG-032)
    input  logic [15:0]                t_init_wait_i, t_dll_wait_i,
    input  logic [7:0]                 t_mrd_wait_i, t_rfc_wait_i,
    input  logic [15:0]                t_cke_wait_i,
    input  logic [15:0]                t_mod_wait_i,
    input  logic [15:0]                t_zqinit_wait_i,
    output logic                       dfi_reset_n_o,

    // ----- ZQ calibration ----
    input  logic                       zq_enable_i,
    input  logic [31:0]                zq_interval_i,
    input  logic [15:0]                t_zqcs_i,
    // ANDESITE MPC DELTA
    input  logic [15:0]                t_zq_i,
    input  logic [5:0]                 zq_mpc_opcode_i,
    output logic                       zq_busy_o,
    output logic [15:0]                zq_total_o,
    output logic [31:0]                zq_interval_cnt_o,
    output logic                       zq_overdue_o,

    // ----- Mode A/B/C CSR fields ----
    input  logic                       ref_elastic_en_i,
    input  logic [7:0]                 ref_pullin_idle_streak_i,
    input  logic [6:0]                 ref_postpone_demand_streak_i,
    input  logic                       ref_tcr_en_i,
    input  logic [1:0]                 ref_trefi_derate_i,
    input  logic [1:0]                 zq_placement_i,
    input  logic [12:0]                zq_overdue_max_i,
    output logic [15:0]                obs_ref_postpone_events_o,
    output logic [15:0]                obs_ref_pullin_events_o,

    // ----- write leveling ----
    input  logic                       wrlvl_strobe_i,
    input  logic [3:0]                 wrlvl_cs_sel_i,
    input  logic [15:0]                t_wldqsen_i,
    input  logic [15:0]                t_wlmrd_i,
    input  logic [15:0]                t_wlmrd_max_i,
    input  logic [15:0]                t_wlo_i,
    input  logic [15:0]                t_wloe_i,
    input  logic                       dfi_prime_dq_i,
    input  logic [NUM_CS-1:0]          dfi_phylvl_ack_cs_n_i,
    output logic [NUM_CS-1:0]          dfi_phylvl_req_cs_n_o,
    output logic [NUM_CS-1:0]          dfi_phy_wrlvl_cs_n_o,
    output logic                       dfi_wrlvl_strobe_o,
    output logic                       wrlvl_en_o,            // MR1[7] decode: in leveling mode
    output logic                       wrlvl_result_valid_o,
    output logic                       wrlvl_result_o,
    output logic [15:0]                wrlvl_attempts_o,
    output logic [15:0]                wrlvl_flips_o,
    output logic                       wrlvl_timeout_o,
    output logic                       wrlvl_ever_done_o,
    output logic [2:0]                 wrlvl_state_o,

    // ----- read leveling ----
    input  logic                       rdlvl_en_i,
    input  logic [3:0]                 rdlvl_cs_sel_i,
    input  logic [15:0]                csr_mr3_mpr_enter_i,
    input  logic [15:0]                csr_mr3_mpr_exit_i,
    input  logic [15:0]                t_mpr_enter_i,
    input  logic [15:0]                t_mpr_exit_i,
    input  logic [15:0]                t_mpr_readout_i,
    input  logic [15:0]                tmod_i,
    input  logic [15:0]                t_rdlvl_timeout_i,
    input  logic                       mpr_pattern_i,
    input  logic [NUM_CS-1:0]          dfi_phylvl_req_cs_n_i,
    output logic [NUM_CS-1:0]          dfi_phylvl_ack_cs_n_o,
    output logic [NUM_CS-1:0]          dfi_phy_rdlvl_cs_n_o,
    output logic                       rdlvl_result_valid_o,
    output logic [NUM_CS-1:0]          rdlvl_result_o,
    output logic [1:0]                 rdlvl_status_o,
    output logic [15:0]                rdlvl_attempts_o,
    output logic [15:0]                rdlvl_results_o,
    output logic [15:0]                rdlvl_timeouts_o,
    output logic [2:0]                 rdlvl_state_o,

    // ----- CA/WDQ training ----
    input  logic                       ca_train_en_i,
    input  logic                       wdq_cal_en_i,
    input  logic                       chan_sel_i,
    input  logic [15:0]                csr_mpc_ca_enter_i,
    input  logic [15:0]                csr_mpc_ca_exit_i,
    input  logic [15:0]                csr_mpc_wdq_enter_i,
    input  logic [15:0]                csr_mpc_wdq_exit_i,
    input  logic [15:0]                t_ca_train_i,
    input  logic [15:0]                t_wdq_cal_i,
    input  logic [15:0]                t_ca_timeout_i,
    input  logic                       ca_sample_i,
    input  logic                       wdq_sample_i,
    output logic                       ca_train_result_valid_o,
    output logic [1:0]                 ca_train_result_o,
    output logic [1:0]                 ca_train_status_o,
    output logic [15:0]                ca_train_attempts_o,
    output logic [15:0]                ca_train_results_o,
    output logic [15:0]                ca_train_timeouts_o,
    output logic [2:0]                 ca_train_state_o,

    // ----- mode-register CSR images ----
    input  logic [15:0]                mr0_i, mr1_i, mr2_i, mr3_i,
    input  logic [15:0]                mr4_i, mr5_i, mr6_i,
    input  logic                       init_restart_i,

    // ----- PHY/DFI runtime placement ----
    input  logic [PHW-1:0]             rd_phase_i,
    input  logic [PHW-1:0]             wr_phase_i,
    input  logic [7:0]                 t_phy_wrlat_i,
    input  logic [7:0]                 t_rddata_en_i,
    // PHY_TIMING.odt_static: 1 = DFI ODT high on every rank once init is done
    // (diorite_core's static ODT; memory-controllers BUG-031)
    input  logic                       odt_static_i,
    input  logic [1:0]                 gear_i,
    input  logic [3:0]                 bl_i,

    // ----- init status ----
    output logic                       init_done_o,
    output logic                       init_err_o,

    // ----- policy outputs from mode register ----
    output logic [2:0]                 rtt_nom_o,
    output logic [2:0]                 rtt_wr_o,
    output logic [2:0]                 rtt_park_o,
    output logic                       rd_dbi_en_o,
    output logic                       wr_dbi_en_o,
    output logic                       parity_enable_o,

    // ---- host AXI4 (data width = DFI word) ----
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

    // ---- DFI 4.0 pin bus (to PHY) ----
    output logic [ADDR_WIDTH-1:0]      dfi_address_o,
    output logic [BKW-1:0]             dfi_bank_o,
    output logic [BGW-1:0]             dfi_bg_o,
    output logic                       dfi_act_n_o,
    output logic                       dfi_ras_n_o,
    output logic                       dfi_cas_n_o,
    output logic                       dfi_we_n_o,
    output logic [NUM_RANKS-1:0]       dfi_cs_o,
    output logic                       dfi_cke_o,
    output logic                       dfi_parity_in_o,
    output logic [NUM_RANKS-1:0]       dfi_odt_o,         // dfi_clk domain (BUG-031)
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
    input  logic                       dfi_init_complete_i
);

    // The only geometry this controller builds: a real DDR4 x8 part, 4 bank
    // groups x 4 banks, as the flat bank index {BG, BA} (see the header of
    // andesite_core). memory-controllers BUG-026.
    generate if ((NUM_BANKS != 16) || (NUM_BG != 4) || (BKW != 4) || (BGW != 2)) begin : g_bad_geo
        $error("andesite_core: the bank-group fold needs NUM_BANKS 16 (flat {BG, BA}) and NUM_BG 4");
    end endgenerate

    localparam int PTRW = $clog2(NUM_ENTRIES);
    localparam int CNTW = $clog2(NUM_ENTRIES + 1);
    localparam int BCW  = (BURST_WORDS > 1) ? $clog2(BURST_WORDS) : 1;
    // a record's column step per DRAM burst, in mapper column units: one CAM
    // burst is BURST_WORDS DFI words (as pumice_core)
    localparam int REC_COL_STRIDE = (BURST_WORDS * (DW / 8)) >> BYTE_OFFSET_WIDTH;
    // the store's CAM lookups, consumed by the pick core: FR-FCFS inside a bank
    localparam logic [MC_LU_N-1:0] HR_LOOKUP = MC_LU_N'(1) << MC_LU_ROW_HIT;
    localparam int CMD_DW = $bits(dram_op_e) + RKW + BKW + BGW + ROW_WIDTH + COL_WIDTH + 1;
    localparam int WD_DW  = 1 + DFI_STRB_WIDTH + DFI_STRB_WIDTH + DFI_DATA_WIDTH;
    localparam int RD_DW  = 1 + 2 + DFI_STRB_WIDTH + DFI_DATA_WIDTH;

    // Boundary reset synchronization. The ports aresetn/dfi_rstn are treated as
    // asynchronous-assert inputs of unknown deassert quality: an N=3 reset_sync
    // (rtl/cdc, formally proven) per flop domain produces the internal reset
    // every block below sees.
    logic w_aresetn;
    reset_sync #(
        .N             (3),
        .KEEP_ATTRS    (1'b1),
        .IN_ACTIVE_LOW (1'b1),
        .OUT_ACTIVE_LOW(1'b1),
        .ASYNC_ASSERT  (1'b1)
    ) u_reset_sync (
        .clk        (aclk),
        .rst_n      (aresetn),
        .sync_rst_n (w_aresetn)
    );

    logic w_aresetn_dfi;
    reset_sync #(
        .N             (3),
        .KEEP_ATTRS    (1'b1),
        .IN_ACTIVE_LOW (1'b1),
        .OUT_ACTIVE_LOW(1'b1),
        .ASYNC_ASSERT  (1'b1)
    ) u_reset_sync_dfi (
        .clk        (dfi_clk),
        .rst_n      (dfi_rstn),
        .sync_rst_n (w_aresetn_dfi)
    );

    // ---- runtime sub-DFI-word framing ----
    localparam int SUBW_MAX = $clog2(N_SUBCMD + 1);
    localparam int CMD_DELAY_EFF = (CMD_DELAY == 0) ? (5 + 2 * BURST_WORDS) : CMD_DELAY;
    logic [7:0] w_t_ccd_eff;
    assign w_t_ccd_eff = (t_ccd_i < 8'(BURST_WORDS)) ? 8'(BURST_WORDS) : t_ccd_i;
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

    // ---- scheduler <-> IFC CAM per-entry vectors ----
    logic [NUM_ENTRIES-1:0]             w_wr_sch_v,     w_rd_sch_v;
    logic [NUM_ENTRIES*BKW-1:0]         w_wr_sch_bank,  w_rd_sch_bank;
    logic [NUM_ENTRIES*ROW_WIDTH-1:0]   w_wr_sch_row,   w_rd_sch_row;
    logic [NUM_ENTRIES*COL_WIDTH-1:0]   w_wr_sch_col,   w_rd_sch_col;
    logic [NUM_ENTRIES*NUM_ENTRIES-1:0] w_wr_sch_older, w_rd_sch_older;
    logic [NUM_ENTRIES-1:0]             w_wr_sch_pend;   // allocated, data not landed
    logic [NUM_ENTRIES-1:0]             w_wr_sch_agex,  w_rd_sch_agex;
    logic [NUM_ENTRIES-1:0]             w_wr_sch_old,   w_rd_sch_old;    // the record lock's age gate
    logic [NUM_ENTRIES*4-1:0]           w_wr_sch_qos,   w_rd_sch_qos;
    logic                      w_wr_commit_v, w_wr_commit_rdy, w_wr_commit_rdy_now;
    logic [PTRW-1:0]           w_wr_commit_slot;
    logic                      w_rd_issue_v, w_rd_issue_rdy;
    logic [PTRW-1:0]           w_rd_issue_slot;

    // ---- IFC wr commit-data -> DFI wrdata ; DFI rddata -> IFC rd return ----
    logic                      w_cm_v, w_cm_rdy, w_cm_last;
    logic [DW-1:0]             w_cm_data;
    logic [SW-1:0]             w_cm_strb;
    logic                      w_ret_v, w_ret_rdy, w_ret_last;
    logic [DW-1:0]             w_ret_data;
    logic [1:0]                w_ret_resp;

    // ---- scheduler cmd stream -> DFI cmd (packed) ----
    logic                      w_cmd_v, w_cmd_rdy;
    dram_op_e                  w_cmd_op;
    logic [RKW-1:0]            w_cmd_rank;
    logic [BKW-1:0]            w_cmd_bank;
    logic [BGW-1:0]            w_cmd_bg;
    logic [ROW_WIDTH-1:0]      w_cmd_row;
    logic [COL_WIDTH-1:0]      w_cmd_col;
    logic                      w_cmd_ap;
    logic [CMD_DW-1:0]         w_cmd_data;
    assign w_cmd_data = {w_cmd_ap, w_cmd_col, w_cmd_row, w_cmd_bg, w_cmd_bank, w_cmd_rank, w_cmd_op};

    // ---- init/status/policy wiring ----
    logic                      w_init_busy;
    logic                      w_cke;
    logic                      w_rd_dbi_en, w_wr_dbi_en;
    logic                      w_wrlvl_en;
    logic [2:0]                w_rtt_nom, w_rtt_wr, w_rtt_park;
    logic                      w_parity_enable;
    logic                      dram_reset_n_o;

    assign w_init_busy = ~init_done_o;
    assign dfi_reset_n_o = dram_reset_n_o;

    // ---- the record contract: storage-plane <-> scheduler ----
    // the record lock's per-slot facts and the per-record ids for the streak cap
    logic [NUM_ENTRIES-1:0][MC_HX_W-1:0] w_rd_slot_x, w_wr_slot_x;
    logic [IW-1:0]                       w_rd_push_id, w_wr_push_id;
    // storage -> scheduler per-bank head records (registered contract), and
    // the scheduler's registered row image back to the storage edge (the
    // records' hit flag is classified there)
    mc_head_rec_t [NUM_BANKS-1:0]              w_wr_head, w_wr_head2, w_rd_head, w_rd_head2;
    mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] w_wr_lu, w_rd_lu;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                w_bank_row_active;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0][ROW_WIDTH-1:0] w_bank_open_row;
    // the streak block (applied inside the exact records) and the record lock
    logic [NUM_ENTRIES-1:0] w_wr_sch_blk, w_rd_sch_blk, w_rd_opening;
    logic                   w_sch_blk_act, w_sch_blk_chg;
    logic [NUM_BANKS-1:0]   w_sch_blk_chg_rd_bank, w_sch_blk_chg_wr_bank, w_ins_hold;
    logic [BKW-1:0]         w_cand_bank;

    // ---- the single axi4-plane -> the record CAM storage-plane ----
    logic                   w_aw_rec_v, w_aw_rec_rdy, w_ar_rec_v, w_ar_rec_rdy;
    mc_rec_pkg::mc_rec_wr_t w_aw_rec;
    mc_rec_pkg::mc_rec_rd_t w_ar_rec;
    logic [BURST_WORDS-1:0] w_ar_rec_mlast, w_rda_mlast;
    logic                   w_swd_v, w_swd_rdy, w_swd_last;
    logic [DW-1:0]          w_swd_data;
    logic [SW-1:0]          w_swd_strb;
    logic                   w_wdone_v, w_wdone_rdy;
    logic [IW-1:0]          w_wdone_id;
    logic                   w_rda_v, w_rda_rdy, w_rda_last;
    logic [IW-1:0]          w_rda_id;
    logic [BCW-1:0]         w_rda_skip, w_rda_keep;
    logic [CNTW-1:0]        w_wr_live, w_rd_live;

    // ======================================================================
    // Plane 1: the single axi4-plane (memory-controllers MC-060). Host AXI4 ->
    // one record per page chunk of an AR / AW, whole padded DRAM bursts of
    // write data, one B per AW, and the read return. The store issues one
    // id's bursts in AR order, so the return is the issue-order FIFO
    // (RD_RETURN_RING = 0). No narrow pack, no aggregation CAM.
    // ======================================================================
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
        .REC_MAX_BURSTS     (REC_MAX_BURSTS),
        .RD_RET_DEPTH       (RD_RET_DEPTH),
        .RD_RETURN_RING     (1'b0),
        .AGG_DEPTH          (0),
        .NARROW_EN          (1'b0)
    ) u_axi_plane (
        .aclk          (aclk),
        .aresetn       (w_aresetn),
        .bank_lsb_i    (bank_lsb_i),
        .hash_en_i     (hash_en_i),
        .hash_seed_i   (hash_seed_i),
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
        // storage seam: write records, padded write data, B release
        .aw_rec_valid_o     (w_aw_rec_v),
        .aw_rec_ready_i     (w_aw_rec_rdy),
        .aw_rec_o           (w_aw_rec),
        .wd_valid_o         (w_swd_v),
        .wd_ready_i         (w_swd_rdy),
        .wd_data_o          (w_swd_data),
        .wd_strb_o          (w_swd_strb),
        .wd_last_o          (w_swd_last),
        .wr_done_valid_i    (w_wdone_v),
        .wr_done_ready_o    (w_wdone_rdy),
        .wr_done_id_i       (w_wdone_id),
        // storage seam: read records, the return entry per issued burst
        .ar_rec_valid_o     (w_ar_rec_v),
        .ar_rec_ready_i     (w_ar_rec_rdy),
        .ar_rec_o           (w_ar_rec),
        .ar_rec_mlast_o     (w_ar_rec_mlast),
        .rd_alloc_valid_i   (w_rda_v),
        .rd_alloc_ready_o   (w_rda_rdy),
        .rd_alloc_id_i      (w_rda_id),
        .rd_alloc_skip_i    (w_rda_skip),
        .rd_alloc_keep_i    (w_rda_keep),
        .rd_alloc_last_i    (w_rda_last),
        .rd_alloc_mlast_i   (w_rda_mlast),
        .rd_alloc_ticket_o  (),               // ring only (RD_RETURN_RING = 0)
        .rd_iss_valid_i     (1'b0),
        .rd_iss_ready_o     (),
        .rd_iss_ticket_i    ('0),
        .agg_wr_live_i      (w_wr_live),
        .agg_rd_live_i      (w_rd_live),
        // DFI return stream
        .rd_dfi_ret_valid_i (w_ret_v),
        .rd_dfi_ret_ready_o (w_ret_rdy),
        .rd_dfi_ret_data_i  (w_ret_data),
        .rd_dfi_ret_resp_i  (w_ret_resp),
        .rd_dfi_ret_last_i  (w_ret_last),
        .ev_ring_full_o     (),
        .dbg_aw_slverr_o    (),
        .dbg_ar_slverr_o    (),
        .dbg_ret_orphan_o   (),
        .busy_o             (),
        // no aggregation CAM (AGG_DEPTH = 0)
        .agg_enable_i       (1'b0),
        .agg_age_i          ('0),
        .agg_bypass_thresh_i('0),
        .agg_idle_i         ('0),
        .agg_wr_merge_o     (),
        .agg_rd_merge_o     ()
    );

    // ======================================================================
    // Plane 1b: the record CAM storage-plane (mc_store_cam): one CAM record
    // per page chunk, NUM_ENTRIES records per direction, the exact per-bank
    // head records. A record holds several DRAM bursts and its slot stays
    // live until the last one issues.
    // ======================================================================
    mc_store_cam #(
        .AXI_ID_WIDTH       (IW),
        .AXI_DATA_WIDTH     (DW),
        .NUM_BANKS          (NUM_BANKS),
        .ROW_WIDTH          (ROW_WIDTH),
        .COL_WIDTH          (COL_WIDTH),
        .AXI_BEATS_PER_BURST(BURST_WORDS),
        .COL_STRIDE         (REC_COL_STRIDE),
        .NUM_ENTRIES        (NUM_ENTRIES),
        .REC_MAX_BURSTS     (REC_MAX_BURSTS),
        .FAIR_OLD_AGE       (REC_FAIR_AGE),
        .N_SRAM_SLOTS       (N_SRAM_SLOTS),
        .AGE_WIDTH          (AGE_WIDTH),
        .CAM_LOOKUP         (HR_LOOKUP),
        .BANK_CNT           (1'b0),
        .ISS_FROM_BANK      (1'b1),           // the record lock's pick core names the winner bank
        .AGG_DEPTH          (0)
    ) u_store (
        .aclk               (aclk),
        .aresetn            (w_aresetn),
        .aw_rec_valid_i     (w_aw_rec_v),
        .aw_rec_ready_o     (w_aw_rec_rdy),
        .aw_rec_i           (w_aw_rec),
        .wd_valid_i         (w_swd_v),
        .wd_ready_o         (w_swd_rdy),
        .wd_data_i          (w_swd_data),
        .wd_strb_i          (w_swd_strb),
        .wd_last_i          (w_swd_last),
        .wr_done_valid_o    (w_wdone_v),
        .wr_done_ready_i    (w_wdone_rdy),
        .wr_done_id_o       (w_wdone_id),
        .ar_rec_valid_i     (w_ar_rec_v),
        .ar_rec_ready_o     (w_ar_rec_rdy),
        .ar_rec_i           (w_ar_rec),
        .ar_rec_mlast_i     (w_ar_rec_mlast),
        .rd_alloc_valid_o   (w_rda_v),
        .rd_alloc_ready_i   (w_rda_rdy),
        .rd_alloc_id_o      (w_rda_id),
        .rd_alloc_skip_o    (w_rda_skip),
        .rd_alloc_keep_o    (w_rda_keep),
        .rd_alloc_last_o    (w_rda_last),
        .rd_alloc_mlast_o   (w_rda_mlast),
        .wr_live_o          (w_wr_live),
        .rd_live_o          (w_rd_live),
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
        // exact per-bank head records (the storage -> scheduler contract)
        .bank_row_active_i  (w_bank_row_active[0]),
        .bank_open_row_i    (w_bank_open_row[0]),
        .wr_head_o          (w_wr_head),
        .wr_head2_o         (w_wr_head2),
        .rd_head_o          (w_rd_head),
        .rd_head2_o         (w_rd_head2),
        .wr_lu_o            (w_wr_lu),
        .rd_lu_o            (w_rd_lu),
        .wr_bank_cnt_o      (),               // BANK_CNT = 0: no per-bank occupancy register here
        .rd_bank_cnt_o      (),
        .wr_sch_blk_i       (w_wr_sch_blk),   // the streak block, applied by the exact records
        .rd_sch_blk_i       (w_rd_sch_blk),
        .sch_blk_act_i      (w_sch_blk_act),
        .sch_blk_chg_i      (w_sch_blk_chg),
        .rd_opening_i       (w_rd_opening),
        .sch_blk_chg_rd_bank_i(w_sch_blk_chg_rd_bank),
        .sch_blk_chg_wr_bank_i(w_sch_blk_chg_wr_bank),
        .ins_hold_o         (w_ins_hold),
        .iss_bank_i         (w_cand_bank),
        // scheduler -> CAMs
        .wr_commit_valid_i  (w_wr_commit_v),
        .wr_commit_slot_i   (w_wr_commit_slot),
        .wr_commit_ready_o  (w_wr_commit_rdy),
        .wr_commit_ready_now_o(w_wr_commit_rdy_now),
        .rd_issue_valid_i   (w_rd_issue_v),
        .rd_issue_slot_i    (w_rd_issue_slot),
        .rd_issue_ready_o   (w_rd_issue_rdy),
        // commit data to the DFI write path
        .wr_cm_rd_valid_o   (w_cm_v),
        .wr_cm_rd_ready_i   (w_cm_rdy),
        .wr_cm_rd_data_o    (w_cm_data),
        .wr_cm_rd_strb_o    (w_cm_strb),
        .wr_cm_rd_last_o    (w_cm_last),
        .ev_aw_stall_o      (),
        .ev_ar_stall_o      (),
        .busy_o             ()
    );

    // ---- run-time pick-core knobs (the SCHED_KNOBS / SCHED_FR_DIR ports),
    // packed for the scheduler plane's knob latch (scoria_core's packing) ----
    mc_sched_knobs_t w_knobs;
    always_comb begin
        w_knobs                   = '0;
        w_knobs.close_on_drain    = close_on_drain_i;
        w_knobs.prepick_ap_last   = fr_prepick_ap_last_i;
        w_knobs.ap_next_row_early = fr_ap_next_row_early_i;
        w_knobs.ap_guard_same_row = fr_ap_guard_same_row_i;
        w_knobs.pre_early         = fr_pre_early_i;
        w_knobs.ap_on_conflict    = fr_ap_on_conflict_i;
        w_knobs.ap_drain_open     = fr_ap_drain_open_i;
        w_knobs.anre_lane         = fr_anre_lane_i;
        w_knobs.ref_early         = fr_ref_early_i;
        w_knobs.pre_hold_hit      = fr_pre_hold_hit_i;
        w_knobs.rd_prio           = fr_rd_prio_i;
        w_knobs.rd_prio_wr_starve = fr_wr_starve_i;
        w_knobs.rd_prio_wr_burst  = fr_wr_burst_i;
        w_knobs.rd_prio_idle      = fr_dir_idle_i;
        w_knobs.ap_drain_armed    = bank_ap_drain_armed_i;
        w_knobs.ap_sibling_hold   = bank_ap_sibling_hold_i;
        w_knobs.row_fire_stale    = bank_row_fire_stale_i;
        w_knobs.dir_owns_rows     = bank_dir_owns_rows_i;
        w_knobs.dir_hold_idle     = bank_dir_hold_idle_i;
        w_knobs.pp_open_drain_arm = pp_open_drain_arm_i;
    end

    // ---- training-plane maintenance command channel nets ----
    logic              w_trn_cmd_req, w_trn_cmd_ack;
    dram_op_e          w_trn_cmd_op;
    logic [2:0]        w_trn_cmd_bank;
    logic [17:0]       w_trn_cmd_addr;
    logic [5:0]        w_trn_cmd_mpc;

    // ======================================================================
    // Plane 2: command scheduler
    // ======================================================================
    andesite_scheduler_plane #(
        .NUM_RANKS     (NUM_RANKS),
        .NUM_CS        (NUM_CS),
        .NUM_BANKS     (NUM_BANKS),
        .NUM_BG        (NUM_BG),
        .ROW_WIDTH     (ROW_WIDTH),
        .COL_WIDTH     (COL_WIDTH),
        .AXI_ID_WIDTH  (IW),
        .NUM_ENTRIES   (NUM_ENTRIES),
        .AGE_WIDTH     (AGE_WIDTH),
        .CMD_HISTORY_EN(CMD_HISTORY_EN),
        .HIST_T_RFC    (HIST_T_RFC_CORE),
        .HIST_T_RTW    (HIST_T_RTW_CORE),
        .HIST_T_WTR    (HIST_T_WTR_CORE),
        .CMD_DELAY     (CMD_DELAY_EFF),
        .N_LU          (N_LU)
    ) u_sched_plane (
        .aclk               (aclk),
        .aresetn            (w_aresetn),
        .page_policy_i      (page_policy_i),
        .memtype_i          (memtype_i),
        .page_mode_i        (page_mode_i),
        .page_tr_init_i     (page_tr_init_i),
        .dual_issue_en_i    (dual_issue_en_i),
        .fast_rd_en_i       (fast_rd_en_i),
        .fast_rearm_span_i  (fast_rearm_span_i),
        .knobs_i            (w_knobs),
        .sched_rd_prio_en_i (sched_rd_prio_en_i),
        .sched_wr_starve_i  (sched_wr_starve_i),
        .sched_wr_burst_i   (sched_wr_burst_i),
        .dir_adapt_en_i     (dir_adapt_en_i),
        .dir_wr_hi_i        (dir_wr_hi_i),
        .dir_wr_lo_i        (dir_wr_lo_i),
        .dir_idle_i         (dir_idle_i),
        .dir_starve_i       (dir_starve_i),
        .dir_close_i        (dir_close_i),
        .dir_close_excl_i   (dir_close_excl_i),
        .fair_en_i          (fair_en_i),
        .fair_cap_i         (fair_cap_i),
        .t_rp_ap_rd_i       (t_rp_ap_rd_i),
        .t_rp_ap_wr_i       (t_rp_ap_wr_i),
        .stall_bp_o        (stall_bp_o),
        .stall_refresh_o        (stall_refresh_o),
        .stall_turnaround_o        (stall_turnaround_o),
        .stall_tccd_o        (stall_tccd_o),
        .stall_actlimit_o        (stall_actlimit_o),
        .stall_banktimer_o        (stall_banktimer_o),
        .stall_noreq_o        (stall_noreq_o),
        .stall_zq_o           (stall_zq_o),
        .stat_page_hit_o    (stat_page_hit_o),
        .stat_row_hit_o     (stat_row_hit_o),
        .stat_page_miss_o   (stat_page_miss_o),
        .stat_page_empty_o  (stat_page_empty_o),
        .stat_act_o         (stat_act_o),
        .stat_pre_o         (stat_pre_o),
        .stat_ref_o         (stat_ref_o),
        .stat_ref_busy_o    (stat_ref_busy_o),
        .t_rcd_i            (t_rcd_i),
        .t_rp_i             (t_rp_i),
        .t_ras_i            (t_ras_i),
        .t_rc_i             (t_rc_i),
        .t_wr_i             (t_wr_i),
        .t_rtp_i            (t_rtp_i),
        .t_faw_i            (t_faw_i),
        .t_rrd_i            (t_rrd_i),
        .t_wtr_i            (t_wtr_i),
        .t_rtw_i            (t_rtw_i),
        .t_ccd_i            (w_t_ccd_eff),
        .t_ccd_l_i          (t_ccd_l_i),
        .t_ccd_s_i          (t_ccd_s_i),
        .t_rrd_l_i          (t_rrd_l_i),
        .t_rrd_s_i          (t_rrd_s_i),
        .t_refi_i           (t_refi_i),
        .refi_reload_i      (refi_reload_i),
        .t_rfc_i            (t_rfc_i),
        .fgr_factor_i       (fgr_factor_i),
        .t_rfc_2x_i         (t_rfc_2x_i),
        .t_rfc_4x_i         (t_rfc_4x_i),
        .refresh_burst_i    (refresh_burst_i),
        .ref_postpone_i     (ref_postpone_i),
        .ref_pullin_i       (ref_pullin_i),
        .ref_mode_i         (ref_mode_i),
        .ref_trefi_pb_i     (ref_trefi_pb_i),
        .ref_trfc_pb_i      (ref_trfc_pb_i),
        .t_init_wait_i      (t_init_wait_i),
        .t_dll_wait_i       (t_dll_wait_i),
        .t_mrd_wait_i       (t_mrd_wait_i),
        .t_rfc_wait_i       (t_rfc_wait_i),
        .t_cke_wait_i       (t_cke_wait_i),
        .t_mod_wait_i       (t_mod_wait_i),
        .t_zqinit_wait_i    (t_zqinit_wait_i),
        .dram_reset_n_o     (dram_reset_n_o),
        .cke_o              (w_cke),
        .wrlvl_en_o         (w_wrlvl_en),
        .zq_enable_i        (zq_enable_i),
        .zq_interval_i      (zq_interval_i),
        .t_zqcs_i           (t_zqcs_i),
        .zq_busy_o          (zq_busy_o),
        .zq_total_o         (zq_total_o),
        .zq_interval_cnt_o  (zq_interval_cnt_o),
        .zq_overdue_o       (zq_overdue_o),
        .ref_elastic_en_i            (ref_elastic_en_i),
        .ref_pullin_idle_streak_i    (ref_pullin_idle_streak_i),
        .ref_postpone_demand_streak_i(ref_postpone_demand_streak_i),
        .ref_tcr_en_i                (ref_tcr_en_i),
        .ref_trefi_derate_i          (ref_trefi_derate_i),
        .zq_placement_i              (zq_placement_i),
        .zq_overdue_max_i            (zq_overdue_max_i),
        .t_zq_i                      (t_zq_i),
        .zq_mpc_opcode_i             (zq_mpc_opcode_i),
        .obs_ref_postpone_events_o   (obs_ref_postpone_events_o),
        .obs_ref_pullin_events_o     (obs_ref_pullin_events_o),
        .mr0_i              (mr0_i),
        .mr1_i              (mr1_i),
        .mr2_i              (mr2_i),
        .mr3_i              (mr3_i),
        .mr4_i              (mr4_i),
        .mr5_i              (mr5_i),
        .mr6_i              (mr6_i),
        .init_restart_i     (init_restart_i),
        .init_done_o        (init_done_o),
        .init_err_o         (init_err_o),
        .zq_cal_start_o     (),
        .gear_down_entry_o  (),
        .ca_train_start_o   (),
        .parity_enable_o    (w_parity_enable),
        .rtt_nom_o          (w_rtt_nom),
        .rtt_wr_o           (w_rtt_wr),
        .rtt_park_o         (w_rtt_park),
        .rd_dbi_en_o        (w_rd_dbi_en),
        .wr_dbi_en_o        (w_wr_dbi_en),
        .mpr_page_o         (),
        .fgr_factor_o       (),
        .ca_parity_lat_o    (),
        .lpddr4_odt_o       (),
        .wr_sch_valid_i     (w_wr_sch_v),
        .wr_sch_bank_i      (w_wr_sch_bank),
        .wr_sch_row_i       (w_wr_sch_row),
        .wr_sch_col_i       (w_wr_sch_col),
        .wr_sch_older_i     (w_wr_sch_older),
        .wr_sch_pend_i      (w_wr_sch_pend),
        .sched_order_mode_i (sched_order_mode_i),
        .sched_row_sel_i    (sched_row_sel_i),
        .sched_col_sel_i    (sched_col_sel_i),
        .sched_access_pref_i(sched_access_pref_i),
        .sched_wr_high_wm_i (sched_wr_high_wm_i),
        .sched_wr_batch_max_i (sched_wr_batch_max_i),
        .sched_wr_low_wm_i  (sched_wr_low_wm_i),
        .sched_prio_sub_i   (sched_prio_sub_i),
        .sched_qos_en_i     (sched_qos_en_i),
        .rd_sch_qos_i       (w_rd_sch_qos),
        .wr_sch_qos_i       (w_wr_sch_qos),
        .wr_sch_age_exceed_i(w_wr_sch_agex),
        .wr_sch_head_rel_i  (16'd0),          // the FR-FCFS core's input; unread on the record contract
        .rd_sch_age_exceed_i(w_rd_sch_agex),
        .rd_sch_head_rel_i  (16'd0),
        // the record contract (mc_store_cam <-> BANK_PICK with the record lock)
        .wr_commit_ready_now_i(w_wr_commit_rdy_now),
        .wr_sch_old_i       (w_wr_sch_old),
        .rd_sch_old_i       (w_rd_sch_old),
        .wr_head_i          (w_wr_head),
        .wr_head2_i         (w_wr_head2),
        .rd_head_i          (w_rd_head),
        .rd_head2_i         (w_rd_head2),
        .wr_lu_i            (w_wr_lu),
        .rd_lu_i            (w_rd_lu),
        .rd_slot_x_i        (w_rd_slot_x),
        .wr_slot_x_i        (w_wr_slot_x),
        .rd_push_id_i       (w_rd_push_id),
        .wr_push_id_i       (w_wr_push_id),
        .ins_hold_i         (w_ins_hold),
        .wr_sch_blk_o       (w_wr_sch_blk),
        .rd_sch_blk_o       (w_rd_sch_blk),
        .sch_blk_act_o      (w_sch_blk_act),
        .sch_blk_chg_o      (w_sch_blk_chg),
        .sch_blk_chg_rd_bank_o(w_sch_blk_chg_rd_bank),
        .sch_blk_chg_wr_bank_o(w_sch_blk_chg_wr_bank),
        .rd_opening_o       (w_rd_opening),
        .cand_bank_o        (w_cand_bank),
        .bank_row_active_o  (w_bank_row_active),
        .bank_open_row_o    (w_bank_open_row),
        .wr_commit_ready_i  (w_wr_commit_rdy),
        .wr_commit_valid_o  (w_wr_commit_v),
        .wr_commit_slot_o   (w_wr_commit_slot),
        .rd_sch_valid_i  (w_rd_sch_v),
        .rd_sch_bank_i   (w_rd_sch_bank),
        .rd_sch_row_i    (w_rd_sch_row),
        .rd_sch_col_i    (w_rd_sch_col),
        .rd_sch_older_i  (w_rd_sch_older),
        .rd_issue_ready_i(w_rd_issue_rdy),
        .rd_issue_valid_o(w_rd_issue_v),
        .rd_issue_slot_o (w_rd_issue_slot),
        .cmd_valid_o(w_cmd_v),
        .cmd_ready_i(w_cmd_rdy),
        .cmd_op_o   (w_cmd_op),
        .cmd_rank_o (w_cmd_rank),
        .cmd_bank_o (w_cmd_bank),
        .cmd_bg_o   (w_cmd_bg),
        .cmd_row_o  (w_cmd_row),
        .cmd_col_o  (w_cmd_col),
        .cmd_ap_o   (w_cmd_ap),
        // maintenance training command channel (from training plane)
        .trn_cmd_req_i      (w_trn_cmd_req),
        .trn_cmd_ack_o      (w_trn_cmd_ack),
        .trn_cmd_op_i       (w_trn_cmd_op),
        .trn_cmd_bank_i     (w_trn_cmd_bank),
        .trn_cmd_addr_i     (w_trn_cmd_addr),
        .trn_cmd_mpc_i      (w_trn_cmd_mpc),
        .busy_o     ()
);

    // ======================================================================
    // Plane 3: training plane
    // ======================================================================
    mc_xddr4_training_plane #(
        .NUM_CS(NUM_CS)
    ) u_train_plane (
        .mc_clk             (aclk),
        .mc_rst_n           (w_aresetn),
        .wrlvl_en_i         (w_wrlvl_en),
        .wrlvl_strobe_i     (wrlvl_strobe_i),
        .wrlvl_cs_sel_i     (wrlvl_cs_sel_i),
        .t_wldqsen_i        (t_wldqsen_i),
        .t_wlmrd_i          (t_wlmrd_i),
        .t_wlmrd_max_i      (t_wlmrd_max_i),
        .t_wlo_i            (t_wlo_i),
        .t_wloe_i           (t_wloe_i),
        .rdlvl_en_i         (rdlvl_en_i),
        .rdlvl_cs_sel_i     (rdlvl_cs_sel_i),
        .csr_mr3_mpr_enter_i(csr_mr3_mpr_enter_i),
        .csr_mr3_mpr_exit_i (csr_mr3_mpr_exit_i),
        .t_mpr_enter_i      (t_mpr_enter_i),
        .t_mpr_exit_i       (t_mpr_exit_i),
        .t_mpr_readout_i    (t_mpr_readout_i),
        .tmod_i             (tmod_i),
        .t_rdlvl_timeout_i  (t_rdlvl_timeout_i),
        .ca_train_en_i      (ca_train_en_i),
        .wdq_cal_en_i       (wdq_cal_en_i),
        .chan_sel_i         (chan_sel_i),
        .csr_mpc_ca_enter_i (csr_mpc_ca_enter_i),
        .csr_mpc_ca_exit_i  (csr_mpc_ca_exit_i),
        .csr_mpc_wdq_enter_i(csr_mpc_wdq_enter_i),
        .csr_mpc_wdq_exit_i (csr_mpc_wdq_exit_i),
        .t_ca_train_i       (t_ca_train_i),
        .t_wdq_cal_i        (t_wdq_cal_i),
        .t_ca_timeout_i     (t_ca_timeout_i),
        .dfi_clk            (dfi_clk),
        .dfi_rstn           (w_aresetn_dfi),
        .dfi_phylvl_req_cs_n_o(dfi_phylvl_req_cs_n_o),
        .dfi_phylvl_ack_cs_n_i(dfi_phylvl_ack_cs_n_i),
        .dfi_phy_wrlvl_cs_n_o (dfi_phy_wrlvl_cs_n_o),
        .dfi_wrlvl_strobe_o   (dfi_wrlvl_strobe_o),
        .dfi_phylvl_ack_cs_n_o(dfi_phylvl_ack_cs_n_o),
        .dfi_phylvl_req_cs_n_i(dfi_phylvl_req_cs_n_i),
        .dfi_phy_rdlvl_cs_n_o (dfi_phy_rdlvl_cs_n_o),
        .wrlvl_prime_dq_i     (dfi_prime_dq_i),
        .mpr_pattern_i        (mpr_pattern_i),
        .ca_sample_i          (ca_sample_i),
        .wdq_sample_i         (wdq_sample_i),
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
        .rdlvl_result_valid_o (rdlvl_result_valid_o),
        .rdlvl_result_o       (rdlvl_result_o),
        .rdlvl_status_o       (rdlvl_status_o),
        .rdlvl_attempts_o     (rdlvl_attempts_o),
        .rdlvl_results_o      (rdlvl_results_o),
        .rdlvl_timeouts_o     (rdlvl_timeouts_o),
        .rdlvl_state_o        (rdlvl_state_o),
        .ca_train_result_valid_o(ca_train_result_valid_o),
        .ca_train_result_o    (ca_train_result_o),
        .ca_train_status_o    (ca_train_status_o),
        .ca_train_attempts_o  (ca_train_attempts_o),
        .ca_train_results_o   (ca_train_results_o),
        .ca_train_timeouts_o  (ca_train_timeouts_o),
        .ca_train_state_o     (ca_train_state_o)
    );

    // ---- policy outputs also exposed on core boundary ----
    assign wrlvl_en_o    = w_wrlvl_en;
    assign rtt_nom_o     = w_rtt_nom;
    assign rtt_wr_o      = w_rtt_wr;
    assign rtt_park_o    = w_rtt_park;
    assign rd_dbi_en_o   = w_rd_dbi_en;
    assign wr_dbi_en_o   = w_wr_dbi_en;
    assign parity_enable_o = w_parity_enable;

    // ======================================================================
    // Plane 4: DFI plane (async CDC + datapath)
    // ======================================================================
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
        .RD_EN_CYC       (RD_EN_CYC_CORE),
        .BL_WORDS        (RD_EN_CYC_CORE),
        .RD_MAX_OUTSTANDING(RD_RET_DEPTH),
        .RD_FIFO_DEPTH   (RD_RET_DEPTH * BURST_WORDS),
        .WD_FIFO_DEPTH   (32)
    ) u_dfi_plane (
        .ctl_clk            (aclk),
        .ctl_rstn           (w_aresetn),
        .cmd_valid_i        (w_cmd_v),
        .cmd_ready_o        (w_cmd_rdy),
        .cmd_data_i         (w_cmd_data),
        .wd_valid_i         (w_cm_v),
        .wd_ready_o         (w_cm_rdy),
        .wd_data_i          (w_cm_data),
        .wd_strb_i          (w_cm_strb),
        .wd_dbi_i           ('0),
        .wd_last_i          (w_cm_last),
        .rd_valid_o         (w_ret_v),
        .rd_ready_i         (w_ret_rdy),
        .rd_data_o          (w_ret_data),
        .rd_dbi_o           (),
        .rd_resp_o          (w_ret_resp),
        .rd_last_o          (w_ret_last),
        .init_busy_i        (w_init_busy),
        .init_done_i        (init_done_o),
        // DBI is not supported (wd_dbi_i tied 0, rd_dbi_o open above): the
        // plane's enables are 0 whatever MR5 holds (memory-controllers BUG-028)
        .rd_dbi_en_i        (1'b0),
        .wr_dbi_en_i        (1'b0),
        .memtype_i          (memtype_i),
        .parity_en_i        (w_parity_enable),
        .gear_i             (gear_i),
        .rd_phase_i         (rd_phase_i),
        .wr_phase_i         (wr_phase_i),
        .t_phy_wrlat_i      (t_phy_wrlat_i),
        .t_rddata_en_i      (t_rddata_en_i),
        .cke_i              (w_cke),
        .dfi_clk            (dfi_clk),
        .dfi_rstn           (w_aresetn_dfi),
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
        .dfi_wrdata_o       (dfi_wrdata_o),
        .dfi_wrdata_en_o    (dfi_wrdata_en_o),
        .dfi_wrdata_mask_o  (dfi_wrdata_mask_o),
        .dfi_wrdata_cs_o    (dfi_wrdata_cs_o),
        .dfi_rddata_en_o    (dfi_rddata_en_o),
        .dfi_rddata_i       (dfi_rddata_i),
        .dfi_rddata_valid_i (dfi_rddata_valid_i),
        .dfi_rddata_dbi_i   (dfi_rddata_dbi_i),
        .dfi_rddata_cs_o    (dfi_rddata_cs_o),
        .dfi_init_start_o   (dfi_init_start_o),
        .dfi_init_complete_i(dfi_init_complete_i)
    );

    // ======================================================================
    // DFI ODT (dfi_clk): diorite_core's static ODT (memory-controllers
    // BUG-031). mc_dfi_4p0_plane carries no ODT, so it is built beside the
    // plane, as diorite does: odt_static_i gated by init_done -- low through
    // power-up and the init MRS chain, high from init done, low again the
    // cycle a restart drops init_done -- on every rank. mc_dfi_4p0_plane is
    // always built crossing here (DFI_CDC_EN at its default), so this is
    // diorite's g_odt_sync form: a 3-flop synchronizer into dfi_clk. Not a
    // per-command window: no RTT_WR / RTT_NOM switching around a write (the
    // reset mode registers keep the RTT fields off, BUG-029). Moving the stage
    // into the shared plane for both DDR4 controllers is pending a ruling.
    // andesite_odt_ctrl (fub/) is the per-rank policy form; it is not used
    // (it asserts ODT in its park state and runs on aclk).
    // ======================================================================
    logic w_odt_on_src, w_odt_on;
    assign w_odt_on_src = odt_static_i & init_done_o;
    cdc_synchronizer #(.WIDTH(1), .FLOP_COUNT(3)) u_odt_sync (
        .clk      (dfi_clk),
        .rst_n    (w_aresetn_dfi),
        .async_in (w_odt_on_src),
        .sync_out (w_odt_on)
    );
    assign dfi_odt_o = {NUM_RANKS{w_odt_on}};

endmodule : andesite_core
