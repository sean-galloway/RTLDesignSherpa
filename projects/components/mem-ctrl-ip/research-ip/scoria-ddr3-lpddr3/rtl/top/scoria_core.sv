// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: scoria_core
// Purpose: The scoria DDR3/LPDDR3 research controller core: pumice_core's
//          pre-record-store plane stack (pumice before MC-043 moved it to
//          mc_axi4_rec_plane) with gabbro_core's DDR3 blocks (scoria TASK-010).
//          Wires the common-ip planes directly, no scoria-local plane:
//            1. mc_axi4_plane            (host AXI; intakes + return ring)   = pumice
//            2. mc_storage_plane         (the wr / rd CAM store; per-entry
//                                         vectors for FR-FCFS, per-bank head
//                                         records for BANK_PICK)              = pumice
//            3. mc_xddr3_init_sequencer  (JESD79-3 power-up: RESET#, CKE,
//               + mc_xddr3_mode_register  tXPR, MR2/3/1/0, ZQCL; MR shadow) = gabbro
//            4. mc_xddr3_refresh_ctrl    (elastic DDR3 refresh, LPDDR3
//                                         REFpb; outside the scheduler)      = gabbro
//            5. mc_scheduler_plane       (SCHED_CORE: BANK_PICK by default,
//                                         FR-FCFS selectable; external init
//                                         and refresh; HAS_ZQ = 1)           = pumice knobs
//            6. mc_xddr3_training_plane  (ZQCS scheduling + write leveling)  = gabbro
//            7. mc_dfi_3p1_plane         (DFI 3.1 datapath + write-leveling
//                                         CDC; the DUAL_ISSUE row lane)      = gabbro
//            8. mc_ocelus_plane          (Ocelus port monitors + events)     = pumice / gabbro
//          plus gabbro_core's two DFI-side stages (static ODT, the DFI 3.1
//          tphy_wrdata write-data offset).
//
//          Host AXI + scheduler + CAMs run on aclk; the DFI phase-packer + PHY
//          run on dfi_clk; the crossing lives in mc_dfi_3p1_plane (compiled
//          out with DFI_CDC_EN = 0, the Genesys2 board). Internal data unit =
//          the DFI word; the host AXI data width is the DFI word too
//          (scoria_top_geared gears a host width to it).
//
// Parameters (sim defaults; the Genesys2 board point is scoria_pkg SCORIA_G2_*):
//   - AXI_ID_WIDTH / AXI_ADDR_WIDTH / UW: host AXI id / address / user widths
//   - NUM_RANKS, NUM_CS = NUM_RANKS, NUM_BANKS, ROW_WIDTH, COL_WIDTH: geometry
//   - DFI_RATE (must equal the PHY's nphases), DRAM_BEAT_WIDTH (DFI data per
//     phase), DRAM_DEVICE_WIDTH (the DQ bus), DRAM_BL (JEDEC MR0 BL)
//   - NUM_ENTRIES: CAM entries per direction; RD_RET_DEPTH: reads in flight
//   - SCHED_CORE: mc_common_pkg MC_SCHED_BANK_PICK (default since scoria
//     TASK-013: the family core on the head-record CAM store) or
//     MC_SCHED_FRFCFS (the research core on the per-entry vectors, as pumice). The FR_* / BANK_* / AP_* policy knobs of pumice_core are
//     RUNTIME here (scoria TASK-012): ports driven by the SCHED_KNOBS /
//     SCHED_FR_DIR / SCHED_BANK_DIR CSRs, reset = pumice_core's values, taken
//     by mc_scheduler_plane (RUNTIME_POLICY_KNOBS) at a quiescent point
//   - HEAD_REC_STORE (scoria TASK-013, default 1): the head-record CAM store --
//     the pooled CAM store with EXACT per-bank head / head2 records (no
//     one-cycle lag), a registered per-bank oldest-row-hit record, and the
//     per-bank allocated-entry counts (SCHED_BANK_CNT_* CSRs, stat_bank_cnt_*).
//     On BANK_PICK the core takes the exact records (no pop shadow), the hit
//     record (FR-FCFS inside the bank) and the streak block inside the store.
//     The records need the pooled CAM store (BANK_CAM_DEPTH 0) and age order
//     (HEAD_HIT_FIRST 0); otherwise only the counts are built.
//   - HAS_STREAK_CAP: MC-037 row-hit streak cap + AXI-id batch fairness
//     (runtime SCHED_FAIR_CFG; reset on, cap 16)
//   - RESTART_QUIESCE: a runtime init restart quiesces first (runtime
//     CTRL.restart_quiesce_en, reset 0 = the old unquiesced restart)
//   - DUAL_ISSUE: build the row lane (runtime SCHED_POLICY.dual_issue, reset
//     off; DDR3 only, row_phase off both column phases, one column per word)
//   - FAST_RD_RELEASE: build the scheduler's fast read release (runtime
//     SCHED_POLICY.fast_rd_release)
//   - HAS_SNARF / NARROW_EN / WR_MERGE_EN / RD_MERGE_EN / WR_B_AW_ORDER:
//     AXI-plane and store features; scoria's research defaults keep snarf and
//     the narrow pack on (the old scoria build), combining off, Bs in AW order
//   - DFI_CDC_EN: 0 = aclk and dfi_clk are one clock (the board)
//   - HAS_MON + MON_*: Ocelus observability; 0 = not built
//   - CMD_HISTORY_EN / HIST_T_*_CORE: DV command-history scoreboards
// Notes:
//   - dfi_reset_n_o and dfi_cke_o are aclk-domain levels (the init
//     sequencer's latches), presented on the DFI command interface. They move
//     only during init.
//   - aresetn / dfi_rstn are used as given (pumice_core / gabbro_core); the
//     top synchronizes them. scoria_core's own reset_sync pair is gone.
//   - A runtime init restart (CTRL.init_force_restart) quiesces only with
//     CTRL.restart_quiesce_en set (RESTART_QUIESCE builds, both pick cores):
//     demand stops, every open bank closes, in-flight reads return and
//     in-flight writes drain before RESET#. With it clear (reset) scoria
//     restarts as it always did -- the sequencer re-runs from RESET# without
//     waiting -- so restart only while the controller is idle.
//   - Read-enable window = one read's DQ occupancy in DFI cycles, gabbro's
//     derivation ((BL_PUMICE + DFI_RATE - 1) / DFI_RATE). scoria's old
//     ceil(DRAM_BL / DFI_RATE) double-counted when a phase carries two device
//     beats (the Genesys2 k7ddrphy: BL8 on a 32-bit DQ is ONE 4-phase cycle).
//
// Documentation: projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/docs/
`timescale 1ns / 1ps

`include "reset_defs.svh"

module scoria_core
    import scoria_pkg::*;
    import mc_common_pkg::*;   // Vivado: pkg export of the family symbols is not honored; import explicitly
#(
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int NUM_RANKS      = 1,
    // One CS_n per rank; its own parameter because the DFI v3.1 leveling
    // handshake is per CS.
    parameter int NUM_CS         = NUM_RANKS,
    parameter int NUM_BANKS      = 8,
    parameter int ROW_WIDTH      = 14,
    parameter int COL_WIDTH      = 10,
    parameter int DFI_RATE       = 2,
    parameter int DRAM_BEAT_WIDTH = 64,
    // Physical DRAM device word width (the DQ bus). When < DRAM_BEAT_WIDTH one
    // DFI phase packs DRAM_BEAT_WIDTH/DRAM_DEVICE_WIDTH device beats.
    parameter int DRAM_DEVICE_WIDTH = DRAM_BEAT_WIDTH,
    parameter int DRAM_BL        = 8,        // burst length, JEDEC device beats (MR0)
    parameter int NUM_ENTRIES    = 8,        // CAM entries per direction
    parameter int N_SRAM_SLOTS   = NUM_ENTRIES,
    parameter int RD_RET_DEPTH   = 32,       // reads in flight (return ring), power of 2
    parameter int CMD_DELAY      = 0,        // command release delay (aclk); 0 = auto: 5 + 2*BURST_WORDS
    parameter int AGE_WIDTH      = 16,

    // ---- scheduler pick core: STRUCTURAL build knobs only ----
    // The behavioural pick knobs (CLOSE_ON_DRAIN, PREPICK_AP_LAST, AP_*,
    // PRE_EARLY, FR_*, PP_OPEN_DRAIN_ARM, BANK_AP_*, BANK_ROW_FIRE_STALE,
    // BANK_DIR_*, BANK_RD_PRIO / WR_STARVE / WR_BURST) are runtime inputs
    // since scoria TASK-012 (the SCHED_KNOBS_* CSRs; see the ports and the
    // knob table in the TASK-012 record).
    parameter int SCHED_CORE     = mc_common_pkg::MC_SCHED_BANK_PICK,
    parameter bit DUAL_ISSUE     = 1'b1,
    parameter bit FAST_RD_RELEASE = 1'b1,
    parameter bit RUNTIME_PICK_MODES = 1'b1,  // research: SCHED_POLICY pick knobs live
    parameter bit ROW_HIT_HELD      = 1'b1,   // built only with WR_MERGE_EN = 0
    // BANK_PICK-only store build knobs (inert on FR-FCFS), pumice_core's
    parameter bit HEAD_HIT_FIRST       = 1'b0,
    parameter int BANK_CAM_DEPTH       = 0,   // > 0: the per-bank CAM store (BANK_PICK only)
    parameter int BANK_CAM_WR_POOL     = 0,
    // scoria TASK-013: the head-record CAM store (see the header)
    parameter bit HEAD_REC_STORE       = 1'b1,
    // MC-037: build the row-hit streak cap + AXI-id batch fairness (runtime:
    // SCHED_FAIR_CFG). 0 = not built.
    parameter bit HAS_STREAK_CAP       = 1'b1,
    // Runtime init restart quiesces (CTRL.restart_quiesce_en, reset 0):
    // builds the pick core's close-every-bank path, the init sequencer's
    // S_QUIESCE wait and the in-flight counters below. 0 = not built.
    parameter bit RESTART_QUIESCE      = 1'b1,

    // ---- AXI plane / store features ----
    parameter bit HAS_SNARF      = 1'b1,
    parameter bit NARROW_EN      = 1'b1,
    parameter bit WR_MERGE_EN    = 1'b0,
    parameter bit RD_MERGE_EN    = 1'b0,
    parameter bit WR_B_AW_ORDER  = 1'b1,      // pumice BUG-034: FR-FCFS commits across banks

    // ---- DFI plane ----
    parameter bit DFI_CDC_EN         = 1'b1,  // 0 = aclk and dfi_clk are one clock (the board)
    parameter int DFI_CMD_FIFO_DEPTH = 32,
    parameter int DFI_WD_FIFO_DEPTH  = 32,
    parameter int DFI_RD_FIFO_DEPTH  = 4,     // same-clock builds only (else RD_RET_DEPTH x BURST_WORDS)

    // ---- Ocelus observability (mc_ocelus_plane) ----
    parameter bit HAS_MON           = 1'b0,
    parameter int MON_ACLK_MHZ      = 100,
    parameter logic [7:0]  MON_UNIT_ID   = 8'h20,
    parameter logic [15:0] MON_AGENT_RD  = 16'h0010,
    parameter logic [15:0] MON_AGENT_WR  = 16'h0011,
    parameter logic [15:0] MON_AGENT_CORE = 16'h0012,

    // ---- DV: command-history scoreboards (0 = generate-off) ----
    parameter int CMD_HISTORY_EN  = 0,
    parameter int HIST_T_RFC_CORE = 0,
    parameter int HIST_T_RTW_CORE = 0,
    parameter int HIST_T_WTR_CORE = 0,

    // ---- derived ----
    parameter int BYTE_OFFSET_WIDTH = $clog2(DRAM_DEVICE_WIDTH / 8),
    parameter int BL_SHIFT   = (DRAM_BEAT_WIDTH > DRAM_DEVICE_WIDTH)
                             ? $clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH) : 0,
    parameter int BL_PUMICE  = DRAM_BL >> BL_SHIFT,
    // sub-DFI-word burst framing (pumice_core task #146): exactly one regime
    // is active -- a burst of >= one DFI word (BURST_WORDS words, N_SUBCMD 1)
    // or N_SUBCMD bursts packed in one word (BURST_WORDS 1).
    parameter int BURST_WORDS = (BL_PUMICE >= DFI_RATE) ? (BL_PUMICE / DFI_RATE) : 1,
    parameter int N_SUBCMD    = (DFI_RATE > BL_PUMICE) ? (DFI_RATE / BL_PUMICE) : 1,
    parameter int SUB_COL_STRIDE = DRAM_BL,
    parameter int SUB_PHASE_STRIDE = (N_SUBCMD > 1) ? (DFI_RATE / N_SUBCMD) : 1,
    // Read-enable window in DFI cycles = one read's DQ occupancy (see Notes).
    // scoria_top floors tRTW on the same expression (RD_EN_CYC_TOP).
    parameter int RD_EN_CYC_CORE = (BL_PUMICE + DFI_RATE - 1) / DFI_RATE,

    parameter int DFI_DATA_WIDTH = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int DW  = DFI_DATA_WIDTH,      // host AXI data width == DFI word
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
    // ---- controller clock (host AXI + scheduler + CAMs) ----
    input  logic                       aclk,
    input  logic                       aresetn,
    // ---- DFI/PHY clock ----
    input  logic                       dfi_clk,
    input  logic                       dfi_rstn,

    // ---- config (ports; scoria_csr drives them in scoria_top) ----
    input  memtype_e                   memtype_i,
    input  page_policy_e               page_policy_i,

    // ---- runtime page policy / scheduler pick knobs ----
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
    input  logic                       dual_issue_en_i,  // SCHED_POLICY.dual_issue (DUAL_ISSUE builds)
    input  logic                       fast_rd_en_i,     // SCHED_POLICY.fast_rd_release (FAST_RD_RELEASE builds)
    // ---- runtime pick-core policy knobs (scoria TASK-012; SCHED_KNOBS /
    //      SCHED_FR_DIR / SCHED_BANK_DIR). Applied by mc_scheduler_plane only
    //      at a quiescent point (512 cycles with no demand and no command).
    input  logic                       close_on_drain_i,
    input  logic                       fr_prepick_ap_last_i,
    input  logic                       fr_ap_next_row_early_i,
    input  logic                       fr_ap_guard_same_row_i,
    input  logic                       fr_pre_early_i,
    input  logic                       fr_ap_on_conflict_i,
    input  logic                       fr_ap_drain_open_i,
    input  logic                       fr_anre_lane_i,
    input  logic                       fr_ref_early_i,
    input  logic                       fr_pre_hold_hit_i,
    input  logic                       fr_rd_prio_i,
    input  logic [11:0]                fr_wr_starve_i,
    input  logic [7:0]                 fr_wr_burst_i,
    input  logic [7:0]                 fr_dir_idle_i,
    input  logic                       pp_open_drain_arm_i,
    input  logic                       bank_ap_drain_armed_i,
    input  logic                       bank_ap_sibling_hold_i,
    input  logic                       bank_row_fire_stale_i,
    input  logic                       bank_dir_owns_rows_i,
    input  logic [7:0]                 bank_dir_hold_idle_i,
    input  logic                       bank_rd_prio_i,
    input  logic [11:0]                bank_wr_starve_i,
    input  logic [7:0]                 bank_wr_burst_i,
    // ---- MC-037 (SCHED_FAIR_CFG): 0 = row-hit streak cap + AXI-id batch
    //      fairness; 1 = BC4 on the fly (NOT IMPLEMENTED: BL8 always, the
    //      streak cap off). fair_en_i / fair_cap_i shape the cap.
    input  logic                       fair_bc4_otf_i,
    input  logic                       fair_en_i,
    input  logic [7:0]                 fair_cap_i,
    // ---- CTRL.restart_quiesce_en (RESTART_QUIESCE builds), sampled at the
    //      CTRL.init_force_restart edge
    input  logic                       restart_quiesce_en_i,
    // stall-cause attribution / page and command telemetry
    output logic [31:0]                stall_bp_o,
    output logic [31:0]                stall_refresh_o,
    output logic [31:0]                stall_turnaround_o,
    output logic [31:0]                stall_tccd_o,
    output logic [31:0]                stall_actlimit_o,
    output logic [31:0]                stall_banktimer_o,
    output logic [31:0]                stall_noreq_o,
    output logic [31:0]                stall_zq_o,
    output logic [31:0]                stat_page_hit_o,
    output logic [31:0]                stat_row_hit_o [NUM_BANKS],  // per-bank row hits (BUG-020)
    output logic [31:0]                stat_page_miss_o,
    output logic [31:0]                stat_page_empty_o,
    output logic [31:0]                stat_act_o,
    output logic [31:0]                stat_pre_o,
    output logic [31:0]                stat_ref_o,
    output logic [31:0]                stat_ref_busy_o,
    output logic [31:0]                stat_merge_o,      // write merges (WR_MERGE_EN)
    output logic [31:0]                stat_rd_merge_o,   // read merges (RD_MERGE_EN)
    // per-bank allocated entries in the write / read CAM, 0..NUM_ENTRIES
    // (HEAD_REC_STORE; 0 otherwise): the SCHED_BANK_CNT_WR* / RD* status CSRs.
    // Flopped in the store on aclk, the CSR block's clock.
    output logic [7:0]                 stat_bank_cnt_wr_o [NUM_BANKS],
    output logic [7:0]                 stat_bank_cnt_rd_o [NUM_BANKS],

    // ---- address map ----
    input  logic [4:0]                 bank_lsb_i,
    input  logic                       hash_en_i,
    input  logic [7:0]                 hash_seed_i,

    // ---- JEDEC timings (mc_clk cycles) ----
    input  logic [7:0]                 t_rcd_i, t_rp_i, t_ras_i, t_rc_i, t_wr_i, t_rtp_i,
    input  logic [7:0]                 t_rp_ap_rd_i, t_rp_ap_wr_i,   // TIMINGS_RP_AP (MC-020)
    input  logic [7:0]                 t_faw_i, t_rrd_i, t_wtr_i, t_rtw_i, t_ccd_i,

    // ---- refresh: mc_xddr3_refresh_ctrl ----
    input  logic [15:0]                t_refi_i,
    // DV/bring-up knob: pulse to reload the tREFI countdown with t_refi_i.
    input  logic                       refi_reload_i,
    input  logic [15:0]                t_rfc_i,
    input  logic [3:0]                 refresh_burst_i,
    input  logic [3:0]                 ref_postpone_i,
    input  logic [3:0]                 ref_pullin_i,
    input  logic [1:0]                 ref_mode_i,       // 2 = REFpb (LPDDR3 only)
    input  logic [15:0]                ref_trefi_pb_i,
    input  logic [7:0]                 ref_trfc_pb_i,
    input  logic                       ref_elastic_en_i,
    input  logic [7:0]                 ref_pullin_idle_streak_i,
    input  logic [6:0]                 ref_postpone_demand_streak_i,
    input  logic                       ref_tcr_en_i,
    input  logic [1:0]                 ref_trefi_derate_i,
    output logic [3:0]                 ref_pending_o,
    output logic [15:0]                obs_ref_refi_cnt_o,
    output logic [3:0]                 obs_ref_drain_remaining_o,
    output logic [15:0]                obs_ref_grants_total_o,
    output logic [3:0]                 obs_ref_pullin_credit_o,
    output logic [15:0]                obs_ref_postpone_events_o,
    output logic [15:0]                obs_ref_pullin_events_o,

    // ---- init: mc_xddr3_init_sequencer + mc_xddr3_mode_register ----
    input  logic [15:0]                t_init_wait_i, t_dll_wait_i,
    input  logic [7:0]                 t_mrd_wait_i, t_rp_wait_i, t_rfc_wait_i,
    input  logic [15:0]                t_xpr_wait_i,     // tXPR, init step 5
    input  logic [15:0]                t_zqinit_wait_i,  // tZQinit, init step 11
    input  logic [15:0]                mr0_i, mr1_i, mr2_i, mr3_i,  // CSR MR0..MR3.VAL
    input  logic                       init_restart_i,              // CTRL.init_force_restart
    output logic [4:0]                 mr_wr_o,          // write recovery MR0[11:9]
    output logic                       wrlvl_en_o,       // MR1[7]
    output logic [3:0]                 cl_o, cwl_o, bl_o,
    output logic                       init_done_o,

    // ---- ZQ calibration (DDR3): mc_xddr3_training_plane -> scheduler ZQ port ----
    input  logic                       zq_enable_i,
    input  logic [31:0]                zq_interval_i,
    input  logic [15:0]                t_zqcs_i,
    input  logic [1:0]                 zq_placement_i,
    input  logic [12:0]                zq_overdue_max_i,
    output logic                       zq_busy_o,
    output logic [15:0]                zq_total_o,
    output logic [31:0]                zq_interval_cnt_o,
    output logic                       zq_overdue_o,

    // ---- write leveling (DDR3): mc_xddr3_training_plane ----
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

    // ---- DFI framing / PHY alignment ----
    input  logic [PHW-1:0]             rd_phase_i, wr_phase_i,
    input  logic [PHW-1:0]             row_phase_i,      // DFI_PHASE.row_phase: every non-column command
    input  logic [7:0]                 t_phy_wrlat_i, t_rddata_en_i,
    // DFI 3.1 tphy_wrdata: dfi_wrdata / mask trail dfi_wrdata_en by this many
    // DFI cycles (0..3). 0 = data with its enable. The k7ddrphy wants 1.
    input  logic [1:0]                 t_phy_wrdata_i,
    // 1 = DFI ODT high on every rank and phase once init is done (static ODT).
    input  logic                       odt_static_i,
    // Active DFI gear = log2(active DFI rate); DFI_RATE is the compile-time max.
    input  logic [1:0]                 gear_i,
    // JEDEC burst length (device beats: 4/8/16), the single source of truth
    // for the active burst framing (with gear_i).
    input  logic [3:0]                 bl_i,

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

    // ---- DFI 3.1 pin bus ----
    output logic [DFI_ADDR_BUS_W-1:0]  dfi_address_o,
    output logic [DFI_BANK_BUS_W-1:0]  dfi_bank_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_cas_n_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_ras_n_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_we_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_cs_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_odt_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_cke_o,        // the init sequencer's CKE, per rank per phase
    // DDR3 RESET#, on the DFI command interface (DFI carries it for DDR3 since
    // v2.1; named for the interface it leaves on, scoria TASK-005).
    output logic                       dfi_reset_n_o,
    output logic [DFI_DATA_WIDTH-1:0]  dfi_wrdata_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_wrdata_en_o,
    output logic [DFI_STRB_WIDTH-1:0]  dfi_wrdata_mask_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_rddata_en_o,
    // DFI v3.1 data-phase chip selects (v3.1 only; renamed in v4.0). One rank:
    // rank 0, constant, driven by the controller (its side of the contract).
    output logic [DFI_CS_BUS_W-1:0]    dfi_wrdata_cs_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_rddata_cs_n_o,
    input  logic [DFI_DATA_WIDTH-1:0]  dfi_rddata_i,
    input  logic [DFI_VALID_WIDTH-1:0] dfi_rddata_valid_i,
    output logic                       dfi_init_start_o,
    input  logic                       dfi_init_complete_i,
    // DFI v3.1 write-leveling handshake (per CS; crosses inside mc_dfi_3p1_plane)
    output logic [NUM_CS-1:0]          dfi_phylvl_req_cs_n_o,
    input  logic [NUM_CS-1:0]          dfi_phylvl_ack_cs_n_i,
    output logic [NUM_CS-1:0]          dfi_phy_wrlvl_cs_n_o,
    output logic                       dfi_wrlvl_strobe_o,
    input  logic                       dfi_prime_dq_i      // dfi_clk domain
);

    // With BANK_CAM_DEPTH > 0 each direction holds NUM_BANKS x BANK_CAM_DEPTH
    // entries (the per-bank CAM store, BANK_PICK only); otherwise the pooled
    // CAM store's NUM_ENTRIES per direction (pumice_core).
    localparam int CAM_N      = (BANK_CAM_DEPTH > 0) ? (NUM_BANKS * BANK_CAM_DEPTH) : NUM_ENTRIES;
    localparam int CAM_SRAM_N = (BANK_CAM_DEPTH > 0) ? ((BANK_CAM_WR_POOL > 0) ? BANK_CAM_WR_POOL : CAM_N)
                                                     : N_SRAM_SLOTS;
    localparam int PTRW = $clog2(CAM_N);
    generate if ((BANK_CAM_DEPTH > 0) && (SCHED_CORE != mc_common_pkg::MC_SCHED_BANK_PICK)) begin : g_bad_cam_core
        $error("scoria_core: BANK_CAM_DEPTH > 0 (the per-bank CAM store) needs SCHED_CORE = BANK_PICK");
    end endgenerate

    // mc_dfi_3p1_plane command word: no MRR bit; DUAL_ISSUE adds {row_phase,
    // act, pre, bank, row} above it (gabbro_core's word).
    localparam int CMD_DW = $bits(dram_op_e) + RKW + BKW + ROW_WIDTH + COL_WIDTH + 1
                          + (DUAL_ISSUE ? (PHW + 2 + BKW + ROW_WIDTH) : 0);

    localparam int SUBW_MAX = $clog2(N_SUBCMD + 1);
    localparam int CMD_DELAY_EFF = (CMD_DELAY == 0) ? (5 + 2 * BURST_WORDS) : CMD_DELAY;

    // tCCD never below a column's DQ occupancy. LOAD-BEARING: the DFI cmd path
    // does not pace columns, so this clamp is the only thing between a too-small
    // tCCD CSR and columns issued on top of the previous burst's data.
    logic [7:0] w_t_ccd_eff;
    assign w_t_ccd_eff = (t_ccd_i < 8'(BURST_WORDS)) ? 8'(BURST_WORDS) : t_ccd_i;

    // ---- runtime sub-DFI-word framing from the bl + gear CSRs (pumice_core) ----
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
        w_sub_col_stride   = COL_WIDTH'(bl_i);
        w_sub_phase_stride = PHW'(w_bl_pumice);
    end

    // DUAL_ISSUE effective enable: DDR3 (an LPDDR3 command fills the CA word
    // across the phases), the row phase clear of both column phases -- an ACT
    // AND-merged onto a WR phase decodes as MRS -- and one column command per
    // DFI word. Static CSRs.
    logic w_dual_en;
    assign w_dual_en = DUAL_ISSUE && dual_issue_en_i && (memtype_i == MEMTYPE_DDR3)
                    && (row_phase_i != rd_phase_i) && (row_phase_i != wr_phase_i)
                    && (w_n_subcmd == SUBW_MAX'(1));

    // ---- scheduler <-> CAM per-entry vectors ----
    logic [CAM_N-1:0]             w_wr_sch_v,     w_rd_sch_v;
    logic [CAM_N*BKW-1:0]         w_wr_sch_bank,  w_rd_sch_bank;
    logic [CAM_N*ROW_WIDTH-1:0]   w_wr_sch_row,   w_rd_sch_row;
    logic [CAM_N*COL_WIDTH-1:0]   w_wr_sch_col,   w_rd_sch_col;
    logic [CAM_N*CAM_N-1:0]       w_wr_sch_older, w_rd_sch_older;
    logic [CAM_N-1:0]             w_wr_sch_pend;   // allocated, data not landed
    logic [CAM_N-1:0]             w_wr_sch_agex,  w_rd_sch_agex;
    logic [CAM_N*4-1:0]           w_wr_sch_qos,   w_rd_sch_qos;
    logic [15:0]                  w_wr_sch_hrel,  w_rd_sch_hrel;
    logic                         w_wr_commit_v, w_wr_commit_rdy, w_wr_commit_rdy_now;
    logic [PTRW-1:0]              w_wr_commit_slot;
    logic                         w_rd_issue_v, w_rd_issue_rdy;
    logic [PTRW-1:0]              w_rd_issue_slot;
    // storage -> scheduler per-bank head records, scheduler row image back
    mc_head_rec_t [NUM_BANKS-1:0] w_wr_head, w_wr_head2, w_rd_head, w_rd_head2;
    // head-record CAM store (TASK-013): hit records, counts, the streak block
    localparam bit HR_EXACT = HEAD_REC_STORE && (BANK_CAM_DEPTH == 0) && !HEAD_HIT_FIRST;
    localparam int CNTW     = $clog2(CAM_N + 1);
    mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] w_wr_hitr, w_rd_hitr;   // CAM lookup lanes (pumice TASK-063)
    logic [NUM_BANKS-1:0][CNTW-1:0]  w_wr_bcnt, w_rd_bcnt;
    logic [CAM_N-1:0]                w_wr_sch_blk, w_rd_sch_blk;
    logic                            w_sch_blk_act, w_sch_blk_chg;
    always_comb
        for (int b = 0; b < NUM_BANKS; b++) begin
            stat_bank_cnt_wr_o[b] = 8'(w_wr_bcnt[b]);
            stat_bank_cnt_rd_o[b] = 8'(w_rd_bcnt[b]);
        end
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                w_bank_row_active;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0][ROW_WIDTH-1:0] w_bank_open_row;

    // ---- store wr commit-data -> DFI wrdata ; DFI rddata -> AXI4 return ring ----
    logic                      w_cm_v, w_cm_rdy, w_cm_last;
    logic [DW-1:0]             w_cm_data;
    logic [SW-1:0]             w_cm_strb;
    logic                      w_ret_v, w_ret_rdy, w_ret_last;
    logic [DW-1:0]             w_ret_data;
    logic [1:0]                w_ret_resp;
    logic                      w_rd_ret_busy;    // mc_dfi_3p1_plane read aligner busy

    // ---- scheduler cmd stream -> DFI cmd ----
    logic                      w_cmd_v, w_cmd_rdy;
    dram_op_e                  w_cmd_op;
    logic [RKW-1:0]            w_cmd_rank;
    logic [BKW-1:0]            w_cmd_bank;
    logic [ROW_WIDTH-1:0]      w_cmd_row;
    logic [COL_WIDTH-1:0]      w_cmd_col;
    logic                      w_cmd_ap;
    logic [CMD_DW-1:0]         w_cmd_data;
    // DUAL_ISSUE row lane, valid with w_cmd_v
    logic                      w_cmd2_act, w_cmd2_pre;
    logic [BKW-1:0]            w_cmd2_bank;
    logic [ROW_WIDTH-1:0]      w_cmd2_row;
    generate if (DUAL_ISSUE) begin : g_cmd2_word
        assign w_cmd_data = {row_phase_i, w_cmd2_act, w_cmd2_pre, w_cmd2_bank, w_cmd2_row,
                             w_cmd_ap, w_cmd_col, w_cmd_row, w_cmd_bank, w_cmd_rank, w_cmd_op};
    end else begin : g_cmd1_word
        assign w_cmd_data = {w_cmd_ap, w_cmd_col, w_cmd_row, w_cmd_bank, w_cmd_rank, w_cmd_op};
        wire _unused_cmd2 = &{1'b0, w_cmd2_act, w_cmd2_pre, w_cmd2_bank, w_cmd2_row,
                              row_phase_i, w_dual_en};
    end endgenerate

    // ---- init sequencer <-> mode register / scheduler / DFI ----
    logic                      w_init_start, w_init_complete;
    logic                      w_init_cmd_v;
    dram_op_e                  w_init_cmd_op;
    logic [BKW-1:0]            w_init_cmd_bank;
    logic [ROW_WIDTH-1:0]      w_init_cmd_row;
    logic                      w_mr_seq_we;
    logic [4:0]                w_mr_seq_index;
    logic [15:0]               w_mr_seq_data;
    logic                      w_cke;
    logic                      w_wrlvl_en;
    assign wrlvl_en_o = w_wrlvl_en;
    assign dfi_cke_o  = {DFI_CS_BUS_W{w_cke}};

    // ---- refresh ctrl <-> scheduler ----
    logic                      w_ref_req, w_ref_drain, w_ref_kind, w_ref_grant;
    logic [BKW-1:0]            w_ref_bank;
    logic [3:0]                w_ref_pending;
    logic                      w_refpb_en;
    logic                      w_demand;
    logic                      w_grant_was_pb;
    assign ref_pending_o = w_ref_pending;
    // REFpb is LPDDR3 only (DDR3 has no per-bank refresh): REF_CTRL.mode 2
    assign w_refpb_en = (ref_mode_i == 2'd2) && (memtype_i == MEMTYPE_LPDDR3);

    // ---- training plane <-> scheduler ZQ port / DFI write-leveling CDC ----
    logic                      w_zq_req, w_zq_grant;
    logic [NUM_CS-1:0]         w_wl_req_cs_n, w_wl_ack_cs_n, w_wl_mode_cs_n;
    logic                      w_wl_strobe, w_wl_prime_dq;

    // ---- internal-event taps for mc_ocelus_plane (pruned at HAS_MON 0) ----
    logic                      w_ev_aw_ragged, w_ev_ret_orphan, w_ev_rd_beat_lost;
    logic                      w_ev_accept, w_ev_to_pre;
    dram_op_e                  w_ev_accept_op;
    logic                      w_ev_dir_flip, w_ev_dir;
    logic [1:0]                w_ev_dir_cause;
    logic [7:0]                w_ev_dir_batch;

    // ---- AXI4 plane <-> storage plane inter-plane nets ----
    logic                aw_push_valid, aw_push_ready;
    logic [BKW-1:0]      aw_push_bank;  logic [ROW_WIDTH-1:0] aw_push_row;
    logic [COL_WIDTH-1:0] aw_push_col;  logic [IW-1:0]        aw_push_id;
    logic                aw_push_agg,   aw_push_last;
    logic                wd_valid, wd_ready, wd_last;
    logic [DW-1:0]       wd_data;       logic [SW-1:0]        wd_strb;
    logic                wr_done_valid; logic [IW-1:0]        wr_done_id;
    logic                wr_done_ready;

    logic                snarf_probe_valid, snarf_hit, snarf_accept;
    logic [BKW-1:0]      snarf_bank;    logic [ROW_WIDTH-1:0] snarf_row;
    logic [COL_WIDTH-1:0] snarf_col;
    logic [IW-1:0]       snarf_id;      logic [7:0]           snarf_len;
    logic                snarf_rd_valid, snarf_rd_ready, snarf_rd_last;
    logic [DW-1:0]       snarf_rd_data;
    logic                ar_push_valid, ar_push_ready;
    logic                rt_alloc_ready, rd_cam_ins_ready, rt_alloc_merge;
    logic [$clog2(RD_RET_DEPTH)-1:0] rt_alloc_src;
    logic [$clog2(RD_RET_DEPTH)-1:0] rt_alloc_ticket, rd_iss_ticket;
    logic                rd_iss_valid, rd_iss_ready;
    logic [BKW-1:0]      ar_push_bank;  logic [ROW_WIDTH-1:0] ar_push_row;
    logic [COL_WIDTH-1:0] ar_push_col;  logic [IW-1:0]        ar_push_id;
    logic [3:0]          ar_push_qos;   logic [3:0]           aw_push_qos;

    // ======================================================================
    // Plane 1: AXI4 interface (splitters + intakes + return ring)
    // ======================================================================
    mc_axi4_plane #(
        .AXI_ID_WIDTH  (IW),
        .AXI_ADDR_WIDTH(AW),
        .AXI_DATA_WIDTH(DW),
        .AXI_USER_WIDTH(UW),
        // Intake / CAM stay DFI-word granular (one AXI beat == one DFI word);
        // N_SUBCMD > 1 is expanded downstream in the DFI plane.
        .DRAM_BEAT_WIDTH  (DW),
        .NUM_RANKS        (NUM_RANKS),
        .NUM_BANKS        (NUM_BANKS),
        .ROW_WIDTH        (ROW_WIDTH),
        .COL_WIDTH        (COL_WIDTH),
        .BYTE_OFFSET_WIDTH(BYTE_OFFSET_WIDTH),
        .AXI_BEATS_PER_BURST   (BURST_WORDS),
        .NUM_ENTRIES      (CAM_N),
        .N_SRAM_SLOTS     (CAM_SRAM_N),
        .RD_RET_DEPTH     (RD_RET_DEPTH),
        .N_SCHED_LU       (N_LU),
        .AGE_WIDTH        (AGE_WIDTH),
        .HAS_SNARF        (HAS_SNARF),
        .NARROW_EN        (NARROW_EN)
    ) u_axi_plane (
        .aclk          (aclk),
        .aresetn       (aresetn),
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
        .aw_push_valid_o    (aw_push_valid),
        .aw_push_ready_i    (aw_push_ready),
        .aw_push_bank_o     (aw_push_bank),
        .aw_push_row_o      (aw_push_row),
        .aw_push_col_o      (aw_push_col),
        .aw_push_id_o       (aw_push_id),
        .aw_push_qos_o      (aw_push_qos),
        .aw_push_agg_o      (aw_push_agg),
        .aw_push_last_o     (aw_push_last),
        .wd_valid_o         (wd_valid),
        .wd_ready_i         (wd_ready),
        .wd_data_o          (wd_data),
        .wd_strb_o          (wd_strb),
        .wd_last_o          (wd_last),
        .wr_done_valid_i    (wr_done_valid),
        .wr_done_ready_o    (wr_done_ready),
        .wr_done_id_i       (wr_done_id),
        .snarf_probe_valid_o(snarf_probe_valid),
        .snarf_probe_bank_o (snarf_bank),
        .snarf_probe_row_o  (snarf_row),
        .snarf_probe_col_o  (snarf_col),
        .snarf_probe_id_o   (snarf_id),
        .snarf_probe_len_o  (snarf_len),
        .snarf_hit_i        (snarf_hit),
        .snarf_accept_o     (snarf_accept),
        .snarf_rd_valid_i   (snarf_rd_valid),
        .snarf_rd_ready_o   (snarf_rd_ready),
        .snarf_rd_data_i    (snarf_rd_data),
        .snarf_rd_last_i    (snarf_rd_last),
        .ar_push_valid_o    (ar_push_valid),
        .ar_push_ready_i    (ar_push_ready),
        .ar_push_bank_o     (ar_push_bank),
        .ar_push_row_o      (ar_push_row),
        .ar_push_col_o      (ar_push_col),
        .ar_push_id_o       (ar_push_id),
        .ar_push_qos_o      (ar_push_qos),
        .rt_alloc_ready_o   (rt_alloc_ready),
        .rt_alloc_ticket_o  (rt_alloc_ticket),
        .rd_iss_ready_o     (rd_iss_ready),
        .rd_iss_valid_i     (rd_iss_valid),
        .rd_iss_ticket_i    (rd_iss_ticket),
        .rd_cam_ins_ready_i (rd_cam_ins_ready),
        .rt_alloc_merge_i   (rt_alloc_merge),
        .rt_alloc_src_i     (rt_alloc_src),
        .rd_dfi_ret_valid_i (w_ret_v),
        .rd_dfi_ret_ready_o (w_ret_rdy),
        .rd_dfi_ret_data_i  (w_ret_data),
        .rd_dfi_ret_resp_i  (w_ret_resp),
        .rd_dfi_ret_last_i  (w_ret_last),
        .busy_o             (),
        .dbg_aw_ragged_o    (w_ev_aw_ragged),
        .dbg_ret_orphan_o   (w_ev_ret_orphan)
    );

    // ======================================================================
    // Plane 1b: storage plane (WR/RD CAMs + snarf), pumice_core's
    // ======================================================================
    mc_storage_plane #(
        .AXI_ID_WIDTH  (IW),
        .AXI_DATA_WIDTH(DW),
        .NUM_RANKS     (NUM_RANKS),
        .NUM_BANKS     (NUM_BANKS),
        .ROW_WIDTH     (ROW_WIDTH),
        .COL_WIDTH     (COL_WIDTH),
        .AXI_BEATS_PER_BURST   (BURST_WORDS),
        .NUM_ENTRIES   (CAM_N),
        .N_SRAM_SLOTS  (CAM_SRAM_N),
        .N_SCHED_LU    (N_LU),
        .AGE_WIDTH     (AGE_WIDTH),
        .RD_RET_DEPTH  (RD_RET_DEPTH),
        .WR_MERGE_EN   (WR_MERGE_EN),
        .WR_B_AW_ORDER (WR_B_AW_ORDER),
        .HEAD_HIT_FIRST(HEAD_HIT_FIRST),
        .BANK_CAM_DEPTH(BANK_CAM_DEPTH),
        .RD_MERGE_EN   (RD_MERGE_EN),
        .HEAD_EXACT    (HR_EXACT),
        .CAM_LOOKUP    (HR_EXACT ? (MC_LU_N'(1) << MC_LU_ROW_HIT) : '0),
        .BANK_CNT      (HEAD_REC_STORE)
    ) u_store_plane (
        .aclk               (aclk),
        .aresetn            (aresetn),
        .aw_push_valid_i    (aw_push_valid),
        .aw_push_ready_o    (aw_push_ready),
        .aw_push_bank_i     (aw_push_bank),
        .aw_push_row_i      (aw_push_row),
        .aw_push_col_i      (aw_push_col),
        .aw_push_id_i       (aw_push_id),
        .aw_push_qos_i      (aw_push_qos),
        .aw_push_agg_i      (aw_push_agg),
        .aw_push_last_i     (aw_push_last),
        .wd_valid_i         (wd_valid),
        .wd_ready_o         (wd_ready),
        .wd_data_i          (wd_data),
        .wd_strb_i          (wd_strb),
        .wd_last_i          (wd_last),
        .wr_done_valid_o    (wr_done_valid),
        .wr_done_ready_i    (wr_done_ready),
        .wr_done_id_o       (wr_done_id),
        .stat_merge_o       (stat_merge_o),
        .stat_rd_merge_o    (stat_rd_merge_o),
        .snarf_probe_valid_i(snarf_probe_valid),
        .snarf_probe_bank_i (snarf_bank),
        .snarf_probe_row_i  (snarf_row),
        .snarf_probe_col_i  (snarf_col),
        .snarf_probe_id_i   (snarf_id),
        .snarf_probe_len_i  (snarf_len),
        .snarf_hit_o        (snarf_hit),
        .snarf_accept_i     (snarf_accept),
        .snarf_rd_valid_o   (snarf_rd_valid),
        .snarf_rd_ready_i   (snarf_rd_ready),
        .snarf_rd_data_o    (snarf_rd_data),
        .snarf_rd_last_o    (snarf_rd_last),
        .ar_push_valid_i    (ar_push_valid),
        .ar_push_ready_o    (ar_push_ready),
        .ar_push_bank_i     (ar_push_bank),
        .ar_push_row_i      (ar_push_row),
        .ar_push_col_i      (ar_push_col),
        .ar_push_id_i       (ar_push_id),
        .ar_push_qos_i      (ar_push_qos),
        .rt_alloc_ready_i   (rt_alloc_ready),
        .rt_alloc_ticket_i  (rt_alloc_ticket),
        .rd_iss_ready_i     (rd_iss_ready),
        .rd_iss_valid_o     (rd_iss_valid),
        .rd_iss_ticket_o    (rd_iss_ticket),
        .rd_cam_ins_ready_o (rd_cam_ins_ready),
        .rd_ins_merge_o     (rt_alloc_merge),
        .rd_ins_merge_ticket_o(rt_alloc_src),
        .sched_age_thresh_i (sched_age_thresh_i),
        .wr_commit_valid_i  (w_wr_commit_v),
        .wr_commit_ready_o  (w_wr_commit_rdy),
        .wr_commit_ready_now_o (w_wr_commit_rdy_now),
        .wr_commit_slot_i   (w_wr_commit_slot),
        .rd_issue_valid_i   (w_rd_issue_v),
        .rd_issue_ready_o   (w_rd_issue_rdy),
        .rd_issue_slot_i    (w_rd_issue_slot),
        .wr_sch_valid_o     (w_wr_sch_v),
        .wr_sch_bank_o      (w_wr_sch_bank),
        .wr_sch_row_o       (w_wr_sch_row),
        .wr_sch_col_o       (w_wr_sch_col),
        .wr_sch_older_o     (w_wr_sch_older),
        .wr_sch_pend_o      (w_wr_sch_pend),
        .wr_sch_age_exceed_o(w_wr_sch_agex),
        .wr_sch_qos_o       (w_wr_sch_qos),
        .wr_sch_head_rel_o  (w_wr_sch_hrel),
        .rd_sch_valid_o     (w_rd_sch_v),
        .rd_sch_bank_o      (w_rd_sch_bank),
        .rd_sch_row_o       (w_rd_sch_row),
        .rd_sch_col_o       (w_rd_sch_col),
        .rd_sch_older_o     (w_rd_sch_older),
        .rd_sch_age_exceed_o(w_rd_sch_agex),
        .rd_sch_qos_o       (w_rd_sch_qos),
        .rd_sch_head_rel_o  (w_rd_sch_hrel),
        .wr_cm_rd_valid_o   (w_cm_v),
        .wr_cm_rd_ready_i   (w_cm_rdy),
        .wr_cm_rd_data_o    (w_cm_data),
        .wr_cm_rd_strb_o    (w_cm_strb),
        .wr_cm_rd_last_o    (w_cm_last),
        .bank_row_active_i  (w_bank_row_active[0]),
        .bank_open_row_i    (w_bank_open_row[0]),
        .wr_head_o          (w_wr_head),
        .wr_head2_o         (w_wr_head2),
        .rd_head_o          (w_rd_head),
        .rd_head2_o         (w_rd_head2),
        .wr_lu_o            (w_wr_hitr),
        .rd_lu_o            (w_rd_hitr),
        .wr_bank_cnt_o      (w_wr_bcnt),
        .rd_bank_cnt_o      (w_rd_bcnt),
        .wr_sch_blk_i       (HR_EXACT ? w_wr_sch_blk : '0),
        .rd_sch_blk_i       (HR_EXACT ? w_rd_sch_blk : '0),
        .sch_blk_act_i      (HR_EXACT && w_sch_blk_act),
        .sch_blk_chg_i      (HR_EXACT && w_sch_blk_chg),
        .busy_o             ()
    );

    // ======================================================================
    // Runtime pick-core knobs (scoria TASK-012): the ports, packed for
    // mc_scheduler_plane, which latches them at a quiescent point.
    // ======================================================================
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

    // ======================================================================
    // Runtime init restart: the quiesce condition (RESTART_QUIESCE; gabbro
    // TASK-001's, on scoria's FR-FCFS and BANK_PICK cores alike)
    // ======================================================================
    // CTRL.init_force_restart with CTRL.restart_quiesce_en: init_done drops,
    // demand stops, the pick core closes every open bank through its normal
    // PRE path, and RESET# waits for no bank open in the timers' image, every
    // read issued returned to the AXI plane and every write committed handed
    // to the DFI plane (gabbro_core's counters and reasoning). The enable is
    // sampled at the restart edge for the core (r_rq_en) as the sequencer
    // samples it, so a CSR write mid-restart cannot split them.
    localparam int INFLW = $clog2(((RD_RET_DEPTH > CAM_N) ? RD_RET_DEPTH : CAM_N) + 1) + 1;
    logic             w_quiesce_done, r_rq_en;
    generate if (RESTART_QUIESCE) begin : g_rq
        logic [INFLW-1:0] r_rd_infl, r_wr_infl;
        logic             r_restart_d;
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                r_rd_infl   <= '0;
                r_wr_infl   <= '0;
                r_restart_d <= 1'b0;
                r_rq_en     <= 1'b0;
            end else begin
                r_rd_infl <= r_rd_infl + INFLW'(w_rd_issue_v && w_rd_issue_rdy)
                                       - INFLW'(w_ret_v && w_ret_rdy && w_ret_last);
                r_wr_infl <= r_wr_infl + INFLW'(w_wr_commit_v && w_wr_commit_rdy)
                                       - INFLW'(w_cm_v && w_cm_rdy && w_cm_last);
                r_restart_d <= init_restart_i;
                if (init_restart_i && !r_restart_d) r_rq_en <= restart_quiesce_en_i;
            end
        )
        assign w_quiesce_done = !(|w_bank_row_active[0]) && (r_rd_infl == '0)
                             && (r_wr_infl == '0);
    end else begin : g_no_rq
        assign w_quiesce_done = 1'b1;
        assign r_rq_en        = 1'b0;
        wire _unused_rq = &{1'b0, restart_quiesce_en_i};
    end endgenerate

    // ======================================================================
    // Plane 2a: DDR3 init (JESD79-3 power-up) + MR shadow, wired as
    // gabbro_core wires them. The sequencer owns RESET# and CKE; its commands
    // inject through the scheduler plane's external-init port.
    // ======================================================================
    mc_xddr3_init_sequencer #(
        .NUM_BANKS(NUM_BANKS),
        .ROW_WIDTH(ROW_WIDTH),
        .RESTART_QUIESCE(RESTART_QUIESCE)   // runtime: CTRL.restart_quiesce_en
    ) u_init (
        .mc_clk             (aclk),
        .mc_rst_n           (aresetn),
        .memtype_i          (memtype_i),
        .dram_reset_n_o     (dfi_reset_n_o),
        .cke_o              (w_cke),
        .t_init_wait_i      (t_init_wait_i),
        .t_dll_wait_i       (t_dll_wait_i),
        .t_xpr_wait_i       (t_xpr_wait_i),
        .t_zqinit_wait_i    (t_zqinit_wait_i),
        .t_mrd_wait_i       (t_mrd_wait_i),
        .t_rp_wait_i        (t_rp_wait_i),
        .t_rfc_wait_i       (t_rfc_wait_i),
        .mr0_i              (mr0_i),
        .mr1_i              (mr1_i),
        .mr2_i              (mr2_i),
        .mr3_i              (mr3_i),
        .init_restart_i     (init_restart_i),
        .quiesce_done_i     (w_quiesce_done),
        .restart_quiesce_en_i(restart_quiesce_en_i),   // sampled on the restart edge
        .dfi_init_start_o   (w_init_start),
        .dfi_init_complete_i(w_init_complete),
        .mr_seq_we_o        (w_mr_seq_we),
        .mr_seq_index_o     (w_mr_seq_index),
        .mr_seq_data_o      (w_mr_seq_data),
        .init_cmd_valid_o   (w_init_cmd_v),
        .init_cmd_op_o      (w_init_cmd_op),
        .init_cmd_bank_o    (w_init_cmd_bank),
        .init_cmd_row_o     (w_init_cmd_row),
        .zqcl_req_o         (),             // legacy handshake; the ZQCL is an init command
        .zqcl_grant_i       (1'b0),
        .init_busy_o        (),
        .init_done_o        (init_done_o)
    );

    mc_xddr3_mode_register #(
        .NUM_RANKS(NUM_RANKS)
    ) u_mode_reg (
        .mc_clk        (aclk),
        .mc_rst_n      (aresetn),
        .memtype_i     (memtype_i),
        .mr_we_i       (w_mr_seq_we),
        .mr_index_i    (w_mr_seq_index),
        .mr_data_i     (w_mr_seq_data),
        .mr_rank_i     ('0),
        .mr_req_o      (),
        .mr_grant_i    (1'b0),
        .mr_req_index_o(),
        .mr_req_data_o (),
        .mr_req_rank_o (),
        .cl_o          (cl_o),
        .cwl_o         (cwl_o),
        .bl_o          (bl_o),
        .al_o          (),
        .drv_strength_o(),
        .odt_o         (),
        .wr_o          (mr_wr_o),
        .wrlvl_en_o    (w_wrlvl_en)
    );

    // ======================================================================
    // Plane 2b: elastic DDR3 refresh (LPDDR3 REFpb), outside the scheduler
    // plane (HAS_REFRESH_CTRL = 0 below).
    // ======================================================================
    // Demand = any queued entry in either direction: the CAMs' per-entry
    // valids, which both pick cores see (the head records are derived from
    // them).
    assign w_demand = (|w_wr_sch_v) || (|w_rd_sch_v);
    // The kind of the command being GRANTED: the core pulses refresh_grant in
    // the cycle it pushes the REF / REFpb into its command FIFO, so this must
    // be the push-side op (mc_scheduler_plane's internal-refresh note). The
    // retired scoria_scheduler_plane read the FIFO-head op here, which advanced
    // the REFpb rotor mirror only by luck of the FIFO contents.
    assign w_grant_was_pb = (w_ev_accept_op == OP_REFPB);

    mc_xddr3_refresh_ctrl #(
        .NUM_BANKS(NUM_BANKS)
    ) u_refresh (
        .mc_clk          (aclk),
        .mc_rst_n        (aresetn),
        .t_refi_i        (t_refi_i),
        .trefi_pb_i      (ref_trefi_pb_i),
        .refresh_burst_i (refresh_burst_i),
        .refpb_mode_i    (w_refpb_en),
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
        .refresh_req_o   (w_ref_req),
        .refresh_grant_i (w_ref_grant),
        .grant_was_pb_i        (w_grant_was_pb),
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
    // Plane 2: command scheduler (external init and refresh; ZQ port on;
    // pumice_core's pick-core knobs)
    // ======================================================================
    mc_scheduler_plane #(
        .NUM_RANKS     (NUM_RANKS),
        .NUM_BANKS     (NUM_BANKS),
        .ROW_WIDTH     (ROW_WIDTH),
        .COL_WIDTH     (COL_WIDTH),
        .AXI_ID_WIDTH  (IW),
        .NUM_ENTRIES   (CAM_N),
        .AGE_WIDTH     (AGE_WIDTH),
        .CMD_HISTORY_EN(CMD_HISTORY_EN),
        .CMD_DELAY     (CMD_DELAY_EFF),
        .HAS_ZQ            (1'b1),        // ZQCS from mc_xddr3_training_plane
        .MAINT_EXTRA_WIDTH (1),
        .HAS_INIT_SEQUENCER(1'b0),        // u_init / u_mode_reg above
        .HAS_MODE_REGISTER (1'b0),
        .HAS_REFRESH_CTRL  (1'b0),        // u_refresh above
        // The knob latch's reset values: scoria_csr's resets (SCHED_KNOBS /
        // SCHED_FR_DIR / SCHED_BANK_DIR), i.e. scoria's build values before
        // TASK-012. The CSRs take over at the first quiescent point.
        .CLOSE_ON_DRAIN    (1'b1),
        .BANK_AP_DRAIN_ARMED(1'b0),
        .BANK_AP_SIBLING_HOLD(1'b0),
        .BANK_ROW_FIRE_STALE(1'b0),
        .HAS_RD_PRIO       (1'b1),        // built; SCHED_KNOBS.bank_rd_prio (reset 0) selects it
        .DIR_OWNS_ROWS     (1'b0),
        .DIR_HOLD_IDLE     (0),
        .PREPICK_AP_LAST   (1'b0),
        .AP_NEXT_ROW_EARLY (1'b1),
        .AP_GUARD_SAME_ROW (1'b1),
        .PRE_EARLY         (1'b1),
        .AP_ON_CONFLICT    (1'b1),
        .FR_RD_PRIO        (1'b1),
        .FR_REF_EARLY      (1'b1),
        .FR_ANRE_LANE      (1'b1),
        .FR_PRE_HOLD_HIT   (1'b1),
        .FR_FAST_CLASSIFY  (1'b1),        // TASK-010: the 100 MHz classify (cycle-identical)
        .PP_OPEN_DRAIN_ARM (1'b1),
        .FR_AP_DRAIN_OPEN  (1'b0),
        .FR_WR_STARVE      (512),
        .FR_WR_BURST       (128),
        .FR_DIR_IDLE       (32),
        .RUNTIME_POLICY_KNOBS(1'b1),
        .HAS_STREAK_CAP    (HAS_STREAK_CAP),
        .RESTART_QUIESCE   (RESTART_QUIESCE),
        .ROW_HIT_HELD      (ROW_HIT_HELD && !WR_MERGE_EN),
        .FAST_RD_RELEASE   (FAST_RD_RELEASE),
        .DUAL_ISSUE        (DUAL_ISSUE),
        .SCHED_CORE        (SCHED_CORE),
        .RUNTIME_PICK_MODES(RUNTIME_PICK_MODES),
        .HEAD_EXACT        (HR_EXACT),
        .CAM_LOOKUP        (HR_EXACT ? (MC_LU_N'(1) << MC_LU_ROW_HIT) : '0)
    ) u_sched_plane (
        .rd_opening_o       (),   // MC-043: the record lock's rows-being-opened (unused here)
        .aclk               (aclk),
        .aresetn            (aresetn),
        .page_policy_i      (page_policy_i),
        .dual_issue_en_i    (w_dual_en),
        .fast_rd_en_i       (fast_rd_en_i),
        .knobs_i            (w_knobs),
        .restart_quiesce_en_i(r_rq_en),
        // MC-037: SCHED_FAIR_CFG.bc4_otf = 1 turns the cap off (BC4 not built)
        .fair_en_i          (fair_en_i && !fair_bc4_otf_i),
        .fair_cap_i         (fair_cap_i),
        .rd_push_id_i       (ar_push_id),
        .wr_push_id_i       (aw_push_id),
        .memtype_i          (memtype_i),
        .page_mode_i        (page_mode_i),
        .page_tr_init_i     (page_tr_init_i),
        .stall_bp_o         (stall_bp_o),
        .stall_refresh_o    (stall_refresh_o),
        .stall_turnaround_o (stall_turnaround_o),
        .stall_tccd_o       (stall_tccd_o),
        .stall_actlimit_o   (stall_actlimit_o),
        .stall_banktimer_o  (stall_banktimer_o),
        .stall_noreq_o      (stall_noreq_o),
        .stall_zq_o         (stall_zq_o),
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
        .t_rp_ap_rd_i       (t_rp_ap_rd_i),
        .t_rp_ap_wr_i       (t_rp_ap_wr_i),
        .t_ras_i            (t_ras_i),
        .t_rc_i             (t_rc_i),
        .t_wr_i             (t_wr_i),
        .t_rtp_i            (t_rtp_i),
        .t_faw_i            (t_faw_i),
        .t_rrd_i            (t_rrd_i),
        .t_wtr_i            (t_wtr_i),
        .t_rtw_i            (t_rtw_i),
        .t_ccd_i            (w_t_ccd_eff),
        .t_ccd_l_i          (8'd0),
        .t_ccd_s_i          (8'd0),
        .t_rrd_l_i          (8'd0),
        .t_rrd_s_i          (8'd0),
        // refresh CSRs: consumed by u_refresh; the plane's own copies are sunk
        // in its HAS_REFRESH_CTRL = 0 branch except tRFC / tRFCpb (recovery)
        .t_refi_i           (t_refi_i),
        .refi_reload_i      (refi_reload_i),
        .t_rfc_i            (t_rfc_i),
        .refresh_burst_i    (refresh_burst_i),
        .ref_postpone_i     (4'd0),
        .ref_pullin_i       (4'd0),
        .ref_mode_i         (ref_mode_i),
        .ref_trefi_pb_i     (16'd0),
        .ref_trfc_pb_i      (ref_trfc_pb_i),
        // init CSRs: unused in external-init mode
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
        // wr CAM per-entry vectors + commit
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
        .wr_commit_ready_i  (w_wr_commit_rdy),
        .wr_commit_ready_now_i (w_wr_commit_rdy_now),
        .wr_commit_valid_o  (w_wr_commit_v),
        .wr_commit_slot_o   (w_wr_commit_slot),
        // rd CAM per-entry vectors + issue
        .rd_sch_valid_i     (w_rd_sch_v),
        .rd_sch_bank_i      (w_rd_sch_bank),
        .rd_sch_row_i       (w_rd_sch_row),
        .rd_sch_col_i       (w_rd_sch_col),
        .rd_sch_older_i     (w_rd_sch_older),
        .rd_sch_age_exceed_i(w_rd_sch_agex),
        .rd_sch_qos_i       (w_rd_sch_qos),
        .rd_sch_head_rel_i  (w_rd_sch_hrel),
        // ROW_HIT_HELD: the slot's row from the intake push
        .rd_push_bank_i     (ar_push_bank),
        .rd_push_row_i      (ar_push_row),
        .wr_push_bank_i     (aw_push_bank),
        .wr_push_row_i      (aw_push_row),
        // per-bank head records (BANK_PICK)
        .wr_head_i          (w_wr_head),
        .wr_head2_i         (w_wr_head2),
        .rd_head_i          (w_rd_head),
        .rd_head2_i         (w_rd_head2),
        .wr_lu_i            (w_wr_hitr),
        .rd_lu_i            (w_rd_hitr),
        .wr_sch_blk_o       (w_wr_sch_blk),
        .rd_sch_blk_o       (w_rd_sch_blk),
        .sch_blk_act_o      (w_sch_blk_act),
        .sch_blk_chg_o      (w_sch_blk_chg),
        .sch_blk_chg_rd_bank_o (),
        .sch_blk_chg_wr_bank_o (),
        .rd_issue_ready_i   (w_rd_issue_rdy),
        .rd_issue_valid_o   (w_rd_issue_v),
        .rd_issue_slot_o    (w_rd_issue_slot),
        .wr_commit_cand_o   (),
        .rd_issue_cand_o    (),
        .cand_bank_o        (),
        .cand_second_o      (),
        .rd_ret_busy_i      (w_rd_ret_busy),
        // scheduling knobs
        .sched_order_mode_i (sched_order_mode_i),
        .sched_row_sel_i    (sched_row_sel_i),
        .sched_col_sel_i    (sched_col_sel_i),
        .sched_access_pref_i(sched_access_pref_i),
        .sched_wr_high_wm_i (sched_wr_high_wm_i),
        .sched_wr_batch_max_i(sched_wr_batch_max_i),
        .sched_wr_low_wm_i  (sched_wr_low_wm_i),
        .sched_rd_prio_en_i (bank_rd_prio_i),   // SCHED_KNOBS / SCHED_BANK_DIR (TASK-012)
        .sched_wr_starve_i  (bank_wr_starve_i),
        .sched_wr_burst_i   (bank_wr_burst_i),
        .sched_prio_sub_i   (sched_prio_sub_i),
        .sched_qos_en_i     (sched_qos_en_i),
        // command stream out
        .cmd_valid_o        (w_cmd_v),
        .cmd_ready_i        (w_cmd_rdy),
        .cmd_op_o           (w_cmd_op),
        .cmd_rank_o         (w_cmd_rank),
        .cmd_bank_o         (w_cmd_bank),
        .cmd_row_o          (w_cmd_row),
        .cmd_col_o          (w_cmd_col),
        .cmd_ap_o           (w_cmd_ap),
        .cmd_extra_o        (),               // MRR flag: LPDDR2 only, not in the 3p1 word
        .cmd2_act_o         (w_cmd2_act),
        .cmd2_pre_o         (w_cmd2_pre),
        .cmd2_bank_o        (w_cmd2_bank),
        .cmd2_row_o         (w_cmd2_row),
        // LPDDR2 maintenance / calibration path: absent on DDR3 (ZQ uses zq_*)
        .maint_req_i        (1'b0),
        .maint_grant_o      (),
        .maint_op_i         (OP_NOP),
        .maint_bank_i       ('0),
        .maint_row_i        ('0),
        .maint_col_i        ('0),
        .maint_extra_i      ('0),
        .maint_busy_i       (1'b0),
        .maint_hold_i       (1'b0),
        .bank_row_active_o  (w_bank_row_active),
        .bank_open_row_o    (w_bank_open_row),
        .busy_o             (),
        .cmd_accept_o       (w_ev_accept),
        .cmd_accept_op_o    (w_ev_accept_op),
        .pick_evt_o         (),               // MC-042 perf pick tap: unused here
        .dbg_dir_flip_o     (w_ev_dir_flip),
        .dbg_dir_o          (w_ev_dir),
        .dbg_dir_cause_o    (w_ev_dir_cause),
        .dbg_dir_batch_o    (w_ev_dir_batch),
        .dbg_ref_pending_o  (),               // 0 with HAS_REFRESH_CTRL = 0; u_refresh's backlog
        .dbg_accept_to_pre_o(w_ev_to_pre),
        .cmd_bg_o           (),
        .zq_req_i           (w_zq_req),
        .zq_grant_o         (w_zq_grant),
        .t_zqcs_i           (t_zqcs_i)
    );

    // ======================================================================
    // Plane 2c: DDR3 training (ZQCS scheduling + write leveling)
    // ======================================================================
    mc_xddr3_training_plane #(
        .NUM_CS(NUM_CS),
        .CSW   ((NUM_CS > 1) ? $clog2(NUM_CS) : 1)
    ) u_train_plane (
        .mc_clk             (aclk),
        .mc_rst_n           (aresetn),
        .init_done_i        (init_done_o),
        .memtype_i          (memtype_i),
        .zq_enable_i        (zq_enable_i),
        .zq_interval_i      (zq_interval_i),
        .t_zqcs_i           (t_zqcs_i),
        .zq_placement_i     (zq_placement_i),
        .zq_overdue_max_i   (zq_overdue_max_i),
        .zq_req_o           (w_zq_req),
        .zq_grant_i         (w_zq_grant),
        .zq_busy_o          (zq_busy_o),
        .zq_total_o         (zq_total_o),
        .zq_interval_cnt_o  (zq_interval_cnt_o),
        .zq_overdue_o       (zq_overdue_o),
        .wrlvl_en_i         (w_wrlvl_en),
        .wrlvl_strobe_i     (wrlvl_strobe_i),
        .wrlvl_cs_sel_i     (wrlvl_cs_sel_i),
        .t_wldqsen_i        (t_wldqsen_i),
        .t_wlmrd_i          (t_wlmrd_i),
        .t_wlmrd_max_i      (t_wlmrd_max_i),
        .t_wlo_i            (t_wlo_i),
        .t_wloe_i           (t_wloe_i),
        .dfi_phylvl_req_cs_n_o (w_wl_req_cs_n),
        .dfi_phylvl_ack_cs_n_i (w_wl_ack_cs_n),
        .dfi_phy_wrlvl_cs_n_o  (w_wl_mode_cs_n),
        .dfi_wrlvl_strobe_o    (w_wl_strobe),
        .wrlvl_prime_dq_i      (w_wl_prime_dq),
        .wrlvl_result_valid_o  (wrlvl_result_valid_o),
        .wrlvl_result_o        (wrlvl_result_o),
        .wrlvl_attempts_o      (wrlvl_attempts_o),
        .wrlvl_flips_o         (wrlvl_flips_o),
        .wrlvl_timeout_o       (wrlvl_timeout_o),
        .wrlvl_ever_done_o     (wrlvl_ever_done_o),
        .wrlvl_state_o         (wrlvl_state_o)
    );

    // ======================================================================
    // Plane 3: DFI 3.1 plane
    // ======================================================================
    // FIFO depths (gabbro_core's derivations): the read return has no
    // backpressure at the PHY, so with the crossing on the aligner and the
    // return FIFO cover every read the ring can hold (RD_RET_DEPTH x
    // BURST_WORDS); write data is staged CMD_DELAY cycles ahead of its command
    // and the wrdata FIFO must hold that lead plus a burst.
    localparam int DFI_RD_FIFO_EFF = ((DFI_RD_FIFO_DEPTH > 0) && !DFI_CDC_EN)
                                   ? DFI_RD_FIFO_DEPTH : (RD_RET_DEPTH * BURST_WORDS);
    localparam int DFI_WD_FIFO_NEED = CMD_DELAY_EFF + 1 + BURST_WORDS;
    localparam int DFI_WD_FIFO_EFF  = (!DFI_CDC_EN || (DFI_WD_FIFO_DEPTH >= DFI_WD_FIFO_NEED))
                                    ? DFI_WD_FIFO_DEPTH : (1 << $clog2(DFI_WD_FIFO_NEED));
    localparam int DFI_CMD_FIFO_EFF = (!DFI_CDC_EN || (DFI_CMD_FIFO_DEPTH >= 32))
                                    ? DFI_CMD_FIFO_DEPTH : 32;

    // DFI v3.1 data-phase chip selects: one rank, so rank 0. Multi-rank must
    // drive these from the granted command's rank, in step with dfi_cs_n.
    assign dfi_wrdata_cs_n_o = '0;
    assign dfi_rddata_cs_n_o = '0;

    // The plane's ODT (the DDR3 formatter's, constant 0) and its write data,
    // before the two DFI-side stages below.
    logic [DFI_CS_BUS_W-1:0]   w_plane_dfi_odt;
    logic [DFI_DATA_WIDTH-1:0] w_plane_dfi_wrdata;
    logic [DFI_STRB_WIDTH-1:0] w_plane_dfi_wrdata_mask;

    mc_dfi_3p1_plane #(
        .NUM_RANKS       (NUM_RANKS),
        .NUM_CS          (NUM_CS),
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
        .RD_EN_CYC       (RD_EN_CYC_CORE),     // set explicitly (scoria TASK-004)
        .RD_MAX_OUTSTANDING(RD_RET_DEPTH),
        .RD_FIFO_DEPTH   (DFI_RD_FIFO_EFF),
        .WD_FIFO_DEPTH   (DFI_WD_FIFO_EFF),
        .CMD_FIFO_DEPTH  (DFI_CMD_FIFO_EFF),
        .DFI_CDC_EN      (DFI_CDC_EN),
        .DUAL_ISSUE      (DUAL_ISSUE),
        .CMD_HISTORY_EN  (CMD_HISTORY_EN),
        .HIST_T_RFC      (HIST_T_RFC_CORE),
        .HIST_T_RTW      (HIST_T_RTW_CORE),
        .HIST_T_WTR      (HIST_T_WTR_CORE)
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
        .init_start_i       (w_init_start),
        .init_complete_o    (w_init_complete),
        .rd_ret_busy_o      (w_rd_ret_busy),
        .rd_beat_lost_o     (w_ev_rd_beat_lost),
        .dfi_clk            (dfi_clk),
        .dfi_rstn           (dfi_rstn),
        .memtype_i          (memtype_i),
        .rd_phase_i         (rd_phase_i),
        .wr_phase_i         (wr_phase_i),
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
        .dfi_odt_o          (w_plane_dfi_odt),
        .dfi_wrdata_o       (w_plane_dfi_wrdata),
        .dfi_wrdata_en_o    (dfi_wrdata_en_o),
        .dfi_wrdata_mask_o  (w_plane_dfi_wrdata_mask),
        .dfi_rddata_en_o    (dfi_rddata_en_o),
        .dfi_rddata_i       (dfi_rddata_i),
        .dfi_rddata_valid_i (dfi_rddata_valid_i),
        .dfi_init_start_o   (dfi_init_start_o),
        .dfi_init_complete_i(dfi_init_complete_i),
        // write leveling: ctl_clk side from the training plane, dfi_clk side to the pins
        .wl_req_cs_n_i      (w_wl_req_cs_n),
        .wl_wrlvl_cs_n_i    (w_wl_mode_cs_n),
        .wl_strobe_i        (w_wl_strobe),
        .wl_ack_cs_n_o      (w_wl_ack_cs_n),
        .wl_prime_dq_o      (w_wl_prime_dq),
        .dfi_phylvl_req_cs_n_o (dfi_phylvl_req_cs_n_o),
        .dfi_phylvl_ack_cs_n_i (dfi_phylvl_ack_cs_n_i),
        .dfi_phy_wrlvl_cs_n_o  (dfi_phy_wrlvl_cs_n_o),
        .dfi_wrlvl_strobe_o    (dfi_wrlvl_strobe_o),
        .dfi_prime_dq_i        (dfi_prime_dq_i)
    );

    // ======================================================================
    // DFI-side stages (dfi_clk): static ODT and the write-data offset
    // (gabbro_core's, unchanged)
    // ======================================================================
    // STATIC ODT: odt_static_i gated by init_done -- low through the power-up
    // and every init MRS / ZQCL, high from init done, low again the cycle a
    // restart drops init_done. ORed with the plane's ODT so a later dynamic
    // ODT keeps control.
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
    assign dfi_odt_o = w_plane_dfi_odt | {DFI_CS_BUS_W{w_odt_on}};

    // WRITE-DATA OFFSET (DFI 3.1 tphy_wrdata): dfi_wrdata / mask from a
    // T_PHY_WRDATA_MAX-deep delay line, tap t_phy_wrdata_i; the enable is not
    // delayed. Tap 0 is the plane's output unregistered (the DFI 2.1 contract).
    // Data-path flops with no reset: only cycles an enable marked are consumed.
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
        .ev_cal_err_i            (1'b0),               // no LPDDR2 DQ calibration on DDR3
        .ev_zq_overdue_i         (zq_overdue_o),
        .ev_ref_pending_i        (w_ref_pending),      // mc_xddr3_refresh_ctrl backlog
        .ev_aw_ragged_i          (w_ev_aw_ragged),
        .ev_rd_beat_lost_i       (w_ev_rd_beat_lost),
        .ev_ret_orphan_i         (w_ev_ret_orphan),
        .ev_init_done_i          (init_done_o),
        .ev_init_state_i         (5'd0),               // the DDR3 init sequencer exports no state
        .ev_dir_flip_i           (w_ev_dir_flip),
        .ev_dir_i                (w_ev_dir),
        .ev_dir_cause_i          (w_ev_dir_cause),
        .ev_dir_batch_i          (w_ev_dir_batch),
        .ev_cmd_accept_i         (w_ev_accept),
        .ev_cmd_accept_op_i      (w_ev_accept_op),
        .ev_accept_to_pre_i      (w_ev_to_pre),
        .ev_store_wr_full_i      (aw_push_valid && !aw_push_ready),
        .ev_store_rd_full_i      (ar_push_valid && !ar_push_ready),
        .ev_ring_full_i          (!rt_alloc_ready),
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

endmodule : scoria_core
