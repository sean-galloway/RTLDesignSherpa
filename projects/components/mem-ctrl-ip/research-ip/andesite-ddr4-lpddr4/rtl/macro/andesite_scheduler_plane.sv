// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: andesite_scheduler_plane
// Purpose: Thin andesite wrapper around the common mc_scheduler_plane core.
//          Instantiates the rock-specific init_sequencer, mode_register,
//          refresh_ctrl, zq_ctrl, and page_policy, and maps the andesite
//          training-command slot and DDR4 bank-group L/S timing onto the
//          common core's generic ports.
//
//          The common core runs on the record store's contract
//          (mc_store_cam, memory-controllers MC-060): the BANK_PICK core
//          (mc_cmd_arb_bank) on exact head records with the record lock and
//          the streak cap. Every policy parameter of mc_scheduler_plane is
//          bound from andesite_sched_cfg.svh as .X(CFG_X), and the knob
//          latch is built (CFG_RUNTIME_POLICY_KNOBS 1). Its inputs and the
//          other run-time knobs (fast release, read priority, the adaptive
//          switch, the streak cap, tRP_AP) are ports, driven by andesite_top's
//          scheduler register block through andesite_core; the registers reset
//          to the same settings (memory-controllers MC-063).
//          The per-entry branch (REC_STORE = 0, the FR-FCFS core on the
//          *_sch_*_i vectors) was removed in MC-063; the per-entry ports
//          remain because the record store drives the valid / pending
//          vectors and the streak cap reads them.
//          BANK_PICK has no bank-group view (memory-controllers ISSUE-030,
//          open). The stand-in for it lives in mc_scheduler_plane since
//          MC-063 (g_bg_standin, built for BANK_PICK with NUM_BG > 1; it was
//          in this wrapper before): cmd_bg_o is cmd_bank_o's upper bits (the
//          slice the FR-FCFS core's pick_group_o is), and the core's single
//          tCCD / tRRD is the larger of the plain and the _L value, so every
//          column / ACT pair keeps the same-group spacing. JEDEC-legal for
//          any pair; the shorter different-group spacing (tCCD_S / tRRD_S)
//          is NOT used. This wrapper passes t_ccd_i / t_rrd_i straight
//          through and takes cmd_bg_o from the plane.
//
// Documentation:
//   projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/docs/andesite_mas/
`timescale 1ns / 1ps

`include "reset_defs.svh"

module andesite_scheduler_plane
    import andesite_pkg::*;
    import mc_common_pkg::*;
#(
    // the scheduler settings (CFG_*): one file per controller, see its header
`include "andesite_sched_cfg.svh"
    parameter int NUM_RANKS   = 1,
    parameter int CMD_HISTORY_EN = 0,
    parameter int HIST_T_RCD  = 0,
    parameter int HIST_T_RP   = 0,
    parameter int HIST_T_RAS  = 0,
    parameter int HIST_T_RFC  = 8,
    parameter int HIST_T_WTR  = 0,
    parameter int HIST_T_RRD  = 0,
    parameter int HIST_T_FAW  = 0,
    parameter int HIST_T_RTW  = 0,
    parameter int NUM_BANKS   = 16,   // flat {BG, BA}: 4 bank groups x 4 banks (andesite_core)
    parameter int NUM_BG      = 4,
    parameter int ROW_WIDTH   = 14,
    parameter int COL_WIDTH   = 10,
    parameter int AXI_ID_WIDTH = 8,
    parameter int NUM_ENTRIES = CFG_NUM_ENTRIES,
    parameter int AGE_WIDTH   = 16,
    parameter int CMD_FIFO_DEPTH = 16,
    parameter int CMD_DELAY      = 6,
    parameter int N_LU  = NUM_BANKS,
    parameter int RKW   = (NUM_RANKS > 1) ? $clog2(NUM_RANKS) : 1,
    parameter int NUM_CS = NUM_RANKS,
    parameter int CSW   = (NUM_CS > 1) ? $clog2(NUM_CS) : 1,
    parameter int BKW   = $clog2(NUM_BANKS),
    parameter int BGW_EFF = (NUM_BG > 1) ? $clog2(NUM_BG) : 1,
    parameter int PTRW  = $clog2(NUM_ENTRIES),
    parameter int IW    = AXI_ID_WIDTH
) (
    input  logic                      aclk,
    input  logic                      aresetn,

    input  page_policy_e              page_policy_i,

    input  logic [1:0]                sched_order_mode_i,
    input  logic [1:0]                sched_row_sel_i,
    input  logic [1:0]                sched_col_sel_i,
    input  logic [1:0]                sched_access_pref_i,
    input  logic [7:0]                sched_wr_high_wm_i,
    input  logic [7:0]                sched_wr_batch_max_i,
    input  logic [7:0]                sched_wr_low_wm_i,
    input  logic [1:0]                sched_prio_sub_i,
    input  logic                      sched_qos_en_i,
    input  logic [2:0]                page_mode_i,
    input  logic [7:0]                page_tr_init_i,

    // ---- run-time scheduler knobs: andesite_top's scheduler register block
    // (common-ip/regs/mc_sched_csr.rdl). The registers reset to the CFG_*
    // settings, so a reset-value controller runs the settings.
    input  logic                      dual_issue_en_i,      // SCHED_POLICY.dual_issue (inert)
    input  logic                      fast_rd_en_i,         // SCHED_POLICY.fast_rd_release
    input  logic                      fast_rearm_span_i,    // SCHED_POLICY.fast_rearm_span
    input  mc_sched_knobs_t           knobs_i,              // SCHED_KNOBS / SCHED_FR_DIR (latched)
    input  logic                      sched_rd_prio_en_i,   // SCHED_POLICY.dir_mode
    input  logic [11:0]               sched_wr_starve_i,    // SCHED_DIR_RP.wr_starve
    input  logic [7:0]                sched_wr_burst_i,     // SCHED_DIR_RP.wr_burst
    input  logic                      dir_adapt_en_i,       // SCHED_DIR_ADAPT
    input  logic [5:0]                dir_wr_hi_i,
    input  logic [5:0]                dir_wr_lo_i,
    input  logic [7:0]                dir_idle_i,
    input  logic [11:0]               dir_starve_i,         // SCHED_DIR_STARVE.starve
    input  logic [3:0]                dir_close_i,
    input  logic                      dir_close_excl_i,
    input  logic                      fair_en_i,            // SCHED_FAIR_CFG.streak_en
    input  logic [7:0]                fair_cap_i,           // SCHED_FAIR_CFG.streak_cap
    input  logic [7:0]                t_rp_ap_rd_i,         // TIMINGS_RP_AP (MC-020)
    input  logic [7:0]                t_rp_ap_wr_i,

    output logic [31:0]               stall_bp_o,
    output logic [31:0]               stall_refresh_o,
    output logic [31:0]               stall_turnaround_o,
    output logic [31:0]               stall_tccd_o,
    output logic [31:0]               stall_actlimit_o,
    output logic [31:0]               stall_banktimer_o,
    output logic [31:0]               stall_noreq_o,
    output logic [31:0]               stall_zq_o,
    output logic [31:0]               stat_page_hit_o,
    output logic [31:0]               stat_row_hit_o [NUM_BANKS],
    output logic [31:0]               stat_page_miss_o,
    output logic [31:0]               stat_page_empty_o,
    output logic [31:0]               stat_act_o,
    output logic [31:0]               stat_pre_o,
    output logic [31:0]               stat_ref_o,
    output logic [31:0]               stat_ref_busy_o,
    input  memtype_e                  memtype_i,
    input  logic [7:0]                t_rcd_i,
    input  logic [7:0]                t_rp_i,
    input  logic [7:0]                t_ras_i,
    input  logic [7:0]                t_rc_i,
    input  logic [7:0]                t_wr_i,
    input  logic [7:0]                t_rtp_i,
    input  logic [7:0]                t_faw_i,
    input  logic [7:0]                t_rrd_i,
    input  logic [7:0]                t_wtr_i,
    input  logic [7:0]                t_rtw_i,
    input  logic [7:0]                t_ccd_i,
    input  logic [7:0]                t_ccd_l_i,
    input  logic [7:0]                t_ccd_s_i,
    input  logic [7:0]                t_rrd_l_i,
    input  logic [7:0]                t_rrd_s_i,
    input  logic [15:0]               t_refi_i,
    input  logic                      refi_reload_i,
    input  logic [15:0]               t_rfc_i,
    input  logic [1:0]                fgr_factor_i,
    input  logic [15:0]               t_rfc_2x_i,
    input  logic [15:0]               t_rfc_4x_i,
    input  logic [3:0]                refresh_burst_i,
    input  logic [3:0]                ref_postpone_i,
    input  logic [3:0]                ref_pullin_i,
    input  logic [1:0]                ref_mode_i,
    input  logic [15:0]               ref_trefi_pb_i,
    input  logic [7:0]                ref_trfc_pb_i,
    // RESET# low (tINIT1) = t_init_wait; RESET# high to CKE (tINIT3) =
    // 2 x t_init_wait, as diorite_core (a 16-bit field cannot hold 500 us at
    // 200 MHz; memory-controllers BUG-032)
    input  logic [15:0]               t_init_wait_i,
    input  logic [15:0]               t_dll_wait_i,
    input  logic [7:0]                t_mrd_wait_i,
    input  logic [7:0]                t_rfc_wait_i,
    input  logic [15:0]               t_cke_wait_i,
    input  logic [15:0]               t_mod_wait_i,
    input  logic [15:0]               t_zqinit_wait_i,
    output logic                      dram_reset_n_o,
    output logic                      cke_o,
    output logic                      wrlvl_en_o,

    input  logic                      zq_enable_i,
    input  logic [31:0]               zq_interval_i,
    input  logic [15:0]               t_zqcs_i,
    output logic                      zq_busy_o,
    output logic [15:0]               zq_total_o,
    output logic [31:0]               zq_interval_cnt_o,
    output logic                      zq_overdue_o,

    input  logic                      ref_elastic_en_i,
    input  logic [7:0]                ref_pullin_idle_streak_i,
    input  logic [6:0]                ref_postpone_demand_streak_i,
    input  logic                      ref_tcr_en_i,
    input  logic [1:0]                ref_trefi_derate_i,
    input  logic [1:0]                zq_placement_i,
    input  logic [12:0]               zq_overdue_max_i,
    input  logic [15:0]               t_zq_i,
    input  logic [5:0]                zq_mpc_opcode_i,
    output logic [15:0]               obs_ref_postpone_events_o,
    output logic [15:0]               obs_ref_pullin_events_o,

    input  logic                      trn_cmd_req_i,
    output logic                      trn_cmd_ack_o,
    input  dram_op_e                  trn_cmd_op_i,
    input  logic [2:0]                trn_cmd_bank_i,
    input  logic [17:0]               trn_cmd_addr_i,
    input  logic [5:0]                trn_cmd_mpc_i,

    input  logic [15:0]               mr0_i,
    input  logic [15:0]               mr1_i,
    input  logic [15:0]               mr2_i,
    input  logic [15:0]               mr3_i,
    input  logic [15:0]               mr4_i,
    input  logic [15:0]               mr5_i,
    input  logic [15:0]               mr6_i,
    input  logic                      init_restart_i,

    output logic                      init_done_o,
    output logic                      init_err_o,
    output logic                      zq_cal_start_o,
    output logic                      gear_down_entry_o,
    output logic                      ca_train_start_o,
    output logic                      parity_enable_o,

    output logic [2:0]                rtt_nom_o,
    output logic [2:0]                rtt_wr_o,
    output logic [2:0]                rtt_park_o,
    output logic                      rd_dbi_en_o,
    output logic                      wr_dbi_en_o,
    output logic [1:0]                mpr_page_o,
    output logic [1:0]                fgr_factor_o,
    output logic [1:0]                ca_parity_lat_o,
    output logic [2:0]                lpddr4_odt_o,

    input  logic [NUM_ENTRIES-1:0]              wr_sch_valid_i,
    input  logic [NUM_ENTRIES*BKW-1:0]          wr_sch_bank_i,
    input  logic [NUM_ENTRIES*ROW_WIDTH-1:0]    wr_sch_row_i,
    input  logic [NUM_ENTRIES*COL_WIDTH-1:0]    wr_sch_col_i,
    input  logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  wr_sch_older_i,
    input  logic [NUM_ENTRIES-1:0]              wr_sch_pend_i,   // allocated, data not landed (FRFCFS close-on-drain)
    input  logic [NUM_ENTRIES-1:0]              wr_sch_age_exceed_i,
    input  logic [NUM_ENTRIES*4-1:0]            wr_sch_qos_i,
    input  logic [15:0]                         wr_sch_head_rel_i,
    input  logic                                wr_commit_ready_i,
    output logic                                wr_commit_valid_o,
    output logic [PTRW-1:0]                     wr_commit_slot_o,

    input  logic [NUM_ENTRIES-1:0]              rd_sch_valid_i,
    input  logic [NUM_ENTRIES*BKW-1:0]          rd_sch_bank_i,
    input  logic [NUM_ENTRIES*ROW_WIDTH-1:0]    rd_sch_row_i,
    input  logic [NUM_ENTRIES*COL_WIDTH-1:0]    rd_sch_col_i,
    input  logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  rd_sch_older_i,
    input  logic [NUM_ENTRIES-1:0]              rd_sch_age_exceed_i,
    input  logic [NUM_ENTRIES*4-1:0]            rd_sch_qos_i,
    input  logic [15:0]                         rd_sch_head_rel_i,
    input  logic                                rd_issue_ready_i,
    output logic                                rd_issue_valid_o,
    output logic [PTRW-1:0]                     rd_issue_slot_o,

    // ---- the record store's contract (mc_store_cam) ---------------------------
    input  wire logic                                wr_commit_ready_now_i = 1'b0,
    input  wire logic [NUM_ENTRIES-1:0]              wr_sch_old_i = '1,   // the record lock's age gate
    input  wire logic [NUM_ENTRIES-1:0]              rd_sch_old_i = '1,
    input  wire mc_head_rec_t [NUM_BANKS-1:0]        wr_head_i  = '0,     // exact per-bank head records
    input  wire mc_head_rec_t [NUM_BANKS-1:0]        wr_head2_i = '0,
    input  wire mc_head_rec_t [NUM_BANKS-1:0]        rd_head_i  = '0,
    input  wire mc_head_rec_t [NUM_BANKS-1:0]        rd_head2_i = '0,
    input  wire mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] wr_lu_i = '0,  // the store's CAM lookup lanes
    input  wire mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] rd_lu_i = '0,
    input  wire logic [NUM_ENTRIES-1:0][MC_HX_W-1:0] rd_slot_x_i = '0,    // the record CAMs' per-slot facts
    input  wire logic [NUM_ENTRIES-1:0][MC_HX_W-1:0] wr_slot_x_i = '0,
    input  wire logic [IW-1:0]                       rd_push_id_i = '0,   // per-record ids (streak cap)
    input  wire logic [IW-1:0]                       wr_push_id_i = '0,
    input  wire logic [NUM_BANKS-1:0]                ins_hold_i = '0,     // a request for the open row waits at the insert
    output logic [NUM_ENTRIES-1:0]                   wr_sch_blk_o,        // the streak block, for the exact records
    output logic [NUM_ENTRIES-1:0]                   rd_sch_blk_o,
    output logic                                     sch_blk_act_o,
    output logic                                     sch_blk_chg_o,
    output logic [NUM_BANKS-1:0]                     sch_blk_chg_rd_bank_o,
    output logic [NUM_BANKS-1:0]                     sch_blk_chg_wr_bank_o,
    output logic [NUM_ENTRIES-1:0]                   rd_opening_o,        // the pick core's rows-being-opened
    output logic [BKW-1:0]                           cand_bank_o,         // the pick core's winner bank
    // the registered bank-state image (the store classifies the records' hit against it)
    output logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_row_active_o,
    output logic [NUM_RANKS-1:0][NUM_BANKS-1:0][ROW_WIDTH-1:0]  bank_open_row_o,

    output logic                      cmd_valid_o,
    input  logic                      cmd_ready_i,
    output dram_op_e                  cmd_op_o,
    output logic [RKW-1:0]            cmd_rank_o,
    output logic [BKW-1:0]            cmd_bank_o,
    output logic [BGW_EFF-1:0]        cmd_bg_o,
    output logic [ROW_WIDTH-1:0]      cmd_row_o,
    output logic [COL_WIDTH-1:0]      cmd_col_o,
    output logic                      cmd_ap_o,

    output logic                      busy_o
);

    logic init_done;
    logic init_cmd_valid; dram_op_e init_cmd_op;
    logic init_cmd_valid_gated;
    // The init sequencer's MRS target is the 3-bit MR index {BG0, BA1, BA0}.
    // It rides the low bits of the flat bank {BG, BA}, zero-extended, so BG1
    // is 0 on every MRS as JESD79-4 requires (diorite_core's wiring;
    // memory-controllers BUG-026).
    logic [2:0]     w_init_cmd_idx;
    logic [BKW-1:0] init_cmd_bank; logic [ROW_WIDTH-1:0] init_cmd_row;
    logic [17:0]      w_init_cmd_addr;
    logic             w_init_accept;
    logic             w_init_cmd_ack;
    logic             w_init_zq_start;
    logic [5:0]       mr_seq_wr_addr;
    logic             mr_seq_we; logic [15:0] mr_seq_data;

    // the init sequencer's counters: 17 bits hold tINIT3 = 2 x t_init_wait
    // (100000 MC cycles at the 50000 reset: 500 us at 200 MHz), as diorite_core
    localparam int TINIT_W = 17;
    logic [TINIT_W-1:0] w_tinit3;
    assign w_tinit3 = {t_init_wait_i, 1'b0};   // 2 x t_init_wait

    logic refresh_req, refresh_drain, refresh_grant;
    logic [15:0] w_refresh_trfc;

    logic                  w_pp_ap_en;
    logic [NUM_BANKS-1:0]  w_pp_ap_close;
    logic                  w_pp_to_req;
    logic [BKW-1:0]        w_pp_to_bank;

    logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 w_bank_row_active;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0][ROW_WIDTH-1:0]  w_bank_open_row;

    logic w_refpb_en;
    logic w_refresh_kind;
    logic [BKW-1:0] w_refresh_bank;
    assign w_refpb_en = (ref_mode_i == 2'd2) && (memtype_i == MEMTYPE_LPDDR3);

    logic w_zq_req, w_zq_grant;
    logic w_zq_run;
    assign w_zq_run = zq_enable_i && init_done
                    && ((memtype_i == MEMTYPE_DDR4) || (memtype_i == MEMTYPE_LPDDR4));

    logic [5:0] w_cmd_extra;
    logic       w_trn_cmd_grant;
    logic       w_cmd_accept;
    dram_op_e   w_cmd_accept_op;

    assign init_done_o    = init_done;
    assign bank_row_active_o = w_bank_row_active;
    assign bank_open_row_o   = w_bank_open_row;
    assign zq_cal_start_o = w_init_zq_start;
    assign trn_cmd_ack_o  = w_trn_cmd_grant;

    // P1 init accept/ack gating. MRS/ZQCL are the only ops init issues on this
    // stream, so the arbiter accept pulse qualified by op class IS the honest
    // ack. The P1 FSM holds cmd_req until it clocks the ack; meanwhile the
    // arbiter RE-PICKS the presented request into its registered pick every
    // cycle, so a held request would push every command twice (the
    // macro-integration suite caught MRS twins one cycle apart). The pick
    // register makes the duplicate visible one cycle EARLY (the accept cycle
    // itself re-arms it), so the gate must be combinational on THIS cycle's
    // accept, not on a delayed copy: a_cmd_valid is the arbiter's registered
    // pick, so w_init_accept is loop-free. The in-flight accept is unaffected --
    // it rides the register, not the request. Legal init spacing (tMRD/tMOD >= 3
    // cycles) tolerates the one-cycle request drop.
    //
    // The BANK_PICK core: the init command is a combinational
    // override there -- it fires in the cycle it is presented and the accept
    // IS that fire, so the P1 FSM clocks the ack and drops the request for the
    // next cycle on its own. The request goes in ungated (gating it on the
    // accept would close a combinational loop through the core's fire).
    assign w_init_accept = w_cmd_accept && ((w_cmd_accept_op == OP_MRS) || (w_cmd_accept_op == OP_ZQCL));
    assign w_init_cmd_ack = w_init_accept;
    assign init_cmd_valid_gated = init_cmd_valid;
    assign init_cmd_row = w_init_cmd_addr[ROW_WIDTH-1:0];

    // ---- demand (refresh postpone / ZQ placement / page-policy telemetry):
    // from the head records the core consumes, as mc_scheduler_plane ----
    logic w_demand;
    always_comb begin
        w_demand = 1'b0;
        for (int b = 0; b < NUM_BANKS; b++)
            if (wr_head_i[b].vld || rd_head_i[b].vld) w_demand = 1'b1;
    end

    // ---- the knob latch's inputs (CFG_RUNTIME_POLICY_KNOBS) are knobs_i,
    // packed by andesite_core from andesite_top's SCHED_KNOBS / SCHED_FR_DIR
    // registers; the latch takes a change only at a quiescent point ----

    // ---- DDR4 bank groups on the record contract: the BANK_PICK stand-in
    // (the same-group spacing for every pair, the bank group from the bank's
    // upper bits) is mc_scheduler_plane's g_bg_standin (MC-063; see the header)

    // ======================================================================
    // Rock-specific children.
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

    // tDLLK / tZQinit count from the ZQCL on the wire. The sequencer starts them
    // when the scheduler takes the command, which then spends the release delay
    // (CMD_DELAY) on the way out; the first ACT does not (memory-controllers
    // BUG-040).
    mc_xddr4_init_sequencer #(
        .TINIT_WIDTH(TINIT_W),
        .ADDR_WIDTH (18),
        .DATA_WIDTH (16)
    ) u_init (
        .clk                (aclk),
        .reset_n            (aresetn),
        .csr_memtype        (3'(memtype_i)),
        .csr_init_trigger   (init_restart_i),
        .csr_geardown_en    (1'b0),
        .csr_parity_en      (1'b0),
        .tinit1_csr         (TINIT_W'(t_init_wait_i)),
        .tinit3_csr         (w_tinit3),
        .tinit4_csr         (TINIT_W'(t_cke_wait_i)),
        .tdllk_csr          (TINIT_W'(t_dll_wait_i) + TINIT_W'(CMD_DELAY)),
        .tzqinit_csr        (TINIT_W'(t_zqinit_wait_i) + TINIT_W'(CMD_DELAY)),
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
        .mr_image_out       (mr_seq_data),
        .mr_load            (mr_seq_we),
        .reset_n_out        (dram_reset_n_o),
        .cke_out            (cke_o),
        .cmd_req            (init_cmd_valid),
        .cmd_op             (init_cmd_op),
        .cmd_bank           (w_init_cmd_idx),
        .cmd_addr           (w_init_cmd_addr),
        .zq_cal_start       (w_init_zq_start),
        .gear_down_entry    (gear_down_entry_o),
        .parity_enable_out  (parity_enable_o),
        .ca_train_start     (ca_train_start_o),
        .init_done          (init_done),
        .init_err           (init_err_o)
    );

    assign init_cmd_bank  = BKW'(w_init_cmd_idx);
    assign mr_seq_wr_addr = {3'b000, w_init_cmd_idx};

    mc_xddr4_mode_register #(
        .DATA_WIDTH(16),
        .RANKS     (NUM_RANKS)
    ) u_mode_reg (
        .clk            (aclk),
        .rst_n          (aresetn),
        .memtype_i      (memtype_i),
        .rank_i         ('0),
        .wr_en_i        (mr_seq_we),
        .wr_addr_i      (mr_seq_wr_addr),
        .wr_data_i      (mr_seq_data),
        .rd_en_i        (1'b0),
        .rd_addr_i      ('0),
        .rd_data_o      (),
        .mr_sel_o       (),
        .mr_data_o      (),
        .mpr_page_o     (mpr_page_o),
        .fgr_factor_o   (fgr_factor_o),
        .rtt_nom_o      (rtt_nom_o),
        .rtt_wr_o       (rtt_wr_o),
        .rtt_park_o     (rtt_park_o),
        .rd_dbi_en_o    (rd_dbi_en_o),
        .wr_dbi_en_o    (wr_dbi_en_o),
        .ca_parity_lat_o(ca_parity_lat_o),
        .wrlvl_en_o     (wrlvl_en_o),
        .lpddr4_odt_o   (lpddr4_odt_o)
    );

    mc_xddr4_refresh_ctrl #(
        .NUM_BANKS(NUM_BANKS)
    ) u_refresh (
        .mc_clk          (aclk),
        .mc_rst_n        (aresetn),
        .t_refi_i        (t_refi_i),
        .trefi_pb_i      (ref_trefi_pb_i),
        .refresh_burst_i (refresh_burst_i),
        .refpb_mode_i    (w_refpb_en),
        .refi_reload_i   (refi_reload_i),
        .enable_i        (init_done),
        .postpone_limit_i(ref_postpone_i),
        .pullin_limit_i  (ref_pullin_i),
        .demand_i        (w_demand),
        .elastic_en_i            (ref_elastic_en_i),
        .pullin_idle_streak_i    (ref_pullin_idle_streak_i),
        .postpone_demand_streak_i(ref_postpone_demand_streak_i),
        .tcr_en_i                (ref_tcr_en_i),
        .trefi_derate_i          (ref_trefi_derate_i),
        .fgr_factor_i            (fgr_factor_i),
        .t_rfc_1x_i              (t_rfc_i),
        .t_rfc_2x_i              (t_rfc_2x_i),
        .t_rfc_4x_i              (t_rfc_4x_i),
        .refresh_trfc_o          (w_refresh_trfc),
        .refresh_req_o   (refresh_req),
        .refresh_grant_i (refresh_grant),
        .grant_was_pb_i        (cmd_op_o == OP_REFPB),
        .pending_refreshes_o   (),
        .refresh_drain_active_o(refresh_drain),
        .refresh_kind_o        (w_refresh_kind),
        .refresh_bank_o        (w_refresh_bank),
        .obs_refi_cnt_o        (),
        .obs_drain_remaining_o (),
        .obs_bank_rotor_o      (),
        .obs_grants_total_o    (),
        .obs_pullin_credit_o   (),
        .obs_postpone_events_o (obs_ref_postpone_events_o),
        .obs_pullin_events_o   (obs_ref_pullin_events_o)
    );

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

    andesite_page_policy #(
        .NUM_RANKS(NUM_RANKS),
        .NUM_BANKS(NUM_BANKS),
        .ROW_WIDTH(ROW_WIDTH)
    ) u_page_policy (
        .aclk              (aclk),
        .aresetn           (aresetn),
        .policy_mode_i     (page_mode_i),
        .tr_init_i         (page_tr_init_i),
        .cmd_valid_i       (cmd_valid_o && cmd_ready_i),
        .cmd_op_i          (cmd_op_o),
        .cmd_bank_i        (cmd_bank_o),
        .cmd_row_i         (cmd_row_o),
        .bank_row_active_i (w_bank_row_active[0]),
        .bank_open_row_i   (w_bank_open_row[0]),
        .ap_mode_en_o      (w_pp_ap_en),
        .ap_close_o        (w_pp_ap_close),
        .timeout_pre_req_o (w_pp_to_req),
        .timeout_pre_bank_o(w_pp_to_bank),
        .stat_page_hit_o   (stat_page_hit_o),
        .stat_row_hit_o    (stat_row_hit_o),
        .stat_page_miss_o  (stat_page_miss_o),
        .stat_page_empty_o (stat_page_empty_o),
        .stat_act_o        (stat_act_o),
        .stat_pre_o        (stat_pre_o),
        .stat_ref_o        (stat_ref_o),
        .demand_i          (w_demand),
        .stat_ref_busy_o   (stat_ref_busy_o)
    );

    // ======================================================================
    // Common scheduler-plane core.
    // ======================================================================
    mc_scheduler_plane #(
        // geometry and wiring (bound by the core)
        // The rock-specific children above own init, the mode registers and
        // refresh: the common plane takes its pass-through ports for them
        // (left at the plane's defaults it built its own xDDR2 sequencer,
        // which waits on a DFI init handshake this wrapper ties off, so
        // init_done never rose). The page POLICY stays the common plane's
        // mc_page_policy (CFG_HAS_PAGE_POLICY) -- its drain-close predictor is
        // what the pick cores gate close-on-drain with; the wrapper's
        // andesite_page_policy supplies the telemetry counters only.
        .NUM_RANKS   (NUM_RANKS),
        .CMD_HISTORY_EN(CMD_HISTORY_EN),
        .HIST_T_RCD  (HIST_T_RCD),
        .HIST_T_RP   (HIST_T_RP),
        .HIST_T_RAS  (HIST_T_RAS),
        .HIST_T_RFC  (HIST_T_RFC),
        .HIST_T_WTR  (HIST_T_WTR),
        .HIST_T_RRD  (HIST_T_RRD),
        .HIST_T_FAW  (HIST_T_FAW),
        .HIST_T_RTW  (HIST_T_RTW),
        .NUM_BANKS   (NUM_BANKS),
        .NUM_BG      (NUM_BG),
        .ROW_WIDTH   (ROW_WIDTH),
        .COL_WIDTH   (COL_WIDTH),
        .AXI_ID_WIDTH(IW),
        .AGE_WIDTH   (AGE_WIDTH),
        .CMD_FIFO_DEPTH(CMD_FIFO_DEPTH),
        .CMD_DELAY   (CMD_DELAY),
        .HAS_ZQ      (1'b1),
        .HAS_INIT_SEQUENCER(1'b0),
        .HAS_MODE_REGISTER (1'b0),
        .HAS_REFRESH_CTRL  (1'b0),
        .MAINT_EXTRA_WIDTH(6),
        // BANK_PICK on the exact head records with the record lock and the
        // streak cap, the store's CAM lookup consumed, and the head-record
        // store's BANK_PICK knobs on (as pumice_core): the adaptive read /
        // write switch on pumice's thresholds, the read-priority register,
        // the demand veto one stage later and the drain-close predictor
        // armed in page mode 0 (research-class convergence, 2026-12-28), and
        // the fast read release. Not taken from pumice: the row lane
        // (CFG_DUAL_ISSUE 0: mc_dfi_4p0_plane has none).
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
        .FAST_REARM_SPAN        (CFG_FAST_REARM_SPAN),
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
        .HAS_PAGE_POLICY        (CFG_HAS_PAGE_POLICY),
        .PP_TIMEOUT_CLOSE       (CFG_PP_TIMEOUT_CLOSE),
        .PP_TELEMETRY           (CFG_PP_TELEMETRY),
        .PP_OPEN_DRAIN_ARM      (CFG_PP_OPEN_DRAIN_ARM),
        .DEMAND_PIPE            (CFG_DEMAND_PIPE),
        // ---- timers and statistics ----
        .BANK_TW                (CFG_BANK_TW),
        .BANK_EVT_REG           (CFG_BANK_EVT_REG),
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
    ) u_core (
        .rd_opening_o       (rd_opening_o),
        // the streak cap: SCHED_FAIR_CFG.streak_en / streak_cap
        .fair_en_i          (fair_en_i),
        .fair_cap_i         (fair_cap_i),
        .rd_push_id_i       (rd_push_id_i),
        .wr_push_id_i       (wr_push_id_i),
        .rd_sch_old_i       (rd_sch_old_i),
        .wr_sch_old_i       (wr_sch_old_i),
        .wr_lu_i            (wr_lu_i),
        .rd_lu_i            (rd_lu_i),
        .rd_slot_x_i        (rd_slot_x_i),
        .wr_slot_x_i        (wr_slot_x_i),
        .ins_hold_i         (ins_hold_i),
        .aclk               (aclk),
        .aresetn            (aresetn),
        .page_policy_i      (page_policy_i),
        // the row lane is not built (CFG_DUAL_ISSUE 0, mc_dfi_4p0_plane has
        // none), so dual_issue_en_i is inert; it is wired so the register is live
        // the day the lane is (memory-controllers MC-066)
        .dual_issue_en_i    (dual_issue_en_i),
        .fast_rd_en_i       (fast_rd_en_i),
        .fast_rearm_span_i  (fast_rearm_span_i),
        .knobs_i            (knobs_i),
        .sched_order_mode_i (sched_order_mode_i),
        .sched_row_sel_i    (sched_row_sel_i),
        .sched_col_sel_i    (sched_col_sel_i),
        .sched_access_pref_i(sched_access_pref_i),
        .sched_wr_high_wm_i (sched_wr_high_wm_i),
        .sched_wr_batch_max_i(sched_wr_batch_max_i),
        .sched_wr_low_wm_i  (sched_wr_low_wm_i),
        // BANK_PICK read priority (SCHED_POLICY.dir_mode / SCHED_DIR_RP, through
        // the knob latch) and the adaptive switch (SCHED_DIR_ADAPT / _STARVE)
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
        .sched_prio_sub_i   (sched_prio_sub_i),
        .sched_qos_en_i     (sched_qos_en_i),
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
        .stat_page_hit_o    (),
        .stat_row_hit_o     (),
        .stat_page_miss_o   (),
        .stat_page_empty_o  (),
        .stat_act_o         (),
        .stat_pre_o         (),
        .stat_ref_o         (),
        .stat_ref_busy_o    (),
        .memtype_i          (memtype_i),
        .t_rcd_i            (t_rcd_i),
        .t_rp_i             (t_rp_i),
        .t_rp_ap_rd_i       (t_rp_ap_rd_i),   // TIMINGS_RP_AP: the self-close reload (MC-020)
        .t_rp_ap_wr_i       (t_rp_ap_wr_i),
        .t_ras_i            (t_ras_i),
        .t_rc_i             (t_rc_i),
        .t_wr_i             (t_wr_i),
        .t_rtp_i            (t_rtp_i),
        .t_faw_i            (t_faw_i),
        .t_rrd_i            (t_rrd_i),
        .t_wtr_i            (t_wtr_i),
        .t_rtw_i            (t_rtw_i),
        .t_ccd_i            (t_ccd_i),
        .t_ccd_l_i          (t_ccd_l_i),
        .t_ccd_s_i          (t_ccd_s_i),
        .t_rrd_l_i          (t_rrd_l_i),
        .t_rrd_s_i          (t_rrd_s_i),
        .t_init_wait_i      (t_init_wait_i),
        .t_dll_wait_i       (t_dll_wait_i),
        .t_mrd_wait_i       (t_mrd_wait_i),
        // the DDR2 init's tRP wait: unused here (HAS_INIT_SEQUENCER 0) and
        // the DDR4 init has none; tied as diorite_core (BUG-032)
        .t_rp_wait_i        (8'd0),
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
        .t_refi_i           (t_refi_i),
        .refi_reload_i      (refi_reload_i),
        .refresh_burst_i    (refresh_burst_i),
        .ref_postpone_i     (ref_postpone_i),
        .ref_pullin_i       (ref_pullin_i),
        .ref_mode_i         (ref_mode_i),
        .ref_trefi_pb_i     (ref_trefi_pb_i),
        .refresh_req_i      (refresh_req),
        .refresh_drain_i    (refresh_drain),
        .refresh_kind_i     (w_refresh_kind),
        .refresh_bank_i     (w_refresh_bank),
        .refresh_grant_o    (refresh_grant),
        .t_rfc_i            (w_refresh_trfc),
        .ref_trfc_pb_i      (ref_trfc_pb_i),
        .zq_req_i           (w_zq_req),
        .zq_grant_o         (w_zq_grant),
        .t_zqcs_i           (t_zqcs_i),
        .maint_req_i        (trn_cmd_req_i),
        .maint_grant_o      (w_trn_cmd_grant),
        // TRAINING (MRS/MPC): all banks must be idle (JESD79-4 MRS /
        // JESD209-4 MPC). Same two-step shape as refresh/ZQ: the common core
        // closes banks first, then issues + grants. Idles rather than falls
        // through so host traffic cannot reopen rows.
        .maint_op_i         (trn_cmd_op_i),
        .maint_bank_i       (BKW'(trn_cmd_bank_i)),   // the MR index on the flat bank, as init
        .maint_row_i        (trn_cmd_addr_i[ROW_WIDTH-1:0]),
        .maint_col_i        (trn_cmd_addr_i[COL_WIDTH-1:0]),
        .maint_extra_i      (trn_cmd_mpc_i),
        .maint_busy_i       (1'b0),
        .maint_hold_i       (1'b0),
        .init_done_i        (init_done),
        .init_cmd_valid_i   (init_cmd_valid_gated),
        .init_cmd_op_i      (init_cmd_op),
        .init_cmd_bank_i    (init_cmd_bank),
        .init_cmd_row_i     (init_cmd_row),
        .ap_mode_en_i       (w_pp_ap_en),
        .ap_close_i         (w_pp_ap_close),
        .timeout_pre_req_i  (w_pp_to_req),
        .timeout_pre_bank_i (w_pp_to_bank),
        .wr_sch_valid_i     (wr_sch_valid_i),
        .wr_sch_bank_i      (wr_sch_bank_i),
        .wr_sch_row_i       (wr_sch_row_i),
        .wr_sch_col_i       (wr_sch_col_i),
        .wr_sch_older_i     (wr_sch_older_i),
        .wr_sch_pend_i      (wr_sch_pend_i),
        .rd_sch_pend_i      ('0),
        .wr_sch_age_exceed_i(wr_sch_age_exceed_i),
        .wr_sch_qos_i       (wr_sch_qos_i),
        .wr_sch_head_rel_i  (wr_sch_head_rel_i),
        .wr_commit_ready_i  (wr_commit_ready_i),
        .wr_commit_ready_now_i  (wr_commit_ready_now_i),
        .wr_commit_valid_o  (wr_commit_valid_o),
        .wr_commit_slot_o   (wr_commit_slot_o),
        .rd_sch_valid_i     (rd_sch_valid_i),
        .rd_sch_bank_i      (rd_sch_bank_i),
        .rd_sch_row_i       (rd_sch_row_i),
        .rd_sch_col_i       (rd_sch_col_i),
        .rd_sch_older_i     (rd_sch_older_i),
        .rd_sch_age_exceed_i(rd_sch_age_exceed_i),
        .rd_sch_qos_i       (rd_sch_qos_i),
        .rd_sch_head_rel_i  (rd_sch_head_rel_i),
        // per-bank head records: the record store's
        .wr_head_i          (wr_head_i),
        .wr_head2_i         (wr_head2_i),
        .rd_head_i          (rd_head_i),
        .rd_head2_i         (rd_head2_i),
        .wr_sch_blk_o       (wr_sch_blk_o),   // the streak block, applied inside the exact records
        .rd_sch_blk_o       (rd_sch_blk_o),
        .sch_blk_act_o      (sch_blk_act_o),
        .sch_blk_chg_o      (sch_blk_chg_o),
        .sch_blk_chg_rd_bank_o (sch_blk_chg_rd_bank_o),
        .sch_blk_chg_wr_bank_o (sch_blk_chg_wr_bank_o),
        .rd_issue_ready_i   (rd_issue_ready_i),
        .rd_issue_valid_o   (rd_issue_valid_o),
        .rd_issue_slot_o    (rd_issue_slot_o),
        .wr_commit_cand_o   (),
        .rd_issue_cand_o    (),
        .cand_bank_o        (cand_bank_o),
        .cand_second_o      (),
        .rd_ret_busy_i      (1'b0),
        .cmd_valid_o        (cmd_valid_o),
        .cmd_ready_i        (cmd_ready_i),
        .cmd_op_o           (cmd_op_o),
        .cmd_rank_o         (cmd_rank_o),
        .cmd_bank_o         (cmd_bank_o),
        .cmd_bg_o           (cmd_bg_o),
        .cmd_row_o          (cmd_row_o),
        .cmd_col_o          (cmd_col_o),
        .cmd_ap_o           (cmd_ap_o),
        .cmd_extra_o        (w_cmd_extra),
        .cmd2_act_o         (),
        .cmd2_pre_o         (),
        .cmd2_bank_o        (),
        .cmd2_row_o         (),
        .bank_row_active_o  (w_bank_row_active),
        .bank_open_row_o    (w_bank_open_row),
        .busy_o             (busy_o),
        .cmd_accept_o       (w_cmd_accept),
        .cmd_accept_op_o    (w_cmd_accept_op),
        .pick_evt_o         (),               // MC-042 perf pick tap: unused here
        .dbg_dir_flip_o      (),
        .dbg_dir_o           (),
        .dbg_dir_cause_o     (),
        .dbg_dir_batch_o     (),
        .dbg_ref_pending_o   (),
        .dbg_accept_to_pre_o ()
    );

    // The page-policy telemetry is produced by the wrapper's own page_policy
    // (not the tied-off outputs of the common core). The common core's
    // telemetry outputs are intentionally unused here.

    // ---- optional command-history scoreboard --------------------------------
    generate if (CMD_HISTORY_EN != 0) begin : g_cmd_history
        andesite_cmd_history_checker #(
            .NUM_RANKS(NUM_RANKS),
            .NUM_BANKS(NUM_BANKS),
            .DEPTH    (32),
            .T_RCD    (HIST_T_RCD),
            .T_RP     (HIST_T_RP),
            .T_RAS    (HIST_T_RAS),
            .T_RFC    (HIST_T_RFC),
            .T_WTR    (HIST_T_WTR),
            .T_RTW    (HIST_T_RTW),
            .T_RRD    (HIST_T_RRD),
            .T_FAW    (HIST_T_FAW)
        ) u_cmd_history (
            .clk        (aclk),
            .rst_n      (aresetn),
            .cmd_valid_i(cmd_valid_o && cmd_ready_i),
            .cmd_op_i   (cmd_op_o),
            .cmd_rank_i (cmd_rank_o),
            .cmd_bank_i (cmd_bank_o),
            .cmd_bg_i   (cmd_bg_o)
        );
    end endgenerate

    wire _unused = &{1'b0, w_cmd_extra};

endmodule : andesite_scheduler_plane
