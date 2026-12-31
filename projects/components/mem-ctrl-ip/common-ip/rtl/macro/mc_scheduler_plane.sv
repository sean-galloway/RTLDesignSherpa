// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_scheduler_plane
// Purpose: Common scheduler-plane macro for the mem-ctrl family. Wires the
//          common command arbiter to the per-bank safe timers, global
//          (bus/rank) timers, an output command FIFO, and the v2 generation's
//          rock-specific children (init_sequencer, mode_register, refresh_ctrl,
//          page_policy, and optional cmd_history_checker).  A product configures
//          which children compose via the HAS_* parameters; the default v2 set
//          matches the pumice reference wiring.
//
//          - NUM_BG > 1 enables DDR4 bank-group L/S timing and carries cmd_bg_o.
//            The FR-FCFS core admits on the L/S windows and reports the
//            picked group. The BANK_PICK core has no bank-group view, by ruling
//            (memory-controllers ISSUE-030), so for it the plane holds the
//            STAND-IN (g_bg_standin, moved here from andesite_scheduler_plane
//            by MC-063): tCCD / tRRD become the larger of the plain and the
//            same-group (_L) value, and cmd_bg_o is cmd_bank_o's upper bits.
//            JEDEC-legal for any pair; the shorter different-group spacing
//            (tCCD_S / tRRD_S) is not used.
//          - HAS_ZQ == 1 exposes the ZQ calibration request/grant/t_zqcs port.
//          - HAS_CMD_HISTORY arms the scheduler-side JEDEC sequencing scoreboard.
//
// Documentation: projects/components/mem-ctrl-ip/common-ip/docs/mc_scheduler_knobs.md
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_scheduler_plane
    import mc_common_pkg::*;
#(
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
    parameter int NUM_BANKS   = 8,
    parameter int NUM_BG      = 1,
    parameter int ROW_WIDTH   = 14,
    parameter int COL_WIDTH   = 10,
    parameter int AXI_ID_WIDTH = 8,
    parameter int NUM_ENTRIES = 8,
    parameter int AGE_WIDTH   = 16,
    parameter int CMD_FIFO_DEPTH = 16,
    parameter int CMD_DELAY      = 6,
    // FAST_RD_RELEASE: let commands bypass the CMD_DELAY write-data lead while
    // no write is in the line (granite TASK-003, 2026-10-31). Off = the uniform
    // delay, bit-identical. Builds the path; fast_rd_en_i is the runtime enable
    // (enable low = the uniform delay, bit-identical). See the fixed-delay
    // release block below.
    parameter bit FAST_RD_RELEASE = 1'b0,
    // FAST_REARM_SPAN: build the span re-arm of the fast release
    // (memory-controllers BUG-009, mc_cmd_release g_span); fast_rearm_span_i
    // selects it at run time. 0 / unselected = the idle-run rule, bit-identical.
    parameter bit FAST_REARM_SPAN = 1'b0,
    parameter bit HAS_ZQ      = 1'b0,
    parameter int MAINT_EXTRA_WIDTH = 1,
    parameter bit CLOSE_ON_DRAIN = 1'b1,
    parameter bit BANK_AP_DRAIN_ARMED = 1'b0,  // mc_cmd_arb_bank AP_DRAIN_ARMED (memory-controllers MC-034)
    parameter bit BANK_DRAIN_CLOSE_ARMED = 1'b0, // mc_cmd_arb_bank DRAIN_CLOSE_ARMED (pumice ISSUE-029; 0 = bit-identical)
    parameter bit BANK_AP_SIBLING_HOLD = 1'b0, // mc_cmd_arb_bank AP_SIBLING_HOLD (memory-controllers MC-034)
    parameter bit BANK_ROW_FIRE_STALE = 1'b0,  // mc_cmd_arb_bank ROW_FIRE_STALE (memory-controllers MC-034)
    parameter bit PREPICK_AP_LAST = 1'b1,  // FR-FCFS: the pre-pick close-on-drain hint (MC-031; 0 = the fire stage's live check alone)
    parameter bit AP_NEXT_ROW_EARLY = 1'b0, // FR-FCFS: the read-side row turn behind an auto-precharge one cycle shorter (MC-032; 0 = the arbiter before)
    parameter bit AP_GUARD_SAME_ROW = 1'b0, // FR-FCFS: the AP column guard only for a candidate on a different row from a column in flight on its bank (memory-controllers BUG-007; 0 = the guard before)
    // FR-FCFS core knobs, memory-controllers BUG-007 (each 0 = the arbiter
    // before; see mc_cmd_arb_frfcfs for the mechanism and the measurements):
    //   PRE_EARLY        the demand PRE classifies with its bank's last column
    //                    still in the pipe, held at the fire stage (gap 1)
    //   AP_ON_CONFLICT   a column with no live same-row entry auto-precharges
    //                    when another row's demand is queued on its bank (gap 2)
    //   FR_AP_DRAIN_OPEN close on drain under legacy open page, no runtime
    //                    policy, as BANK_PICK's build (gap 2; measured, not taken)
    //   FR_ANRE_LANE     AP_NEXT_ROW_EARLY's ACT also beside pending columns when
    //                    the row lane runs, fired-ACT guard waived (gap 3)
    //   FR_REF_EARLY     the refresh drain PRE and the ACT behind a REF classify
    //                    early and hold at the fire stage (the refresh turn)
    //   FR_PRE_HOLD_HIT  no demand PRE on a bank whose open row still has live
    //                    demand outside the pipe (memory-controllers ISSUE-012)
    //   FR_RD_PRIO       read-priority direction register in place of the
    //                    write-drain watermarks (gap 4); FR_WR_STARVE cycles a
    //                    write may wait, FR_WR_BURST write columns per hold
    //                    (0 = no cap), FR_DIR_IDLE cycles without an owner
    //                    column before the other side takes the bus
    parameter bit PRE_EARLY         = 1'b0,
    parameter bit AP_ON_CONFLICT    = 1'b0,
    parameter bit FR_AP_DRAIN_OPEN  = 1'b0,
    parameter bit FR_ANRE_LANE      = 1'b0,
    parameter bit FR_REF_EARLY      = 1'b0,
    parameter bit FR_PRE_HOLD_HIT   = 1'b0,
    // FR_FAST_CLASSIFY (scoria TASK-010): mc_cmd_arb_frfcfs FAST_CLASSIFY,
    // the classify cone restructured for 100 MHz; cycle-identical (proven
    // equal by yosys equiv). 0 = as before.
    parameter bit FR_FAST_CLASSIFY  = 1'b0,
    // mc_page_policy OPEN_DRAIN_ARM (memory-controllers MC-035): the drain-close
    // predictor also arms in page mode 0, and its history clears on a mode
    // change. 0 = timer modes only, as before.
    parameter bit PP_OPEN_DRAIN_ARM = 1'b0,
    parameter bit FR_RD_PRIO        = 1'b0,
    parameter int FR_WR_STARVE      = 512,
    parameter int FR_WR_BURST       = 128,
    parameter int FR_DIR_IDLE       = 32,
    parameter bit ROW_HIT_HELD = 1'b0,      // FR-FCFS: the row hit held per store slot (mc_row_hit_track, MC-033 cut 1); needs rd/wr_push_* and a store with WR_MERGE_EN = 0. 0 = the per-entry compares
    // DUAL_ISSUE: the pick core's row lane (pumice TASK-047 on the FR-FCFS
    // arbiter; memory-controllers MC-014 on mc_cmd_arb_bank). A demand ACT / PRE
    // rides the command word beside a column (cmd2_*_o); the DFI command path
    // puts it on its own phase. dual_issue_en_i is the runtime enable.
    // 0 = single issue, bit-identical.
    parameter bit DUAL_ISSUE     = 1'b0,
    parameter bit RUNTIME_PICK_MODES = 1'b1, // 0 on the FPGA SKU: SCHED_POLICY pick knobs are constants (MC-009 c)
    // Pick core: MC_SCHED_BANK_PICK = mc_cmd_arb_bank, the family core on the
    // per-bank head-record contract (wr/rd_head*_i); MC_SCHED_FRFCFS =
    // mc_cmd_arb_frfcfs, the research core on the per-entry vectors (*_sch_*_i).
    // See common-ip/docs/mc_scheduler_plane_v2.md.
    parameter int SCHED_CORE     = MC_SCHED_BANK_PICK,
    // v2 children composition
    parameter bit HAS_INIT_SEQUENCER = 1'b1,
    parameter bit HAS_MODE_REGISTER  = 1'b1,
    parameter bit HAS_REFRESH_CTRL   = 1'b1,
    parameter bit HAS_PAGE_POLICY    = 1'b1,
    parameter bit PP_TIMEOUT_CLOSE   = 1'b1, // mc_page_policy HAS_TIMEOUT_CLOSE (pumice TASK-059)
    parameter bit PP_TELEMETRY       = 1'b1, // mc_page_policy HAS_TELEMETRY
    parameter int BANK_TW            = 8,    // per-bank timer width (mc_bank_timers TW); 8 = the CSR field width; < 8 is safe for every CSR value (out-of-range guard, ISSUE-010)
    // mc_bank_timers EVT_REG: the per-bank counters load one register after
    // the core's fire strobe (readiness stays exact; mc_bank_timer SET_LAG).
    // On for the pick core, whose fire cone the counters were the widest set
    // of near-failing endpoints of (granite 100 MHz, 2026-10-28). Every
    // controller binds it from its settings file (CFG_BANK_EVT_REG, 1 in all
    // six), so every BANK_PICK build has it on. Off only on the FR-FCFS core.
    parameter bit BANK_EVT_REG       = (SCHED_CORE == MC_SCHED_BANK_PICK),
    parameter bit HAS_STALL_STATS    = 1'b1, // 0 = the stall_*_o counters read 0 (mc_cmd_arb_bank)
    parameter bit DIR_OWNS_ROWS      = 1'b0, // mc_cmd_arb_bank: the bus direction may close the other direction's row
    parameter int DIR_HOLD_IDLE      = 0,    // mc_cmd_arb_bank: hold the direction on a queued head, N idle cycles (0 = off)
    parameter bit HAS_RD_PRIO        = 1'b0, // mc_cmd_arb_bank: build the read-priority direction register (memory-controllers MC-024)
    // mc_cmd_arb_bank (BANK_PICK only): no demand, close every open bank
    // while init_done is low (gabbro TASK-001 runtime restart). Needs the
    // BANK_PICK core and an external, quiescing init sequencer
    // (HAS_INIT_SEQUENCER 0); the plane refuses to elaborate otherwise.
    // Single rank: the close and the quiesce look at rank 0 only.
    parameter bit RESTART_QUIESCE    = 1'b0,
    // RUNTIME_POLICY_KNOBS (scoria TASK-012): the pick cores' behavioural
    // parameters (CLOSE_ON_DRAIN, PREPICK_AP_LAST, AP_*, PRE_EARLY, FR_*,
    // BANK_AP_*, BANK_ROW_FIRE_STALE, DIR_OWNS_ROWS, DIR_HOLD_IDLE,
    // PP_OPEN_DRAIN_ARM) come from knobs_i (CSRs), and the BANK_PICK read
    // priority inputs (sched_rd_prio_en_i / wr_starve / wr_burst) with them.
    // The plane LATCHES them only at a quiescent point (g_knob_latch below).
    // Until the first such point the parameters' values apply (the latch's
    // reset). 0 = bit-identical: knobs_i unread, the parameters as before.
    parameter bit RUNTIME_POLICY_KNOBS = 1'b0,
    // The knob latch's reset of the BANK_PICK read priority (MC-063): enable,
    // write starvation bound (cycles) and write hold cap (columns), the values
    // that apply until the first quiescent point takes sched_rd_prio_en_i /
    // sched_wr_starve_i / sched_wr_burst_i. Read only at RUNTIME_POLICY_KNOBS 1.
    parameter bit RD_PRIO_EN         = 1'b0,
    parameter int WR_STARVE          = 512,
    parameter int WR_BURST           = 128,
    // HAS_STREAK_CAP (memory-controllers MC-037, Micro Architect 2026-12-06):
    // row-hit streak cap with batch fairness by AXI id, for both pick cores.
    // The plane counts consecutive column commands to one (bank, row); when
    // the streak reaches fair_cap_i and live entries of OTHER AXI ids wait,
    // it snapshots the waiting entries (every live entry of another AXI id
    // that is NOT on the streaming row, i.e. one the stream is passing) as a
    // batch and hides every OTHER entry from the
    // core -- the stream, whatever ids it spans, and every later arrival --
    // (FR-FCFS: valid -> pending, so the core still counts them as live
    // same-row demand; BANK_PICK: the head record's vld) until the batch has
    // issued (or 1023 cycles pass), then the stream resumes. A waiting
    // entry is therefore served within fair_cap_i + NUM_ENTRIES columns. Needs rd_push_id_i / wr_push_id_i (the per-slot id
    // is kept beside the slot on mc_row_hit_track's load contract).
    // fair_en_i is the runtime enable. 0 = not built, bit-identical.
    parameter bit HAS_STREAK_CAP     = 1'b0,
    // REC_LOCK (MC-043): the streak cap counts serviced RECORDS; beside it a
    // column backstop also triggers once the streaming (bank, row) has taken
    // STREAK_COL_N columns while other ids wait -- the bound on a starved
    // request's wait whatever the record length. A power of 2, sized above
    // the longest waiter-present same-row column streak of the perf suite
    // (Micro Architect 2026-12-12), so no suite cell triggers it
    parameter int STREAK_COL_N       = 2048,   // suite max 1,540 (MC-043, 2026-12-12)
    // The head-record CAM store (scoria TASK-013). HEAD_EXACT: the store's
    // records are exact (mc_bank_head_records HEAD_EXACT) -- mc_cmd_arb_bank
    // EXACT_REC, and the MC-037 streak block is applied INSIDE the store
    // (the plane exports its block mask, *_sch_blk_o / sch_blk_*_o, and
    // stops masking the records itself).
    // CAM_LOOKUP (pumice TASK-063, was HEAD_HIT_REC): the CAM lookups the pick
    // core consumes, a bit mask over mc_common_pkg MC_LU_* (mc_cmd_arb_bank
    // CAM_LOOKUP), from the store's lookup lanes (wr_lu_i / rd_lu_i). Set it
    // to the store's CAM_LOOKUP. BANK_PICK only; inert on FR-FCFS (its
    // classify already scans the CAM). 0 / '0 = bit-identical.
    parameter bit HEAD_EXACT         = 1'b0,
    parameter logic [MC_LU_N-1:0] CAM_LOOKUP = '0,
    // DIR_ADAPT (pumice TASK-063): mc_cmd_arb_bank's adaptive read / write
    // switch (dry / stalled-past-turnaround / starving / write watermarks),
    // thresholds on the dir_* ports below. BANK_PICK only. 0 = bit-identical.
    parameter bit DIR_ADAPT = 1'b0,
    // REC_LOCK (memory-controllers MC-043, the record store): mc_cmd_arb_bank's
    // record lock on a record store's exact records (their CAMs' per-slot
    // facts on rd/wr_slot_x_i). The streak cap is on under records
    // (ruled Q6): needs HAS_STREAK_CAP, HEAD_EXACT and BANK_PICK, and the
    // fair_en_i / fair_cap_i defaults become on / 32 (ruled NQ3). The
    // streak block's change (trigger / release) breaks the lock.
    // 0 = bit-identical.
    parameter bit REC_LOCK = 1'b0,
    // GATED_ROW (MC-051, aplite): BANK_PICK reads the records' gated bit as
    // "row candidate only" (mc_cmd_arb_bank GATED_ROW). 0 = bit-identical.
    parameter bit GATED_ROW = 1'b0,
    // LANE_AGED (MC-058): the row lane reads the aged set (mc_cmd_arb_bank
    // LANE_AGED). 1 = as before.
    parameter bit LANE_AGED = 1'b1,
    // PRE_COURTESY_AGED (MC-058): mc_cmd_arb_bank PRE_COURTESY_AGED. 1 = as before.
    parameter bit PRE_COURTESY_AGED = 1'b1,
    // DEMAND_PIPE (pumice TASK-063 round 7): the per-entry open-row demand
    // vector (the page policy's idle-timeout veto, FR-FCFS core) takes one
    // more register stage -- per-entry "wants its bank's open row" bits with
    // their bank, then the per-bank OR. The open-row image fanned out to every
    // entry's 13-bit row compare and OR-reduced per bank in one cycle: the
    // pumice 75 MHz board build's worst path (+0.009 ns with the per-id ring,
    // +0.037 without). A two-cycle-old veto is as good as one for an idle
    // timer. 0 = as before, bit-identical.
    parameter bit DEMAND_PIPE = 1'b0,
    parameter bit HAS_CMD_HISTORY    = 1'b0,
    // refresh feature reduction (passed to mc_xddr2_refresh_ctrl)
    parameter bit REF_HAS_POSTPONE    = 1'b1,
    parameter bit REF_HAS_PULLIN      = 1'b1,
    parameter bit REF_HAS_REFPB       = 1'b1,
    parameter bit REF_HAS_DRAIN_BURST = 1'b1,

    parameter int N_LU  = NUM_BANKS,
    parameter int RKW   = (NUM_RANKS > 1) ? $clog2(NUM_RANKS) : 1,
    parameter int NUM_CS = NUM_RANKS,
    parameter int CSW   = (NUM_CS > 1) ? $clog2(NUM_CS) : 1,
    parameter int BKW   = $clog2(NUM_BANKS),
    parameter int PTRW  = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1,
    parameter int IW    = AXI_ID_WIDTH,
    parameter int BGW_EFF = (NUM_BG > 1) ? $clog2(NUM_BG) : 1
) (
    input  logic                      aclk,
    input  logic                      aresetn,

    // ---- config ----
    input  page_policy_e              page_policy_i,
    input  logic                      dual_issue_en_i,   // DUAL_ISSUE runtime enable
    input  logic                      fast_rd_en_i,      // FAST_RD_RELEASE runtime enable
    input  wire logic                 fast_rearm_span_i = 1'b0, // FAST_REARM_SPAN runtime select (BUG-009)
    // RUNTIME_POLICY_KNOBS: the pick cores' policy knobs (unread otherwise)
    input  wire mc_sched_knobs_t      knobs_i = '0,
    // RESTART_QUIESCE runtime enable; hold it stable across a restart (a core
    // latches its CSR at the restart edge). Default on: a RESTART_QUIESCE build
    // that leaves it open behaves as before.
    input  wire logic                 restart_quiesce_en_i = 1'b1,
    // HAS_STREAK_CAP (MC-037): enable, and the row-hit streak cap in column
    // commands (0 = off); the per-slot AXI ids come from the store pushes
    input  wire logic                 fair_en_i  = REC_LOCK,
    input  wire logic [7:0]           fair_cap_i = REC_LOCK ? 8'd32 : 8'd0,
    input  wire logic [IW-1:0]        rd_push_id_i = '0,
    input  wire logic [IW-1:0]        wr_push_id_i = '0,

    // ---- runtime page-policy CSR fields + telemetry ----
    input  logic [1:0]                sched_order_mode_i,
    input  logic [1:0]                sched_row_sel_i,
    input  logic [1:0]                sched_col_sel_i,
    input  logic [1:0]                sched_access_pref_i,
    input  logic [7:0]                sched_wr_high_wm_i,
    input  logic [7:0]                sched_wr_batch_max_i,
    input  logic [7:0]                sched_wr_low_wm_i,
    // read-priority direction register (mc_cmd_arb_bank HAS_RD_PRIO builds; MC-024)
    input  logic                      sched_rd_prio_en_i,
    input  logic [11:0]               sched_wr_starve_i,
    input  logic [7:0]                sched_wr_burst_i,
    input  logic [1:0]                sched_prio_sub_i,
    input  logic                      sched_qos_en_i,
    input  logic [2:0]                page_mode_i,
    input  logic [7:0]                page_tr_init_i,

    // page-policy pass-through (used when HAS_PAGE_POLICY=0)
    input  logic                      ap_mode_en_i,
    input  logic [NUM_BANKS-1:0]      ap_close_i,
    input  logic                      timeout_pre_req_i,
    input  logic [BKW-1:0]            timeout_pre_bank_i,

    // stall-cause attribution from the arbiter
    output logic [31:0]               stall_bp_o,
    output logic [31:0]               stall_refresh_o,
    output logic [31:0]               stall_turnaround_o,
    output logic [31:0]               stall_tccd_o,
    output logic [31:0]               stall_actlimit_o,
    output logic [31:0]               stall_banktimer_o,
    output logic [31:0]               stall_noreq_o,
    output logic [31:0]               stall_zq_o,

    // page-policy telemetry (from the page_policy child)
    output logic [31:0]               stat_page_hit_o,
    output logic [31:0]               stat_row_hit_o [NUM_BANKS],
    output logic [31:0]               stat_page_miss_o,
    output logic [31:0]               stat_page_empty_o,
    output logic [31:0]               stat_act_o,
    output logic [31:0]               stat_pre_o,
    output logic [31:0]               stat_ref_o,
    output logic [31:0]               stat_ref_busy_o,

    // ---- runtime timing CSRs ----
    input  memtype_e                  memtype_i,
    input  logic [7:0]                t_rcd_i,
    input  logic [7:0]                t_rp_i,
    // the tRP the bank timers' auto-precharge self-close reloads, per column
    // path (granite TIMINGS_RP_AP, memory-controllers MC-020 decision 2); a
    // core without the fields ties both to t_rp_i
    input  logic [7:0]                t_rp_ap_rd_i,
    input  logic [7:0]                t_rp_ap_wr_i,
    input  logic [7:0]                t_ras_i,
    input  logic [7:0]                t_rc_i,
    input  logic [7:0]                t_wr_i,
    input  logic [7:0]                t_rtp_i,
    input  logic [7:0]                t_faw_i,
    input  logic [7:0]                t_rrd_i,
    input  logic [7:0]                t_wtr_i,
    input  logic [7:0]                t_rtw_i,
    input  logic [7:0]                t_ccd_i,
    // L/S pair CSRs (tied off in wrappers when NUM_BG == 1)
    input  logic [7:0]                t_ccd_l_i,
    input  logic [7:0]                t_ccd_s_i,
    input  logic [7:0]                t_rrd_l_i,
    input  logic [7:0]                t_rrd_s_i,

    // ---- init sequencer timing / MR CSRs ----
    input  logic [15:0]               t_init_wait_i,
    input  logic [15:0]               t_dll_wait_i,
    input  logic [7:0]                t_mrd_wait_i,
    input  logic [7:0]                t_rp_wait_i,
    input  logic [7:0]                t_rfc_wait_i,
    input  logic [15:0]               mr0_i,
    input  logic [15:0]               mr1_i,
    input  logic [15:0]               mr2_i,
    input  logic [15:0]               mr3_i,
    input  logic                      init_restart_i,

    // init-sequencer pass-through (used when HAS_INIT_SEQUENCER=0)
    input  logic                      init_done_i,
    input  logic                      init_cmd_valid_i,
    input  dram_op_e                  init_cmd_op_i,
    input  logic [BKW-1:0]            init_cmd_bank_i,
    input  logic [ROW_WIDTH-1:0]      init_cmd_row_i,

    output logic                      dfi_init_start_o,
    input  logic                      dfi_init_complete_i,
    output logic                      init_done_o,

    output logic [3:0]                cl_o,
    output logic [3:0]                cwl_o,
    output logic [3:0]                bl_o,

    // ---- refresh CSRs ----
    input  logic [15:0]               t_refi_i,
    input  logic                      refi_reload_i,
    input  logic [15:0]               t_rfc_i,
    input  logic [3:0]                refresh_burst_i,
    input  logic [3:0]                ref_postpone_i,
    input  logic [3:0]                ref_pullin_i,
    input  logic [1:0]                ref_mode_i,
    input  logic [15:0]               ref_trefi_pb_i,
    input  logic [7:0]                ref_trfc_pb_i,

    // refresh pass-through (used when HAS_REFRESH_CTRL=0)
    input  logic                      refresh_req_i,
    input  logic                      refresh_drain_i,
    input  logic                      refresh_kind_i,
    input  logic [BKW-1:0]            refresh_bank_i,
    output logic                      refresh_grant_o,

    // ---- ZQ calibration (from wrapper's zq source; present when HAS_ZQ=1) ----
    input  logic                      zq_req_i,
    output logic                      zq_grant_o,
    input  logic [15:0]               t_zqcs_i,

    // ---- generic maintenance-class commands (from training plane) ----
    input  logic                      maint_req_i,
    output logic                      maint_grant_o,
    input  dram_op_e                  maint_op_i,
    input  logic [BKW-1:0]            maint_bank_i,
    input  logic [ROW_WIDTH-1:0]      maint_row_i,
    input  logic [COL_WIDTH-1:0]      maint_col_i,
    input  logic [MAINT_EXTRA_WIDTH-1:0] maint_extra_i,
    input  logic                      maint_busy_i,
    input  logic                      maint_hold_i,   // no command at all, REF included (BANK_PICK; ISSUE-023)

    // ---- CAM per-entry vectors (external) ----
    input  logic [NUM_ENTRIES-1:0]              wr_sch_valid_i,
    input  logic [NUM_ENTRIES*BKW-1:0]          wr_sch_bank_i,
    input  logic [NUM_ENTRIES*ROW_WIDTH-1:0]    wr_sch_row_i,
    input  logic [NUM_ENTRIES*COL_WIDTH-1:0]    wr_sch_col_i,
    input  logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  wr_sch_older_i,
    input  logic [NUM_ENTRIES-1:0]              wr_sch_pend_i,   // allocated, data not landed (FRFCFS close-on-drain; the records carry it for BANK_PICK)
    input  logic [NUM_ENTRIES-1:0]              wr_sch_age_exceed_i,
    input  logic [NUM_ENTRIES*4-1:0]            wr_sch_qos_i,
    input  logic [15:0]                         wr_sch_head_rel_i,
    input  logic                                wr_commit_ready_i,
    // the accept condition itself for the BANK_PICK core (registers only,
    // no commit_valid term)
    input  logic                                wr_commit_ready_now_i,
    output logic                                wr_commit_valid_o,
    output logic [PTRW-1:0]                     wr_commit_slot_o,

    input  logic [NUM_ENTRIES-1:0]              rd_sch_valid_i,
    input  logic [NUM_ENTRIES*BKW-1:0]          rd_sch_bank_i,
    input  logic [NUM_ENTRIES*ROW_WIDTH-1:0]    rd_sch_row_i,
    input  logic [NUM_ENTRIES*COL_WIDTH-1:0]    rd_sch_col_i,
    input  logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  rd_sch_older_i,
    input  logic [NUM_ENTRIES-1:0]              rd_sch_pend_i,
    input  logic [NUM_ENTRIES-1:0]              rd_sch_age_exceed_i,
    // REC_LOCK (MC-043 age gate): the record has been in the store at least
    // the build's FAIR_OLD_AGE cycles (the CAMs' registered flags). Default
    // all ones = no gate
    input  wire logic [NUM_ENTRIES-1:0]         rd_sch_old_i = '1,
    input  wire logic [NUM_ENTRIES-1:0]         wr_sch_old_i = '1,
    input  logic [NUM_ENTRIES*4-1:0]            rd_sch_qos_i,
    input  logic [15:0]                         rd_sch_head_rel_i,
    // ROW_HIT_HELD: the store's push fields (bank / row of an AR / AW
    // allocation), one cycle before the slot is visible. Unused otherwise.
    input  wire logic [BKW-1:0]                      rd_push_bank_i = '0,
    input  wire logic [ROW_WIDTH-1:0]                rd_push_row_i  = '0,
    input  wire logic [BKW-1:0]                      wr_push_bank_i = '0,
    input  wire logic [ROW_WIDTH-1:0]                wr_push_row_i  = '0,

    // ---- per-bank head records (storage -> scheduler contract; consumed by
    // the BANK_PICK core, ignored by FRFCFS) ---------------------------------
    input  mc_head_rec_t [NUM_BANKS-1:0]        wr_head_i,
    input  mc_head_rec_t [NUM_BANKS-1:0]        wr_head2_i,
    input  mc_head_rec_t [NUM_BANKS-1:0]        rd_head_i,
    input  mc_head_rec_t [NUM_BANKS-1:0]        rd_head2_i,
    // CAM_LOOKUP: the store's lookup lanes (unread for an unbuilt kind)
    input  wire mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] wr_lu_i = '0,
    input  wire mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] rd_lu_i = '0,
    // DIR_ADAPT: the runtime switch policy (CSRs; unread otherwise)
    input  wire logic                           dir_adapt_en_i = 1'b0,
    input  wire logic [5:0]                     dir_wr_hi_i    = '0,
    input  wire logic [5:0]                     dir_wr_lo_i    = '0,
    input  wire logic [7:0]                     dir_idle_i     = '0,
    input  wire logic [11:0]                    dir_starve_i   = '0,
    input  wire logic [3:0]                     dir_close_i    = '0,
    input  wire logic                           dir_close_excl_i = 1'b0,
    // REC_LOCK: the record CAMs' per-slot facts (flops; mc_common_pkg
    // MC_HX_*: left > 1, left > 2, the read same-id gate; writes tie COLOK 1);
    // unread otherwise
    input  wire logic [NUM_ENTRIES-1:0][MC_HX_W-1:0] rd_slot_x_i = '0,
    input  wire logic [NUM_ENTRIES-1:0][MC_HX_W-1:0] wr_slot_x_i = '0,
    // HAS_STREAK_CAP: the block mask for a HEAD_EXACT store (registers: the
    // blocked entries and "a batch is active"), and "the mask changes at the
    // next edge" (trigger / release); all 0 without the cap
    output logic [NUM_ENTRIES-1:0]              wr_sch_blk_o,
    output logic [NUM_ENTRIES-1:0]              rd_sch_blk_o,
    output logic                                sch_blk_act_o,
    output logic                                sch_blk_chg_o,
    // REC_LOCK (MC-043 B2): the banks whose head records must resync at the
    // block change (sch_blk_chg_o): a bank whose live entries keep their
    // block bit keeps its records. Always holds the streaming bank (the
    // record lock's break relies on its resync). All ones otherwise
    output logic [NUM_BANKS-1:0]                sch_blk_chg_rd_bank_o,
    output logic [NUM_BANKS-1:0]                sch_blk_chg_wr_bank_o,
    // REC_LOCK (MC-043 B1): per bank, a request for the bank's open row waits
    // at the record insert (mc_store_cam ins_hold_o, registered)
    input  wire logic [NUM_BANKS-1:0]           ins_hold_i = '0,
    input  logic                                rd_issue_ready_i,
    output logic                                rd_issue_valid_o,
    output logic [PTRW-1:0]                     rd_issue_slot_o,
    output logic [NUM_ENTRIES-1:0]              rd_opening_o,    // REC_LOCK (MC-043): the BANK_PICK core's rows-being-opened
    // the column candidate's coordinates (BANK_PICK only, registers; see
    // mc_cmd_arb_bank). The FRFCFS core never pairs with the FIFO store: tied 0.
    output logic                                wr_commit_cand_o,
    output logic                                rd_issue_cand_o,
    output logic [$clog2(NUM_BANKS)-1:0]        cand_bank_o,
    output logic                                cand_second_o,

    // ---- read-return busy from DFI plane (BANK_PICK core: REF stays out of
    // an open read-return window) ----
    input  logic                                rd_ret_busy_i,

    // ---- output command stream (to DFI plane) ----
    output logic                      cmd_valid_o,
    input  logic                      cmd_ready_i,
    output dram_op_e                  cmd_op_o,
    output logic [RKW-1:0]            cmd_rank_o,
    output logic [BKW-1:0]            cmd_bank_o,
    output logic [BGW_EFF-1:0]        cmd_bg_o,
    output logic [ROW_WIDTH-1:0]      cmd_row_o,
    output logic [COL_WIDTH-1:0]      cmd_col_o,
    output logic                      cmd_ap_o,
    output logic [MAINT_EXTRA_WIDTH-1:0] cmd_extra_o,
    // DUAL_ISSUE row lane, valid with cmd_valid_o (constant 0 without it). The
    // word carries a row command beside -- or, cmd_op_o == OP_NOP, instead of
    // -- the main command; always to another bank than cmd_bank_o.
    output logic                      cmd2_act_o,
    output logic                      cmd2_pre_o,
    output logic [BKW-1:0]            cmd2_bank_o,
    output logic [ROW_WIDTH-1:0]      cmd2_row_o,

    // registered bank-state image (for rock page_policy / history checkers)
    output logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_row_active_o,
    output logic [NUM_RANKS-1:0][NUM_BANKS-1:0][ROW_WIDTH-1:0]  bank_open_row_o,

    output logic                      busy_o,

    // Pre-FIFO command accept (arbiter-side).
    output logic                      cmd_accept_o,
    output dram_op_e                  cmd_accept_op_o,
    // The fired command at the pick, with its bank / row and the row lane
    // (mc_perf_counters' row outcome; MC-042). Unconnected = pruned.
    output mc_pick_evt_t              pick_evt_o,

    // Debug taps for mc_monlite (unconnected = pruned)
    output logic                      dbg_dir_flip_o,      // MC_BANK_PICK only; 0 on FRFCFS
    output logic                      dbg_dir_o,
    output logic [1:0]                dbg_dir_cause_o,
    output logic [7:0]                dbg_dir_batch_o,
    output logic [3:0]                dbg_ref_pending_o,   // refresh backlog (HAS_REFRESH_CTRL; else 0)
    output logic                      dbg_accept_to_pre_o  // the accepted command is a page-timeout PRE
);

    // Both pick cores quiesce (mc_cmd_arb_bank since gabbro TASK-001,
    // mc_cmd_arb_frfcfs since scoria TASK-012 / memory-controllers MC-041).
    generate if (RESTART_QUIESCE && (HAS_INIT_SEQUENCER || (NUM_RANKS != 1))) begin : g_bad_restart_quiesce
        $error({"mc_scheduler_plane: RESTART_QUIESCE needs ",
                "HAS_INIT_SEQUENCER = 0 (an external quiescing sequencer) and one rank"});
    end endgenerate

    generate if (REC_LOCK && !((SCHED_CORE == MC_SCHED_BANK_PICK) && HEAD_EXACT && HAS_STREAK_CAP)) begin : g_bad_rec_lock
        $error("mc_scheduler_plane: REC_LOCK needs the BANK_PICK core, HEAD_EXACT and HAS_STREAK_CAP");
    end endgenerate
    logic w_rec_lock_brk;   // REC_LOCK: the streak block changes at the next edge
    logic [NUM_BANKS-1:0] w_drn_hold;   // REC_LOCK B1: close-on-drain holds (to the BANK_PICK core)

    // ---- RUNTIME_POLICY_KNOBS / HAS_STREAK_CAP nets (logic before the cores) ----
    mc_sched_knobs_t              w_knobs;        // the latched knobs (RUNTIME_POLICY_KNOBS)
    logic                         w_rd_prio_en;   // BANK_PICK read priority, effective
    logic [11:0]                  w_wr_starve;
    logic [7:0]                   w_wr_burst;
    // the store vectors / head records as the pick core sees them
    logic [NUM_ENTRIES-1:0]       c_rd_sch_valid, c_rd_sch_pend, c_wr_sch_valid, c_wr_sch_pend;
    mc_head_rec_t [NUM_BANKS-1:0] c_wr_head, c_wr_head2, c_rd_head, c_rd_head2;
    mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] c_wr_lu, c_rd_lu;   // the lookup lanes after the streak block

    // ---- internal nets ----
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 w_bank_act_ready_la;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 w_bank_rdwr_ready_la;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 w_bank_pre_ready_la;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 w_bank_act_ready;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 w_bank_rdwr_ready;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 w_bank_pre_ready;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 w_bank_row_active;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0][ROW_WIDTH-1:0]  w_bank_open_row;

    logic [NUM_RANKS-1:0] w_tfaw_ok, w_trrd_ok;
    logic w_twtr_ok, w_trtw_ok, w_tccd_ok;
    logic w_tccd_l_ok, w_tccd_s_ok, w_trrd_l_ok, w_trrd_s_ok;

    logic evt_act, evt_rd, evt_wr, evt_pre, evt_ap;
    logic [RKW-1:0] evt_rank; logic [BKW-1:0] evt_bank; logic [ROW_WIDTH-1:0] evt_row;

    // arbiter -> cmd FIFO
    logic          a_cmd_valid, a_cmd_ready;
    logic          a_cmd_to_pre;   // the fired PRE is the policy's timeout close (BUG-030)
    dram_op_e      a_cmd_op;
    logic [RKW-1:0] a_cmd_rank; logic [BKW-1:0] a_cmd_bank;
    logic [BGW_EFF-1:0] a_cmd_bg;
    logic [ROW_WIDTH-1:0] a_cmd_row; logic [COL_WIDTH-1:0] a_cmd_col; logic a_cmd_ap;
    logic [MAINT_EXTRA_WIDTH-1:0] a_cmd_extra;
    // DUAL_ISSUE row lane, fired this cycle (arbiter row2_*)
    logic                 a2_act, a2_pre;
    logic [BKW-1:0]       a2_bank;
    logic [ROW_WIDTH-1:0] a2_row;

    // ======================================================================
    // v2 children: init / mode-register / refresh / page-policy
    // ======================================================================
    logic                       init_done;
    logic                       init_cmd_valid; dram_op_e init_cmd_op;
    logic [BKW-1:0]             init_cmd_bank; logic [ROW_WIDTH-1:0] init_cmd_row;
    logic                       mr_seq_we; logic [4:0] mr_seq_index; logic [15:0] mr_seq_data;

    logic                       refresh_req, refresh_drain, refresh_grant;
    logic                       w_refresh_kind;
    logic [BKW-1:0]             w_refresh_bank;
    assign refresh_grant_o = refresh_grant;

    logic                       w_pp_ap_en;
    logic [NUM_BANKS-1:0]       w_pp_ap_close;
    logic                       w_pp_ap_conflict;
    logic [NUM_BANKS-1:0]       w_pp_drain_ok;   // page policy -> FRFCFS close-on-drain permission (TASK-044)
    logic                       w_pp_to_req;
    logic [BKW-1:0]             w_pp_to_bank;

    logic                       w_refpb_en;
    assign w_refpb_en = (ref_mode_i == 2'd2) && (memtype_i == MEMTYPE_LPDDR2);

    // demand (refresh postpone / page-policy telemetry): from whichever
    // storage view this core consumes
    logic                       w_demand;
    // Per-bank "a queued column wants this bank's OPEN row" (pumice BUG-0XX,
    // 2026-10-22): the page policy's idle-timeout close treated a row as idle
    // whenever no command had reached the bank for tr_init cycles, with no
    // view of the window. With four or more threads one bank apart, every
    // bank is "idle" for three bursts between visits, every bank is expired
    // almost always, and the arbiter's lowest-priority PRE closed, in each
    // free slot, a row whose next burst was already queued: one ACT per
    // eight columns on every family, 307 / 354 MB/s instead of 554 / 553 at
    // four threads on FR-FCFS (BANK_PICK hid it only by leaving no free
    // slot). The policy now treats queued demand for the open row as
    // activity and refuses to name such a bank. Both storage views feed it:
    // the records carry the head's hit against the registered row image;
    // the flat vectors are compared here against the same image.
    logic [NUM_BANKS-1:0]       w_open_row_demand;
    // ROW_HIT_HELD (memory-controllers MC-033 cut 1): the per-slot row hit,
    // held. hit = against the registered image (the arbiter's classify),
    // hit_next = against the live image (the demand vector below).
    localparam bit ROW_HIT_HELD_EFF = ROW_HIT_HELD && (SCHED_CORE != MC_SCHED_BANK_PICK);
    logic [NUM_ENTRIES-1:0] w_rd_hit, w_wr_hit, w_rd_hit_next, w_wr_hit_next;
    generate if (ROW_HIT_HELD_EFF) begin : g_hit_track
        mc_row_hit_track #(
            .NUM_ENTRIES (NUM_ENTRIES),
            .NUM_BANKS   (NUM_BANKS),
            .ROW_WIDTH   (ROW_WIDTH)
        ) u_hit_track (
            .aclk              (aclk),
            .aresetn           (aresetn),
            .bank_row_active_i (w_bank_row_active[0]),
            .bank_open_row_i   (w_bank_open_row[0]),
            .rd_load_i         (rd_sch_valid_i),
            .rd_bank_i         (rd_sch_bank_i),
            .rd_row_i          (rd_sch_row_i),
            .rd_push_bank_i    (rd_push_bank_i),
            .rd_push_row_i     (rd_push_row_i),
            .rd_hit_o          (w_rd_hit),
            .rd_hit_next_o     (w_rd_hit_next),
            .wr_load_i         (wr_sch_pend_i | wr_sch_valid_i),
            .wr_bank_i         (wr_sch_bank_i),
            .wr_row_i          (wr_sch_row_i),
            .wr_push_bank_i    (wr_push_bank_i),
            .wr_push_row_i     (wr_push_row_i),
            .wr_hit_o          (w_wr_hit),
            .wr_hit_next_o     (w_wr_hit_next)
        );
    end else begin : g_no_hit_track
        assign w_rd_hit = '0;  assign w_rd_hit_next = '0;
        assign w_wr_hit = '0;  assign w_wr_hit_next = '0;
    end endgenerate
    // REGISTERED before it reaches the policy: on FR-FCFS this is 2 x
    // NUM_ENTRIES row compares OR-reduced per bank, and the policy's close
    // request feeds the arbiter's pick comb (its timeout branch). Live, that
    // cone cost the 75 MHz board build its floor (-0.277 ns, 15 endpoints);
    // a one-cycle-old veto is fine for an idle timer.
    logic [NUM_BANKS-1:0]       r_open_row_demand;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_open_row_demand <= '0;
        else                        r_open_row_demand <= w_open_row_demand;
    )
    generate if (SCHED_CORE == MC_SCHED_BANK_PICK) begin : g_demand_rec
        always_comb begin
            w_demand = 1'b0;
            for (int b = 0; b < NUM_BANKS; b++) begin
                if (wr_head_i[b].vld || rd_head_i[b].vld) w_demand = 1'b1;
                w_open_row_demand[b] = (wr_head_i[b].vld && wr_head_i[b].hit)
                                    || (rd_head_i[b].vld && rd_head_i[b].hit);
            end
        end
    end else begin : g_demand_vec
        assign w_demand = |rd_sch_valid_i || |wr_sch_valid_i;
        // per entry: this entry's column wants its bank's open row
        logic [NUM_ENTRIES-1:0] w_rd_edem, w_wr_edem;
        always_comb begin
            for (int e = 0; e < NUM_ENTRIES; e++) begin
                automatic logic [BKW-1:0]       rb = rd_sch_bank_i[e*BKW +: BKW];
                automatic logic [BKW-1:0]       wb = wr_sch_bank_i[e*BKW +: BKW];
                automatic logic [ROW_WIDTH-1:0] rr = rd_sch_row_i[e*ROW_WIDTH +: ROW_WIDTH];
                automatic logic [ROW_WIDTH-1:0] wrw = wr_sch_row_i[e*ROW_WIDTH +: ROW_WIDTH];
                w_rd_edem[e] = rd_sch_valid_i[e] && (ROW_HIT_HELD_EFF ? w_rd_hit_next[e]
                        : (w_bank_row_active[0][rb] && (rr == w_bank_open_row[0][rb])));
                w_wr_edem[e] = (wr_sch_valid_i[e] || wr_sch_pend_i[e]) && (ROW_HIT_HELD_EFF ? w_wr_hit_next[e]
                        : (w_bank_row_active[0][wb] && (wrw == w_bank_open_row[0][wb])));
            end
        end
        if (DEMAND_PIPE) begin : g_demand_pipe
            logic [NUM_ENTRIES-1:0]     r_rd_edem, r_wr_edem;
            logic [NUM_ENTRIES*BKW-1:0] r_rd_ebank, r_wr_ebank;
            `ALWAYS_FF_RST(aclk, aresetn,
                if (`RST_ASSERTED(aresetn)) begin
                    r_rd_edem <= '0; r_wr_edem <= '0; r_rd_ebank <= '0; r_wr_ebank <= '0;
                end else begin
                    r_rd_edem <= w_rd_edem; r_wr_edem <= w_wr_edem;
                    r_rd_ebank <= rd_sch_bank_i; r_wr_ebank <= wr_sch_bank_i;
                end
            )
            always_comb begin
                w_open_row_demand = '0;
                for (int e = 0; e < NUM_ENTRIES; e++) begin
                    if (r_rd_edem[e]) w_open_row_demand[r_rd_ebank[e*BKW +: BKW]] = 1'b1;
                    if (r_wr_edem[e]) w_open_row_demand[r_wr_ebank[e*BKW +: BKW]] = 1'b1;
                end
            end
        end else begin : g_demand_direct
        always_comb begin
            w_open_row_demand = '0;
            for (int e = 0; e < NUM_ENTRIES; e++) begin
                automatic logic [BKW-1:0]       rb = rd_sch_bank_i[e*BKW +: BKW];
                automatic logic [BKW-1:0]       wb = wr_sch_bank_i[e*BKW +: BKW];
                automatic logic [ROW_WIDTH-1:0] rr = rd_sch_row_i[e*ROW_WIDTH +: ROW_WIDTH];
                automatic logic [ROW_WIDTH-1:0] wrw = wr_sch_row_i[e*ROW_WIDTH +: ROW_WIDTH];
                if (rd_sch_valid_i[e] && (ROW_HIT_HELD_EFF ? w_rd_hit_next[e]
                        : (w_bank_row_active[0][rb] && (rr == w_bank_open_row[0][rb]))))
                    w_open_row_demand[rb] = 1'b1;
                // TASK-045: a write allocated at AW whose data has not landed
                // (pend) is demand for its row as much as a landed one -- the
                // columns arrive at the W rate. Counting only sch_valid left
                // every bank "idle" for the beats between a generator's bursts
                // at eight threads, the 2-cycle timer closed it, and the next
                // column paid an ACT (+ the PRE slot): 761 ACTs per 16 384
                // incremental columns on FR-FCFS against 523 on BANK_PICK,
                // 539 vs 557 MB/s (perf proxy, 2026-10-23).
                if ((wr_sch_valid_i[e] || wr_sch_pend_i[e]) && (ROW_HIT_HELD_EFF ? w_wr_hit_next[e]
                        : (w_bank_row_active[0][wb] && (wrw == w_bank_open_row[0][wb]))))
                    w_open_row_demand[wb] = 1'b1;
            end
        end
            wire _unused_edem = &{1'b0, w_rd_edem, w_wr_edem};
        end
    end endgenerate

    generate
        if (HAS_INIT_SEQUENCER) begin : g_init
            mc_xddr2_init_sequencer #(
                .NUM_BANKS(NUM_BANKS),
                .ROW_WIDTH(ROW_WIDTH)
            ) u_init (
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
                // Legacy internal-init path: tie the LPDDR2 MR OP data to the
                // JEDEC defaults the old hardcoded localparams carried
                // (8'h23/8'h01/8'h02). The xDDR2-generation products run
                // HAS_INIT_SEQUENCER=0 and take CSR-backed values through
                // mc_init_plane instead.
                .lp_mr1_op_i        (8'h23),
                .lp_mr2_op_i        (8'h01),
                .lp_mr3_op_i        (8'h02),
                .init_restart_i     (init_restart_i),
                .dfi_init_start_o   (dfi_init_start_o),
                .dfi_init_complete_i(dfi_init_complete_i),
                .mr_seq_we_o        (mr_seq_we),
                .mr_seq_index_o     (mr_seq_index),
                .mr_seq_data_o      (mr_seq_data),
                .init_cmd_valid_o   (init_cmd_valid),
                .init_cmd_op_o      (init_cmd_op),
                .init_cmd_bank_o    (init_cmd_bank),
                .init_cmd_row_o     (init_cmd_row),
                .zqcl_req_o         (),
                .zqcl_grant_i       (1'b0),
                .init_busy_o        (),
                .init_done_o        (init_done),
                .init_state_o       ()
            );
        end else begin : g_no_init
            assign dfi_init_start_o = 1'b0;
            assign init_done        = init_done_i;
            assign init_cmd_valid   = init_cmd_valid_i;
            assign init_cmd_op      = init_cmd_op_i;
            assign init_cmd_bank    = init_cmd_bank_i;
            assign init_cmd_row     = init_cmd_row_i;
            assign mr_seq_we        = 1'b0;
            assign mr_seq_index     = 5'd0;
            assign mr_seq_data      = 16'd0;
            wire _unused_init = &{1'b0, dfi_init_complete_i, t_init_wait_i, t_dll_wait_i,
                                  t_mrd_wait_i, t_rp_wait_i, t_rfc_wait_i,
                                  mr0_i, mr1_i, mr2_i, mr3_i, init_restart_i};
        end
    endgenerate

    generate
        if (HAS_MODE_REGISTER) begin : g_mode_reg
            mc_xddr2_mode_register #(
                .NUM_RANKS(NUM_RANKS)
            ) u_mode_reg (
                .mc_clk        (aclk),
                .mc_rst_n      (aresetn),
                .memtype_i     (memtype_i),
                .mr_we_i       (mr_seq_we),
                .mr_index_i    (mr_seq_index),
                .mr_data_i     (mr_seq_data),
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
                .odt_o         ()
            );
        end else begin : g_no_mode_reg
            assign cl_o  = 4'd0;
            assign cwl_o = 4'd0;
            assign bl_o  = 4'd0;
        end
    endgenerate

    generate
        if (HAS_REFRESH_CTRL) begin : g_refresh
            mc_xddr2_refresh_ctrl #(
                .NUM_BANKS        (NUM_BANKS),
                .HAS_POSTPONE     (REF_HAS_POSTPONE),
                .HAS_PULLIN       (REF_HAS_PULLIN),
                .HAS_REFPB        (REF_HAS_REFPB),
                .HAS_DRAIN_BURST  (REF_HAS_DRAIN_BURST)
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
                .refresh_req_o   (refresh_req),
                .refresh_grant_i (refresh_grant),
                // The kind of the command being GRANTED: both cores pulse
                // refresh_grant in the cycle they push the REF/REFpb into the
                // command FIFO, so it is the push-side op. (The FIFO-head op
                // was used here before; at the push cycle the head is an older
                // command or empty, so the REFpb rotor mirror only advanced
                // by luck of the FIFO contents -- it never did on mc_cmd_arb_bank,
                // and the controller then precharged the wrong bank ahead of
                // every device refresh: pumice refpb read back zeros.)
                .grant_was_pb_i  (a_cmd_op == OP_REFPB),
                .pending_refreshes_o   (dbg_ref_pending_o),
                .refresh_drain_active_o(refresh_drain),
                .refresh_kind_o        (w_refresh_kind),
                .refresh_bank_o        (w_refresh_bank),
                .obs_refi_cnt_o        (),
                .obs_drain_remaining_o (),
                .obs_bank_rotor_o      (),
                .obs_grants_total_o    (),
                .obs_pullin_credit_o   ()
            );
        end else begin : g_no_refresh
            assign refresh_req    = refresh_req_i;
            assign refresh_drain  = refresh_drain_i;
            assign w_refresh_kind = refresh_kind_i;
            assign w_refresh_bank = refresh_bank_i;
            assign dbg_ref_pending_o = '0;
            wire _unused_ref = &{1'b0, t_refi_i, refi_reload_i, refresh_burst_i,
                                 ref_postpone_i, ref_pullin_i, ref_mode_i,
                                 ref_trefi_pb_i, ref_trfc_pb_i};
        end
    endgenerate

    generate
        if (HAS_PAGE_POLICY) begin : g_page_policy
            mc_page_policy #(
                .NUM_RANKS(NUM_RANKS),
                .NUM_BANKS(NUM_BANKS),
                .ROW_WIDTH(ROW_WIDTH),
                .HAS_TIMEOUT_CLOSE(PP_TIMEOUT_CLOSE),
                .HAS_TELEMETRY    (PP_TELEMETRY),
                .OPEN_DRAIN_ARM   (PP_OPEN_DRAIN_ARM),
                .RUNTIME_OPEN_DRAIN_ARM(RUNTIME_POLICY_KNOBS),
                // the bank-pick core's command row is a slot lookup at the end
                // of its fire cone: the predictor reads it a cycle late (the
                // parameter's note); the FR-FCFS core is unchanged
                .PRED_CMD_REG     (SCHED_CORE == MC_SCHED_BANK_PICK)
            ) u_page_policy (
                .aclk              (aclk),
                .aresetn           (aresetn),
                .policy_mode_i     (page_mode_i),
                .open_drain_arm_i  (w_knobs.pp_open_drain_arm),
                .tr_init_i         (page_tr_init_i),
                // FIRE side, not the command FIFO's read side: the bank image
                // the policy compares against updates when a core fires into
                // the FIFO, and the FIFO's occupancy put each command in front
                // of the policy an arbitrary number of cycles later -- by
                // which time the row image had dropped and the expired flag
                // was cleared, so every timeout close classified as a
                // conflict and the idle timer re-warmed late (BUG-030).
                .cmd_valid_i       (a_cmd_valid && a_cmd_ready),
                .cmd_op_i          (a_cmd_op),
                .cmd_bank_i        (a_cmd_bank),
                .cmd_row_i         (a_cmd_row),
                .cmd_ap_i          (a_cmd_ap),
                .pre_is_timeout_i  (a_cmd_to_pre),
                .cmd2_act_i        (a2_act),
                .cmd2_pre_i        (a2_pre),
                .cmd2_bank_i       (a2_bank),
                .cmd2_row_i        (a2_row),
                .bank_row_active_i (w_bank_row_active[0]),
                .bank_open_row_i   (w_bank_open_row[0]),
                .ap_mode_en_o      (w_pp_ap_en),
                .ap_close_o        (w_pp_ap_close),
                .ap_conflict_only_o(w_pp_ap_conflict),
                .timeout_pre_req_o (w_pp_to_req),
                .timeout_pre_bank_o(w_pp_to_bank),
                .drain_close_ok_o  (w_pp_drain_ok),
                .stat_page_hit_o   (stat_page_hit_o),
                .stat_row_hit_o    (stat_row_hit_o),
                .stat_page_miss_o  (stat_page_miss_o),
                .stat_page_empty_o (stat_page_empty_o),
                .stat_act_o        (stat_act_o),
                .stat_pre_o        (stat_pre_o),
                .stat_ref_o        (stat_ref_o),
                .demand_i          (w_demand),
                .open_row_demand_i (r_open_row_demand),
                .stat_ref_busy_o   (stat_ref_busy_o)
            );
        end else begin : g_no_page_policy
            assign w_pp_ap_en     = ap_mode_en_i;
            assign w_pp_ap_close  = ap_close_i;
            assign w_pp_ap_conflict = 1'b0;
            assign w_pp_to_req    = timeout_pre_req_i;
            assign w_pp_to_bank   = timeout_pre_bank_i;
            assign w_pp_drain_ok  = {NUM_BANKS{1'b1}};   // external policy: close-on-drain ungated, as before
            assign stat_page_hit_o   = '0;
            assign stat_row_hit_o    = '{default: '0};
            assign stat_page_miss_o  = '0;
            assign stat_page_empty_o = '0;
            assign stat_act_o        = '0;
            assign stat_pre_o        = '0;
            assign stat_ref_o        = '0;
            assign stat_ref_busy_o   = '0;
            wire _unused_pp = &{1'b0, page_mode_i, page_tr_init_i};
        end
    endgenerate

    assign init_done_o = init_done;

    // ======================================================================
    // Common scheduler-plane core.
    // ======================================================================
    // Pumice maps its single-bit MRR training flag onto maint_extra[0];
    // wider MAINT_EXTRA_WIDTH (andesite v4) passes through full width.
    localparam int MEW = (MAINT_EXTRA_WIDTH > 0) ? MAINT_EXTRA_WIDTH : 1;
    logic w_maint_grant;
    logic [MEW-1:0] w_maint_extra_in;
    logic [MEW-1:0] w_maint_extra_out;
    assign w_maint_extra_in = (MAINT_EXTRA_WIDTH > 0) ? MEW'(maint_extra_i) : '0;

    // ======================================================================
    // mc_bank_timers — per-bank safe timers (open-page).
    // ======================================================================
    // Lookahead depth = the pick core's decode-to-fire depth: 2 for
    // mc_cmd_arb_bank (decode -> winner -> fire), 4 for the FRFCFS pipe (its LA
    // sweep saturated at 3; see the pumice CLAUDE.md). The AP-aware term is
    // what lets mc_cmd_arb_bank request the ACT exactly tRP after an RDA/WRA
    // self-close; the research core keeps the original conservative la.
    localparam int BANK_LA_EFF = (SCHED_CORE == MC_SCHED_BANK_PICK) ? 2 : 4;
    mc_bank_timers #(
        .NUM_RANKS (NUM_RANKS),
        .NUM_BANKS (NUM_BANKS),
        .ROW_WIDTH (ROW_WIDTH),
        .BANK_LA   (BANK_LA_EFF),
        .BANK_LA_AP(SCHED_CORE == MC_SCHED_BANK_PICK),
        .TW        (BANK_TW),
        .EVT_REG   (BANK_EVT_REG)
    ) u_bank_timers (
        .aclk             (aclk),
        .aresetn          (aresetn),
        .t_rcd_i          (t_rcd_i),
        .t_rp_i           (t_rp_i),
        .t_ras_i          (t_ras_i),
        .t_rc_i           (t_rc_i),
        .t_wr_i           (t_wr_i),
        .t_rtp_i          (t_rtp_i),
        .t_rp_ap_rd_i     (t_rp_ap_rd_i),
        .t_rp_ap_wr_i     (t_rp_ap_wr_i),
        .evt_act_i        (evt_act),
        .evt_rd_i         (evt_rd),
        .evt_wr_i         (evt_wr),
        .evt_pre_i        (evt_pre),
        .evt_ap_i         (evt_ap),
        .evt_rank_i       (evt_rank),
        .evt_bank_i       (evt_bank),
        .evt_row_i        (evt_row),
        .evt2_act_i       (a2_act),
        .evt2_pre_i       (a2_pre),
        .evt2_bank_i      (a2_bank),
        .evt2_row_i       (a2_row),
        .bank_act_ready_la_o (w_bank_act_ready_la),
        .bank_rdwr_ready_la_o(w_bank_rdwr_ready_la),
        .bank_pre_ready_la_o (w_bank_pre_ready_la),
        .bank_act_ready_o (w_bank_act_ready),
        .bank_rdwr_ready_o(w_bank_rdwr_ready),
        .bank_pre_ready_o (w_bank_pre_ready),
        .bank_row_active_o(w_bank_row_active),
        .bank_open_row_o  (w_bank_open_row),
        .bank_state_o     (),
        .obs_act_cnt_nz_o (),
        .obs_preblk_nz_o  (),
        .obs_ras_nz_o     (),
        .obs_ap_pending_o ()
    );

    // ======================================================================
    // mc_global_timers — tFAW/tRRD (per-rank), tWTR/tRTW/tCCD (global),
    // plus optional L/S pair windows (per-(rank,group) ACT, per-group column).
    // ======================================================================
    localparam bit HAS_LS_PAIRS = (NUM_BG > 1);
    // ---- the BANK_PICK bank-group stand-in (MC-063; ISSUE-030: kept, by ruling) ----
    // BANK_PICK enforces one tCCD and one tRRD and has no bank-group view:
    // with bank groups built, give the plane the same-group (_L) value when
    // that is the larger, so no column / ACT pair is closer than JEDEC allows.
    // NUM_BG 1 or the FR-FCFS core: w_t_ccd / w_t_rrd are t_ccd_i / t_rrd_i.
    localparam bit BP_BG_STANDIN = (SCHED_CORE == MC_SCHED_BANK_PICK) && (NUM_BG > 1);
    logic [7:0] w_t_ccd, w_t_rrd;
    assign w_t_ccd = (BP_BG_STANDIN && (t_ccd_l_i > t_ccd_i)) ? t_ccd_l_i : t_ccd_i;
    assign w_t_rrd = (BP_BG_STANDIN && (t_rrd_l_i > t_rrd_i)) ? t_rrd_l_i : t_rrd_i;
    logic [BGW_EFF-1:0] w_evt_bg;
    assign w_evt_bg = HAS_LS_PAIRS ? evt_bank[BKW-1 -: BGW_EFF] : '0;

    mc_global_timers #(
        .NUM_RANKS  (NUM_RANKS),
        .NUM_BANKS  (NUM_BANKS),
        .NUM_BG     (NUM_BG),
        .BGW        (BGW_EFF),
        .HAS_LS_PAIRS(HAS_LS_PAIRS)
    ) u_global_timers (
        .mc_clk          (aclk),
        .mc_rst_n        (aresetn),
        .t_faw_i         (t_faw_i),
        .t_rrd_i         (w_t_rrd),
        .t_wtr_global_i  (t_wtr_i),
        .t_rtw_i         (t_rtw_i),
        .t_ccd_i         (w_t_ccd),
        .t_ccd_l_i       (t_ccd_l_i),
        .t_ccd_s_i       (t_ccd_s_i),
        .t_rrd_l_i       (t_rrd_l_i),
        .t_rrd_s_i       (t_rrd_s_i),
        // a lane-2 ACT never fires beside a main-lane ACT, and it is rank 0
        .evt_act_i       (evt_act || a2_act),
        .evt_act_rank_i  (a2_act ? RKW'(0) : evt_rank),
        .evt_act_bg_i    (w_evt_bg),
        .evt_rd_i        (evt_rd),
        .evt_wr_i        (evt_wr),
        .evt_col_bg_i    (w_evt_bg),
        .cand_rank_i     ('0),
        .cand_bg_i       (a_cmd_bg),
        .tfaw_window_ok_o(w_tfaw_ok),
        .trrd_window_ok_o(w_trrd_ok),
        .twtr_global_ok_o(w_twtr_ok),
        .trtw_window_ok_o(w_trtw_ok),
        .tccd_window_ok_o(w_tccd_ok),
        .tccd_l_window_ok_o(w_tccd_l_ok),
        .tccd_s_window_ok_o(w_tccd_s_ok),
        .trrd_l_window_ok_o(w_trrd_l_ok),
        .trrd_s_window_ok_o(w_trrd_s_ok),
        .obs_faw_nz_o    (),
        .obs_trrd_nz_o   (),
        .obs_twtr_nz_o   (),
        .obs_trtw_nz_o   (),
        .obs_tccd_nz_o   ()
    );

    // ======================================================================
    // Pick core: MC_SCHED_BANK_PICK = mc_cmd_arb_bank on the head records (the
    // family core); MC_SCHED_FRFCFS = mc_cmd_arb_frfcfs on the per-entry
    // vectors (research). Both drive the plane outputs directly (exactly one
    // branch elaborates).
    // ======================================================================
    // rd_ret_busy_i originates in the DFI plane's dfi_clk domain; synchronize
    // to aclk before gating the per-bank core's refresh grant.
    logic r_rd_ret_busy_sync0, r_rd_ret_busy_sync1;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_rd_ret_busy_sync0 <= 1'b0;
            r_rd_ret_busy_sync1 <= 1'b0;
        end else begin
            r_rd_ret_busy_sync0 <= rd_ret_busy_i;
            r_rd_ret_busy_sync1 <= r_rd_ret_busy_sync0;
        end
    )

    // ======================================================================
    // RUNTIME_POLICY_KNOBS: the knob latch (scoria TASK-012)
    // ======================================================================
    // knobs_i and the read-priority inputs are taken only at a quiescent
    // point. Every knob changes what the core may PICK and how its fire stage
    // HOLDS what it picked; a knob turned off under a command picked with it
    // on can lose a hold the pick relied on (REF_EARLY's fire-stage tRFC
    // check, CLOSE_ON_DRAIN's ACT hold behind an AP).
    //
    // The rule (BUG-023). A cycle is busy when either store direction has an
    // entry valid or pending, or the core offers a command that is not
    // periodic maintenance, or the row lane fires. KNOB_QUIET consecutive
    // cycles that are not busy fill the quiet count; any busy cycle restarts
    // it. With no demand and no such command for KNOB_QUIET cycles nothing
    // is in the pick pipe and every row-close window an 8-bit timer CSR can
    // program (tWR / tRTP + tRP_AP, at most 510) has run out.
    //
    // Periodic maintenance is a REF, a REFPB or a ZQCS offered by the core.
    // It neither restarts the quiet count nor stops it: a refresh comes every
    // tREFI whether or not there is traffic, and when it restarted the count
    // a refresh interval of KNOB_QUIET cycles or less meant the latch never
    // took (the register read back the new value and the scheduler ran the
    // old one). Counting through it is safe because a full count says there
    // has been no demand, so the refresh is the only thing in the pick pipe,
    // and the take waits that command out: it is blocked in every cycle the
    // command is offered and, from the cycle it is accepted, for the
    // command's own window, counted here as the core counts it, in aclk
    // cycles from the same input (t_rfc_i behind a REF or a REFPB, the
    // all-bank value, which is the longer of the two; t_zqcs_i behind a
    // ZQCS). The core's tRFC / tZQCS counter is therefore zero at the take,
    // and so is every hold that reads it.
    //
    // What is left for a write to be taken: one cycle outside a refresh or
    // ZQCS window after KNOB_QUIET demand-free cycles, at any refresh
    // interval. Reset = the parameters' values.
    localparam int KNOB_QUIET = 512;
    generate if (RUNTIME_POLICY_KNOBS) begin : g_knob_latch
        localparam mc_sched_knobs_t KNOB_RST = '{
            close_on_drain:    CLOSE_ON_DRAIN,
            prepick_ap_last:   PREPICK_AP_LAST,
            ap_next_row_early: AP_NEXT_ROW_EARLY,
            ap_guard_same_row: AP_GUARD_SAME_ROW,
            pre_early:         PRE_EARLY,
            ap_on_conflict:    AP_ON_CONFLICT,
            ap_drain_open:     FR_AP_DRAIN_OPEN,
            anre_lane:         FR_ANRE_LANE,
            ref_early:         FR_REF_EARLY,
            pre_hold_hit:      FR_PRE_HOLD_HIT,
            rd_prio:           FR_RD_PRIO,
            rd_prio_wr_starve: 12'(FR_WR_STARVE),
            rd_prio_wr_burst:  8'(FR_WR_BURST),
            rd_prio_idle:      8'(FR_DIR_IDLE),
            ap_drain_armed:    BANK_AP_DRAIN_ARMED,
            ap_sibling_hold:   BANK_AP_SIBLING_HOLD,
            row_fire_stale:    BANK_ROW_FIRE_STALE,
            dir_owns_rows:     DIR_OWNS_ROWS,
            dir_hold_idle:     8'(DIR_HOLD_IDLE),
            pp_open_drain_arm: PP_OPEN_DRAIN_ARM};
        localparam int QW = $clog2(KNOB_QUIET) + 1;
        logic [QW-1:0]   r_quiet;
        mc_sched_knobs_t r_knobs;
        logic            r_rp_en;
        logic [11:0]     r_rp_starve;
        logic [7:0]      r_rp_burst;
        logic [15:0]     r_maint_hold;   // cycles left of the last REF / ZQCS window
        logic            w_maint, w_busy, w_take;
        // periodic maintenance offered by the core (accepted or not)
        assign w_maint = a_cmd_valid && ((a_cmd_op == OP_REF) || (a_cmd_op == OP_REFPB)
                                         || (a_cmd_op == OP_ZQCS));
        assign w_busy = (|rd_sch_valid_i) || (|rd_sch_pend_i) || (|wr_sch_valid_i)
                     || (|wr_sch_pend_i) || (a_cmd_valid && !w_maint) || a2_act || a2_pre;
        assign w_take = !w_busy && !w_maint && (r_quiet == QW'(KNOB_QUIET))
                     && (r_maint_hold == 16'd0);
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                r_quiet      <= '0;
                r_maint_hold <= '0;
                r_knobs      <= KNOB_RST;
                r_rp_en      <= RD_PRIO_EN;
                r_rp_starve  <= 12'(WR_STARVE);
                r_rp_burst   <= 8'(WR_BURST);
            end else begin
                if (w_busy)                            r_quiet <= '0;
                else if (r_quiet != QW'(KNOB_QUIET))   r_quiet <= r_quiet + 1'b1;
                // the accepted command's window, as the core loads its own counter
                if (w_maint && a_cmd_ready)
                    r_maint_hold <= (a_cmd_op == OP_ZQCS) ? t_zqcs_i : t_rfc_i;
                else if (r_maint_hold != 16'd0)
                    r_maint_hold <= r_maint_hold - 16'd1;
                if (w_take) begin
                    r_knobs     <= knobs_i;
                    r_rp_en     <= sched_rd_prio_en_i;
                    r_rp_starve <= sched_wr_starve_i;
                    r_rp_burst  <= sched_wr_burst_i;
                end
            end
        )
        assign w_knobs      = r_knobs;
        assign w_rd_prio_en = r_rp_en;
        assign w_wr_starve  = r_rp_starve;
        assign w_wr_burst   = r_rp_burst;
    end else begin : g_knob_params
        assign w_knobs      = '0;   // unread by the cores at RUNTIME_POLICY_KNOBS 0
        assign w_rd_prio_en = sched_rd_prio_en_i;
        assign w_wr_starve  = sched_wr_starve_i;
        assign w_wr_burst   = sched_wr_burst_i;
        wire _unused_knobs = &{1'b0, knobs_i, RD_PRIO_EN, 12'(WR_STARVE), 8'(WR_BURST)};
    end endgenerate

    // ======================================================================
    // HAS_STREAK_CAP: row-hit streak cap + batch fairness by AXI id (MC-037)
    // ======================================================================
    generate if (HAS_STREAK_CAP) begin : g_streak_cap
        // -- the AXI id beside each slot: loaded the cycle the slot becomes
        //    visible, from the push of the cycle before (mc_row_hit_track's
        //    store contract: rd load = valid, wr load = valid | pending)
        logic [IW-1:0]          r_rd_pid, r_wr_pid;
        logic [NUM_ENTRIES-1:0] r_rd_ld_q, r_wr_ld_q, w_rd_ld, w_wr_ld;
        logic [IW-1:0]          r_rd_id [NUM_ENTRIES];
        logic [IW-1:0]          r_wr_id [NUM_ENTRIES];
        logic [IW-1:0]          w_rd_id [NUM_ENTRIES];
        logic [IW-1:0]          w_wr_id [NUM_ENTRIES];
        assign w_rd_ld = rd_sch_valid_i;
        assign w_wr_ld = wr_sch_valid_i | wr_sch_pend_i;
        always_comb begin
            for (int e = 0; e < NUM_ENTRIES; e++) begin
                w_rd_id[e] = (w_rd_ld[e] && !r_rd_ld_q[e]) ? r_rd_pid : r_rd_id[e];
                w_wr_id[e] = (w_wr_ld[e] && !r_wr_ld_q[e]) ? r_wr_pid : r_wr_id[e];
            end
        end
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                r_rd_pid <= '0; r_wr_pid <= '0; r_rd_ld_q <= '0; r_wr_ld_q <= '0;
                for (int e = 0; e < NUM_ENTRIES; e++) begin
                    r_rd_id[e] <= '0; r_wr_id[e] <= '0;
                end
            end else begin
                r_rd_pid <= rd_push_id_i; r_wr_pid <= wr_push_id_i;
                r_rd_ld_q <= w_rd_ld;     r_wr_ld_q <= w_wr_ld;
                for (int e = 0; e < NUM_ENTRIES; e++) begin
                    r_rd_id[e] <= w_rd_id[e]; r_wr_id[e] <= w_wr_id[e];
                end
            end
        )

        // -- the column commands the core hands the store
        logic                 w_rd_fire, w_wr_fire, w_fire;
        logic [PTRW-1:0]      w_fslot;
        logic [BKW-1:0]       w_fbank;
        logic [ROW_WIDTH-1:0] w_frow;
        logic [IW-1:0]        w_fid;
        assign w_rd_fire = rd_issue_valid_o && rd_issue_ready_i;
        assign w_wr_fire = wr_commit_valid_o
                        && ((SCHED_CORE == MC_SCHED_BANK_PICK) ? wr_commit_ready_now_i
                                                               : wr_commit_ready_i);
        // REC_LOCK (MC-043 timing round 1): the streak counts a REGISTERED
        // copy of the fire (fire, direction, slot), one cycle later: the
        // slot-indexed bank / row / id lookups and the row compare left the
        // fire cone. The fired record's fields are still in the CAM that
        // cycle (a read slot retires at the fire edge and is offered again at
        // the earliest two edges later; a write slot stays to its drain).
        // The cap then sees each column one cycle late. 0 = as before.
        logic                 r_ff_vld, r_ff_rd;
        // REC_LOCK (MC-043, Micro Architect: "count it differently"): the
        // registered fire was its record's LAST burst (the slot's MORE flop,
        // indexed by the registered winner slot; the fire only enables)
        logic                 r_ff_last;
        logic [PTRW-1:0]      r_ff_slot;
        logic                 w_st_fire, w_st_rd;
        logic [PTRW-1:0]      w_st_slot;
        assign w_fire    = w_rd_fire || w_wr_fire;
        if (REC_LOCK) begin : g_ff_reg
            `ALWAYS_FF_RST(aclk, aresetn,
                if (`RST_ASSERTED(aresetn)) begin
                    r_ff_vld <= 1'b0; r_ff_rd <= 1'b0; r_ff_slot <= '0;
                    r_ff_last <= 1'b0;
                end else begin
                    r_ff_vld  <= w_fire;
                    r_ff_rd   <= w_rd_fire;
                    r_ff_slot <= w_rd_fire ? rd_issue_slot_o : wr_commit_slot_o;
                    r_ff_last <= w_rd_fire ? !rd_slot_x_i[rd_issue_slot_o][MC_HX_MORE]
                                           : !wr_slot_x_i[wr_commit_slot_o][MC_HX_MORE];
                end
            )
            assign w_st_fire = r_ff_vld;
            assign w_st_rd   = r_ff_rd;
            assign w_st_slot = r_ff_slot;
        end else begin : g_ff_now
            assign r_ff_vld  = 1'b0; assign r_ff_rd = 1'b0; assign r_ff_slot = '0;
            assign r_ff_last = 1'b0;
            assign w_st_fire = w_fire;
            assign w_st_rd   = w_rd_fire;
            assign w_st_slot = w_rd_fire ? rd_issue_slot_o : wr_commit_slot_o;
        end
        always_comb begin
            w_fslot = w_st_slot;
            if (w_st_rd) begin
                w_fbank = rd_sch_bank_i[w_fslot*BKW +: BKW];
                w_frow  = rd_sch_row_i[w_fslot*ROW_WIDTH +: ROW_WIDTH];
                w_fid   = REC_LOCK ? r_rd_id[w_fslot] : w_rd_id[w_fslot];
            end else begin
                w_fbank = wr_sch_bank_i[w_fslot*BKW +: BKW];
                w_frow  = wr_sch_row_i[w_fslot*ROW_WIDTH +: ROW_WIDTH];
                w_fid   = REC_LOCK ? r_wr_id[w_fslot] : w_wr_id[w_fslot];
            end
        end

        // -- the streak, the batch, the block
        logic                   r_lvld, r_act;
        logic [BKW-1:0]         r_lbank;
        logic [ROW_WIDTH-1:0]   r_lrow;
        logic [IW-1:0]          r_sid;
        logic [7:0]             r_streak;
        // REC_LOCK: the column backstop's count (saturates at STREAK_COL_N)
        localparam int SCW = $clog2(STREAK_COL_N) + 1;
        logic [SCW-1:0]         r_cstreak;
        logic                   w_cstreak_hit;
        assign w_cstreak_hit = REC_LOCK && r_cstreak[SCW-1];   // >= STREAK_COL_N (a power of 2)
        logic [9:0]             r_esc;
        logic [NUM_ENTRIES-1:0] r_bat_rd, r_bat_wr, w_oth_rd, w_oth_wr, w_rd_blk, w_wr_blk;
        logic                   w_en, w_trig, w_done;
        assign w_en = fair_en_i && (fair_cap_i != 8'd0);
        always_comb begin
            for (int e = 0; e < NUM_ENTRIES; e++) begin
                // WAITING: another id's entry the stream is passing -- not on
                // the streaming (bank, row), whose entries the stream serves
                // REC_LOCK (MC-043 review finding 1): a same-id-gated read
                // record is no batch member. It cannot issue a column until
                // the older record of its id retires, and that one may sit
                // on the streaming row (outside the batch, so blocked): the
                // batch could then end only on FAIR_ESCAPE. The record's
                // COLOK is the CAM's flop; constant 1 without REC_LOCK.
                w_oth_rd[e] = rd_sch_valid_i[e] && (w_rd_id[e] != r_sid)
                           && (!REC_LOCK || rd_slot_x_i[e][MC_HX_COLOK])
                           && !((rd_sch_bank_i[e*BKW +: BKW] == r_lbank)
                                && (rd_sch_row_i[e*ROW_WIDTH +: ROW_WIDTH] == r_lrow));
                w_oth_wr[e] = wr_sch_valid_i[e] && (w_wr_id[e] != r_sid)
                           && !((wr_sch_bank_i[e*BKW +: BKW] == r_lbank)
                                && (wr_sch_row_i[e*ROW_WIDTH +: ROW_WIDTH] == r_lrow));
            end
        end
        // during a batch only the batch is schedulable: the stream (whatever
        // ids it spans) and every later arrival wait. REC_LOCK (MC-043
        // timing round 2): the mask is its own register, loaded with the
        // value r_act && !r_bat takes after the edge (cycle-exact with the
        // form below), so the head records' early rank starts at a flop.
        if (REC_LOCK) begin : g_blk_reg
            logic [NUM_ENTRIES-1:0] r_rd_blk, r_wr_blk;
            `ALWAYS_FF_RST(aclk, aresetn,
                if (`RST_ASSERTED(aresetn)) begin
                    r_rd_blk <= '0; r_wr_blk <= '0;
                end else if (w_done) begin
                    r_rd_blk <= '0; r_wr_blk <= '0;
                end else if (w_trig) begin
                    r_rd_blk <= ~w_oth_rd; r_wr_blk <= ~w_oth_wr;
                end else if (r_act) begin
                    r_rd_blk <= ~(r_bat_rd & rd_sch_valid_i);
                    r_wr_blk <= ~(r_bat_wr & wr_sch_valid_i);
                end
            )
            assign w_rd_blk = r_rd_blk;
            assign w_wr_blk = r_wr_blk;
        end else begin : g_blk_now
            assign w_rd_blk = {NUM_ENTRIES{r_act}} & ~r_bat_rd;
            assign w_wr_blk = {NUM_ENTRIES{r_act}} & ~r_bat_wr;
        end
        // REC_LOCK (MC-043 age gate, Micro Architect 2026-12-12): the record
        // streak at the cap triggers only once a waiting other-id record has
        // been in the store FAIR_OLD_AGE cycles (rd/wr_sch_old_i, registered);
        // the column backstop triggers on any waiter, as the starvation bound
        assign w_trig = w_en && !r_act && r_lvld
                     && ((REC_LOCK ? ((r_streak >= fair_cap_i)
                                      && ((|(w_oth_rd & rd_sch_old_i)) || (|(w_oth_wr & wr_sch_old_i))))
                                   : (r_streak >= fair_cap_i))
                         || w_cstreak_hit)
                     && ((|w_oth_rd) || (|w_oth_wr));
        // REC_LOCK (MC-043 B2): a batch member firing its LAST column this
        // cycle counts as gone, so the batch ends at that column's edge
        // instead of the edge after (the dead cycle with every record
        // blocked). The members' masks and the last flags are flops; the
        // fire only selects (w_bat_rd_nf / w_bat_rd_f).
        logic [NUM_ENTRIES-1:0] w_lpop_rd, w_lpop_wr;
        always_comb begin
            w_lpop_rd = '0; w_lpop_wr = '0;
            if (REC_LOCK) begin
                for (int e = 0; e < NUM_ENTRIES; e++) begin
                    w_lpop_rd[e] = w_rd_fire && (rd_issue_slot_o  == PTRW'(e)) && !rd_slot_x_i[e][MC_HX_MORE];
                    w_lpop_wr[e] = w_wr_fire && (wr_commit_slot_o == PTRW'(e)) && !wr_slot_x_i[e][MC_HX_MORE];
                end
            end
        end
        assign w_done = r_act && (!w_en || (r_esc == 10'h3FF)   // FAIR_ESCAPE: a batch never holds the stream longer

                                  || (((r_bat_rd & rd_sch_valid_i & ~w_lpop_rd) == '0)
                                      && ((r_bat_wr & wr_sch_valid_i & ~w_lpop_wr) == '0)));
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                r_lvld <= 1'b0; r_act <= 1'b0; r_lbank <= '0; r_lrow <= '0;
                r_sid <= '0; r_streak <= '0; r_esc <= '0; r_cstreak <= '0;
                r_bat_rd <= '0; r_bat_wr <= '0;
            end else begin
                // the batch members: loaded at the trigger, thinned while the
                // batch runs. Read only while r_act, so under REC_LOCK their
                // update takes no w_done term (MC-043 Phase B timing: w_done
                // carries the live fire -- B2, a member's LAST column counts
                // as gone -- and as the members' clock enable it was the
                // routed worst path, fire -> w_lpop -> w_done -> r_bat_rd CE,
                // 13 levels). trig and done never coincide (trig needs !r_act);
                // after done r_act is 0 until the next trigger reloads them,
                // so no cycle of behaviour changes. Without REC_LOCK: as before.
                if (REC_LOCK || !w_done) begin
                    if (w_trig) begin
                        r_bat_rd <= w_oth_rd;
                        r_bat_wr <= w_oth_wr;
                    end else if (r_act) begin
                        r_bat_rd <= r_bat_rd & rd_sch_valid_i;
                        r_bat_wr <= r_bat_wr & wr_sch_valid_i;
                    end
                end
                if (w_done) begin
                    r_act    <= 1'b0;
                    r_streak <= 8'd0;
                    r_cstreak <= '0;
                    r_lvld   <= 1'b0;
                end else if (w_trig) begin
                    r_act    <= 1'b1;
                    r_esc    <= '0;
                end else begin
                    if (r_act) begin
                        r_esc    <= r_esc + 10'd1;
                    end
                    if (w_st_fire) begin
                        if (r_lvld && (w_fbank == r_lbank) && (w_frow == r_lrow)) begin
                            // REC_LOCK: the streak counts serviced RECORDS (the
                            // streaming row's completed transactions), so the
                            // cap means "N same-row transactions in a row" and a
                            // record build triggers where a per-burst store
                            // would; otherwise one per column, as before
                            if ((!REC_LOCK || r_ff_last) && (r_streak != 8'hFF)) r_streak <= r_streak + 8'd1;
                            if (REC_LOCK && !r_cstreak[SCW-1]) r_cstreak <= r_cstreak + SCW'(1);
                        end else begin
                            r_streak <= (!REC_LOCK || r_ff_last) ? 8'd1 : 8'd0;
                            r_cstreak <= REC_LOCK ? SCW'(1) : '0;
                        end
                        r_lvld  <= 1'b1;
                        if (!REC_LOCK) begin
                            r_lbank <= w_fbank;
                            r_lrow  <= w_frow;
                            if (!r_act) r_sid <= w_fid;
                        end
                    end
                end
                // REC_LOCK (MC-043 Phase B timing): the streaming (bank, row,
                // id) load takes no w_done term (the live fire, as for r_bat):
                // in a w_done cycle r_lvld clears, so the loaded values are
                // unread until the next fire reloads them, and r_sid does not
                // load while r_act. The trigger cycle still skips the load.
                if (REC_LOCK && w_st_fire && !w_trig) begin
                    r_lbank <= w_fbank;
                    r_lrow  <= w_frow;
                    if (!r_act) r_sid <= w_fid;
                end
            end
        )

        // -- what the core sees: a blocked entry is live but not schedulable
        assign c_rd_sch_valid = rd_sch_valid_i & ~w_rd_blk;
        assign c_rd_sch_pend  = rd_sch_pend_i  | (rd_sch_valid_i & w_rd_blk);
        assign c_wr_sch_valid = wr_sch_valid_i & ~w_wr_blk;
        assign c_wr_sch_pend  = wr_sch_pend_i  | (wr_sch_valid_i & w_wr_blk);
        // the mask, for a store that applies it itself (HEAD_EXACT)
        assign wr_sch_blk_o  = w_wr_blk;
        assign rd_sch_blk_o  = w_rd_blk;
        assign sch_blk_act_o = r_act;
        // REC_LOCK (MC-043 B2): a trigger resyncs its banks in the store (it
        // is formed from flops); a release does NOT resync at all: w_done
        // carries the fire (the early end above), which must not reach the
        // head records, and a release only ADDS candidates. For the one cycle
        // after the release edge the released banks' records are a subset
        // (formed under the old mask, the just-unblocked entries missing):
        // every record shown is still issuable; a close-on-drain on a stale
        // behind_empty is held by B1's registered r_blk_live_bank, still set
        // that cycle; the batch's blocked stream record is not shown, and the
        // registered lock break lands that cycle. (A blank at the pick core's
        // input, rt3, put a gate in front of every pick path: routed -0.015.)
        assign sch_blk_chg_o = REC_LOCK ? w_trig : (w_trig || w_done);
        // REC_LOCK (MC-043 B2): the banks a block change touches. A release
        // (w_done) unblocks every blocked live entry: their banks. A trigger
        // blocks every live entry outside the batch (~w_oth): their banks.
        // Both from flops; the late w_done only selects. Plus the streaming
        // bank (r_lbank: the locked record's), whose resync ends the lock.
        // B1: the banks holding a blocked live record (registered).
        logic [NUM_BANKS-1:0] w_cb_rd_rel, w_cb_wr_rel, w_cb_rd_trg, w_cb_wr_trg, w_blk_live_bank;
        logic [NUM_BANKS-1:0] r_blk_live_bank;
        always_comb begin
            w_cb_rd_rel = '0; w_cb_wr_rel = '0; w_cb_rd_trg = '0; w_cb_wr_trg = '0;
            for (int e = 0; e < NUM_ENTRIES; e++) begin
                automatic logic rl = rd_sch_valid_i[e];
                automatic logic wl = wr_sch_valid_i[e] || wr_sch_pend_i[e];
                automatic int rb = int'(rd_sch_bank_i[e*BKW +: BKW]);
                automatic int wb = int'(wr_sch_bank_i[e*BKW +: BKW]);
                if (rl && w_rd_blk[e])  w_cb_rd_rel[rb] = 1'b1;
                if (wl && w_wr_blk[e])  w_cb_wr_rel[wb] = 1'b1;
                if (rl && !w_oth_rd[e]) w_cb_rd_trg[rb] = 1'b1;
                if (wl && !w_oth_wr[e]) w_cb_wr_trg[wb] = 1'b1;
            end
            w_blk_live_bank = w_cb_rd_rel | w_cb_wr_rel;
        end
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) r_blk_live_bank <= '0;
            else                        r_blk_live_bank <= REC_LOCK ? w_blk_live_bank : '0;
        )
        assign sch_blk_chg_rd_bank_o = !REC_LOCK ? '1 : (w_cb_rd_trg | (NUM_BANKS'(1) << r_lbank));
        assign sch_blk_chg_wr_bank_o = !REC_LOCK ? '1 : (w_cb_wr_trg | (NUM_BANKS'(1) << r_lbank));

        assign w_drn_hold = REC_LOCK ? (r_blk_live_bank | ins_hold_i) : '0;
        // REC_LOCK: the record lock's break is the block change REGISTERED
        // (MC-043 timing round 1): the trigger's id / bank / row compares
        // ran on into the pick core's decode. One cycle late is harmless:
        // at the block change's edge every head record resyncs (shows vld 0
        // for a cycle, sch_blk_chg_o), so a locked pair has no candidate and
        // its record's more / gate read 0, which ends the lock by itself; the
        // break only has to hold it off the cycle after. (Registering the
        // trigger itself was measured instead: the batch then starts a cycle
        // late, which cost test_pumice_core_perf_paging_sweep's 100 % write
        // stream a 21-cycle W stall at the 1-bank -> 8-bank turn.)
        if (REC_LOCK) begin : g_brk_reg
            logic r_brk;
            `ALWAYS_FF_RST(aclk, aresetn,
                if (`RST_ASSERTED(aresetn)) r_brk <= 1'b0;
                else                        r_brk <= w_trig || w_done;
            )
            assign w_rec_lock_brk = r_brk;
        end else begin : g_brk_now
            assign w_rec_lock_brk = w_trig || w_done;
        end
        // the block on the records the BANK_PICK core reads: heads AND the
        // lookup lanes (memory-controllers BUG-009 follow-up: the lanes went
        // through unmasked, so on a lagged store a blocked entry could win as
        // the lane's row-hit candidate). HEAD_EXACT: the store already left
        // the blocked entries out, so nothing is applied here.
        mc_sched_blk_mask #(
            .NUM_BANKS(NUM_BANKS), .NUM_ENTRIES(NUM_ENTRIES), .APPLY(!HEAD_EXACT)
        ) u_blk_mask (
            .wr_blk_i  (w_wr_blk),    .rd_blk_i   (w_rd_blk),
            .wr_head_i (wr_head_i),   .wr_head2_i (wr_head2_i),
            .rd_head_i (rd_head_i),   .rd_head2_i (rd_head2_i),
            .wr_lu_i   (wr_lu_i),     .rd_lu_i    (rd_lu_i),
            .wr_head_o (c_wr_head),   .wr_head2_o (c_wr_head2),
            .rd_head_o (c_rd_head),   .rd_head2_o (c_rd_head2),
            .wr_lu_o   (c_wr_lu),     .rd_lu_o    (c_rd_lu)
        );
    end else begin : g_no_streak_cap
        assign c_rd_sch_valid = rd_sch_valid_i;
        assign c_rd_sch_pend  = rd_sch_pend_i;
        assign c_wr_sch_valid = wr_sch_valid_i;
        assign c_wr_sch_pend  = wr_sch_pend_i;
        assign c_wr_head  = wr_head_i;  assign c_wr_head2 = wr_head2_i;
        assign c_rd_head  = rd_head_i;  assign c_rd_head2 = rd_head2_i;
        assign c_wr_lu    = wr_lu_i;    assign c_rd_lu    = rd_lu_i;
        assign wr_sch_blk_o  = '0;
        assign rd_sch_blk_o  = '0;
        assign sch_blk_act_o = 1'b0;
        assign sch_blk_chg_o = 1'b0;
        assign sch_blk_chg_rd_bank_o = '1;
        assign sch_blk_chg_wr_bank_o = '1;
        assign w_drn_hold = REC_LOCK ? ins_hold_i : '0;
        assign w_rec_lock_brk = 1'b0;
        wire _unused_fair = &{1'b0, fair_en_i, fair_cap_i, rd_push_id_i, wr_push_id_i};
    end endgenerate

    generate if (SCHED_CORE == MC_SCHED_BANK_PICK) begin : g_bank_pick
        mc_cmd_arb_bank #(
            .NUM_RANKS   (NUM_RANKS),
            .NUM_BANKS   (NUM_BANKS),
            .ROW_WIDTH   (ROW_WIDTH),
            .COL_WIDTH   (COL_WIDTH),
            .NUM_ENTRIES (NUM_ENTRIES),
            .HAS_ZQ      (HAS_ZQ),
            .AP_DRAIN_ARMED(BANK_AP_DRAIN_ARMED),
            .DRAIN_CLOSE_ARMED(BANK_DRAIN_CLOSE_ARMED),
            .AP_SIBLING_HOLD(BANK_AP_SIBLING_HOLD),
            .ROW_FIRE_STALE(BANK_ROW_FIRE_STALE),
            .CLOSE_ON_DRAIN(CLOSE_ON_DRAIN),
            .MAINT_EXTRA_WIDTH(MAINT_EXTRA_WIDTH),
            .LA          (BANK_LA_EFF),
            .HAS_STALL_STATS(HAS_STALL_STATS),
            .DIR_OWNS_ROWS(DIR_OWNS_ROWS),
            .DIR_HOLD_IDLE(DIR_HOLD_IDLE),
            .HAS_RD_PRIO (HAS_RD_PRIO),
            .DUAL_ISSUE  (DUAL_ISSUE),
            .RESTART_QUIESCE(RESTART_QUIESCE),
            .RUNTIME_POLICY_KNOBS(RUNTIME_POLICY_KNOBS),
            .EXACT_REC   (HEAD_EXACT || GATED_ROW),   // GATED_ROW stores are exact (the archived mc_dir_fifo_store)
            .CAM_LOOKUP  (CAM_LOOKUP),
            .DIR_ADAPT   (DIR_ADAPT),
            .REC_LOCK    (REC_LOCK),
            .GATED_ROW   (GATED_ROW),
            .LANE_AGED   (LANE_AGED),
            .PRE_COURTESY_AGED(PRE_COURTESY_AGED)
        ) u_bank_pick (
            .aclk               (aclk),
            .aresetn            (aresetn),
            .page_policy_i      (page_policy_i),
            .dual_issue_en_i    (dual_issue_en_i),
            .knobs_i            (w_knobs),
            .restart_quiesce_en_i(restart_quiesce_en_i),
            .ap_mode_en_i       (w_pp_ap_en),
            .ap_close_i         (w_pp_ap_close),
            .ap_conflict_only_i (w_pp_ap_conflict),
            .drain_close_ok_i   (w_pp_drain_ok),
            .drain_hold_i       (w_drn_hold),
            .timeout_pre_req_i  (w_pp_to_req),
            .timeout_pre_bank_i (w_pp_to_bank),
            .wr_head_i          (c_wr_head),
            .wr_head2_i         (c_wr_head2),
            .rd_head_i          (c_rd_head),
            .rd_head2_i         (c_rd_head2),
            .wr_lu_i            (c_wr_lu),
            .rd_lu_i            (c_rd_lu),
            .dir_adapt_en_i     (dir_adapt_en_i),
            .dir_wr_hi_i        (dir_wr_hi_i),
            .dir_wr_lo_i        (dir_wr_lo_i),
            .dir_idle_i         (dir_idle_i),
            .dir_starve_i       (dir_starve_i),
            .dir_close_i        (dir_close_i),
            .dir_close_excl_i   (dir_close_excl_i),
            .dir_t_rtw_i        (t_rtw_i),
            .dir_t_wtr_i        (t_wtr_i),
            .rd_slot_x_i        (rd_slot_x_i),
            .wr_slot_x_i        (wr_slot_x_i),
            .rec_lock_brk_i     (w_rec_lock_brk),
            .wr_slot_row_i      (wr_sch_row_i),
            .wr_slot_col_i      (wr_sch_col_i),
            .rd_slot_row_i      (rd_sch_row_i),
            .rd_slot_col_i      (rd_sch_col_i),
            .wr_commit_ready_now_i  (wr_commit_ready_now_i),
            .wr_commit_valid_o  (wr_commit_valid_o),
            .wr_commit_slot_o   (wr_commit_slot_o),
            .rd_issue_ready_i   (rd_issue_ready_i),
            .rd_issue_valid_o   (rd_issue_valid_o),
            .rd_issue_slot_o    (rd_issue_slot_o),
            .rd_opening_o       (rd_opening_o),
            .wr_commit_cand_o   (wr_commit_cand_o),
            .rd_issue_cand_o    (rd_issue_cand_o),
            .cand_bank_o        (cand_bank_o),
            .cand_second_o      (cand_second_o),
            .init_done_i        (init_done),
            .init_cmd_valid_i   (init_cmd_valid),
            .init_cmd_op_i      (init_cmd_op),
            .init_cmd_bank_i    (init_cmd_bank),
            .init_cmd_row_i     (init_cmd_row),
            .refresh_req_i      (refresh_req),
            .refresh_drain_i    (refresh_drain),
            .refresh_kind_i     (w_refresh_kind),
            .refresh_bank_i     (w_refresh_bank),
            .refresh_grant_o    (refresh_grant),
            .t_rfc_i            (t_rfc_i),
            .t_rfc_pb_i         (ref_trfc_pb_i),
            .rd_ret_busy_i      (r_rd_ret_busy_sync1),
            .zq_req_i           (zq_req_i),
            .zq_grant_o         (zq_grant_o),
            .t_zqcs_i           (t_zqcs_i),
            .maint_req_i        (maint_req_i),
            .maint_grant_o      (w_maint_grant),
            .maint_op_i         (maint_op_i),
            .maint_bank_i       (maint_bank_i),
            .maint_row_i        (maint_row_i),
            .maint_col_i        (maint_col_i),
            .maint_extra_i      (maint_extra_i),
            .maint_busy_i       (maint_busy_i),
            .maint_hold_i       (maint_hold_i),
            .bank_act_ready_i   (w_bank_act_ready),
            .bank_rdwr_ready_i  (w_bank_rdwr_ready),
            .bank_pre_ready_i   (w_bank_pre_ready),
            .bank_act_ready_la_i (w_bank_act_ready_la),
            .bank_rdwr_ready_la_i(w_bank_rdwr_ready_la),
            .bank_pre_ready_la_i (w_bank_pre_ready_la),
            .bank_row_active_i  (w_bank_row_active),
            .tfaw_ok_i          (w_tfaw_ok),
            .trrd_ok_i          (w_trrd_ok),
            .twtr_ok_i          (w_twtr_ok),
            .trtw_ok_i          (w_trtw_ok),
            .t_ccd_i            (w_t_ccd),
            .t_rcd_i            (t_rcd_i),
            .t_rp_i             (t_rp_i),
            .t_wr_i             (t_wr_i),
            .t_rtp_i            (t_rtp_i),
            .dir_batch_max_i    (sched_wr_batch_max_i),
            .rd_prio_en_i       (w_rd_prio_en),
            .wr_starve_i        (w_wr_starve),
            .wr_burst_i         (w_wr_burst),
            .evt_act_o          (evt_act),
            .evt_rd_o           (evt_rd),
            .evt_wr_o           (evt_wr),
            .evt_pre_o          (evt_pre),
            .evt_ap_o           (evt_ap),
            .evt_rank_o         (evt_rank),
            .evt_bank_o         (evt_bank),
            .evt_row_o          (evt_row),
            .cmd_valid_o        (a_cmd_valid),
            .cmd_timeout_pre_o  (a_cmd_to_pre),
            .cmd_ready_i        (a_cmd_ready),
            .cmd_op_o           (a_cmd_op),
            .cmd_rank_o         (a_cmd_rank),
            .cmd_bank_o         (a_cmd_bank),
            .cmd_row_o          (a_cmd_row),
            .cmd_col_o          (a_cmd_col),
            .cmd_ap_o           (a_cmd_ap),
            .cmd_extra_o        (a_cmd_extra),
            .row2_act_o         (a2_act),
            .row2_pre_o         (a2_pre),
            .row2_bank_o        (a2_bank),
            .row2_row_o         (a2_row),
            .stall_bp_o         (stall_bp_o),
            .stall_refresh_o    (stall_refresh_o),
            .stall_turnaround_o (stall_turnaround_o),
            .stall_tccd_o       (stall_tccd_o),
            .stall_actlimit_o   (stall_actlimit_o),
            .stall_banktimer_o  (stall_banktimer_o),
            .stall_noreq_o      (stall_noreq_o),
            .stall_zq_o         (stall_zq_o),
            .dbg_dir_flip_o     (dbg_dir_flip_o),
            .dbg_dir_o          (dbg_dir_o),
            .dbg_dir_cause_o    (dbg_dir_cause_o),
            .dbg_dir_batch_o    (dbg_dir_batch_o)
        );
        assign a_cmd_bg = '0;
        // research-core-only inputs
        wire _unused_pick = &{1'b0, sched_order_mode_i, sched_row_sel_i, sched_col_sel_i,
                              sched_access_pref_i, sched_wr_high_wm_i, sched_wr_low_wm_i,
                              sched_prio_sub_i, sched_qos_en_i,
                              w_tccd_ok, w_tccd_l_ok, w_trrd_l_ok,
                              wr_sch_bank_i, wr_sch_row_i, wr_sch_col_i, wr_sch_older_i,
                              wr_sch_age_exceed_i, wr_sch_qos_i, wr_sch_head_rel_i,
                              rd_sch_bank_i, rd_sch_row_i, rd_sch_col_i, rd_sch_older_i,
                              rd_sch_age_exceed_i, rd_sch_qos_i, rd_sch_head_rel_i,
                              wr_sch_valid_i, rd_sch_valid_i, wr_commit_ready_i,
                              wr_sch_pend_i, rd_sch_pend_i, w_pp_drain_ok,
                              c_wr_sch_valid, c_wr_sch_pend, c_rd_sch_valid, c_rd_sch_pend};
    end else begin : g_arbiter
        assign rd_opening_o = '0;   // MC-043: the FRFCFS core has no record lock
    assign wr_commit_cand_o = 1'b0;
    assign rd_issue_cand_o  = 1'b0;
    assign cand_bank_o      = '0;
    assign cand_second_o    = 1'b0;
    // ======================================================================
    // mc_cmd_arb_frfcfs — the FRFCFS research pick core.
    // ======================================================================
    mc_cmd_arb_frfcfs #(
        .NUM_RANKS   (NUM_RANKS),
        .NUM_BANKS   (NUM_BANKS),
        .NUM_BG      (NUM_BG),
        .ROW_WIDTH   (ROW_WIDTH),
        .COL_WIDTH   (COL_WIDTH),
        .AXI_ID_WIDTH(IW),
        .NUM_ENTRIES (NUM_ENTRIES),
        .AGE_WIDTH   (AGE_WIDTH),
        .HAS_ZQ      (HAS_ZQ),
        .MAINT_EXTRA_WIDTH(MAINT_EXTRA_WIDTH),
        .CLOSE_ON_DRAIN(CLOSE_ON_DRAIN),
        .PREPICK_AP_LAST(PREPICK_AP_LAST),
        .AP_NEXT_ROW_EARLY(AP_NEXT_ROW_EARLY),
        .AP_GUARD_SAME_ROW(AP_GUARD_SAME_ROW),
        .PRE_EARLY   (PRE_EARLY),
        .AP_ON_CONFLICT(AP_ON_CONFLICT),
        .AP_DRAIN_OPEN(FR_AP_DRAIN_OPEN),
        .ANRE_LANE   (FR_ANRE_LANE),
        .REF_EARLY   (FR_REF_EARLY),
        .PRE_HOLD_HIT(FR_PRE_HOLD_HIT),
        .FAST_CLASSIFY(FR_FAST_CLASSIFY),
        .RD_PRIO     (FR_RD_PRIO),
        .RD_PRIO_WR_STARVE(FR_WR_STARVE),
        .RD_PRIO_WR_BURST (FR_WR_BURST),
        .RD_PRIO_IDLE     (FR_DIR_IDLE),
        .ROW_HIT_HELD(ROW_HIT_HELD_EFF),
        .DUAL_ISSUE  (DUAL_ISSUE),
        .RUNTIME_PICK_MODES(RUNTIME_PICK_MODES),
        .RUNTIME_POLICY_KNOBS(RUNTIME_POLICY_KNOBS),
        .RESTART_QUIESCE(RESTART_QUIESCE)
    ) u_arbiter (
        .aclk               (aclk),
        .aresetn            (aresetn),
        .page_policy_i      (page_policy_i),
        .dual_issue_en_i    (dual_issue_en_i),
        .knobs_i            (w_knobs),
        .restart_quiesce_en_i(restart_quiesce_en_i),
        .ap_mode_en_i       (w_pp_ap_en),
        .ap_close_i         (w_pp_ap_close),
        .timeout_pre_req_i  (w_pp_to_req),
        .timeout_pre_bank_i (w_pp_to_bank),
        .init_done_i        (init_done),
        .init_cmd_valid_i   (init_cmd_valid),
        .init_cmd_op_i      (init_cmd_op),
        .init_cmd_bank_i    (init_cmd_bank),
        .init_cmd_row_i     (init_cmd_row),
        .refresh_req_i      (refresh_req),
        .refresh_drain_i    (refresh_drain),
        .refresh_grant_o    (refresh_grant),
        .refresh_kind_i     (w_refresh_kind),
        .refresh_bank_i     (w_refresh_bank),
        .t_rfc_i            (t_rfc_i),
        .t_rfc_pb_i         (ref_trfc_pb_i),
        .zq_req_i           (zq_req_i),
        .zq_grant_o         (zq_grant_o),
        .t_zqcs_i           (t_zqcs_i),
        .maint_req_i        (maint_req_i),
        .maint_grant_o      (w_maint_grant),
        .maint_op_i         (maint_op_i),
        .maint_bank_i       (maint_bank_i),
        .maint_row_i        (maint_row_i),
        .maint_col_i        (maint_col_i),
        .maint_extra_i      (maint_extra_i),
        .maint_busy_i       (maint_busy_i),
        .bank_act_ready_i   (w_bank_act_ready),
        .bank_rdwr_ready_i  (w_bank_rdwr_ready),
        .bank_pre_ready_i   (w_bank_pre_ready),
        .bank_act_ready_la_i (w_bank_act_ready_la),
        .bank_rdwr_ready_la_i(w_bank_rdwr_ready_la),
        .bank_pre_ready_la_i (w_bank_pre_ready_la),
        .bank_row_active_i  (w_bank_row_active),
        .bank_open_row_i    (w_bank_open_row),
        .tfaw_ok_i          (w_tfaw_ok),
        .trrd_ok_i          (w_trrd_ok),
        .twtr_ok_i          (w_twtr_ok),
        .trtw_ok_i          (w_trtw_ok),
        .tccd_ok_i          (w_tccd_ok),
        .tccd_l_ok_i        (w_tccd_l_ok),
        .trrd_l_ok_i        (w_trrd_l_ok),
        .pick_group_o       (a_cmd_bg),
        .t_ccd_i            (w_t_ccd),
        .wr_sch_valid_i     (c_wr_sch_valid),
        .wr_sch_bank_i      (wr_sch_bank_i),
        .wr_sch_row_i       (wr_sch_row_i),
        .wr_sch_col_i       (wr_sch_col_i),
        .wr_sch_older_i     (wr_sch_older_i),
        .wr_sch_pend_i      (c_wr_sch_pend),
        .drain_close_ok_i   (w_pp_drain_ok),
        .sched_order_mode_i (sched_order_mode_i),
        .sched_row_sel_i    (sched_row_sel_i),
        .sched_col_sel_i    (sched_col_sel_i),
        .sched_access_pref_i(sched_access_pref_i),
        .sched_wr_high_wm_i (sched_wr_high_wm_i),
        .sched_wr_batch_max_i (sched_wr_batch_max_i),
        .sched_wr_low_wm_i  (sched_wr_low_wm_i),
        .sched_prio_sub_i   (sched_prio_sub_i),
        .sched_qos_en_i     (sched_qos_en_i),
        .rd_sch_qos_i       (rd_sch_qos_i),
        .wr_sch_qos_i       (wr_sch_qos_i),
        .wr_sch_age_exceed_i(wr_sch_age_exceed_i),
        .wr_sch_head_rel_i  (wr_sch_head_rel_i),
        .rd_sch_age_exceed_i(rd_sch_age_exceed_i),
        .rd_sch_head_rel_i  (rd_sch_head_rel_i),
        .wr_commit_ready_i  (wr_commit_ready_i),
        .wr_commit_valid_o  (wr_commit_valid_o),
        .wr_commit_slot_o   (wr_commit_slot_o),
        .rd_sch_valid_i     (c_rd_sch_valid),
        .rd_sch_bank_i      (rd_sch_bank_i),
        .rd_sch_row_i       (rd_sch_row_i),
        .rd_sch_col_i       (rd_sch_col_i),
        .rd_sch_older_i     (rd_sch_older_i),
        .rd_sch_pend_i      (c_rd_sch_pend),
        .rd_sch_hit_i       (w_rd_hit),
        .wr_sch_hit_i       (w_wr_hit),
        .rd_issue_ready_i   (rd_issue_ready_i),
        .rd_issue_valid_o   (rd_issue_valid_o),
        .rd_issue_slot_o    (rd_issue_slot_o),
        .evt_act_o          (evt_act),
        .evt_rd_o           (evt_rd),
        .evt_wr_o           (evt_wr),
        .evt_pre_o          (evt_pre),
        .evt_ap_o           (evt_ap),
        .evt_rank_o         (evt_rank),
        .evt_bank_o         (evt_bank),
        .evt_row_o          (evt_row),
        .cmd_valid_o        (a_cmd_valid),
        .cmd_timeout_pre_o  (a_cmd_to_pre),
        .cmd_ready_i        (a_cmd_ready),
        .cmd_op_o           (a_cmd_op),
        .cmd_rank_o         (a_cmd_rank),
        .cmd_bank_o         (a_cmd_bank),
        .cmd_row_o          (a_cmd_row),
        .cmd_col_o          (a_cmd_col),
        .cmd_ap_o           (a_cmd_ap),
        .cmd_extra_o        (a_cmd_extra),
        .row2_act_o         (a2_act),
        .row2_pre_o         (a2_pre),
        .row2_bank_o        (a2_bank),
        .row2_row_o         (a2_row),
        .stall_bp_o         (stall_bp_o),
        .stall_refresh_o    (stall_refresh_o),
        .stall_turnaround_o (stall_turnaround_o),
        .stall_tccd_o       (stall_tccd_o),
        .stall_actlimit_o   (stall_actlimit_o),
        .stall_banktimer_o  (stall_banktimer_o),
        .stall_noreq_o      (stall_noreq_o),
        .stall_zq_o         (stall_zq_o)
    );
        // the research core has no direction register
        assign dbg_dir_flip_o  = 1'b0;
        assign dbg_dir_o       = 1'b0;
        assign dbg_dir_cause_o = 2'd0;
        assign dbg_dir_batch_o = 8'd0;
        wire _unused_arb = &{1'b0, wr_head_i, wr_head2_i, rd_head_i, rd_head2_i,
                             r_rd_ret_busy_sync1, sched_wr_batch_max_i,
                             w_rd_prio_en, w_wr_starve, w_wr_burst,
                             c_wr_head, c_wr_head2, c_rd_head, c_rd_head2,
                             wr_lu_i, rd_lu_i, dir_adapt_en_i, dir_wr_hi_i, dir_wr_lo_i,
                             dir_idle_i, dir_starve_i, dir_close_i, dir_close_excl_i, wr_commit_ready_now_i};
    end endgenerate

    assign maint_grant_o = w_maint_grant;
    generate
        if (MAINT_EXTRA_WIDTH > 0) begin : g_extra_out
            assign cmd_extra_o = w_maint_extra_out;
        end else begin : g_no_extra
            assign cmd_extra_o = '0;
        end
    endgenerate

    // ======================================================================
    // Output command FIFO (scheduler -> DFI). Packs {ap,col,row,bg,bank,rank,extra,op}.
    // ======================================================================
    // DUAL_ISSUE: the word grows by the row lane {act, pre, bank, row}, and a
    // word may carry the row lane alone (main op OP_NOP). The row lane's fire
    // already includes a_cmd_ready (it fires only into a free slot), so the
    // push is the OR of the two fires.
    localparam int CMD_W1 = $bits(dram_op_e) + RKW + BKW + BGW_EFF + ROW_WIDTH + COL_WIDTH + 1 + MAINT_EXTRA_WIDTH;
    localparam int CMD_W2 = DUAL_ISSUE ? (2 + BKW + ROW_WIDTH) : 0;
    localparam int CMD_W  = CMD_W1 + CMD_W2;
    logic [CMD_W-1:0]  w_cmd_wr_data, w_cmd_rd_data;
    logic [CMD_W1-1:0] w_cmd1_wr_data;
    logic              w_push_valid;
    dram_op_e          w_push_op;
    // Since MC-028 both cores fire the lane only beside a main-lane column, so
    // a2_* imply a_cmd_valid. The FR-FCFS branch keeps them in the push valid
    // (harmless, a word never carries the lane alone); the bank core's stay
    // OUT of it: with them in, the lane sat on
    // the command-valid cone into the DFI path and the granite sys100 build
    // missed by 1.5 ns there (memory-controllers MC-014, 2026-11-12).
    assign w_push_valid   = (SCHED_CORE == MC_SCHED_BANK_PICK) ? a_cmd_valid : (a_cmd_valid || a2_act || a2_pre);
    assign w_push_op      = a_cmd_valid ? a_cmd_op : OP_NOP;
    assign w_cmd1_wr_data = {a_cmd_ap, a_cmd_col, a_cmd_row, a_cmd_bg, a_cmd_bank, a_cmd_rank, a_cmd_extra, w_push_op};
    generate if (DUAL_ISSUE) begin : g_cmd2_pack
        assign w_cmd_wr_data = {a2_act, a2_pre, a2_bank, a2_row, w_cmd1_wr_data};
        assign {cmd2_act_o, cmd2_pre_o, cmd2_bank_o, cmd2_row_o} = w_cmd_rd_data[CMD_W-1 -: CMD_W2];
    end else begin : g_cmd1_pack
        assign w_cmd_wr_data = w_cmd1_wr_data;
        assign cmd2_act_o  = 1'b0;
        assign cmd2_pre_o  = 1'b0;
        assign cmd2_bank_o = '0;
        assign cmd2_row_o  = '0;
    end endgenerate

    // ---- command release line (mc_cmd_release) --------------------------------
    // The in-order command FIFO, the CMD_DELAY release and the FAST_RD_RELEASE
    // bypass (memory-controllers BUG-009 moved them into their own block,
    // unchanged; FAST_REARM_SPAN adds the span re-arm there).
    logic w_cmd_rd_valid;
    dram_op_e w_rd_op;
    dram_op_e w_head_op;
    logic     w_head_act2, w_head_pre2;
    assign w_head_op = dram_op_e'(w_cmd_rd_data[$bits(dram_op_e)-1:0]);
    generate if (DUAL_ISSUE) begin : g_head2
        assign w_head_act2 = w_cmd_rd_data[CMD_W-1];
        assign w_head_pre2 = w_cmd_rd_data[CMD_W-2];
    end else begin : g_head1
        assign w_head_act2 = 1'b0;
        assign w_head_pre2 = 1'b0;
    end endgenerate
    mc_cmd_release #(
        .CMD_W          (CMD_W),
        .CMD_FIFO_DEPTH (CMD_FIFO_DEPTH),
        .CMD_DELAY      (CMD_DELAY),
        .FAST_RD_RELEASE(FAST_RD_RELEASE),
        .FAST_REARM_SPAN(FAST_REARM_SPAN)
    ) u_cmd_release (
        .aclk           (aclk),
        .aresetn        (aresetn),
        .push_valid_i   (w_push_valid),
        .push_ready_o   (a_cmd_ready),
        .push_data_i    (w_cmd_wr_data),
        .push_op_i      (w_push_op),
        .cmd_valid_o    (cmd_valid_o),
        .cmd_ready_i    (cmd_ready_i),
        .cmd_data_o     (w_cmd_rd_data),
        .head_valid_o   (w_cmd_rd_valid),
        .head_op_i      (w_head_op),
        .head_act2_i    (w_head_act2),
        .head_pre2_i    (w_head_pre2),
        .push_fast_o    (),
        .init_done_i    (init_done),
        .fast_rd_en_i   (fast_rd_en_i),
        .fast_rearm_span_i(fast_rearm_span_i),
        .hold_i         (maint_hold_i),
        .t_rfc_i        (t_rfc_i),
        .t_rcd_i        (t_rcd_i),   .t_rp_i     (t_rp_i),     .t_ras_i   (t_ras_i),
        .t_rc_i         (t_rc_i),    .t_wr_i     (t_wr_i),     .t_rtp_i   (t_rtp_i),
        .t_faw_i        (t_faw_i),   .t_rrd_i    (w_t_rrd),    .t_wtr_i   (t_wtr_i),
        .t_rtw_i        (t_rtw_i),   .t_ccd_i    (w_t_ccd),    .t_ccd_l_i (t_ccd_l_i),
        .t_ccd_s_i      (t_ccd_s_i), .t_rrd_l_i  (t_rrd_l_i),  .t_rrd_s_i (t_rrd_s_i),
        .t_rp_ap_rd_i   (t_rp_ap_rd_i), .t_rp_ap_wr_i(t_rp_ap_wr_i),
        .t_rfc_pb_i     (ref_trfc_pb_i),
        .t_zqcs_i       (t_zqcs_i)
    );

    logic [BGW_EFF-1:0] w_cmd_bg;   // the bank group carried in the command word
    assign {cmd_ap_o, cmd_col_o, cmd_row_o, w_cmd_bg, cmd_bank_o, cmd_rank_o, w_maint_extra_out, w_rd_op} = w_cmd_rd_data[CMD_W1-1:0];
    generate if (BP_BG_STANDIN) begin : g_bg_standin
        // BANK_PICK carries 0 in the word (a_cmd_bg): the bank group is the
        // bank index's upper bits (mc_cmd_arb_frfcfs pick_group_o takes the
        // same slice of the picked bank)
        assign cmd_bg_o = cmd_bank_o[BKW-1 -: BGW_EFF];
        wire _unused_bg = &{1'b0, w_cmd_bg};
    end else begin : g_bg_word
        assign cmd_bg_o = w_cmd_bg;
    end endgenerate
    assign cmd_op_o    = w_rd_op;

    assign bank_row_active_o = w_bank_row_active;
    assign bank_open_row_o   = w_bank_open_row;

    assign busy_o = !init_done || refresh_req || w_cmd_rd_valid
                 || (|w_bank_row_active[0]);

    assign cmd_accept_o    = a_cmd_valid && a_cmd_ready;
    assign cmd_accept_op_o = a_cmd_op;
    always_comb begin
        pick_evt_o       = '0;
        pick_evt_o.vld   = a_cmd_valid && a_cmd_ready;
        pick_evt_o.op    = a_cmd_op;
        pick_evt_o.ap    = a_cmd_ap;
        pick_evt_o.bank  = MC_HEAD_BANK_W'(a_cmd_bank);
        pick_evt_o.row   = MC_HEAD_ROW_W'(a_cmd_row);
        pick_evt_o.act2  = a2_act;
        pick_evt_o.pre2  = a2_pre;
        pick_evt_o.bank2 = MC_HEAD_BANK_W'(a2_bank);
        pick_evt_o.row2  = MC_HEAD_ROW_W'(a2_row);
    end
    assign dbg_accept_to_pre_o = a_cmd_valid && a_cmd_ready && a_cmd_to_pre;

    // ---- optional command-history scoreboard -------------------------------
    generate if (HAS_CMD_HISTORY && (CMD_HISTORY_EN != 0)) begin : g_cmd_history
        mc_cmd_history_checker #(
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
            // the row lane's ACT / PRE riding the same word (0 without
            // DUAL_ISSUE): without it a lane PRE reads as "no PRE"
            .cmd2_valid_i((cmd_valid_o && cmd_ready_i) && (cmd2_act_o || cmd2_pre_o)),
            .cmd2_op_i   (cmd2_act_o ? OP_ACT : OP_PRE),
            .cmd2_bank_i (cmd2_bank_o)
        );
    end endgenerate

endmodule : mc_scheduler_plane
