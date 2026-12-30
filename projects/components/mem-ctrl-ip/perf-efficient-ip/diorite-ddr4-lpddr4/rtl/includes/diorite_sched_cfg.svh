// diorite: scheduler settings. Included at the head of diorite_core's parameter list.
// SPDX-License-Identifier: MIT
//
// One line per setting, the same names in the same order in every controller's
// file, so drift is one diff away:
//   diff granite_sched_cfg.svh diorite_sched_cfg.svh
// Class: perf-efficient. Reference controller: granite.
// A value that differs from the reference carries a DRIFT comment with the
// reason; common-ip dv test_mc_sched_cfg_alignment holds that rule.
// Every policy parameter X of mc_scheduler_plane has its CFG_X line here, and
// the controller's instance binds .X(CFG_X) (MC-063); the same test holds it.
// A setting described as "out of reset" is a register reset where the controller
// has the register: the RDL reset value must equal it.
// diorite_core binds every CFG_* below (MC-066). Granite's values, except the
// lines marked DRIFT, which DDR4 or diorite's DFI 4.0 plane forces.
// verilator lint_off UNUSEDPARAM
    // ---- store contract and pick core ----
    localparam int CFG_NUM_ENTRIES            = 16,     // seam entries per direction (MC-065) -- DRIFT (granite 8): DDR4 revisits a bank no faster than DDR3 in controller cycles, so diorite starts from gabbro's pool of 16 and, once it has a core, gabbro's 8-deep queues (BANK_FIFO_DEPTH); a 16-bank device may need 32; not measured, to be priced in the model first
    localparam int CFG_SCHED_CORE             = 1,      // pick core, mc_common_pkg MC_SCHED_*: 1 = BANK_PICK (mc_cmd_arb_bank), 0 = the per-entry core
    localparam bit CFG_HEAD_EXACT             = 1'b0,   // the store's head records are exact (mc_cmd_arb_bank EXACT_REC)
    localparam int CFG_CAM_LOOKUP             = 0,      // CAM lookups the pick core consumes, mc_common_pkg MC_LU_* bit mask (1 = MC_LU_ROW_HIT)
    localparam bit CFG_REC_LOCK               = 1'b0,   // mc_cmd_arb_bank REC_LOCK: the record lock (MC-043)
    localparam bit CFG_GATED_ROW              = 1'b0,   // mc_cmd_arb_bank GATED_ROW: a gated record is a row candidate only (MC-051)
    // ---- row lane and command release ----
    localparam bit CFG_DUAL_ISSUE             = 1'b0,   // build the row lane -- DRIFT (granite 1'b1): mc_dfi_4p0_plane has no row-lane port and takes one command per DFI cycle, so a second command per cycle has nowhere to go (MC-066)
    localparam bit CFG_FAST_RD_RELEASE        = 1'b1,   // build the fast read release
    localparam bit CFG_FAST_REARM_SPAN        = 1'b1,   // fast release re-arms on the span rule (BUG-009)
    // ---- pick core, BANK_PICK ----
    localparam bit CFG_CLOSE_ON_DRAIN         = 1'b1,   // last same-row column carries auto-precharge
    localparam bit CFG_BANK_AP_DRAIN_ARMED    = 1'b0,   // mc_cmd_arb_bank AP_DRAIN_ARMED (MC-034)
    localparam bit CFG_BANK_DRAIN_CLOSE_ARMED = 1'b0,   // mc_cmd_arb_bank DRAIN_CLOSE_ARMED (pumice ISSUE-029)
    localparam bit CFG_BANK_AP_SIBLING_HOLD   = 1'b1,   // mc_cmd_arb_bank AP_SIBLING_HOLD: hold the close-page AP for a same-row sibling
    localparam bit CFG_BANK_ROW_FIRE_STALE    = 1'b0,   // mc_cmd_arb_bank ROW_FIRE_STALE (MC-034)
    localparam bit CFG_LANE_AGED              = 1'b0,   // mc_cmd_arb_bank LANE_AGED: the row lane reads the aged set (MC-058)
    localparam bit CFG_PRE_COURTESY_AGED      = 1'b0,   // mc_cmd_arb_bank PRE_COURTESY_AGED (MC-058)
    localparam bit CFG_RESTART_QUIESCE        = 1'b0,   // close every bank and hold demand across a restart
    // ---- bus direction, BANK_PICK ----
    localparam bit CFG_HAS_RD_PRIO            = 1'b1,   // build the read-priority direction register (MC-024)
    localparam bit CFG_RD_PRIO_EN             = 1'b0,   // read priority enabled out of reset
    localparam int CFG_WR_STARVE              = 512,    // read priority: write starvation bound, cycles
    localparam int CFG_WR_BURST               = 128,    // read priority: write hold cap, columns
    localparam bit CFG_DIR_OWNS_ROWS          = 1'b1,   // the bus direction may close the other direction's row
    localparam int CFG_DIR_HOLD_IDLE          = 8,      // hold the direction on a queued head, idle cycles
    localparam bit CFG_DIR_ADAPT              = 1'b0,   // build the adaptive read / write switch
    localparam int CFG_DIR_WR_HI              = 0,      // adaptive switch: write-queue high threshold
    localparam int CFG_DIR_WR_LO              = 0,      // adaptive switch: write-queue release threshold
    localparam int CFG_DIR_IDLE               = 0,      // adaptive switch: idle cycles before the other side takes the bus
    localparam int CFG_DIR_STARVE             = 0,      // adaptive switch: starvation bound, cycles
    // ---- streak cap and record fairness ----
    localparam bit CFG_HAS_STREAK_CAP         = 1'b0,   // build the row-hit streak cap with batch fairness by AXI id (MC-037)
    localparam int CFG_STREAK_COL_N           = 2048,   // streak cap column backstop, columns (MC-043)
    localparam int CFG_REC_FAIR_AGE           = 0,      // record lock: age at which the streak cap acts, cycles
    localparam int CFG_FAIR_CAP               = 0,      // streak cap out of reset, columns
    // ---- page policy ----
    localparam bit CFG_HAS_PAGE_POLICY        = 1'b1,   // build the run-time page-policy engine (mc_page_policy)
    localparam bit CFG_PP_TIMEOUT_CLOSE       = 1'b1,   // page policy: build the idle-timeout close
    localparam bit CFG_PP_TELEMETRY           = 1'b0,   // page policy: build the telemetry counters
    localparam bit CFG_PP_OPEN_DRAIN_ARM      = 1'b0,   // page policy: drain-close predictor arms in page mode 0
    localparam bit CFG_DEMAND_PIPE            = 1'b0,   // mc_scheduler_plane DEMAND_PIPE: the open-row demand vector one register later
    // ---- timers and statistics ----
    localparam int CFG_BANK_TW                = 5,      // per-bank timer width, bits
    localparam bit CFG_BANK_EVT_REG           = 1'b1,   // bank timers load one register after the fire strobe
    localparam bit CFG_HAS_STALL_STATS        = 1'b0,   // build the stall counters (mc_cmd_arb_bank HAS_STALL_STATS)
    // ---- run-time knob latch ----
    localparam bit CFG_RUNTIME_POLICY_KNOBS   = 1'b0,   // build the knob latch: the pick knobs and the read priority come from registers, taken at a quiescent point
    // ---- per-entry core only (not built at SCHED_CORE = BANK_PICK) ----
    localparam bit CFG_RUNTIME_PICK_MODES     = 1'b1,   // SCHED_POLICY order / row / column / access knobs are live
    localparam bit CFG_PREPICK_AP_LAST        = 1'b1,   // the pre-pick close-on-drain hint (MC-031)
    localparam bit CFG_AP_NEXT_ROW_EARLY      = 1'b0,   // the row turn behind an auto-precharge one cycle shorter (MC-032)
    localparam bit CFG_AP_GUARD_SAME_ROW      = 1'b0,   // the AP column guard only for a candidate on a different row (BUG-007)
    localparam bit CFG_PRE_EARLY              = 1'b0,   // the demand PRE classifies with its bank's last column in the pipe (BUG-007)
    localparam bit CFG_AP_ON_CONFLICT         = 1'b0,   // auto-precharge when another row's demand is queued on the bank (BUG-007)
    localparam bit CFG_FR_AP_DRAIN_OPEN       = 1'b0,   // close on drain under legacy open page (BUG-007; measured, not taken)
    localparam bit CFG_FR_ANRE_LANE           = 1'b0,   // the early ACT also beside pending columns when the row lane runs (BUG-007)
    localparam bit CFG_FR_REF_EARLY           = 1'b0,   // the refresh drain PRE and the ACT behind a REF classify early (BUG-007)
    localparam bit CFG_FR_PRE_HOLD_HIT        = 1'b0,   // no demand PRE while the open row has live demand (ISSUE-012)
    localparam bit CFG_FR_FAST_CLASSIFY       = 1'b0,   // the classify cone restructured for 100 MHz, cycle-identical (scoria TASK-010)
    localparam bit CFG_FR_RD_PRIO             = 1'b0,   // read-priority direction register in place of the write-drain watermarks (BUG-007)
    localparam int CFG_FR_WR_STARVE           = 512,    // read priority: cycles a write may wait
    localparam int CFG_FR_WR_BURST            = 128,    // read priority: write columns per hold
    localparam int CFG_FR_DIR_IDLE            = 32,     // read priority: idle cycles before the other side takes the bus
    localparam bit CFG_ROW_HIT_HELD           = 1'b0,   // the row hit held per store slot (mc_row_hit_track, MC-033 cut 1)
// verilator lint_on UNUSEDPARAM
