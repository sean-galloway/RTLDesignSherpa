// gabbro: scheduler settings. Included at the head of the parameter lists of gabbro_core and its top wrappers.
// SPDX-License-Identifier: MIT
//
// One line per setting, the same names in the same order in every controller's
// file, so drift is one diff away:
//   diff granite_sched_cfg.svh gabbro_sched_cfg.svh
// Class: perf-efficient. Reference controller: granite.
// A value that differs from the reference carries a DRIFT comment with the
// reason; common-ip dv test_mc_sched_cfg_alignment holds that rule.
// A setting described as "out of reset" is a register reset where the controller
// has the register: the RDL reset value must equal it.
// verilator lint_off UNUSEDPARAM
    localparam int CFG_NUM_ENTRIES            = 16,     // records (research) or seam entries (perf-efficient) per direction
    localparam bit CFG_DUAL_ISSUE             = 1'b1,   // build the row lane
    localparam bit CFG_FAST_RD_RELEASE        = 1'b1,   // build the fast read release
    localparam bit CFG_FAST_REARM_SPAN        = 1'b1,   // fast release re-arms on the span rule (BUG-009)
    localparam bit CFG_CLOSE_ON_DRAIN         = 1'b1,   // last same-row column carries auto-precharge
    localparam bit CFG_BANK_AP_DRAIN_ARMED    = 1'b0,   // mc_cmd_arb_bank AP_DRAIN_ARMED (MC-034)
    localparam bit CFG_BANK_DRAIN_CLOSE_ARMED = 1'b0,   // mc_cmd_arb_bank DRAIN_CLOSE_ARMED (pumice ISSUE-029)
    localparam bit CFG_BANK_AP_SIBLING_HOLD   = 1'b1,   // mc_cmd_arb_bank AP_SIBLING_HOLD: hold the close-page AP for a same-row sibling
    localparam bit CFG_BANK_ROW_FIRE_STALE    = 1'b0,   // mc_cmd_arb_bank ROW_FIRE_STALE (MC-034)
    localparam bit CFG_PP_OPEN_DRAIN_ARM      = 1'b0,   // page policy: drain-close predictor arms in page mode 0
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
    localparam bit CFG_DEMAND_PIPE            = 1'b0,   // mc_scheduler_plane DEMAND_PIPE: the open-row demand vector one register later
    localparam bit CFG_RESTART_QUIESCE        = 1'b1,   // close every bank and hold demand across a restart -- DRIFT (granite 1'b0): DDR3 restart drops RESET#: the banks must be closed first
    localparam int CFG_REC_FAIR_AGE           = 0,      // record lock: age at which the streak cap acts, cycles
    localparam int CFG_FAIR_CAP               = 0,      // streak cap out of reset, columns
    localparam bit CFG_LANE_AGED              = 1'b0,   // mc_cmd_arb_bank LANE_AGED: the row lane reads the aged set (MC-058)
    localparam bit CFG_PRE_COURTESY_AGED      = 1'b0,   // mc_cmd_arb_bank PRE_COURTESY_AGED (MC-058)
    localparam int CFG_BANK_TW                = 5,      // per-bank timer width, bits
    localparam bit CFG_BANK_EVT_REG           = 1'b1,   // bank timers load one register after the fire strobe
// verilator lint_on UNUSEDPARAM
