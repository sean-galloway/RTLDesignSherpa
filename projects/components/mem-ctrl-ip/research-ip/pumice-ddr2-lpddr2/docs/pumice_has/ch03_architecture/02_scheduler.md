<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/sean-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/sean-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

# Command Scheduler

The command-scheduling plane is the common `mc_scheduler_plane` (`common-ip/rtl/macro/mc_scheduler_plane.sv`), instantiated directly by `pumice_core` as `u_sched_plane` (`rtl/top/pumice_core.sv:1041`). It runs on the controller clock (`aclk`) and emits one abstract DRAM command stream `{op, rank, bank, row, col, ap, mrr}` into the scheduler-to-DFI command interface, plus an optional row command on the row lane.

Until 2026-10-09 this block was a pumice-local plane. The pick machinery and timers moved to common-ip in the Phase-2 campaign, and on 2026-10-11 the DDR2/LPDDR2 children followed. Pumice selects its scheduler purely by parameter.

The plane does not hold the transaction queue. The records live in `mc_axi4_rec_plane`, which presents the per-bank head records, the lookup lanes and the per-bank counts to the plane, and takes the commit (write) and issue (read) handshakes back. The scheduler plane itself is documented in the family MAS ([`mc_scheduler_plane`](../../../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md)) and the record store in [mc_record_store.md](../../../../../common-ip/docs/mc_record_store.md). This chapter describes how pumice configures and connects it.

## Composition

`pumice_core` builds `mc_scheduler_plane` in external-init mode (`HAS_INIT_SEQUENCER = 0`, `HAS_MODE_REGISTER = 0`): init and the mode registers live in `mc_init_plane` (Ch 3.5), which drives the plane's `init_done_i` and injects its commands through the plane's init command port. The plane builds:

- `mc_xddr2_refresh_ctrl` (`HAS_REFRESH_CTRL = 1`): tREFI tracking with postpone / pull-in credits, the drain burst and per-bank refresh (see `04_refresh.md`).
- `mc_page_policy` (`HAS_PAGE_POLICY = 1`): the runtime page-policy engine and the per-bank close-on-drain arming.
- `mc_bank_timers`, `mc_global_timers` and the BANK_PICK core `mc_cmd_arb_bank` (with `mc_row_lane` when `DUAL_ISSUE = 1`).
- `mc_sched_blk_mask`: the MC-037 streak-cap block (`SCHED_FAIR_CFG`).
- `mc_cmd_release`: the scheduler-to-DFI command FIFO, the `CMD_DELAY` release and the fast read release with its re-arm (memory-controllers BUG-009).

`HAS_CMD_HISTORY` is left at 0, so the scheduler-side `mc_cmd_history_checker` is not built; the `CMD_HISTORY_EN` knob arms the DFI-wire checker inside `mc_dfi_cmd_path` instead (Ch 3.6).

## The pick core

`SCHED_CORE = 1` (BANK_PICK) is the only buildable core. `SCHED_CORE = 0`, the per-entry FR-FCFS arbiter `mc_cmd_arb_frfcfs` that was pumice's default from 2026-10-22 to 2026-12-08, stops elaboration since MC-043 (`pumice_core.sv:603-622`, gated by `test_pumice_core_elab_guards.py`). The settings `pumice_core` passes are build constants, not parameters of `pumice_top`:

| Setting | Value in pumice | Effect |
|---|---|---|
| Head records | exact (`HEAD_EXACT = 1`), `ISS_FROM_BANK = 1`, `BANK_CNT = 1` | the head record shown for a bank is its true oldest eligible record |
| Record lock | `REC_LOCK = 1` | a started record streams its bursts to the end, unless the batch cap, an aged record, refresh or maintenance, or the streak cap ends the lock |
| Age | `FAIR_OLD_AGE = REC_FAIR_AGE = 2048` cycles | a record older than this ends another record's lock |
| Streak cap | `HAS_STREAK_CAP = 1` always | `SCHED_FAIR_CFG.streak_en` / `streak_cap` (reset on, 32) |
| Read priority | `sched_rd_prio_en = 1` | reads keep the bus unless the direction policy turns it |
| Write bounds | `BANK_WR_STARVE = 512`, `BANK_WR_BURST = 128` | build constants passed as `sched_wr_starve` / `sched_wr_burst` |
| Direction policy | `BP_DIR_ADAPT = 1` | runtime `SCHED_DIR_ADAPT` / `SCHED_DIR_STARVE` (below) |
| BANK_PICK options | `BP_AP_DRAIN_ARMED`, `BP_DRAIN_CLOSE_ARMED`, `BP_AP_SIBLING_HOLD`, `BP_ROW_FIRE_STALE`, `BP_RD_PRIO` all 1 | the MC-034 option set |
| Lookup lane | `CAM_LOOKUP = 1 << MC_LU_ROW_HIT` (the `pumice_top` default) | the row-hit lookup lane beside each head record |
| Demand pipe | `DEMAND_PIPE = 1` | one register stage on the open-row demand vector |
| Row ownership | `DIR_OWNS_ROWS = BANK_DIR_OWNS_ROWS = 0` | |

: Pumice pick core settings (`pumice_core.sv:585-622`, `:1041-1295`)

The record plane's head-record formation runs with `HR_ISS_OH = 1`, `HR_GS_REG = 1` and `HR_INS_TOT = 1` (MC-049, closed 2026-12-15, the plane's defaults; `pumice_core` does not override them). `RD_ISS_PIPE` (MC-048), a registered read-issue stage, is a `pumice_top` parameter, default 0: the Micro Architect kept it off because the BL4 build was no better with it on.

On BANK_PICK the following scheduler CSR inputs are not read: `SCHED_POLICY.order_mode`, `prio_sub`, `row_sel`, `col_sel`, `access_pref`, `qos_en`, `age_thresh`, and all of `SCHED_WR_WM`. `SCHED_POLICY.dual_issue`, `fast_rd_release` and `fast_rearm_span` are read.

## Read / write direction policy

With `SCHED_DIR_ADAPT.en = 1` (reset) the bus leaves the current direction only when the other side has work and one of these holds: the current side is dry; it has fired no column of its own for `max(idle, the turnaround the switch costs)` cycles; the other side has waited `SCHED_DIR_STARVE.starve` cycles (reset 128; 512 until 2026-12-17, ISSUE-025); or the write depth reaches `wr_hi` (reset 0 = off), after which the writes keep the bus until the depth falls to `wr_lo`. ISSUE-018 (fixed 2026-12-16) made the drought, starvation and batch counters restart cleanly at each turn. ISSUE-020 found that the write-drain term could undo a starvation turn the next cycle (unreachable with the reset `wr_hi = 0`). Under the Micro Architect's ruling ("starvation wins", 2026-12-16) the RTL now holds a taken read turn (`r_rd_turn`) until a read column fires, cycle-identical at `wr_hi = 0` (`test_pumice_dir_drain.py`). The issue stays open for the board runs and the formal check.

## Mapping the training channel onto the generic maintenance slot

The scheduler plane exposes one generic maintenance slot: `maint_req_i` / `maint_grant_o`, `maint_op_i`, `maint_bank_i`, `maint_row_i`, `maint_col_i`, `maint_extra_i`, `maint_busy_i`. `pumice_core` wires the `mc_training_plane` command channel onto it:

| Training plane signal | Scheduler maintenance slot |
|---|---|
| `trn_cmd_req_o` | `maint_req_i` |
| `trn_cmd_grant_i` | `maint_grant_o` |
| `trn_cmd_op_o` | `maint_op_i` |
| `trn_cmd_bank_o` | `maint_bank_i` |
| `trn_cmd_row_o` | `maint_row_i` |
| (tied `'0`) | `maint_col_i` |
| `trn_cmd_mrr_o` | `maint_extra_i[0]` |
| `cal_busy_o` | `maint_busy_i` |

The single-bit `mrr` flag rides in `maint_extra_i[0]` and comes back on the command output as `cmd_extra_o`, which `pumice_core` packs into the command word as `w_cmd_mrr`. The plane's own ZQ request (`zq_req_i`) is tied to 0; LPDDR2 ZQ arrives through the maintenance slot. No training logic is inside the scheduler plane (see `09_training.md`).

## Command priority

In `mc_cmd_arb_bank`, from highest to lowest: an init command, the restart-quiesce precharge, refresh (precharge the open banks, then REF or REFpb), ZQ (tied off in pumice), maintenance (the training plane), demand, and the background idle-timeout precharge. Demand is blocked while `maint_busy_i` is set, and while `init_done` is low on every build (memory-controllers BUG-016, fixed 2026-12-17: a build without `RESTART_QUIESCE`, the default, used to let a queued demand command fire in the waits between init commands). `maint_busy_i` is not a term of the maintenance grant (memory-controllers BUG-015, fixed 2026-12-17: the DQ calibration is its own source of it, so it was never granted); the training plane's port-ownership register keeps the ZQ and DQ-calibration commands apart instead. With the record lock the override is decided one cycle ahead and re-checks its live safety at the fire, and a maintenance override also re-checks that its request is still up (a `cal_abort`). A maintenance request blocks demand and closes the open rows itself, and no command, refresh included, issues during a ZQ hold (`maint_hold_i`, memory-controllers ISSUE-023, 2026-12-21).

## Page policy

`mc_page_policy` consumes `PAGE_POLICY_CFG.policy_mode` and `PAGE_TIMEOUT_CFG.tr_init` and arms close-on-drain per bank. The static override `REFRESH_TUNING.page_policy_or` sets the build default (Ch 5.4). The adaptive modes `adapt_time` and `adapt_access` were retired 2026-09-27 (TASK-014).

## Measured history

These measurements predate the record store and describe the per-entry arbiter or the earlier BANK_PICK on the per-burst CAMs; they are kept as history, not as statements about the current build:

- **pumice BUG-021**: dropping an ACT whose only obstacle was the rank-global tFAW/tRRD window regressed close-page throughput from 30.77% to 28.57%; holding recovered to 30.14%.
- **ISSUE-002**: moving tFAW/tRRD to the classify mask drained the 3-stage pipeline and dropped close-page throughput from 30.77% to about 18%.
- **hrcam13 (2026-12-08)**: BANK_PICK on the lagged head-record store measured 0.995 of the per-entry arbiter over 189 board cells.

The record store's own measurements are in Ch 5.3.

## v1 Scope Notes

The plane is built with `NUM_RANKS` (default 1); the record plane supports one rank only (Ch 2.1). Power-down coordination is not implemented (Ch 3.5).
