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

# Command scheduler macro — `mc_scheduler_plane` instantiation

**Module:** `mc_scheduler_plane` (common IP)  
**Location:** `projects/components/mem-ctrl-ip/common-ip/rtl/macro/mc_scheduler_plane.sv`  
**Category:** Plane-2 macro in `pumice_core`  
**Instance:** `u_sched_plane` (`rtl/top/pumice_core.sv:1041-1291`)  
**Child FUBs (pumice build):** `mc_xddr2_refresh_ctrl`, `mc_page_policy`, `mc_bank_timers` (`mc_bank_timer` per bank), `mc_global_timers`, `mc_sched_blk_mask` (pass-through), `mc_cmd_arb_bank` (BANK_PICK), `mc_cmd_release` (the command FIFO and release). Init and the mode-register shadow are in `mc_init_plane` (`u_init_plane`, `pumice_core.sv:999-1035`).

## Purpose

`pumice_core` instantiates the common `mc_scheduler_plane` directly, on `aclk`, between `u_rec_plane` (`mc_axi4_rec_plane`, the record store) and `u_dfi_plane` (`mc_dfi_2p1_plane`). It owns the pick machinery, the bank and global timers, the DDR2/LPDDR2 refresh controller, the runtime page-policy engine, and the output command FIFO, and it emits one abstract command `{mrr, ap, col, row, bank, rank, op}` per accepted pick.

Until 2026-10-09 this was a pumice-local plane that bundled all of those functions. The Phase-2 extraction moved the pick machinery and timers into the common `mc_scheduler_plane`, and a thin `pumice_scheduler_plane` wrapper kept the DDR2/LPDDR2 children for one day. On 2026-10-11 those children moved into common-ip as the `mc_xddr2_*` FUBs and `mc_page_policy`, the common plane gained `HAS_*` selectors to compose them, and the wrapper was removed. Pumice now configures the plane purely by parameter and port wiring.

The common scheduler microarchitecture is documented in [Chapter 4 of the common MAS](../../../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md); the family plane-stack and descriptor-seam architecture are defined in the [common HAS](../../../../../common-ip/docs/common_has/common_has_index.md).

## Children built in the pumice configuration

`pumice_core` builds the plane in its external-init mode (`HAS_INIT_SEQUENCER = 0`, `HAS_MODE_REGISTER = 0`; init lives in `u_init_plane`) and leaves the other `HAS_*` selectors at their defaults, so the plane elaborates:

| Instance | Module | Selector | Role |
|---|---|---|---|
| `u_refresh` | `mc_xddr2_refresh_ctrl` | `HAS_REFRESH_CTRL = 1` | `tREFI` down-counter, postpone/pull-in, and REFab/REFpb selection (enabled only after init). |
| `u_page_policy` | `mc_page_policy` | `HAS_PAGE_POLICY = 1` | Runtime page-policy engine producing the auto-precharge / timeout-precharge controls, the per-bank drain-close arming and the page telemetry. Built with `OPEN_DRAIN_ARM = PP_OPEN_DRAIN_ARM` (1) and `PRED_CMD_REG = 1` (BANK_PICK). |
| `u_bank_timers` | `mc_bank_timers` | always | One FSM-free `mc_bank_timer` per (rank, bank); `BANK_LA = 2`, `BANK_LA_AP = 1`, `EVT_REG = 1` under BANK_PICK (`mc_scheduler_plane.sv:947-956`). |
| `u_global_timers` | `mc_global_timers` | always | tFAW / tRRD / tWTR / tRTW / tCCD. |
| `g_streak_cap` (`u_blk_mask`) | logic in the plane, plus `mc_sched_blk_mask` | `HAS_STREAK_CAP = 1` | The MC-037 streak cap with id fairness on records (`mc_scheduler_plane.sv:1142`); its block mask goes to the record store. `mc_sched_blk_mask` is built with `APPLY = !HEAD_EXACT = 0`, a pass-through, because the exact store applies the block itself. |
| `g_bank_pick.u_bank_pick` | `mc_cmd_arb_bank` | `SCHED_CORE = BANK_PICK` | The pick core on the record store ([ch02/26](../ch02_blocks/26_cmd_arb_bank.md)). |
| `u_cmd_release` | `mc_cmd_release` | always | Scheduler-to-DFI command FIFO (`CMD_FIFO_DEPTH`, default 16, not overridden by pumice), the `CMD_DELAY` release (`CMD_DELAY_EFF` = 5 + 2 x `BURST_WORDS` when `CMD_DELAY` is 0, `pumice_core.sv:670`) and the fast read release with its re-arm (`FAST_REARM_SPAN`; memory-controllers BUG-009). |

: Table M2.1: mc_scheduler_plane children in the pumice build

Not built in pumice: `g_arbiter` (`mc_cmd_arb_frfcfs`, retired for pumice by MC-043, [ch02/07](../ch02_blocks/07_scheduler.md)) and `mc_row_hit_track`: `pumice_core` still passes `ROW_HIT_HELD`, but the plane builds the tracker only when `SCHED_CORE` is not BANK_PICK (`ROW_HIT_HELD_EFF`, `mc_scheduler_plane.sv:597`). The `FR_*`, `PRE_EARLY`, `AP_ON_CONFLICT`, `PREPICK_AP_LAST`, `AP_NEXT_ROW_EARLY` and `AP_GUARD_SAME_ROW` parameters it passes are read only by the per-entry arbiter.

`HAS_CMD_HISTORY` stays 0, so the scheduler-side `mc_cmd_history_checker` (`u_cmd_history`) is not built in pumice; pumice's `CMD_HISTORY_EN` arms the DFI-wire checker inside `mc_dfi_cmd_path` instead. Init comes from outside the plane: `init_done_i` is `u_init_plane`'s `init_done_o`, `init_cmd_{valid,op,bank,row}_i` carry `u_init_plane`'s commands into the arbiter, and the plane's own `dfi_init_start_o`, `init_done_o`, `cl_o`, `cwl_o` and `bl_o` are left open (`dfi_init_complete_i = 0`). Refresh and the page policy are internal, so their override inputs are tied off: `refresh_req_i = 0`, `ap_mode_en_i = 0`, `timeout_pre_req_i = 0`, and the rest to zero.

### Record-store build

`pumice_core` binds the plane for BANK_PICK on the record store (`pumice_core.sv:632-645` for the build constants, 1033-1283 for the instance):

| Plane parameter | Value | Effect |
|---|---|---|
| `SCHED_CORE` | `SCHED_CORE_EFF` = BANK_PICK | any other value of `pumice_core` `SCHED_CORE` is an elaboration `$error` |
| `HEAD_EXACT` | `HR_EXACT` = 1 | `mc_cmd_arb_bank` `EXACT_REC` |
| `REC_LOCK` | 1 | the record lock; the plane registers the drain hold `w_drn_hold = r_blk_live_bank \| ins_hold_i` |
| `HAS_STREAK_CAP` | 1 | the streak cap, runtime `fair_en_i` / `fair_cap_i` from `SCHED_FAIR_CFG` |
| `CAM_LOOKUP` | `HR_LOOKUP` = `MC_LU_ROW_HIT` | the row-hit lane |
| `DIR_ADAPT` | `BP_DIR_ADAPT` = 1 | the adaptive switch, CSRs `SCHED_DIR_ADAPT` / `SCHED_DIR_STARVE` |
| `HAS_RD_PRIO` | `BP_RD_PRIO` = 1 | read priority; `sched_rd_prio_en_i` tied to 1, `sched_wr_starve_i` = `BANK_WR_STARVE` (512), `sched_wr_burst_i` = `BANK_WR_BURST` (128) |
| `BANK_AP_DRAIN_ARMED`, `BANK_DRAIN_CLOSE_ARMED`, `BANK_AP_SIBLING_HOLD`, `BANK_ROW_FIRE_STALE` | 1 each | MC-034 / ISSUE-029 BANK_PICK knobs |
| `DIR_OWNS_ROWS`, `DIR_HOLD_IDLE` | 0, 0 | not taken |
| `DUAL_ISSUE`, `FAST_RD_RELEASE`, `FAST_REARM_SPAN` | pumice parameters (1 by default) | row lane and fast read release |
| `DEMAND_PIPE` | 1 | inert on BANK_PICK (see below) |

: Table M2.2: Record-store binding of mc_scheduler_plane in pumice_core

Ports specific to the record store, all to or from `u_rec_plane`:

- in: the head records `wr_head_i` / `wr_head2_i` / `rd_head_i` / `rd_head2_i`, the lanes `wr_lu_i` / `rd_lu_i`, the per-slot record facts `rd_slot_x_i` / `wr_slot_x_i`, the age flags `rd_sch_old_i` / `wr_sch_old_i` (in the store `FAIR_OLD_AGE` = `REC_FAIR_AGE` = 2048 cycles), and `ins_hold_i` (a refused insert for an open row during a batch);
- out: the streak-block mask and its controls (`wr_sch_blk_o`, `rd_sch_blk_o`, `sch_blk_act_o`, `sch_blk_chg_o`, `sch_blk_chg_{rd,wr}_bank_o`), `cand_bank_o` (the winner's bank, the store's `iss_bank_i`), `rd_opening_o` (read slots whose ACT just fired) and `pick_evt_o` (to the perf counters);
- tied off: `wr_sch_head_rel_i` / `rd_sch_head_rel_i` (16'd0) and the push `{bank, row}` ports (`'0`), read only by the per-entry arbiter and the row-hit tracker.

`DEMAND_PIPE = 1` is still passed (pumice TASK-063 round 7, when it moved the per-entry arbiter's open-row demand veto one stage later for 75 MHz). It has no effect on a BANK_PICK build, whose demand comes from the head records.

### Maintenance-slot mapping

`mc_training_plane` presents one maintenance request at a time. `pumice_core` wires it onto the plane's generic maintenance slot:

- `maint_req_i`      ← `trn_cmd_req_o` (`w_trn_req`)
- `maint_op_i`       ← `trn_cmd_op_o`
- `maint_bank_i`     ← `trn_cmd_bank_o`
- `maint_row_i`      ← `trn_cmd_row_o`
- `maint_col_i`      ← `'0`
- `maint_extra_i[0]` ← `trn_cmd_mrr_o`
- `maint_busy_i`     ← `cal_busy_o` (`w_cal_busy`)

`maint_grant_o` returns to the training plane as `trn_cmd_grant_i`, and the MRR flag comes back on `cmd_extra_o`, which `pumice_core` packs as `w_cmd_mrr`. The arbiter priority inside `mc_scheduler_plane` is init > refresh > maintenance > demand; see the [training-plane chapter](05_training_plane_macro.md) and the [training interface contracts](../ch04_apb_config/05_training_interface_contracts.md).

### Tie-offs and constants

Because pumice is a DDR2/LPDDR2 single-rank rock, several common features are disabled or tied off in `pumice_core`:

- `NUM_BG = 1` (default); `t_ccd_l_i`, `t_ccd_s_i`, `t_rrd_l_i`, `t_rrd_s_i` are tied to `8'd0`; `cmd_bg_o` is left open.
- `HAS_ZQ = 1'b0` (default): `zq_req_i` is tied to `1'b0`, `t_zqcs_i` to `16'd0`, and `stall_zq_o` / `zq_grant_o` are left open. ZQ calibration is handled by `mc_training_plane`, not the scheduler.
- `MAINT_EXTRA_WIDTH = 1` (default): the single-bit MRR flag is the only maintenance extra payload.
- `t_ccd_i` is driven from `w_t_ccd_eff`, the CSR value floored at `BURST_WORDS` (`pumice_core.sv:677`).
- `busy_o` is left open. `bank_row_active_o` / `bank_open_row_o` return to `mc_axi4_rec_plane` for the head records' hit flag; `cmd_accept_o`, `cmd_accept_op_o` and the `dbg_*` taps feed `mc_ocelus_plane`; the stall counters and page statistics (`stall_*_o`, `stat_*_o`) are routed out to `pumice_top`'s CSR telemetry.

## External boundaries

- **Record-store ports (to and from `mc_axi4_rec_plane`):** per-direction per-entry vectors (`*_sch_valid/bank/row/col/older/age_exceed/old/qos`, plus `wr_sch_pend`), the per-bank head records and lookup lanes, the per-slot record facts, the streak-block mask, `cand_bank_o`, `rd_opening_o`, `ins_hold_i`, write `commit_*` and read `issue_*` handshakes.
- **Command stream out (to `mc_dfi_2p1_plane`):** `cmd_valid/ready` + `{mrr, ap, col, row, bank, rank, op}`.
- **Maintenance channel in (from `mc_training_plane`):** `maint_req` + payload + `maint_grant` back.
- **Init in (from `mc_init_plane`):** `init_done_i` and the `init_cmd_*` command injection. The mode-register shadow (`cl_o` / `cwl_o` / `bl_o`) and the DFI init handshake belong to `mc_init_plane`, not this plane.
- **Config in:** JEDEC timings, refresh/programming parameters, `page_policy_i`, `page_mode_i`, `page_tr_init_i`, and scheduler knobs — all delivered from the CSR by name.

## Pumice integration details that stay

- **Single controller clock:** the plane runs on `aclk`; the only controller-to-PHY datapath crossing is inside `mc_dfi_2p1_plane`.
- **External CAMs:** the schedulable-entry / commit / issue ports remain external; the record CAMs live in `mc_axi4_rec_plane`.
- **Training priority and gating:** demand commands are blocked while `maint_busy_i` is asserted, and while `init_done_i` is low on every build (memory-controllers BUG-016, 2026-12-17); the training request obeys the init > refresh > training > demand priority cone. `maint_busy_i` is not a term of the maintenance grant (memory-controllers BUG-015, 2026-12-17: with it the LPDDR2 DQ calibration, which raises the busy while it waits, was never granted); the training plane's port ownership keeps ZQ and DQ calibration apart ([ch02/05](05_training_plane_macro.md)).

## Tests

The common `mc_scheduler_plane` owns the macro-level description of the pick machinery, bank/global timers, and command FIFO; see the [common MAS](../../../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md). In pumice, scheduler behaviour is exercised through `pumice_core` / `pumice_top` (`dv/tests/top/`). The two scheduler-level macro tests, `test_pumice_scheduler_plane.py` and `test_pumice_sched_matrix.py`, still named the removed `pumice_scheduler_plane` wrapper; both were removed from the pumice area 2026-10-13 (pumice tests target only pumice DUTs); no common-ip replacement exists yet. The page-policy sweep the matrix carried now lives in the pumice_top pairwise covering array (`dv/tests/top/test_pumice_config_sweep.py`).
