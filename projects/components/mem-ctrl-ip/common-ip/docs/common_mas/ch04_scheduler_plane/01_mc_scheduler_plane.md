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

# Chapter 4 — Scheduler Plane and Pick Machinery

This chapter documents the common `mc_scheduler_plane` and its two pick cores, selected by `SCHED_CORE`. Both are FR-FCFS schedulers; they differ only in the hardware that implements it. The per-entry arbiter (`mc_cmd_arb_frfcfs`, `MC_SCHED_FRFCFS`) classifies every pool entry each cycle. BANK_PICK (`mc_cmd_arb_bank`, `MC_SCHED_BANK_PICK`) picks among the per-bank head records the storage side registers. Which core and which store each product builds:

| Product | Pick core | Records from | BANK_PICK options |
|---|---|---|---|
| granite | BANK_PICK (the per-bank FIFO store refuses any other core, `granite_core` `$error`) | the per-bank FIFO store (`mc_bank_fifo_store`, lagged head and head2 records), back since 2026-12-18; on the record store from MC-045 (2026-12-15) until the Micro Architect reverted it | `DIR_OWNS_ROWS`, `DIR_HOLD_IDLE` 8, `HAS_RD_PRIO`, `BANK_AP_SIBLING_HOLD` (since 2026-12-19) |
| pumice | BANK_PICK, the only core it elaborates (`pumice_core` refuses `SCHED_CORE != MC_SCHED_BANK_PICK`) | the record store since memory-controllers MC-043 (2026-12-12) | `HEAD_EXACT`, `CAM_LOOKUP` = `MC_LU_ROW_HIT`, `DIR_ADAPT`, `HAS_STREAK_CAP`, `REC_LOCK` |
| gabbro | BANK_PICK | the per-bank FIFO store (`mc_bank_fifo_store`, lagged records) | `DIR_OWNS_ROWS`, `DIR_HOLD_IDLE` 8, `RESTART_QUIESCE` |
| scoria | BANK_PICK by default (`SCHED_CORE` is a build knob; 0 selects the per-entry arbiter) | the head-record CAM store (`mc_storage_plane` with `HEAD_REC_STORE`, exact records in the default build) | `HEAD_EXACT`, `CAM_LOOKUP`, `HAS_STREAK_CAP`; behavioural knobs at run time (`RUNTIME_POLICY_KNOBS`) |
| andesite | per-entry arbiter (`andesite_scheduler_plane` passes `MC_SCHED_FRFCFS`) | the per-entry CAM vectors | none |

: Pick core and record source per product

On the CAM stores BANK_PICK also consumes the CAM lookup lanes and runs the adaptive read / write switch (section 8.3; pumice TASK-063), and on the record store it adds the record lock beside the MC-037 streak cap (section 8.4). The per-entry arbiter stays intact and selectable as the A/B reference; pumice built it as its default until MC-043, and the per-entry history in sections 4 and 8.2 is pumice's. Both cores put their DUAL_ISSUE row lane through one block, `mc_row_lane` (memory-controllers MC-028, 2026-11-28; section 8.1). Until 2026-11-27 they were named `mc_cmd_arbiter` and `mc_bank_pick`; tracker items, dated reports and the formal history before that date use the old names. The surrounding plane-stack and descriptor-seam architecture are defined in the [Hardware Architecture Specification (HAS)](../../common_has/common_has_index.md); this chapter does not restate them.

### Figure 4.1: `mc_scheduler_plane` internal block diagram

![mc_scheduler_plane internal block diagram](../assets/graphviz/03_mc_scheduler_plane.png)

## 1. Top-level parameters

All parameters are declared at `macro/mc_scheduler_plane.sv:27-219`.

| Parameter | Default | Notes |
|---|---|---|
| `NUM_RANKS` | 1 | Rank count; drives `RKW` and `NUM_CS`. |
| `CMD_HISTORY_EN` | 0 | Arms the command-history checker child (built only when `HAS_CMD_HISTORY` is also 1). |
| `HIST_T_RCD`, `HIST_T_RP`, `HIST_T_RAS`, `HIST_T_RFC`, `HIST_T_WTR`, `HIST_T_RRD`, `HIST_T_FAW`, `HIST_T_RTW` | varies | History-checker timing parameters. |
| `NUM_BANKS` | 8 | Banks per rank; drives `BKW`. |
| `NUM_BG` | 1 | Bank groups; `>1` enables DDR4 L/S windows and `cmd_bg_o`. |
| `ROW_WIDTH` | 14 | Row-address width. |
| `COL_WIDTH` | 10 | Column-address width. |
| `AXI_ID_WIDTH` | 8 | AXI ID width; drives `IW`. |
| `NUM_ENTRIES` | 8 | CAM entries per direction; drives `PTRW`. |
| `AGE_WIDTH` | 16 | Age-counter width. |
| `CMD_FIFO_DEPTH` | 16 | Scheduler-to-DFI command FIFO depth. |
| `CMD_DELAY` | 6 | Fixed token delay between FIFO push and `cmd_valid_o`. |
| `FAST_RD_RELEASE` | 0 | 1 = a command skips `CMD_DELAY` while no write is in the line: left by a WR push (that WR takes the full delay), re-armed by one of two rules in `mc_cmd_release` (memory-controllers BUG-009). The span rule (`FAST_REARM_SPAN` 1) re-arms once every spacing an earlier delayed command started has expired at the DFI and the line is empty; the idle-run rule (0) waits for the line to be empty for `CMD_DELAY` + the largest programmed spacing. The parameter builds the path; `fast_rd_en_i` enables it at runtime. Granite and gabbro set both 1 and tie both runtime inputs high; pumice builds both and drives them from `SCHED_POLICY.fast_rd_release` and `SCHED_POLICY.fast_rearm_span`, both reset on; scoria builds the fast release without the span rule (the idle-run rule). The line itself is `mc_cmd_release` (section 7). |
| `FAST_REARM_SPAN` | 1'b0 | Build the span re-arm in `mc_cmd_release` (`g_span`, memory-controllers BUG-009); `fast_rearm_span_i` selects it at run time. 0, or the input low, is the idle-run rule, bit-identical to the plane before BUG-009 (`macro/mc_scheduler_plane.sv:53-56`). |
| `DIR_OWNS_ROWS` | 1'b0 | `mc_cmd_arb_bank`: the direction holding the bus (`r_dir`) may close the other direction's open row until its batch cap; 0 keeps the courtesy that withholds a PRE while the other direction's head hits the row. From the cap on the courtesy holds again, so the owner cannot close the row the waiting direction opens for the column that flips the bus. Gabbro and granite set 1 (`gabbro_pkg`, `granite_pkg` `GRANITE_SCHED_DIR_OWNS_ROWS`; granite passed neither this nor `DIR_HOLD_IDLE` on the record store, 2026-12-15 to 2026-12-18). Pumice passes 0 (the adaptive switch's blocked-owner close replaces it). |
| `DIR_HOLD_IDLE` | 0 | `mc_cmd_arb_bank`: the direction register also holds while the current direction has a queued head in any bank, for at most this many cycles without a command of its own (0 = off; the batch cap still bounds a run). Gabbro and granite set 8 (`GRANITE_SCHED_DIR_HOLD_IDLE`). With `DIR_OWNS_ROWS` it ended the one-bank-per-run lock of a mixed load on granite (board, 100 MHz, 2026-11-01, six runs each: mixed window read 202 -> 283 or 319 MB/s at power-on, 202 -> 330 open page, 197 -> 236 fixed open). |
| `HAS_RD_PRIO` | 1'b0 | `mc_cmd_arb_bank`: build the read-priority direction register (memory-controllers MC-024); the per-entry arbiter's equivalent is `FR_RD_PRIO`. Granite and gabbro set it from their package constants, pumice builds it as a constant 1, scoria builds it and selects it at run time (`macro/mc_scheduler_plane.sv:134`). |
| `CLOSE_ON_DRAIN` | 1'b1 | Per-entry arbiter: a column that is the last demand for its (bank, row) in the window issues as RDA / WRA (section 8.2). |
| `BANK_AP_DRAIN_ARMED` | 1'b0 | `mc_cmd_arb_bank` `AP_DRAIN_ARMED` (memory-controllers MC-034): under the runtime page policy a column also auto-precharges where the policy's predictor has armed its bank and no same-row entry is live behind it in either direction. 0 = `ap_close_i` alone. Pumice builds 1; granite and gabbro leave it 0 (`macro/mc_scheduler_plane.sv:60`; `fub/mc_cmd_arb_bank.sv:168-176`). |
| `BANK_DRAIN_CLOSE_ARMED` | 1'b0 | `mc_cmd_arb_bank` `DRAIN_CLOSE_ARMED` (pumice ISSUE-029): with the runtime page policy off (page mode 0) the close-on-drain auto-precharge also needs the policy's predictor to have armed the bank (`drain_close_ok_i`), the per-entry arbiter's rule. Without it every drained bank closed, and a page-hit write stream spread across banks paid an ACT per burst. Pumice builds 1; granite and gabbro leave it 0 (`macro/mc_scheduler_plane.sv:61`; `fub/mc_cmd_arb_bank.sv:177-186`). |
| `BANK_AP_SIBLING_HOLD` | 1'b0 | `mc_cmd_arb_bank` `AP_SIBLING_HOLD` (MC-034): a close-page auto-precharge is withheld while a same-row entry is live behind the column in either direction, as the per-entry arbiter's `w_ap_sibling` does. Pumice builds 1 (`BP_AP_SIBLING_HOLD`); granite builds 1 since 2026-12-19 (`GRANITE_AP_SIBLING_HOLD`, e6eec497f): on the per-bank FIFO store the same-row-behind facts are the bank queue's head2 and the other direction's head, and without the hold every close-page burst carried AP (board 2026-12-18: close_page 0.340x pumice, bank_interleave 0.774x; 2026-12-20: 1.000x and 0.958x). Gabbro leaves it 0 (`macro/mc_scheduler_plane.sv:62`; `fub/mc_cmd_arb_bank.sv:187-194`). |
| `BANK_ROW_FIRE_STALE` | 1'b0 | `mc_cmd_arb_bank` `ROW_FIRE_STALE` (MC-034): a main-lane ACT / PRE marks its pair stale for the next cycle too, so the row lane does not reload the same row command and fail it. Pumice builds 1; granite and gabbro leave it 0 (`macro/mc_scheduler_plane.sv:63`; `fub/mc_cmd_arb_bank.sv:195-203`). |
| `PREPICK_AP_LAST` | 1'b1 | Per-entry arbiter: the pre-pick's close-on-drain hint. 0 = the fire stage decides alone on live state (memory-controllers MC-031). Scoria builds 0. |
| `AP_NEXT_ROW_EARLY` | 1'b0 | Per-entry arbiter: the read row turn behind an RDA at the JEDEC floor (MC-032). Scoria builds 1. |
| `AP_GUARD_SAME_ROW` | 1'b0 | Per-entry arbiter: the auto-precharge column guard only against a column on a different row (memory-controllers BUG-007). Scoria builds 1. |
| `PRE_EARLY` | 1'b0 | Per-entry arbiter: the demand PRE classifies with its bank's last column still in the pipe and holds at the fire stage (BUG-007 gap 1). Scoria builds 1. |
| `AP_ON_CONFLICT` | 1'b0 | Per-entry arbiter: a column with no live same-row entry auto-precharges when another row's demand waits on its bank (BUG-007 gap 2). Scoria builds 1. |
| `FR_AP_DRAIN_OPEN` | 1'b0 | Per-entry arbiter `AP_DRAIN_OPEN`: close on drain under legacy open page (BUG-007 gap 2). Measured and not taken; scoria builds 0. |
| `FR_ANRE_LANE` | 1'b0 | Per-entry arbiter `ANRE_LANE`: `AP_NEXT_ROW_EARLY`'s ACT also beside other banks' pending columns, on the row lane (BUG-007 gap 3). Needs `AP_NEXT_ROW_EARLY`. Scoria builds 1. |
| `FR_REF_EARLY` | 1'b0 | Per-entry arbiter `REF_EARLY`: the refresh drain PRE and the ACT behind a REF classify early and hold at the fire stage (BUG-007). Needs `PRE_EARLY`. Scoria builds 1. |
| `FR_PRE_HOLD_HIT` | 1'b0 | Per-entry arbiter `PRE_HOLD_HIT`: no demand PRE on a bank whose open row still has live demand outside the pipe (memory-controllers ISSUE-012). Scoria builds 1. |
| `FR_RD_PRIO` | 1'b0 | Per-entry arbiter `RD_PRIO`: a read-priority direction register owns the column bus in place of the write-drain watermarks (BUG-007 gap 4). Scoria builds 1. |
| `FR_WR_STARVE`, `FR_WR_BURST`, `FR_DIR_IDLE` | 512, 128, 32 | Per-entry arbiter `RD_PRIO_WR_STARVE`, `RD_PRIO_WR_BURST`, `RD_PRIO_IDLE`: cycles a write may wait, write columns per hold (0 = no cap), idle owner cycles before the other side takes the bus. Scoria builds the defaults, which are BANK_PICK's MC-024 values. |
| `FR_FAST_CLASSIFY` | 1'b0 | Per-entry arbiter `FAST_CLASSIFY` (scoria TASK-010): the classify cone restructured for 100 MHz, cycle-identical (proven equal by yosys `equiv`). Scoria builds 1 (`macro/mc_scheduler_plane.sv:92-95`). |
| `ROW_HIT_HELD` | 1'b0 | Per-entry arbiter: an entry's row hit comes from a bit held per store slot (`mc_row_hit_track`, MC-033 cut 1) instead of a compare against the bank's open row. Built only with the BANK_PICK core off (`ROW_HIT_HELD_EFF`, `macro/mc_scheduler_plane.sv:597`); needs `rd/wr_push_*` and a store with `WR_MERGE_EN = 0`. Scoria passes 1, which takes effect only in its per-entry build. |
| `PP_OPEN_DRAIN_ARM` | 1'b0 | `mc_page_policy` `OPEN_DRAIN_ARM` (memory-controllers MC-035): the drain-close predictor also arms in page mode 0, and its history clears on a mode change. Scoria builds 1. |
| `DUAL_ISSUE` | 1'b0 | Build the pick core's row lane, `mc_row_lane` (section 8.1), on either core. Pumice passes it through `pumice_core`, `pumice_top` and `pumice_top_geared` (default 1 since 2026-11-27, pumice TASK-047); granite through `granite_core` and `granite_top_geared` (default 1 since 2026-11-16, MC-017); gabbro and scoria default it to 1 in their cores; andesite leaves it 0 and ties `dual_issue_en_i` low. The runtime enable is `dual_issue_en_i`. |
| `RUNTIME_PICK_MODES` | 1'b1 | Per-entry arbiter: 0 makes the `SCHED_POLICY` pick knobs (`sched_order_mode_i`, `sched_row_sel_i`, `sched_col_sel_i`, `sched_access_pref_i`, `sched_prio_sub_i`, `sched_qos_en_i`) their reset values and ignores the CSR inputs, so those selectors fold out (memory-controllers MC-009 step c). Passed only to `mc_cmd_arb_frfcfs` (`macro/mc_scheduler_plane.sv:111`; `fub/mc_cmd_arb_frfcfs.sv:247-254`, `486-491`). Granite passes 0. |
| `SCHED_CORE` | `MC_SCHED_BANK_PICK` | Pick core: `MC_SCHED_BANK_PICK` (1) = `mc_cmd_arb_bank` on the per-bank head records; `MC_SCHED_FRFCFS` (0) = `mc_cmd_arb_frfcfs` on the per-entry vectors. Granite, pumice, gabbro and scoria's default build select BANK_PICK; andesite selects the per-entry arbiter (table at the head of the chapter; `macro/mc_scheduler_plane.sv:112-116`; `includes/mc_common_pkg.sv:136-137`). |
| `RUNTIME_POLICY_KNOBS` | 1'b0 | Scoria TASK-012: the pick cores' behavioural parameters (`CLOSE_ON_DRAIN`, `PREPICK_AP_LAST`, `AP_*`, `PRE_EARLY`, `FR_*`, `BANK_AP_*`, `BANK_ROW_FIRE_STALE`, `DIR_OWNS_ROWS`, `DIR_HOLD_IDLE`, `PP_OPEN_DRAIN_ARM`) and BANK_PICK's read-priority inputs come from `knobs_i`, latched only at a quiescent point: no valid or pending entry in either direction and no command offered for `KNOB_QUIET` = 512 consecutive cycles (`g_knob_latch`). Until the first such point the parameters' values apply. Scoria builds 1 (`macro/mc_scheduler_plane.sv:141-149`, `1063-1137`). |
| `HAS_STREAK_CAP` | 1'b0 | Build the MC-037 row-hit streak cap with batch fairness by AXI ID, for both cores (section 8.4). Runtime `fair_en_i` / `fair_cap_i`. Pumice and scoria build 1; granite and gabbro leave it 0 (granite built it on the record store, 2026-12-15 to 2026-12-18) (`macro/mc_scheduler_plane.sv:150-164`). |
| `STREAK_COL_N` | 2048 | `REC_LOCK` builds: the column backstop of the streak cap, a power of 2 sized above the longest waiter-present same-row column streak of the perf suite (1,540, MC-043, 2026-12-12) (`macro/mc_scheduler_plane.sv:165-171`). |
| `HEAD_EXACT` | 1'b0 | The store's head records are exact (`mc_bank_head_records` `HEAD_EXACT`): passed to `mc_cmd_arb_bank` as `EXACT_REC` (no pop shadow), and the MC-037 streak block is applied inside the store, so the plane exports its block mask on `wr_sch_blk_o` / `rd_sch_blk_o` / `sch_blk_act_o` / `sch_blk_chg_o` and stops masking the records itself (`macro/mc_scheduler_plane.sv:172-182`). Pumice builds 1 (granite did on the record store, 2026-12-15 to 2026-12-18); scoria builds 1 in its default (pooled, exact) store. |
| `CAM_LOOKUP` | `'0` | Bit mask over `MC_LU_*`: the CAM lookup lanes BANK_PICK consumes from `wr_lu_i` / `rd_lu_i` (section 8.3). Set it to the store's `CAM_LOOKUP`. BANK_PICK only; inert on the per-entry arbiter, whose classify already scans the CAM. Pumice and scoria's exact build set `MC_LU_ROW_HIT`; granite and gabbro leave it `'0` (`macro/mc_scheduler_plane.sv:183`). |
| `DIR_ADAPT` | 1'b0 | `mc_cmd_arb_bank`: build the adaptive read / write switch (section 8.3), thresholds on the `dir_*` ports. BANK_PICK only. Pumice builds 1; granite (since the 2026-12-18 revert) and gabbro leave it 0 (`macro/mc_scheduler_plane.sv:184-187`). |
| `REC_LOCK` | 1'b0 | `mc_cmd_arb_bank`'s record lock on the record store's exact records (memory-controllers MC-043, section 8.4). Needs BANK_PICK, `HEAD_EXACT` and `HAS_STREAK_CAP`, or the plane refuses to elaborate (`g_bad_rec_lock`); with it the `fair_en_i` / `fair_cap_i` defaults become on / 32. Pumice builds 1 (granite did on the record store, 2026-12-15 to 2026-12-18) (`macro/mc_scheduler_plane.sv:188-195`, `508-510`). |
| `DEMAND_PIPE` | 1'b0 | Per-entry arbiter builds: the open-row demand vector that vetoes the page policy's idle timeout takes one more register stage (section 9). Built for pumice's per-entry arbiter (pumice TASK-063 round 7). Pumice still passes 1; on its BANK_PICK build it is inert. Granite and gabbro leave it 0 (`macro/mc_scheduler_plane.sv:196-204`). |
| `HAS_ZQ` | 1'b0 | Include ZQ calibration branch and tZQCS block. |
| `MAINT_EXTRA_WIDTH` | 1 | Width of `cmd_extra_o` / `maint_extra_i` (pumice=MRR, andesite=MPC[5:0]). |
| `HAS_INIT_SEQUENCER` | 1'b1 | Build the `mc_xddr2_init_sequencer` child; 0 takes the init stream from the `init_*_i` ports. |
| `HAS_MODE_REGISTER` | 1'b1 | Build the `mc_xddr2_mode_register` child (drives `cl_o`/`cwl_o`/`bl_o`). |
| `HAS_REFRESH_CTRL` | 1'b1 | Build the `mc_xddr2_refresh_ctrl` child; 0 takes refresh from the `refresh_*_i` ports. |
| `HAS_PAGE_POLICY` | 1'b1 | Build the `mc_page_policy` child; 0 takes the AP/timeout-PRE controls from the `ap_*_i` / `timeout_pre_*_i` ports and ties the page statistics to 0. |
| `PP_TIMEOUT_CLOSE` | 1'b1 | `mc_page_policy` `HAS_TIMEOUT_CLOSE` (pumice TASK-059): 0 compiles out the per-bank idle timers and the timeout-PRE request, so rows close only on drain (`macro/mc_scheduler_plane.sv:122`; `fub/mc_page_policy.sv:62-65`). |
| `PP_TELEMETRY` | 1'b1 | `mc_page_policy` `HAS_TELEMETRY`: 0 = the `stat_*_o` page counters read 0. Granite and gabbro build 0 (`macro/mc_scheduler_plane.sv:123`; `fub/mc_page_policy.sv:66-67`). |
| `BANK_TW` | 8 | Per-bank timer width (`mc_bank_timers` `TW`); 8 = the CSR field width. Narrower is safe for every CSR value through the out-of-range guard (section 6, memory-controllers ISSUE-010). Granite and gabbro build 5 (`macro/mc_scheduler_plane.sv:124`). |
| `BANK_EVT_REG` | `SCHED_CORE == MC_SCHED_BANK_PICK` | `mc_bank_timers` `EVT_REG`: the per-bank counters load one register after the core's fire strobe; readiness stays exact. On for the BANK_PICK core to take the counters off its fire cone (granite 100 MHz, 2026-10-28) (`macro/mc_scheduler_plane.sv:125-130`). |
| `HAS_STALL_STATS` | 1'b1 | `mc_cmd_arb_bank`: 0 = the `stall_*_o` counters read 0. Granite and gabbro build 0 (`macro/mc_scheduler_plane.sv:131`). |
| `HAS_CMD_HISTORY` | 1'b0 | Build the `mc_cmd_history_checker` child (simulation scoreboard). |
| `RESTART_QUIESCE` | 1'b0 | `mc_cmd_arb_bank` only: close every open bank while `init_done` is low (gabbro TASK-001 runtime restart). Demand is held while `init_done` is low on every build, with or without it (`w_dmd_en = init_done_i`, `fub/mc_cmd_arb_bank.sv:1823-1824`; memory-controllers BUG-016, 2026-12-17, before which a build without it let demand fire between init commands); the knob decides only whether open banks are closed first. Without it a restart with a row open loses writes, because the init PRE-all does not clear the bank image (memory-controllers BUG-018), so such a build may restart only when idle: no transaction in flight and every row closed (Micro Architect, 2026-12-21). Needs the BANK_PICK core and `HAS_INIT_SEQUENCER = 0`; and one rank; the plane refuses to elaborate otherwise. Gabbro builds 1; pumice and scoria pass their own `RESTART_QUIESCE` parameter. The runtime enable is `restart_quiesce_en_i` (`macro/mc_scheduler_plane.sv:135-140`, `503-506`). |
| `REF_HAS_POSTPONE`, `REF_HAS_PULLIN`, `REF_HAS_REFPB`, `REF_HAS_DRAIN_BURST` | 1'b1 | Feature reduction passed to `mc_xddr2_refresh_ctrl`. Granite builds all four 0. |
| `N_LU` | `NUM_BANKS` | Legacy lookup-width hint; kept for port compatibility with the pumice-era CAM lookup interface. |
| `RKW` | derived | `(NUM_RANKS>1) ? $clog2(NUM_RANKS) : 1`. |
| `NUM_CS` | `NUM_RANKS` | Chip-select count for rank-side tracking. |
| `CSW` | derived | `(NUM_CS>1) ? $clog2(NUM_CS) : 1`. |
| `BKW` | derived | `$clog2(NUM_BANKS)`. |
| `PTRW` | derived | `$clog2(NUM_ENTRIES)`. |
| `IW` | derived | `AXI_ID_WIDTH`. |
| `BGW_EFF` | derived | `(NUM_BG>1) ? $clog2(NUM_BG) : 1`. |

## 2. Top-level ports

Ports are declared at `macro/mc_scheduler_plane.sv:220-499`.

| Group | Signals | Direction | Width / type | Description |
|---|---|---|---|---|
| Clock/reset | `aclk`, `aresetn` | in | 1 | MC clock and active-low reset. |
| Config | `page_policy_i` | in | `page_policy_e` | OPEN / CLOSE selector (`2'h2`, the retired HAPPY_HYBRID, and `PAGE_POLICY_RSVD` are not CLOSE). |
| Config | `dual_issue_en_i` | in | 1 | Row-lane runtime enable (`DUAL_ISSUE` builds, both cores; ignored otherwise). The core gates it: DDR2, a row phase off both column phases, one column command per DFI word. |
| Config | `fast_rd_en_i` | in | 1 | Fast-release runtime enable (`FAST_RD_RELEASE` builds; ignored otherwise). Low gates the entry and clears fast mode, so the stream is the uniform-delay stream; it may change at any time. |
| Config | `fast_rearm_span_i` | in | 1 (default 0) | Selects the span re-arm on a `FAST_REARM_SPAN` build (memory-controllers BUG-009); 0 = the idle-run rule. |
| Config | `knobs_i` | in | `mc_sched_knobs_t` (default 0) | The pick cores' behavioural knobs (`RUNTIME_POLICY_KNOBS` builds; unread otherwise), latched at a quiescent point. |
| Config | `restart_quiesce_en_i` | in | 1 (default 1) | `RESTART_QUIESCE` runtime enable; hold it stable across a restart. |
| Streak cap | `fair_en_i`, `fair_cap_i`, `rd_push_id_i`, `wr_push_id_i` | in | 1, 8, `IW`, `IW` | `HAS_STREAK_CAP` (section 8.4): enable, cap in column commands (records under `REC_LOCK`; 0 = off) and the AXI ID of each AR / AW push. The enable and cap default to `REC_LOCK` / 32 on a `REC_LOCK` build, else 0 / 0; pumice drives them from `SCHED_FAIR_CFG` (0x1AC, `streak_en` reset 1, `streak_cap` reset 32). Granite has no `SCHED_FAIR_CFG` since the 2026-12-18 revert. |
| Scheduler CSR | `sched_order_mode_i`, `sched_row_sel_i`, `sched_col_sel_i`, `sched_access_pref_i` | in | 2 each | ORDER mode, row/col select, class preference. |
| Scheduler CSR | `sched_wr_high_wm_i`, `sched_wr_batch_max_i`, `sched_wr_low_wm_i` | in | 8 each | Write-batch watermarks and max; `sched_wr_batch_max_i` is also BANK_PICK's direction batch cap. |
| Scheduler CSR | `sched_rd_prio_en_i`, `sched_wr_starve_i`, `sched_wr_burst_i` | in | 1, 12, 8 | BANK_PICK read-priority mode (`HAS_RD_PRIO` builds, MC-024): select, write-starvation bound and write-hold cap. |
| Scheduler CSR | `sched_prio_sub_i`, `sched_qos_en_i` | in | 2, 1 | Read-vs-write tie-break and QoS enable. |
| Page-policy CSR | `page_mode_i`, `page_tr_init_i` | in | 3, 8 | Consumed by the `mc_page_policy` child (`HAS_PAGE_POLICY=1`). |
| Stall telemetry | `stall_bp_o`, `stall_refresh_o`, `stall_turnaround_o`, `stall_tccd_o`, `stall_actlimit_o`, `stall_banktimer_o`, `stall_noreq_o`, `stall_zq_o` | out | 32 each | Per-cause stall counters. |
| Page telemetry | `stat_page_hit_o`, `stat_row_hit_o`, `stat_page_miss_o`, `stat_page_empty_o`, `stat_act_o`, `stat_pre_o`, `stat_ref_o`, `stat_ref_busy_o` | out | 32 / `[NUM_BANKS][32]` | Page/policy telemetry. |
| Timing CSR | `memtype_i` | in | `memtype_e` | DRAM generation selector. |
| Timing CSR | `t_rcd_i`, `t_rp_i`, `t_ras_i`, `t_rc_i`, `t_wr_i`, `t_rtp_i`, `t_faw_i`, `t_rrd_i`, `t_wtr_i`, `t_rtw_i`, `t_ccd_i` | in | 8 each | Core JEDEC timing. |
| Timing CSR | `t_ccd_l_i`, `t_ccd_s_i`, `t_rrd_l_i`, `t_rrd_s_i` | in | 8 each | DDR4 long/short pair timing. |
| Timing CSR | `t_rp_ap_rd_i`, `t_rp_ap_wr_i` | in | 8 each | The tRP the bank timers' auto-precharge self-close reloads, per column path (`TIMINGS_RP_AP`, memory-controllers MC-020; granite, and pumice since MC-031). A core without the fields ties both to `t_rp_i`. |
| Refresh | `refresh_req_i`, `refresh_drain_i`, `refresh_kind_i`, `refresh_bank_i`, `refresh_grant_o`, `t_rfc_i`, `t_rfc_pb_i` | in/out | `BKW`/`16`/`8` | Refresh request/grant/recovery; the request ports are used only when `HAS_REFRESH_CTRL=0`. |
| ZQ | `zq_req_i`, `zq_grant_o`, `t_zqcs_i` | in/out | 1/1/16 | ZQ calibration (present when `HAS_ZQ=1`). |
| Maintenance | `maint_req_i`, `maint_grant_o`, `maint_op_i`, `maint_bank_i`, `maint_row_i`, `maint_col_i`, `maint_extra_i`, `maint_busy_i`, `maint_hold_i` | in/out | varies | Generic maintenance/training slot. `maint_busy_i` blocks demand only; on both cores it is not a term of the maintenance grant (section 8). |
| Init passthrough | `init_done_i`, `init_cmd_valid_i`, `init_cmd_op_i`, `init_cmd_bank_i`, `init_cmd_row_i` | in | varies | External init command stream; used only when `HAS_INIT_SEQUENCER=0`. |
| Init / MR child | `t_init_wait_i`, `t_dll_wait_i`, `t_mrd_wait_i`, `t_rp_wait_i`, `t_rfc_wait_i`, `mr0_i`..`mr3_i`, `init_restart_i`, `dfi_init_start_o`, `dfi_init_complete_i`, `init_done_o`, `cl_o`, `cwl_o`, `bl_o` | in/out | varies | CSRs and outputs of the built-in `mc_xddr2_init_sequencer` / `mc_xddr2_mode_register`. |
| Refresh child | `t_refi_i`, `refi_reload_i`, `refresh_burst_i`, `ref_postpone_i`, `ref_pullin_i`, `ref_mode_i`, `ref_trefi_pb_i`, `ref_trfc_pb_i` | in | varies | CSRs of the built-in `mc_xddr2_refresh_ctrl`. |
| Page-policy engine | `ap_mode_en_i`, `ap_close_i`, `timeout_pre_req_i`, `timeout_pre_bank_i` | in | 1/`[NUM_BANKS]`/1/`[BKW]` | External runtime AP and timeout-PRE controls; used only when `HAS_PAGE_POLICY=0`. |
| Write CAM | `wr_sch_valid_i`, `wr_sch_bank_i`, `wr_sch_row_i`, `wr_sch_col_i`, `wr_sch_older_i`, `wr_sch_pend_i`, `wr_sch_age_exceed_i`, `wr_sch_qos_i`, `wr_sch_head_rel_i`, `wr_commit_ready_i`, `wr_commit_ready_now_i`, `wr_commit_valid_o`, `wr_commit_slot_o` | in/out | varies | Write schedulable-entry vectors and commit handshake. `wr_sch_pend_i` is allocated-but-data-not-landed (close-on-drain demand); `wr_commit_ready_now_i` is the CAM's accept condition from registers, BANK_PICK's sink check. |
| Read CAM | `rd_sch_valid_i`, `rd_sch_bank_i`, `rd_sch_row_i`, `rd_sch_col_i`, `rd_sch_older_i`, `rd_sch_pend_i`, `rd_sch_age_exceed_i`, `rd_sch_qos_i`, `rd_sch_head_rel_i`, `rd_issue_ready_i`, `rd_issue_valid_o`, `rd_issue_slot_o` | in/out | varies | Read schedulable-entry vectors and issue handshake. |
| Record age gate | `rd_sch_old_i`, `wr_sch_old_i` | in | `NUM_ENTRIES` each (default all ones) | `REC_LOCK`: the record has been in the store at least the record plane's `FAIR_OLD_AGE` cycles; the streak cap's record trigger waits for an old waiter (section 8.4). |
| Head records | `wr_head_i`, `wr_head2_i`, `rd_head_i`, `rd_head2_i` | in | `mc_head_rec_t [NUM_BANKS]` each | The storage plane's registered per-bank records (chapter 3); read by BANK_PICK and by the BANK_PICK branch of the open-row demand. |
| CAM lookups | `wr_lu_i`, `rd_lu_i` | in | `mc_head_rec_t [MC_LU_N][NUM_BANKS]` each | `CAM_LOOKUP` lanes from the store; defaulted to 0. |
| Direction policy | `dir_adapt_en_i`, `dir_wr_hi_i`, `dir_wr_lo_i`, `dir_idle_i`, `dir_starve_i`, `dir_close_i`, `dir_close_excl_i` | in | 1, 6, 6, 8, 12, 4, 1 | `DIR_ADAPT` runtime thresholds (pumice: `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`); defaulted to 0, unread otherwise. The plane adds `t_rtw_i` / `t_wtr_i` as the turnaround costs. |
| Streak block | `wr_sch_blk_o`, `rd_sch_blk_o`, `sch_blk_act_o`, `sch_blk_chg_o` | out | `NUM_ENTRIES`, `NUM_ENTRIES`, 1, 1 | The MC-037 block mask for a `HEAD_EXACT` store (registers), and "the mask changes at the next edge" (under `REC_LOCK` the trigger only; a release does not resync); all 0 without the streak cap. |
| Streak block | `sch_blk_chg_rd_bank_o`, `sch_blk_chg_wr_bank_o` | out | `NUM_BANKS` each | `REC_LOCK` (MC-043 B2): the banks whose head records resync at a block change, always including the streaming bank; all ones otherwise. |
| Record facts | `rd_slot_x_i`, `wr_slot_x_i` | in | `[NUM_ENTRIES][MC_HX_W]` each | `REC_LOCK`: the record CAMs' per-slot flops (`MC_HX_MORE`, `MC_HX_MORE2`, `MC_HX_COLOK`, `MC_HX_GSOON`, `MC_HX_OLDEST`). Read by the plane's streak cap; the core reads the same facts from the candidate records. |
| Record insert | `ins_hold_i` | in | `NUM_BANKS` | `REC_LOCK` (MC-043 B1): a request for the bank's open row waits at the record insert (from `mc_axi4_rec_plane`, registered); close-on-drain does not close such a bank. |
| Record opening | `rd_opening_o` | out | `NUM_ENTRIES` | `REC_LOCK`: per read slot, an ACT for the slot's row fired (main or row lane) within the last two cycles. |
| Candidate | `wr_commit_cand_o`, `rd_issue_cand_o`, `cand_bank_o`, `cand_second_o` | out | 1, 1, `BKW`, 1 | BANK_PICK only, registers: the column the fire stage holds this cycle as coordinates (direction, bank, which head record); the FIFO store resolves them for its merge search. Tied 0 on the per-entry arbiter. |
| Read return | `rd_ret_busy_i` | in | 1 | The DFI plane's open read-return window (dfi_clk domain), synchronized to aclk in the plane; BANK_PICK keeps a REF out of it when `REF_WAIT_RD_RETURN` is set (default 0). |
| Store push | `rd_push_bank_i`, `rd_push_row_i`, `wr_push_bank_i`, `wr_push_row_i` | in | `BKW`, `ROW_WIDTH` | Bank and row of an AR / AW allocation, one cycle before the slot is visible. Read only by `ROW_HIT_HELD` builds; defaulted to 0 so other consumers need not connect them. |
| Command output | `cmd_valid_o`, `cmd_ready_i`, `cmd_op_o`, `cmd_rank_o`, `cmd_bank_o`, `cmd_bg_o`, `cmd_row_o`, `cmd_col_o`, `cmd_ap_o`, `cmd_extra_o` | out/in | varies | DFI command descriptor. |
| Row lane | `cmd2_act_o`, `cmd2_pre_o`, `cmd2_bank_o`, `cmd2_row_o` | out | 1, 1, `BKW`, `ROW_WIDTH` | The second command of the same word (valid with `cmd_valid_o`); constant 0 without `DUAL_ISSUE`. With a row command alone in the word, `cmd_op_o` is `OP_NOP`. |
| Bank state | `bank_row_active_o`, `bank_open_row_o` | out | `[NUM_RANKS][NUM_BANKS]`, `[NUM_RANKS][NUM_BANKS][ROW_WIDTH-1:0]` | Registered bank-state image. |
| Status | `busy_o` | out | 1 | `!init_done \|\| refresh_req \|\| cmd_fifo_valid \|\| any_bank_active` (internal init/refresh when the children are built). |
| Pre-FIFO accept | `cmd_accept_o`, `cmd_accept_op_o` | out | 1, `dram_op_e` | Same-cycle accept pulse and opcode. |
| Pick event | `pick_evt_o` | out | `mc_pick_evt_t` | The accepted command at the pick with its bank, row, auto-precharge and the row lane's ACT / PRE, bank and row; read by `mc_perf_counters` for the row outcome (memory-controllers MC-042). Unconnected = pruned. |
| Debug taps (chapter 11) | `dbg_dir_flip_o`, `dbg_dir_o`, `dbg_dir_cause_o`, `dbg_dir_batch_o`, `dbg_ref_pending_o`, `dbg_accept_to_pre_o` | out | 1, 1, 2, 8, 4, 1 | `mc_cmd_arb_bank`'s direction turn (pulse), the direction, why it turned (0 old-direction fire, 1 drained, 2 batch cap or the `DIR_ADAPT` permission, 3 read-priority write starvation) and the length of the batch that ended -- 0 on the per-entry arbiter; the refresh backlog (0 without `HAS_REFRESH_CTRL`); the accepted command is a page-timeout PRE. For `mc_ocelus_plane`; unconnected = pruned. |

## 3. Internal structure

The plane instantiates the blocks below in `macro/mc_scheduler_plane.sv`. The first four rows are the DDR2/LPDDR2-generation ("v2") children, each behind its `HAS_*` selector; with the selector at 0 the plane takes that function from its external ports instead. Until 2026-10-11 these children lived in pumice's `pumice_scheduler_plane` wrapper; they are now common-ip FUBs composed here. Granite, pumice, gabbro and scoria take init and the mode registers from outside (`HAS_INIT_SEQUENCER = 0`, `HAS_MODE_REGISTER = 0`); granite and pumice keep the built-in refresh controller and page policy, gabbro and scoria take refresh from their DDR3 controller.

| Instance | Module | Built when | Key parameters | Role |
|---|---|---|---|---|
| `u_init` | `mc_xddr2_init_sequencer` | `HAS_INIT_SEQUENCER` | `NUM_BANKS`, `ROW_WIDTH` | DDR2/LPDDR2 JEDEC init; drives `dfi_init_start_o` and the init command stream; produces `init_done`. |
| `u_mode_reg` | `mc_xddr2_mode_register` | `HAS_MODE_REGISTER` | `NUM_RANKS` | MR shadow updated by init writes; decodes `cl_o` / `cwl_o` / `bl_o`. |
| `u_refresh` | `mc_xddr2_refresh_ctrl` | `HAS_REFRESH_CTRL` | `NUM_BANKS`, `REF_HAS_*` | tREFI accumulator, postpone/pull-in, REFab/REFpb selection; enabled after `init_done`. |
| `u_page_policy` | `mc_page_policy` | `HAS_PAGE_POLICY` | `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH` | Runtime page-policy engine and page telemetry. |
| `u_bank_timers` | `mc_bank_timers` | always | `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH`, `BANK_LA` (4 per-entry arbiter, 2 BANK_PICK), `BANK_LA_AP` (BANK_PICK), `TW`, `EVT_REG` | Per-bank safe timers and open-row state. |
| `u_global_timers` | `mc_global_timers` | always | `NUM_BG`, `HAS_LS_PAIRS=(NUM_BG>1)` | Rank/global windows (tFAW, tRRD, tWTR, tRTW, tCCD, L/S pairs). |
| `g_hit_track.u_hit_track` | `mc_row_hit_track` | `ROW_HIT_HELD` and the per-entry arbiter | `NUM_BANKS`, `NUM_ENTRIES`, `ROW_WIDTH` | The row-hit bit held per store slot (section 4). |
| `g_streak_cap.u_blk_mask` | `mc_sched_blk_mask` | `HAS_STREAK_CAP` | `APPLY = !HEAD_EXACT` | Applies the MC-037 block mask to the head records and the lookup lanes BANK_PICK reads (a lagged store); passes them through for a `HEAD_EXACT` store, which applies the block itself (section 8.4). |
| `g_bank_pick.u_bank_pick` | `mc_cmd_arb_bank` | `SCHED_CORE == MC_SCHED_BANK_PICK` (granite, pumice, gabbro, scoria default) | `LA`, `HAS_ZQ`, `AP_DRAIN_ARMED`, `DRAIN_CLOSE_ARMED`, `AP_SIBLING_HOLD`, `ROW_FIRE_STALE`, `DIR_OWNS_ROWS`, `DIR_HOLD_IDLE`, `HAS_RD_PRIO`, `DUAL_ISSUE`, `RESTART_QUIESCE`, `RUNTIME_POLICY_KNOBS`, `EXACT_REC` (= `HEAD_EXACT`), `CAM_LOOKUP`, `DIR_ADAPT`, `REC_LOCK` | BANK_PICK: the FR-FCFS pick over the per-bank head records (section 8.3). With `DUAL_ISSUE` it holds the row lane, `g_lane2.u_row_lane` (`mc_row_lane`, section 8.1). |
| `g_arbiter.u_arbiter` | `mc_cmd_arb_frfcfs` | `SCHED_CORE == MC_SCHED_FRFCFS` (andesite; scoria with `SCHED_CORE` 0) | `NUM_BG`, `HAS_ZQ`, `MAINT_EXTRA_WIDTH`, `DUAL_ISSUE` | The per-entry arbiter: the FR-FCFS pick over every pool entry. With `DUAL_ISSUE` it holds the row lane, `g_lane2.u_row_lane` (`mc_row_lane`, section 8.1). |
| `u_cmd_release` | `mc_cmd_release` (holds `u_cmd_fifo`, `gaxi_fifo_sync`) | always | `CMD_W`, `CMD_FIFO_DEPTH`, `CMD_DELAY`, `FAST_RD_RELEASE`, `FAST_REARM_SPAN` | The command release line: the in-order scheduler-to-DFI FIFO, the `CMD_DELAY` token release and the fast-release bypass (section 7). |
| `g_cmd_history.u_cmd_history` | `mc_cmd_history_checker` | `HAS_CMD_HISTORY && CMD_HISTORY_EN != 0` | `NUM_RANKS`, `NUM_BANKS`, `HIST_T_*` | Simulation-only JEDEC sequencing scoreboard. |

`busy_o` is `!init_done || refresh_req || w_cmd_rd_valid || (|w_bank_row_active[0])` (`macro/mc_scheduler_plane.sv:1937-1938`).

## 4. Schedulable-entry view and unified prospect pool

The arbiter folds the two CAMs into one `POOL = 2*NUM_ENTRIES` vector: upper half writes, lower half reads (`fub/mc_cmd_arb_frfcfs.sv:1166-1175`). Each entry carries `{valid, bank, row, col}` and is classified as column, activate, or precharge against the registered bank image (the classify block opens at `fub/mc_cmd_arb_frfcfs.sv:1193`). Column eligibility further requires row hit, per-bank `bank_rdwr_ready`, the forward tCCD guard, safe turnaround, sink-FIFO room, and clear in-flight guards. This unified-pool refactor (adopted from pumice Task 4.5) is bit-identical to the earlier split loops (`../../mc_scheduler_knobs.md` §4.1). With `ROW_HIT_HELD` (memory-controllers MC-033; pumice's per-entry build, now scoria's) an entry's row hit is the `rd_sch_hit_i` / `wr_sch_hit_i` bit that `mc_row_hit_track` in the plane holds per slot -- the same compare, kept as a flop, proven equal in `formal/mc_common/mc_row_hit_track` -- instead of a per-entry compare through the bank mux; the plane takes the AR / AW push fields (`rd_push_*_i`, `wr_push_*_i`, defaulted inputs) to load it.

Pumice built `NUM_ENTRIES = 16` per direction on this core, a 32-entry pool (memory-controllers MC-031, taking granite's MC-015 depth). Its per-entry select spans the whole pool, so the select was restructured to close 75 MHz at that depth: STAGE-1b returns the argmax one-hot, the pre-pick takes bank, row and column by AND-OR instead of an encode then an N:1 mux, and `PREPICK_AP_LAST = 0` drops the pre-pick's close-on-drain hint (section 8.2).

With `ROW_HIT_HELD` (memory-controllers MC-033 cut 1) the row-hit term of that classification is not a compare. `mc_row_hit_track`, in the plane, holds one bit per store slot: loaded from a compare of the AR / AW push the cycle before the slot becomes visible, cleared when the bank closes, and recomputed against the broadcast row when the bank opens one (`mc_bank_timers` opens at most two a cycle). The arbiter reads it on `rd_sch_hit_i` / `wr_sch_hit_i`, and the plane's open-row demand reads its next state. The held bit equals the compare (`formal/mc_common/mc_row_hit_track`, unbounded); the classify cone loses 2N row compares and bank muxes. The push carries the slot's row only without write combining, so it is built only with `WR_MERGE_EN = 0`.

## 5. Generic maintenance slot

Rock-specific training/init/ZQ requesters collapse to a generic maintenance slot: `{maint_req_i, maint_grant_o, maint_op_i, maint_bank_i, maint_row_i, maint_col_i, maint_extra_i, maint_busy_i}` (`macro/mc_scheduler_plane.sv:360-367`). `maint_extra_i` is rock-defined (pumice=MRR, andesite=MPC[5:0]) (`fub/mc_cmd_arb_frfcfs.sv:240`; `../../mc_scheduler_knobs.md` §6.3). ZQ keeps its own `zq_req_i`/`zq_grant_o`/`t_zqcs_i` because the tZQCS window must block every other command (`fub/mc_cmd_arb_frfcfs.sv:356-358`, `622-631`). On BANK_PICK without `HAS_ZQ` the tZQCS counter and its nonzero flag are tied to constant 0 (`g_no_zq`, `fub/mc_cmd_arb_bank.sv:824-830`); they were a reset-only `ALWAYS_FF_RST` block with no else arm, which yosys-slang does not elaborate (memory-controllers BUG-014).

## 6. Bank and global timer parameterization

`mc_bank_timers` stamps one `mc_bank_timer` per `(rank,bank)` with advisory lookahead `BANK_LA`, which the plane sets to 4 for the per-entry arbiter and 2 for BANK_PICK (`BANK_LA_EFF`; BANK_PICK also sets `BANK_LA_AP`, the auto-precharge-aware lookahead that lets it request the ACT exactly tRP after an RDA / WRA self-close) (`macro/mc_scheduler_plane.sv:940-955`; `fub/mc_bank_timers.sv:41`; `fub/mc_bank_timer.sv:43`). Each timer is FSM-free — preset/decrement counters plus a row-open register — so a just-issued command is reflected one cycle later (`fub/mc_bank_timer.sv:12-17`).

The per-bank counters are `BANK_TW` bits (`mc_bank_timers` `TW`; 8 = the CSR width, granite and gabbro build 5). A narrow build is safe for every CSR value, not only the ones that fit (memory-controllers ISSUE-010): when any of the eight bank-timing CSRs exceeds `2^TW - 1`, the out-of-range guard (`g_ovf_guard` in `fub/mc_bank_timers.sv`) holds every bank's readiness, live and lookahead, for `G = 2 x max(t)` cycles after each command. `G` covers the longest window a command can start (the RDA/WRA self-close chain, recovery plus `tRP_AP`), so no window is enforced shorter than programmed; the cost is throughput, one command per `G + 1` cycles. In range the guard never arms and the outputs are the timers' own, identical to a `TW = 8` build (`formal/mc_common/mc_bank_timers`). Before the guard a narrow timer saturated the value, enforcing a programmed 40 as 31. The pick core's tRFC / tZQCS recovery counters (`mc_cmd_arb_bank`) are the full 16-bit CSR width; the `RFC_W` knob that narrowed them by the same saturation is retired.

`mc_global_timers` exposes DDR4 L/S windows via `NUM_BG`, `BGW`, and `HAS_LS_PAIRS` (`fub/mc_global_timers.sv:56-61`). The plane derives `HAS_LS_PAIRS = (NUM_BG > 1)` and takes the fired command's bank group from the upper bits of `evt_bank` (`macro/mc_scheduler_plane.sv:995-997`). When `HAS_LS_PAIRS=0` the L/S readiness outputs tie to 1 (`fub/mc_global_timers.sv:395-400`).

## 7. Output command descriptor

The FIFO write data is packed `{ap, col, row, bg, bank, rank, extra, op}` and unpacked in the same order at the output. A `DUAL_ISSUE` build prepends the row lane, `{act, pre, bank, row, ...}`. Both cores fire the lane only beside a main-lane column (section 8.1), so every word that carries a row command also carries a column. The per-entry branch still ORs the lane's fire into the push, and `mc_dfi_cmd_path` still drives nothing for a main `OP_NOP`; since MC-028 no core produces such a word. `CMD_DELAY` and `FAST_RD_RELEASE` treat the word as one command (`macro/mc_scheduler_plane.sv:1845-1878`).

The FIFO, the `CMD_DELAY` release and the fast-release bypass are one block, `mc_cmd_release` (`u_cmd_release`, `macro/mc_scheduler_plane.sv:1896-1929`), moved out of the plane unchanged by memory-controllers BUG-009 so it can be proved on its own (`formal/mc_common/mc_cmd_release`). Each pushed command takes a token that matures `CMD_DELAY` cycles later, so a write's data leads its command to the DFI. In fast mode (`r_fast`) a non-write command is released on push; a WR push clears fast mode and takes the full delay. Two rules re-arm it. The idle-run rule waits until the line has been empty (no push, FIFO empty, no token in flight) for `CMD_DELAY` + the largest programmed spacing. The span rule (`g_span`, `fub/mc_cmd_release.sv:222-290`) keeps a countdown `r_wait` of the longest spacing any delayed command started, loaded from each popped word's span (its own and its lane ACT / PRE), and re-arms when that reaches zero with the line empty, so a run of single reads after a write phase re-arms within the read spacing rather than a tRFC-class idle run. Neither rule re-arms while `hold_i` (the plane's `maint_hold_i`, the LPDDR2 ZQ hold) is high or for `CMD_DELAY` cycles after it falls: the hold is timed from the ZQ command's grant, that command may itself leave `CMD_DELAY` cycles late, and a zero-delay command right after the hold would shorten it on the wire (memory-controllers ISSUE-023). The `extra` field carries the maintenance value for generic maintenance commands; otherwise it is zero. This is the scheduler-side seam; DFI-generation packing is described in [DFI Boundary Lineage](../../03_dfi_boundary_lineage.md).

## 8. Fire-stage authority

The output stage is the sole timing authority. A registered pick fires only when the live per-bank and global readiness agree:

```
ACT:  bank_act_ready_i && tfaw_ok_i && trrd_ok_i && w_trrd_ls_ok && !w_zq_busy && !maint_busy_i
      && !(REF_EARLY && w_rfc_busy)
RD/WR: bank_rdwr_ready_i && w_col_row_ok && w_tccd_ls_ok && !w_zq_busy && !maint_busy_i
PRE:  bank_pre_ready_i && !w_zq_busy && !maint_busy_i
```

These terms are at `fub/mc_cmd_arb_frfcfs.sv:666-680`; `w_col_row_ok` (`:641-643`) requires the column's row to be the live open row (pumice TASK-044). Upstream classify and STAGE-1b masks are advisory. The rest of this section describes the per-entry arbiter; BANK_PICK's fire stage (`fub/mc_cmd_arb_bank.sv:1543` on) is the same authority over its winner register, holding a winner that waits on a timer and releasing one whose class no longer applies.

On BANK_PICK the same `maint_busy_i` block sits in the demand class check (`!maint_busy_i` on an ACT, `fub/mc_cmd_arb_bank.sv:1850`, and on the row lane's ACT, `:1951`), and every demand fire, the idle-timeout PRE included, also needs `w_dmd_en = init_done_i` (`:1823-1824`, `:1856`, `:1917`) on every build (memory-controllers BUG-016, 2026-12-17; it was `!w_rq_en || init_done_i`, which left demand enabled during init on a build without `RESTART_QUIESCE`). `maint_busy_i` is a demand block only. The maintenance grant, `w_maint_safe = w_all_act_ready && !w_rfc_busy && !w_zq_busy`, does not include it (memory-controllers BUG-015, 2026-12-17: the LPDDR2 DQ calibration is the source of its own busy, so with the term the calibration was never granted), matching the per-entry arbiter. The override re-checks safety as it fires, and a non-ZQ maintenance override also re-checks `maint_req_i` (`:1904-1908`), so a request withdrawn by `cal_abort` after the override was decided does not fire. Keeping two maintenance requesters apart is the training plane's port ownership (chapter 5), not this core's. Since 2026-12-21 (memory-controllers BUG-019) a request on the generic maintenance port also needs `w_maint_col_ok`: the forward tCCD count expired after the last RD and the tWTR window after the last WR, the JESD209-2F spacing from a column to an MRR; it also counts 24 cycles after a RD (`r_maint_rdq`), which covers RL + tDQSCK + BL/2, the spacing from a read to an MRW (the ZQ command). The same day (ISSUE-023) a maintenance request began to block demand on every bank and close the open rows through the refresh drain's PRE search, and `maint_hold_i` plus the two cycles behind a maintenance grant (`w_maint_quiet`) block every command, refresh included. `maint_req_i` tied 0 (gabbro, scoria, DDR2-only builds) leaves all of it inert.

A pick that fails the live check is normally **dropped**, not held, because CAM commit/issue are qualified by `w_fire_out` and the entry stays schedulable. `w_out_hold` keeps a pick in the output register instead in these cases, each bounded by a timer:

- an ACT blocked only by the rank-global tFAW / tRRD windows;
- an ACT whose bank is closed but not yet act-ready, or is auto-precharging (`r_ap_closing`) and not yet act-ready;
- with `REF_EARLY`, an ACT behind a REF while tRFC is still counting;
- a column on the live open row whose bank is not rdwr-ready but will be within the lookahead;
- with `PRE_EARLY`, a PRE whose bank is open and whose tRTP / tWR / tRAS is still counting within the lookahead (`w_pre_hold`).

A PRE to a bank that is not open, or is auto-precharging, is still dropped. The first case, the ACT held on tFAW / tRRD, is measured history:

- **pumice BUG-021**: dropping such an ACT regressed close-page throughput from the accepted 30.77% calibration to 18.57%; holding recovered to 30.14% (`fub/mc_cmd_arb_frfcfs.sv:602-611`; `../../mc_scheduler_knobs.md` §6.4).
- **scoria BUG-001**: 3/3 seeds failed with a global tRRD violation ("ACT only 1 cyc after another ACT"), leading to the `tfaw_ok_i`/`trrd_ok_i` fire-stage re-check (`fub/mc_cmd_arb_frfcfs.sv:610-618`; `../../mc_scheduler_knobs.md` §6.4).
- **ISSUE-002**: moving tFAW/tRRD to the classify mask drained the 3-stage pipeline and dropped close-page throughput from 30.77% to ~18% (`fub/mc_cmd_arb_frfcfs.sv:1194-1208`; `../../mc_scheduler_knobs.md` §6.4).

Other proven guard terms:

- **ONE-CYCLE BLIND SPOT**: turnaround history registers load the cycle after a fire, so a command picked in the same cycle another fires sees stale history. The fix adds an in-flight fire term to the live turnaround equations (`fub/mc_cmd_arb_frfcfs.sv:1776-1798`; `fub/mc_global_timers.sv:109-134`).
- **Parked-victim PRE guard**: a PRE leaves the registered row image stale for up to three cycles; a column picked against it lands on the closed row and wedges the AR-order drain. The column mask includes `!w_pre_col_guard` (`fub/mc_cmd_arb_frfcfs.sv:1005-1017`).
- **BUG-002 / tZQCS fire-stage block**: the tZQCS counter loads on accepted fire, so a classify-time check is one cycle early. Every demand-class fire gate includes `!w_zq_busy` (`fub/mc_cmd_arb_frfcfs.sv:622-631`, `666-680`). Refresh is placed above ZQ in the priority cone because inside tZQCS the refresh branch cannot run; `w_zq_safe` carries `!w_rfc_busy`, while refresh is kept out of the ZQ window by cone priority rather than a term on `w_ref_safe`, and the code warns not to "tidy" this into symmetry (`fub/mc_cmd_arb_frfcfs.sv:2276`, `2296-2299`, `2786-2794`).

### 8.1 The row lane, `mc_row_lane` (`DUAL_ISSUE`, both cores)

At DFI 1:2 with BL4 on x16, one column per MC cycle saturates the data bus, so
a single-issue scheduler spends a command slot of its own on every ACT and PRE:
9 slots per 8-column row on a bank walk even with bank preparation hiding tRCD.
The PHY takes a command on each DFI phase, so the second phase is free. Both
pick cores fill it through one block, `fub/mc_row_lane.sv` (memory-controllers
MC-014, pumice TASK-047; one block since MC-028). It has four stages.

#### Waveform 4.1: Row lane, one 8-column row at the board geometry, lane off and on

![Row lane: one 8-column row at the board geometry, lane off and on](../assets/wavedrom/01_row_lane_slots.png)

**Source:** [01_row_lane_slots.json](../assets/wavedrom/01_row_lane_slots.json)

The waveform shows one bank-interleaved row at the board geometry. With the
lane off, the next row's ACT takes a phase-0 slot of its own, so the row costs 9
slots. With it on, that ACT rides phase 1 (`row_phase`) beside a column, so the
row costs 8. The row's eight columns fill phase 0 either way.

| Stage | Rule |
|---|---|
| Candidates | Per (bank, direction) pair, from the core's registered requests (`act_req_i`, `pre_req_i`). A pair is a candidate only if its bank has no column pending in either direction (`col_pend_i`): such a bank is streaming an open row, where an ACT is impossible and a PRE would close the row under the column. A PRE must also be in the riding column's direction (`ride_wr_i`); an ACT must be too when `ACT_SAME_DIR` is 1. |
| Pick | ACT before PRE, then the age tie-break and the rotor (`aged_i`, `below_i`). A core with neither ties them low and gets the lowest pair. |
| Register | `{vld, pair, class}`. A hold keeps it, an update (`upd_i`) loads this cycle's pick, otherwise it is dropped. |
| Fire | On the live bank image: an ACT needs the bank closed, `bank_act_ready_i`, tFAW, tRRD and no tRFC; a PRE needs the bank open and `bank_pre_ready_i`; then the core's terms (`core_ok_i`, `core_fire_i`). A blocked command holds while the core still wants it (`core_ok_i`, and no tRFC for an ACT) and its bank is in the state it needs (closed or `closing_i` for an ACT, open for a PRE), and is dropped otherwise. Row commands consume no pool entry, so a drop is lossless. |

Everything into the candidate and pick stages is a register: neither core's
lane pick reads the main select. The row address is not the lane's. The per-entry
arbiter latches it with the pick (`r2_row`); the bank core looks it up from the
held pair's head slot at the fire, because a bank head can move while the lane
holds and a latched row would open a stale one.

**What each core feeds.**

| Input | `mc_cmd_arb_frfcfs` | `mc_cmd_arb_bank` |
|---|---|---|
| `col_pend_i` | the two column candidates' banks | every live pair whose class is a column |
| `ride_wr_i` | the riding column's direction | the batch direction `r_dir` |
| `ACT_SAME_DIR` | 1 | 0 |
| `aged_i`, `below_i` | tied low | the pool's age flags and the rotor mask |
| `closing_i` | auto-precharge and PRE closing | tied low |
| `upd_i` | the output register accepts | every cycle |
| `core_fire_i` | `cmd_ready_i` with a main-lane column | the main lane's column fires |

Both cores fire the lane only beside a main-lane column, never beside a row,
refresh, ZQ or maintenance command. A word therefore carries at most one row
command, tRRD and tFAW see at most one ACT per cycle, and the two lanes never
touch one bank in one word. The lane never blocks the main lane.

**Why `ACT_SAME_DIR` is per core.** MC-028 measured every rule the two cores
had done differently on both perf proxies (`ddr2_char_framework`, mixed,
`col_ilv` and `col_major`, 4 threads, 8,000 transactions each). Every rule
measured neutral on one core or both, and became common, except the ACT
direction. The per-entry arbiter's pool, then 8 entries per direction (16 since MC-031), cannot see the other direction's
coming stream, so an ACT for it opens a row the core closes again: mixed fell
20.8 % (367.5 to 291.2 MB/s) and PREs rose 59 %. The bank core's per-bank
queues do see that stream, and gating its ACTs to one direction cost it the open
row at the batch flip: mixed fell 4.8 % (557.1 to 530.3 MB/s). A PRE in either
direction cost the per-entry arbiter 1.8 % on mixed and the bank core nothing, so the
PRE rule is common. `col_ilv` and `col_major` were identical under every
variant, with 0 mismatches.

The hold rule shows why the default config alone was not enough. Holding on
the bank state without `core_ok_i` was neutral on both cores there, but on the
granite board's `bank_interleave` close-page cells it cost 10 to 17 % (row-hit
streams 518..583 to 485 MB/s, `col_major_bl4` 443 to 389). The bank core's
lane kept a command whose slot record had gone, or whose bank the main lane
had taken, until the bank changed state. The proxy in that config
(`TEST_ADDR_SCHEME=2 TEST_PAGE_POLICY=2 TEST_TREFI=780`) reproduces the board
to 1 MB/s; with `core_ok_i` in the hold it is the pre-MC-028 core cycle for
cycle, as are both cores on the default config.

**Around the lane.** In the per-entry arbiter the lane's register counts as a row
command in flight for every shadow the main lane's does (`w_inflight_preact`,
`w_if_preact_out`, `w_act_guard`, the speculative-hit and early-ACT forward
terms), and its fires feed `r_guard0`, `r_actg0`, `r_actsh_*`, `r_pre_closing`
and `r_preguard0`. In the bank core the main select masks the lane's pair the
cycle after a load or a fire, and while it holds with a column pending
(`w2_stale_nxt`). `mc_bank_timers` takes a second event set (`evt2_*`),
`mc_global_timers` sees the lane's ACT on `evt_act_i`, and `mc_page_policy`
takes it on `cmd2_*`. `mc_dfi_cmd_path` drives the lane with its own formatter
on `row_phase_i`, which also carries every main-lane non-column command. The
core enables the lane only with `row_phase` off `rd_phase` and `wr_phase`.

**Verification.** Each core's formal wrapper has a `dual` task: tRRD and tFAW
across both lanes, one row command per word, the runtime enable, the two lanes
on different banks, and the live gate. Its `dual_cover` reaches an ACT and a
PRE beside a column (`formal/mc_common/mc_cmd_arb_frfcfs`,
`formal/mc_common/mc_cmd_arb_bank`). `formal/mc_common/mc_row_lane` holds the
lane-off build to the cores before MC-028, cycle for cycle. The bench
`test_pumice_core_bankprep.py` (board geometry, bank-interleaved rows,
2026-11-03) went from 9 to 8 slots per row in both directions. Not lane-aware:
the scheduler-side and DFI-wire command-history checkers, the Ocelus accept tap,
and the DDR4 L/S windows (`NUM_BG > 1` builds leave the lane off).

### 8.2 Per-entry arbiter pick options (`mc_cmd_arb_frfcfs`)

Between 2026-11-29 and 2026-12-05 the per-entry arbiter gained the options below, to bring pumice level with granite's BANK_PICK core on the same workloads (memory-controllers MC-031, MC-032, MC-033 cut 1, BUG-007, ISSUE-012). Each is a build parameter; 0 is the arbiter before, cycle for cycle. The common default leaves every one off except `CLOSE_ON_DRAIN` and `PREPICK_AP_LAST`, so andesite is unchanged. Pumice built the set below until it left this core at MC-043 (2026-12-12); `scoria_core` passes the same values, which are the reset values of its runtime knobs (`RUNTIME_POLICY_KNOBS`, scoria TASK-012) and apply when scoria builds the per-entry arbiter. The plane passes them through under the names in section 1 (`FR_*` where BANK_PICK has a parameter of the same name). The BANK_PICK core ignores them.

| Option (arbiter name) | Default | Scoria (pumice until MC-043) | Item | Rule |
|------------------------|-------------|-------------|----------------|--------------------------------------|
| `CLOSE_ON_DRAIN` | 1 | 1 | `bf984205e`, 2026-10-14, no tracker item (live check: pumice TASK-044) | A column that is the last live demand for its (bank, row), with no same-row sibling in either direction (`w_ap_sibling`), issues as RDA / WRA when the page policy arms the bank. |
| `PREPICK_AP_LAST` | 1 | 0 | MC-031 | 0 drops the pre-pick's "youngest same-row" hint; the fire stage makes the same close on the live pool. The hint was the worst path at 16 entries. |
| `AP_NEXT_ROW_EARLY` | 0 | 1 | MC-032 | The next row's ACT classifies as closing from the RDA in the output register as it fires (reads only, while no column waits in the snapshot), and the new row's speculative column skips the AP column guard. |
| `AP_GUARD_SAME_ROW` | 0 | 1 | BUG-007 | The AP column guard holds a candidate only when it is on a different row from a column in flight on its bank; a same-row candidate is the sibling that keeps the row open. |
| `PRE_EARLY` | 0 | 1 | BUG-007 gap 1 | A row-miss entry classifies as a PRE once no live entry hits the open row outside the pipe and no row command to the bank is in flight; the fire stage holds it for tRTP / tWR / tRAS. |
| `AP_ON_CONFLICT` | 0 | 1 | BUG-007 gap 2 | A column with no live same-row sibling auto-precharges when another row's demand is queued on its bank (`w_ap_conflict`), in every page mode. |
| `AP_DRAIN_OPEN` | 0 | 0 | BUG-007 gap 2 | Under page mode 0 with no runtime policy, a column with no live same-row sibling auto-precharges. Not taken. |
| `ANRE_LANE` | 0 | 1 | BUG-007 gap 3 | `AP_NEXT_ROW_EARLY`'s ACT also classifies beside other banks' pending columns when the row lane runs, rides lane 2, and has the fired-ACT guard waived. |
| `REF_EARLY` | 0 | 1 | BUG-007 | The refresh drain PRE is guarded only against row commands in flight; the ACT behind a REF classifies while tRFC counts and holds at the fire stage for the rest. |
| `PRE_HOLD_HIT` | 0 | 1 | ISSUE-012 | No demand PRE on a bank while a live entry (valid or pending) still hits its open row outside the pipe; under `RD_PRIO`, an entry of the owning direction. Refresh and ZQ drain PREs are not held. |
| `RD_PRIO` + three limits | 0 | 1 | BUG-007 gap 4 | A direction register owns the column bus in place of the write-drain watermarks (below). |
| `ROW_HIT_HELD` | 0 | 1 | MC-033 cut 1 | The row hit is the held per-slot bit (section 4). |

: Per-entry arbiter pick options, defaults and scoria's build

**Auto-precharge and the AP column guard.** Under an auto-precharge page mode the AP column guard keeps a column away from a bank whose earlier column may close the row. Before `AP_GUARD_SAME_ROW` it refused every column while another column to the bank was in the pick pipeline, so a row's columns went one pipeline transit (4 cycles) apart. The fire stage drops the AP whenever a same-row sibling is live, and the refused candidate is that sibling, so the guard now applies only across rows, by a direct row compare against the pre-pick columns and the output register. `AP_ON_CONFLICT` makes the close that a queued row miss needs anyway at tRTP / tWR + tRP_AP instead of a demand PRE through the pick. A drained queue still leaves the row open, the open-page promise to a late same-row access. `AP_DRAIN_OPEN` would close on drain as well; it gained a little on random traffic but failed eight `pumice_core` cells, because a page-hit read stream under a 200-cycle read latency closes its row whenever the window runs dry, and `mc_page_policy` records a mode-0 auto-precharge as a predicted close and then vetoes the mode-3 timeout. Page mode 0's drain close is instead the page policy's predictor (`PP_OPEN_DRAIN_ARM`, MC-035).

**The row turn.** Three options shorten the gap between a row's last column and the next row's first.

- `AP_NEXT_ROW_EARLY` takes the read turn to tRTP + tRP_AP + tRCD by classifying the ACT one cycle before `r_ap_closing` sets and letting the new row's speculative column past the AP guard. Both terms are needed; each alone moved the cycle to the other. It applies to reads only: a write-side ACT that early waits out tWR + tRP_AP_WR at the fire stage and freezes the pipe. The fire stage's live-row check stays the authority for the speculative column (`a_col_live_row`).
- `ANRE_LANE` lets that ACT ride the row lane beside another bank's column, so `bank_interleave` reads reach each bank at tRC rather than tRC + 1.
- `PRE_EARLY` classifies the demand PRE while its bank's last column is still in the pipe. STAGE-1b keeps it out of the pre-pick while a column to that bank sits there, so it cannot overtake the column, and the fire stage holds it (`w_pre_hold`) rather than dropping it.

`PRE_HOLD_HIT` is the rule that keeps the early PRE from closing a row that is still wanted. The fire stage already demotes a column's auto-precharge while a same-row sibling is live, but the plain PRE classify checked only the column guards, so a younger row miss on the bank could take a PRE, usually on the row lane, while the sibling waited its turn in age order, and the sibling then re-opened the same row. On `bank_interleave` col_major AxLEN 16 the proxy showed 568 write-phase and 760 read-phase PREs each followed two cycles later by an ACT to the row they closed. The hold uses the same per-bank scan as `PRE_EARLY` (`w_bk_open_own`). A per-bank in-order core cannot make this mistake, because the miss queues behind the row's entries.

**The refresh turn.** `REF_EARLY` removes the four cycles a refresh cost the per-entry arbiter over BANK_PICK on a streaming row: the drain PRE is held at the fire stage for tWR / tRTP instead of being re-guarded behind the last column, and the ACT behind the REF classifies at three cycles of tRFC to go and is held for the rest. The fire stage checks tRFC itself. It needs `PRE_EARLY` for the PRE hold.

The row lane drops a held command when a refresh or ZQ request is pending (`w2_core_ok`, memory-controllers BUG-006). A refresh issues no columns, so a lane command held through it could never fire, and because the held command counts as a row command in flight it kept the refresh from ever becoming safe. The bank core already dropped its hold on refresh.

**Read priority.** `RD_PRIO` is BANK_PICK's MC-024 direction register on the per-entry pick. Only the owning direction's columns enter the pre-pick and fire; the other direction's ACT and PRE run only on banks where the owner has no live entry (`r_bk_rd_dmd`, `r_bk_wr_dmd`), so they prepare idle banks and never close the owner's rows. Reads own by default and run uncapped. The writes take the bus when a write has waited `RD_PRIO_WR_STARVE` cycles with no write column fired, when the reads run dry, or when the owner has fired no column for `RD_PRIO_IDLE` cycles with the other side queued. A write hold ends after `RD_PRIO_WR_BURST` columns (0 = no cap) with reads queued, or when the writes run dry. With it on the write-drain watermark CSRs (`sched_wr_*_wm_i`, `sched_wr_batch_max_i`) are inert. Before it a read whose row was closed needed a PRE on a bank the writers kept hitting, row hits beat it every cycle, and on a four-generator mixed run the reads waited out the whole write stream (read latency up to 2,960 cycles).

**Verification.** The arbiter's formal wrapper (`formal/mc_common/mc_cmd_arb_frfcfs`) builds each option set as a task: `prove_pal0` (`PREPICK_AP_LAST = 0`), `prove_anre` (MC-032), `prove_rhh` (MC-033), `prove_agsr` / `cover_agsr` (`AP_GUARD_SAME_ROW`), `prove_fr36` / `cover_fr36` (the BUG-007 set) and `prove_fr38` / `cover_fr38` (that set plus `PRE_HOLD_HIT`, pumice's build at the time and scoria's now). `a_no_col_after_ap` (no column to a bank its auto-precharge closed until an ACT), `a_pre_live` and `a_ap_no_sibling` run in every task. `make equiv` and `make equiv_pumice` prove the MC-032 per-bank fold of the classify terms equal to a golden copy (yosys `equiv_induct`).

### 8.3 BANK_PICK on the CAM stores (`mc_cmd_arb_bank`)

BANK_PICK is the FR-FCFS pick over per-bank head records: per (bank, direction) pair it forms one candidate from the storage plane's registered records, classifies it against the bank image (column, ACT or PRE), picks one winner a cycle ahead of its fire, and re-qualifies it at the fire stage against the live timers. On gabbro the records come from the per-bank FIFO store (lagged). Pumice TASK-063 (2026-12-07) put BANK_PICK on the head-record CAM store (chapter 3) and added two CAM-side features behind parameters that default off, so a build without them is bit-identical (formal `equiv` against the reference passes): the CAM lookup consumer (`CAM_LOOKUP`) and the adaptive read / write switch (`DIR_ADAPT`). Scoria builds both on its head-record CAM store; pumice (MC-043) builds both on the record store, whose exact records carry one record per AR / AW page chunk, and adds the record lock (section 8.4). Granite built the same set on the record store from MC-045 (2026-12-15) until the 2026-12-18 revert; on the per-bank FIFO store it builds neither.

### Figure 4.2: BANK_PICK on the CAM stores

![BANK_PICK on the CAM stores](../assets/graphviz/10_mc_cmd_arb_bank.png)

**Source:** [10_mc_cmd_arb_bank.dot](../assets/graphviz/10_mc_cmd_arb_bank.dot)

| Parameter (`mc_cmd_arb_bank`) | Plane parameter | Default | Meaning |
|---|---|---|---|
| `EXACT_REC` | `HEAD_EXACT` | 0 | The records carry no one-cycle lag, so the pop shadow is not built: the candidate is always the head record (`cand_second_o` reads 0) |
| `CAM_LOOKUP` | `CAM_LOOKUP` | `'0` | Lookup kinds consumed from `wr_lu_i` / `rd_lu_i`; each kind is one override of the pair candidate |
| `DIR_ADAPT` | `DIR_ADAPT` | 0 | The adaptive read / write switch; runtime thresholds on the `dir_*` ports |
| `REC_LOCK` | `REC_LOCK` | 0 | The record lock (section 8.4); needs `EXACT_REC` (`g_bad_rec_lock` elaboration error) |

: BANK_PICK CAM-store parameters

*Parameter block:* `fub/mc_cmd_arb_bank.sv:160-345` (these four at `:270-341`).

#### The pair candidate

Stage 0 forms each pair's candidate from flops only (`fub/mc_cmd_arb_bank.sv:585-646`):

- **Lagged records** (`EXACT_REC = 0`: the per-bank FIFO store (gabbro), and the head-record CAM store in its lagged forms). A record still shows a popped entry the cycle after its column fired. The pop shadow `r_shadow` (one-hot, the pair whose column fired last cycle) makes that pair's candidate `head2` for one cycle; no slot compare sits at the head of the fire cone.
- **Exact records** (`EXACT_REC = 1`). The record has already moved on, so `r_shadow` is never set and the candidate is always `head`.
- **Row-hit lookup** (`CAM_LOOKUP` with `MC_LU_ROW_HIT`). When the bank's lookup lane holds a row hit and the pair's head is either absent or neither a row hit nor age-exceeded, the lane's entry becomes the candidate (`w_cand_lu`): a column instead of a PRE, FR-FCFS inside the bank. An age-exceeded head is never overtaken, which is the starvation bound. The head-valid term matters: a record can carry `hit` or `age_exceed` with `vld = 0` (a resync, or the plane's streak mask), and must not then block the lane. Under `REC_LOCK` a hit head that is same-ID gated (`gated`: it can request no column until an older record of its AXI ID retires) does not hide the lane either; a lane column taken past such a head never auto-precharges (`w_lane_held`), because an older record of the bank waits on that row (MC-043 review finding 2). The lane's hit is the record's (registered row image, one cycle stale); the fire stage re-qualifies it against the live bank timers exactly as it does the head's.
- **Lane re-take on a lagged store.** The cycle after a column fired from a lookup lane (`r_shadow_lu`, one-hot), the pair takes the lane again if it is valid, otherwise its head, never `head2`: the pop shadow's `head2` can be the entry just fired. This is correct because the lagged lane registered at the fire's edge already excludes the popped slot (`mc_bank_head_records` A/B select, chapter 3). The earlier guard left the pair with no candidate for that cycle, so lane columns issued every other cycle; the re-take took multigen incremental from 0.825 / 0.840 to 0.978 / 0.984 of the per-entry arbiter (pumice TASK-063 tweak 1). With the pop select removed from the lane, the `bank_mix` cells hang on both lagged builds (the mutant check).

| Case (per pair) | `r_shadow` | `r_shadow_lu` | Head record | Lane valid | Candidate |
|---|---|---|---|---|---|
| head is a hit or aged | 0 | 0 | valid, and `hit` or `age_exceed` | x | `head` |
| no lane | 0 | 0 | x | 0 | `head` (possibly invalid) |
| row-hit lookup | 0 | 0 | invalid, or valid with no hit and not aged | 1 | lane (`w_cand_lu = 1`) |
| pop shadow (lagged) | 1 | 0 | x | x | `head2` |
| re-take after a lane column (lagged) | x | 1 | x | 1 | lane |
| re-take, lane empty | x | 1 | x | 0 | `head` |

: BANK_PICK pair candidate (CAM_LOOKUP with MC_LU_ROW_HIT)

`r_shadow_lu` implies `r_shadow` (both mark the pair that fired last cycle), so the re-take row overrides the pop shadow. `r_shadow_lu` is set only on a lagged build with lookups (`(CAM_LOOKUP != 0) && !EXACT_REC`) when the fired pair's candidate was a lane's (`fub/mc_cmd_arb_bank.sv:2585-2586`). The decision table with its invariants is computed in the pumice signal-contracts workbook. The `CAM_LOOKUP` parameter comment (`fub/mc_cmd_arb_bank.sv:286-290`) still describes the rule before the re-take (no candidate for that cycle); the code at `:631-639` is the re-take described here.

#### Waveform 4.2: CAM_LOOKUP lane fire and re-take on a lagged store (simulated)

![CAM_LOOKUP lane fire and re-take](../assets/wavedrom/04_cam_lookup_lane_retake.png)

**Source:** [04_cam_lookup_lane_retake.json](../assets/wavedrom/04_cam_lookup_lane_retake.json). Captured from a Verilator run of the real `mc_bank_head_records` (lagged, `CAM_LOOKUP` = `MC_LU_ROW_HIT`), `mc_bank_timers` and `mc_cmd_arb_bank` (`EXACT_REC` 0, `CAM_LOOKUP` 1, `DIR_ADAPT` 1, `CLOSE_ON_DRAIN` 1, tRCD 3, tRP 3) fed by a behavioural CAM; the head and foot of the figure carry the full settings.

Reads to bank 0 arrive at cycles 2-6: slot 0 on row 5, slot 1 on row 7, slots 2-4 on row 5. The ACT of row 5 fires at 6 and the head record shows "s0 hit" from 8; the lane shows s0 from 9, a cycle behind the head's `hit` because it ranks on the held per-slot hit. RD s0 fires at 10 from the head. At 11 the pop shadow (`r_shadow`) makes the candidate `head2` = s1, a miss, so nothing fires; the lane has already moved to s2 (formed without the popped s0), but the override is gated by `!r_shadow`. At 12 the head is "s1 miss", not age-exceeded, and the lane overrides it: RD s2 fires (`w_cand_lu` = 1). At 13 and 14 `r_shadow_lu` re-takes the fresh lane: RD s3, then RDA s4 (auto-precharged, nothing on row 5 behind it). Three lane columns issue on consecutive cycles; before the re-take the pair idled a cycle after each. Row 7 is then opened (ACT at 19) and RDA s1 fires at 23.

#### The adaptive read / write switch (`DIR_ADAPT`)

Without it BANK_PICK turns the bus the moment the current direction has no column pending, or holds a fixed `DIR_HOLD_IDLE`. On pumice's concurrent `col_major_interleaved` cell that rule turned the bus 97 times where the per-entry arbiter turned 10, and a fixed hold of 8 fixed that one cell only. The Micro Architect asked for an adaptive mechanism; `DIR_ADAPT` ports the per-entry arbiter's `RD_PRIO` register and its write-drain watermarks to BANK_PICK (`fub/mc_cmd_arb_bank.sv:294-331`, `g_dir_adapt` at `:2212-2311`). Pumice builds it; granite built it only on the record store (2026-12-15 to 2026-12-18).

The bus leaves the owning direction `r_dir` only when the other side has a live head and one of the terms below holds (`w_adapt_go`). Every term is a flop or a registered compare, so nothing on the fire cone feeds it:

| Term | Register | Set when |
|---|---|---|
| owner dry | (records) | no schedulable head of the owner's direction in any bank (`!w_cur_live`) |
| owner stalled | `r_stalled` | `r_cur_idle >= max(dir_idle_i, turnaround)`: no column of its own for that many cycles; the turnaround is `dir_t_rtw_i` (tRTW) leaving reads, `dir_t_wtr_i` (tWTR) leaving writes, so a drought shorter than the switch would cost is waited out |
| other side starves | `r_starved` | `dir_starve_i != 0` and `r_oth_wait >= dir_starve_i`: the other side has waited that many cycles with no column of its own |
| write pressure (reads own) | `r_drain`, `r_rd_turn` | the write depth (schedulable `head` + `head2` records over all banks, the same measure on the CAM and the FIFO store) reached `dir_wr_hi_i` (0 = off); it releases at `dir_wr_lo_i`. The term is off while `r_rd_turn` is set: the bus has turned to the reads and no read column has fired since (memory-controllers ISSUE-020) |
| batch cap (writes own, no pressure) | `r_batch_done` | the write hold reached `dir_batch_max` / the write burst, with no write pressure left |

: DIR_ADAPT switch terms

`r_cur_idle` clears on a turn and on a column fire of the owner's direction; `r_oth_wait` clears on a turn, when the other side has no live head, and on a column fire of the other direction. The three flags are the counters' compares one cycle late, except at a turn: there `r_starved` loads 0, `r_stalled` loads "the new direction's threshold is 0" and `r_own_blk` loads `dir_close_i == 0`, the compares on the cleared counters under the new direction (memory-controllers ISSUE-018). Loaded from the old counters, they described the hold that had just ended for one cycle; with the old side still requesting a column, `w_adapt_go` turned the bus straight back before the new side's column could fire, every `dir_starve` + 2 cycles, and the waiting side was never served (formal `mc_dir_adapt` task SERVE). The same fix applies to the read-priority write-starvation flag (`r_wr_starved`, `HAS_RD_PRIO`): it loads from the counter's next value, so a write column fire clears it at that edge rather than one cycle later, when it had turned the bus straight back to the writes after a starvation turn to the reads (SERVE_RP). With `dir_adapt_en_i = 1` the permission replaces the old rule in `w_xdir_ok` and in the direction next state, where a turn needs `w_adapt_go` and a column of the other direction ready (`fub/mc_cmd_arb_bank.sv:1234-1236`, `:2313-2369`).

**The read turn stands against the write drain (`r_rd_turn`, memory-controllers ISSUE-020, the Micro Architect 2026-12-16: starvation wins).** Without it a deep write queue (`r_drain`) undid a starvation or stall turn to the reads the next cycle, before the read column picked under the old direction could fire, so `SCHED_DIR_STARVE` was no bound while the drain was armed. `r_rd_turn` sets on a turn from writes to reads that no read column paid for, and clears on a read column fire or a turn back to writes (`fub/mc_cmd_arb_bank.sv:2220-2263`). While it is set the write-pressure term cannot turn the bus. The other exits stay open: the reads running dry, stalling (`r_stalled`), the writes' own starvation (`r_starved`) and the read-priority write-starvation turn. A read that cannot fire therefore holds the writes out for at most the stall threshold, max(`dir_idle`, tRTW) + 1 cycles. This is a latency bound for the reads, not a bandwidth share: with the drain still armed they get about one column per starvation window. Two branches still come first: a column fire of the other direction turns the bus (unless it is the leftover right after a turn), and the read-priority write-starvation term (`HAS_RD_PRIO`) hands the writes the bus. With `dir_adapt_en_i = 0` the register runs as before.

**Starvation yields the row preference (`w_row_yield`, memory-controllers BUG-020).** The starvation turn needs a column ready on the waiting side. A side whose bank holds the owner's row has only a PRE or an ACT, and the row preference (`w_row_pref_mask`) and the owner's short-hop hint keep the owner's row commands first until the batch cap; under `DIR_ADAPT` the cap is never reached, so such a side waited until the owner drained (one writer and two readers on one bank: 3,318-25,620-cycle writes at every `starve`). `w_row_yield = w_dir_batch_done || (dir_adapt_en_i && r_starved && !w_oth_col_req)` now turns the preference and yields the hint the way the cap does, for a starved side with no column request of its own (registered requests; with one, the starvation turn already serves it) (`fub/mc_cmd_arb_bank.sv:1163-1180`): the starved side's PRE / ACT goes first, its first column fires and the cross-direction fire turns the bus.

**The owner's close.** BANK_PICK's precharge courtesy withholds a PRE on a row the other direction's head hits. With the switch alone, concurrent `col_major_interleaved` ran exactly 64 columns per direction and turned 58 times: the injector's 8-burst window wraps to bank 0 after one bank pass, the waiting side has opened bank 0 for its queued hits, and the owner's only heads (banks 0 and 1) are misses on those rows, so the courtesy parked the owner until the stall term turned the bus. `DIR_ADAPT` lets a blocked owner close such a row: `w_own_blk` is set when the owner has had no column of its own for `dir_close_i` cycles while it has a live head, and, with `dir_close_excl_i`, only while it has no column request in any bank; the PRE classify then ignores the courtesy for the owner's pairs (`fub/mc_cmd_arb_bank.sv:886-894`, `:2299-2300`). `dir_close_i = 0` closes at once, as the per-entry arbiter's owner does: 9 turns where the per-entry arbiter turned 10, with read runs of 434-494 columns. One, two or four idle cycles first turned 19 times (0.89 / 0.85 / 0.81x). `dir_close_excl_i` helped windows mixed (0.889 to 0.915) but cost concurrent `col_major_interleaved` 0.980 to 0.933, so it resets off.

| Port | Pumice CSR field | Reset | Meaning |
|---|---|---|---|
| `dir_adapt_en_i` | `SCHED_DIR_ADAPT.en` (0x1D0 bit 0) | 1 | 1 = the adaptive switch; 0 = the register as before |
| `dir_close_excl_i` | `SCHED_DIR_ADAPT.close_excl` (bit 1) | 0 | close only while the owner has no column request anywhere |
| `dir_close_i` | `SCHED_DIR_ADAPT.close` (bits 7:4) | 0 | own-column drought before a blocked owner may close the other side's row |
| `dir_wr_hi_i` | `SCHED_DIR_ADAPT.wr_hi` (bits 13:8) | 0 | write depth that forces the writes; 0 = no watermark (pumice runs read priority) |
| `dir_wr_lo_i` | `SCHED_DIR_ADAPT.wr_lo` (bits 21:16) | 4 | write depth that releases a watermark drain |
| `dir_idle_i` | `SCHED_DIR_ADAPT.idle` (bits 31:24) | 32 | own-column drought before the switch (at least the turnaround) |
| `dir_starve_i` | `SCHED_DIR_STARVE.starve` (0x1D4) | 128 | the other side's wait bound; 0 = off |

: DIR_ADAPT ports and the pumice CSRs (resets are the measured recommended values). Granite carried the same fields from MC-045 until the 2026-12-18 revert removed `SCHED_DIR_ADAPT` and `SCHED_DIR_STARVE` from its map

The resets are the per-entry arbiter's values (`FR_DIR_IDLE` 32, `FR_WR_STARVE` 512). A `wr_hi` of 12 turned the bus every ~100 cycles on concurrent `col_major_interleaved` (0.69x in the proxy) and cost multigen 0.85x, so the watermark resets off. On the flip-bound test (measured 2026-12-07, before ISSUE-018 and ISSUE-020; `test_ddr2_char_perf_dir_flip`: one writer and one reader on the same banks, at most 16 turns per mixed segment, at most one per 8 columns, no same-direction gap over 768 cycles) the per-entry arbiter turns 10 times, BANK_PICK with exact records 11 and with lagged records 9; with `SCHED_DIR_ADAPT.en = 0` it turns 91 times and fails. The switch decision is mapped in the pumice signal-contracts workbook.

#### Waveform 4.3: DIR_ADAPT turn on a stalled owner, then on a dry owner (simulated)

![DIR_ADAPT turn on a stalled owner](../assets/wavedrom/03_dir_adapt_stall_turn.png)

**Source:** [03_dir_adapt_stall_turn.json](../assets/wavedrom/03_dir_adapt_stall_turn.json). The same bench as Waveform 4.2 with `CLOSE_ON_DRAIN` 0, tRP 6, tRCD 6 and runtime `dir_idle_i` 2, `dir_t_rtw_i` 6, `dir_t_wtr_i` 4, `dir_starve_i` 512, `dir_wr_hi_i` 0; the bench ties `twtr_ok` / `trtw_ok` high, so the turnaround appears only through the threshold. The run was captured on 2026-12-07; the values of `r_stalled` and `w_adapt_go` at cycle 34 were then changed by hand to the ISSUE-018 rule (a flag loads the compare on the cleared counter at a turn), not re-simulated. No command, `r_dir` or counter value changes: `w_rd_col_any` is low at 34, so the old high `w_adapt_go` there turned nothing.

Reads own the bus. RD s0 and RD s1 (bank 0, row 5) fire at 24 and 25 and clear `r_cur_idle`; the next read (slot 2, row 9) is a conflict, so the owner fires a PRE at 27 and then no column. Writes to bank 1 have been live since 25. `r_cur_idle` counts to 6 at 32; the threshold is max(`dir_idle_i` 2, tRTW 6) = 6, so `r_stalled` rises at 33 and `w_adapt_go` with it (the other side has a column ready). The owner's ACT of row 9 still fires at 33. `r_dir` turns to writes at 34, and at that edge `r_stalled` loads the compare on the cleared counter under the writes' threshold, so it and `w_adapt_go` are low at 34 (ISSUE-018); WR s0 and WR s1 fire at 34 and 35 (threshold now tWTR 4). The write queue empties, the owner is dry from 37 (`w_cur_live` low, one cycle of record lag), and when the read column is ready after tRCD the bus turns back at 39 and RD s2 fires. Because `r_stalled` is a register of last cycle's count, it stays high for one cycle after the owner resumes without a turn; at 25 it caused no turn only because no write column was ready that cycle. The lag is the design's (every term is a flop or a registered compare).

### 8.4 The streak cap and the record lock (`HAS_STREAK_CAP`, `REC_LOCK`)

**The streak cap (memory-controllers MC-037, both cores).** The plane's `g_streak_cap` block (`macro/mc_scheduler_plane.sv:1138-1499`) bounds how long a row-hit stream can pass waiting requests of other AXI IDs. It keeps the AXI ID beside each store slot, loaded from `rd_push_id_i` / `wr_push_id_i` on `mc_row_hit_track`'s load contract, and counts the streak of column commands to one (bank, row). When the streak reaches `fair_cap_i` and a live entry of another ID waits off the streaming row, it snapshots those waiting entries as a batch and blocks every other entry (the stream, whatever IDs it spans, and every later arrival) until the batch has issued, or until `FAIR_ESCAPE` (1,023 cycles, `r_esc`) passes; then the stream resumes. A waiting entry is served within `fair_cap_i` + `NUM_ENTRIES` columns. On the per-entry arbiter a blocked entry is turned from valid into pending, so it still counts as live same-row demand. On BANK_PICK the block reaches the records in one of two ways: a lagged store's head records and lookup lanes are masked by `mc_sched_blk_mask` (`APPLY = 1`; the lanes were unmasked until the BUG-009 follow-up of 2026-12-08), and a `HEAD_EXACT` store takes the mask on `*_sch_blk_o` and leaves blocked entries out itself (`APPLY = 0`).

**Under `REC_LOCK` the cap counts records.** On the record store one candidate is a record, the part of one AR / AW in one page chunk, issued one burst per column. The plane counts serviced records, so the cap means "N same-row transactions in a row" (`r_ff_last`, from the slot's `MC_HX_MORE` flop). The record trigger also waits for a waiter that has been in the store `FAIR_OLD_AGE` cycles (`rd_sch_old_i` / `wr_sch_old_i`). A column backstop triggers on any waiter once the streaming (bank, row) has taken `STREAK_COL_N` columns, which bounds a starved request whatever the record length. A same-ID-gated read record is no batch member, because it cannot issue until an older record of its ID retires. Several pieces move to registers under `REC_LOCK` for timing (MC-043 timing rounds 1 and 2): the fire the streak counts (one cycle late), the block mask, and the lock break (`w_rec_lock_brk`, the block change registered). A trigger resyncs only the banks it touches plus the streaming bank (`sch_blk_chg_*_bank_o`); a release does not resync. A bank holding a blocked live record, or one whose open row has a request waiting at the record insert (`ins_hold_i`), is not drained: the plane passes both to the core as `drain_hold_i`, and close-on-drain does not close it (MC-043 B1).

**The record lock (`mc_cmd_arb_bank`, `fub/mc_cmd_arb_bank.sv:131-152`, `2383-2470`).** Without it the pick handed out columns one at a time, alternating pairs: round 10 of MC-043 measured about 6,500 single-column runs against the per-entry arbiter's 1,240 eight-column runs. With it a record streams:

- the next search starts at the pair whose record continues (`r_win_lock`, decided at the fire from the record's `more` / `more2` flags);
- the column-to-column speculation (`w_lk_spec`) fires that record's next column whatever else requests, one column per cycle at tCCD 1, and only in the direction that holds the bus;
- the row lane keeps opening other banks' rows beside those columns;
- a column needs the record's column permission (`gated` clear: the read CAM's same-ID gate open); a gated record is still a row candidate, and the decode may request its column the cycle before the gate opens (`gsoon`), while the fire and the lock still require the gate open;
- no column of a record with a burst behind it carries auto-precharge, under any page policy.

The lock ends at the record's last burst, at the direction batch cap (the lock is kept only in the direction that holds the bus next cycle), at an aged request of another pair, on refresh, maintenance, ZQ or init demand, and at the streak cap's block change (`rec_lock_brk_i`). Another pair's column therefore waits at most min(the record's remaining run, `fair_cap`, batch cap) columns plus the pipe. The facts the lock reads come from the candidate record itself (its post-edge `gated`, `more`, `more2` and `gsoon` flops), not by slot from the CAM; `rd_slot_x_i` / `wr_slot_x_i` reach the core but are unread there, and the plane's streak cap reads them.

Two more `REC_LOCK` terms close the hop from an ACT to its record's first column. `rd_opening_o` marks, per read slot, an ACT for the slot's row that fired in the last two cycles, so a same-ID successor does not starve that ACT (`:2709-2730`). The decode's "row just opened" term (`w_hit_dec`, `:2681-2697`) treats a pair whose ACT of its own direction has just opened the bank, for the same record slot, as a hit one cycle before the record shows it. Two RTL defects were fixed here. `r_rslot`, the record slot each request was decoded for, takes no reset since memory-controllers BUG-011 (`:936-944`): every read of it is qualified by reset registers, and loading it in a reset block's else arm with no reset value made it a set/reset-same-priority register (Vivado Synth 8-7137). The bank index of the "row just opened" term is an unsigned variable since memory-controllers BUG-013: `BKW'(p >> 1)` on the `int` loop index kept the operand's signedness, so for the upper half of the banks it was negative; Verilator indexed with the bit pattern and Vivado took the LRM's 0 (Synth 8-324), so the term was dead on the FPGA for those banks while live in simulation.

**Not in this plane.** The record plane's read-issue pipeline (`RD_ISS_PIPE`, memory-controllers MC-048, default 0) and the head-record formation stages (`HR_ISS_OH`, `HR_GS_REG`, `HR_INS_TOT`, MC-049) sit in `mc_axi4_rec_plane` and its record CAMs (chapters 2 and 3). The plane's issue handshake and the records it reads are unchanged cycle for cycle by either.

**Verification.** `formal/mc_common/mc_cmd_arb_bank` proves the block mask and the core together (task `blk_lane`), and the record pick's lock-end property (`mc_rec_pick`, `LOCK_END`) holds except for the one stale pick its comment at `fub/mc_cmd_arb_bank.sv:2414-2421` describes. The direction-switch service properties in `formal/mc_common/mc_dir_adapt` (tasks `serve` and `serve_rp`, ISSUE-018; `serve_drain`, the write drain against a starvation turn, ISSUE-020); `serve` and `serve_drain` each have a cover and a mutant task, and `serve_drain_mutant` removes the `r_rd_turn` guard and must fail.

## 9. Page-policy context

The auto-precharge decision is `w_ap = (page_policy_i == PAGE_POLICY_CLOSE)` unless the runtime engine is enabled, in which case it is per-bank via `ap_close_i[b]`; both fold into the per-bank vector `w_ap_bank` (`fub/mc_cmd_arb_frfcfs.sv:517-525`). `PAGE_POLICY_HAPPY_HYBRID` was retired on 2026-08-25 and is no longer in `page_policy_e`: encoding `2'h2` is unnamed, and both cores test only `== PAGE_POLICY_CLOSE`, so `2'h2` gives no build-policy auto-precharge, the same as OPEN (`includes/mc_common_pkg.sv:97-105`; `fub/mc_cmd_arb_frfcfs.sv:517`; `fub/mc_cmd_arb_bank.sv:1433`, `2041`). The one difference is FR-FCFS `AP_DRAIN_OPEN`, which tests `== PAGE_POLICY_OPEN` exactly (`fub/mc_cmd_arb_frfcfs.sv:1162`); scoria builds it 0. With `HAS_PAGE_POLICY=1` the built-in `mc_page_policy` child supplies the AP-mode enable, per-bank close, and timeout-PRE controls; with it at 0 they come from `ap_mode_en_i`, `ap_close_i`, `timeout_pre_req_i`, and `timeout_pre_bank_i`.

**Open-row demand and `DEMAND_PIPE`.** The page policy's idle-timeout close is vetoed for a bank that still has queued demand for its open row (`w_open_row_demand`, registered once as `r_open_row_demand` before it reaches the policy). On BANK_PICK the demand is the head records' `hit` bits (`g_demand_rec`). On the per-entry arbiter it is every entry's row compared against its bank's open row (or the held hit with `ROW_HIT_HELD`) and OR-reduced per bank (`g_demand_vec`), a fan-out of the open-row image to 2 x `NUM_ENTRIES` compares in one cycle. With the per-AXI-ID return ring that cone became the pumice 75 MHz board build's worst path (+0.009 ns). `DEMAND_PIPE = 1` registers the per-entry demand bits together with their bank, then ORs them per bank, so the veto is two cycles old instead of one, which is as good for an idle timer (`macro/mc_scheduler_plane.sv:628-707`). Pumice built it on the per-entry arbiter (round 7): that bitstream closed at +0.169 ns, then +0.111 ns with the ring's release a cycle sooner, and the proxy was cycle-identical to the build without it on every cell. The default is 0, bit-identical; it has no effect on a BANK_PICK build, so the 1 that granite and pumice still pass is inert.

On the per-entry arbiter that is the policy's part of the decision. `CLOSE_ON_DRAIN`, `AP_ON_CONFLICT` and the same-row sibling demotion decide which column carries the AP (section 8.2).

## 10. P1 init accept/ack gating

For DDR4 P1 init the product's scheduler wrapper (andesite) must ack its own init sequencer in the same cycle the arbiter accepts the command. Because the arbiter's registered pick re-arms every cycle, a held init request would be picked twice, producing MRS twins one cycle apart. The wrapper gates `init_cmd_valid_i` with a combinational accept pulse from `cmd_accept_o`/`cmd_accept_op_o` (`macro/mc_scheduler_plane.sv:486-487`; `../../../../research-ip/andesite-ddr4-lpddr4/rtl/macro/andesite_scheduler_plane.sv:257-271`; `../../mc_scheduler_knobs.md` §6.4).

## 11. Open questions

- The exact encodings of `page_mode_i` and `page_tr_init_i` belong to the `mc_page_policy` child, not to the plane's own logic; this chapter treats them as opaque forwarded CSRs.
- Multi-rank arbitration is fixed at `RK0 = 0` in `mc_cmd_arb_frfcfs.sv:493` (and rank 0 in `mc_cmd_arb_bank`); whether the same fire-stage authority scales to `NUM_RANKS > 1` is not exercised by the present core. Carrying the rank through the record store and BANK_PICK is memory-controllers MC-050 (open; ISSUE-022 closed into it 2026-12-17, Micro Architect ruling: keep the rank, do not guard it).

## References

- Rixner, Dally, Kapasi, Mattson, Owens, "Memory Access Scheduling," ISCA 2000. [PDF](../../../../references/MemoryAccessScheduling__Rixner2000.pdf)
- Mutlu, Moscibroda, "Stall-Time Fair Memory Access Scheduling for Chip Multiprocessors," MICRO 2007. [PDF](../../../../references/StallTimeFairMemoryScheduling__Mutlu2007.pdf)
- Tomasulo, "An Efficient Algorithm for Exploiting Multiple Arithmetic Units," IBM JRD 1967. [PDF](../../../../references/MultipleArithmeticUnits__Tomasulo1967.pdf) (conceptual convergence: schedulable-entry view)
