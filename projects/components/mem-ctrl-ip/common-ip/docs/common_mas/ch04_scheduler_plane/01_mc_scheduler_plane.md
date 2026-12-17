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

This chapter documents the common `mc_scheduler_plane` and its two pick cores, selected by `SCHED_CORE`. Both are FR-FCFS schedulers; they differ only in the hardware that implements it. The per-entry arbiter (`mc_cmd_arb_frfcfs`, `MC_SCHED_FRFCFS`; pumice's default) classifies every pool entry each cycle. BANK_PICK (`mc_cmd_arb_bank`, `MC_SCHED_BANK_PICK`) picks among the per-bank head records the storage plane registers: on granite and gabbro the per-bank FIFO store, and on pumice's `HEAD_REC_STORE` configuration the head-record CAM store, where it also consumes the CAM lookup lanes and runs the adaptive read / write switch (section 8.3; pumice TASK-063). The per-entry arbiter stays intact and selectable as the A/B reference. Both put their DUAL_ISSUE row lane through one block, `mc_row_lane` (memory-controllers MC-028, 2026-11-28; section 8.1). Until 2026-11-27 they were named `mc_cmd_arbiter` and `mc_bank_pick`; tracker items, dated reports and the formal history before that date use the old names. The surrounding plane-stack and descriptor-seam architecture are defined in the [Hardware Architecture Specification (HAS)](../../common_has/common_has_index.md); this chapter does not restate them.

### Figure 4.1: `mc_scheduler_plane` internal block diagram

![mc_scheduler_plane internal block diagram](../assets/graphviz/03_mc_scheduler_plane.png)

## 1. Top-level parameters

All parameters are declared at `macro/mc_scheduler_plane.sv:27-199`.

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
| `FAST_RD_RELEASE` | 0 | 1 = a command skips `CMD_DELAY` while no write is in the line: left by a WR push (that WR takes the full delay), re-armed by one of two rules in `mc_cmd_release` (memory-controllers BUG-009). The span rule (`FAST_REARM_SPAN` 1) re-arms once every spacing an earlier delayed command started has expired at the DFI and the line is empty; the idle-run rule (0) waits for the line to be empty for `CMD_DELAY` + the largest programmed spacing. The parameter builds the path; `fast_rd_en_i` enables it at runtime. Granite and gabbro set both 1 and tie the enable high; pumice builds both and drives them from `SCHED_POLICY.fast_rd_release` and `SCHED_POLICY.fast_rearm_span`, both reset on; scoria keeps the idle-run rule. |
| `DIR_OWNS_ROWS` | 1'b0 | `mc_cmd_arb_bank`: the direction holding the bus (`r_dir`) may close the other direction's open row until its batch cap; 0 keeps the courtesy that withholds a PRE while the other direction's head hits the row. From the cap on the courtesy holds again, so the owner cannot close the row the waiting direction opens for the column that flips the bus. Granite sets 1 (`granite_pkg`). |
| `DIR_HOLD_IDLE` | 0 | `mc_cmd_arb_bank`: the direction register also holds while the current direction has a queued head in any bank, for at most this many cycles without a command of its own (0 = off; the batch cap still bounds a run). Granite sets 8. With `DIR_OWNS_ROWS` it ends the one-bank-per-run lock of a mixed load (board, 100 MHz, 2026-11-01, six runs each: mixed window read 202 -> 283 or 319 MB/s at power-on, 202 -> 330 open page, 197 -> 236 fixed open). |
| `HAS_RD_PRIO` | 1'b0 | `mc_cmd_arb_bank`: build the read-priority direction register (memory-controllers MC-024); the per-entry arbiter's equivalent is `FR_RD_PRIO`. Granite and gabbro set it from their package constants (`macro/mc_scheduler_plane.sv:125`). |
| `CLOSE_ON_DRAIN` | 1'b1 | Per-entry arbiter: a column that is the last demand for its (bank, row) in the window issues as RDA / WRA (section 8.2). |
| `BANK_AP_DRAIN_ARMED` | 1'b0 | `mc_cmd_arb_bank` `AP_DRAIN_ARMED` (memory-controllers MC-034): under the runtime page policy a column also auto-precharges where the policy's predictor has armed its bank and no same-row entry is live behind it in either direction. 0 = `ap_close_i` alone (`macro/mc_scheduler_plane.sv:56`; `fub/mc_cmd_arb_bank.sv:145-153`). |
| `BANK_AP_SIBLING_HOLD` | 1'b0 | `mc_cmd_arb_bank` `AP_SIBLING_HOLD` (MC-034): a close-page auto-precharge is withheld while a same-row entry is live behind the column in either direction, as the per-entry arbiter's `w_ap_sibling` does (`macro/mc_scheduler_plane.sv:57`; `fub/mc_cmd_arb_bank.sv:154-161`). |
| `BANK_ROW_FIRE_STALE` | 1'b0 | `mc_cmd_arb_bank` `ROW_FIRE_STALE` (MC-034): a main-lane ACT / PRE marks its pair stale for the next cycle too, so the row lane does not reload the same row command and fail it (`macro/mc_scheduler_plane.sv:58`; `fub/mc_cmd_arb_bank.sv:162-170`). |
| `PREPICK_AP_LAST` | 1'b1 | Per-entry arbiter: the pre-pick's close-on-drain hint. 0 = the fire stage decides alone on live state (memory-controllers MC-031). Pumice builds 0. |
| `AP_NEXT_ROW_EARLY` | 1'b0 | Per-entry arbiter: the read row turn behind an RDA at the JEDEC floor (MC-032). Pumice builds 1. |
| `AP_GUARD_SAME_ROW` | 1'b0 | Per-entry arbiter: the auto-precharge column guard only against a column on a different row (memory-controllers BUG-007). Pumice builds 1. |
| `PRE_EARLY` | 1'b0 | Per-entry arbiter: the demand PRE classifies with its bank's last column still in the pipe and holds at the fire stage (BUG-007 gap 1). Pumice builds 1. |
| `AP_ON_CONFLICT` | 1'b0 | Per-entry arbiter: a column with no live same-row entry auto-precharges when another row's demand waits on its bank (BUG-007 gap 2). Pumice builds 1. |
| `FR_AP_DRAIN_OPEN` | 1'b0 | Per-entry arbiter `AP_DRAIN_OPEN`: close on drain under legacy open page (BUG-007 gap 2). Measured and not taken; pumice builds 0. |
| `FR_ANRE_LANE` | 1'b0 | Per-entry arbiter `ANRE_LANE`: `AP_NEXT_ROW_EARLY`'s ACT also beside other banks' pending columns, on the row lane (BUG-007 gap 3). Needs `AP_NEXT_ROW_EARLY`. Pumice builds 1. |
| `FR_REF_EARLY` | 1'b0 | Per-entry arbiter `REF_EARLY`: the refresh drain PRE and the ACT behind a REF classify early and hold at the fire stage (BUG-007). Needs `PRE_EARLY`. Pumice builds 1. |
| `FR_PRE_HOLD_HIT` | 1'b0 | Per-entry arbiter `PRE_HOLD_HIT`: no demand PRE on a bank whose open row still has live demand outside the pipe (memory-controllers ISSUE-012). Pumice builds 1. |
| `FR_RD_PRIO` | 1'b0 | Per-entry arbiter `RD_PRIO`: a read-priority direction register owns the column bus in place of the write-drain watermarks (BUG-007 gap 4). Pumice builds 1. |
| `FR_WR_STARVE`, `FR_WR_BURST`, `FR_DIR_IDLE` | 512, 128, 32 | Per-entry arbiter `RD_PRIO_WR_STARVE`, `RD_PRIO_WR_BURST`, `RD_PRIO_IDLE`: cycles a write may wait, write columns per hold (0 = no cap), idle owner cycles before the other side takes the bus. Pumice builds the defaults, which are BANK_PICK's MC-024 values. |
| `ROW_HIT_HELD` | 1'b0 | Per-entry arbiter: an entry's row hit comes from a bit held per store slot (`mc_row_hit_track`, MC-033 cut 1) instead of a compare against the bank's open row. Built only with the BANK_PICK core off; needs `rd/wr_push_*` and a store with `WR_MERGE_EN = 0`. Pumice builds 1. |
| `PP_OPEN_DRAIN_ARM` | 1'b0 | `mc_page_policy` `OPEN_DRAIN_ARM` (memory-controllers MC-035): the drain-close predictor also arms in page mode 0, and its history clears on a mode change. Pumice builds 1. |
| `DUAL_ISSUE` | 1'b0 | Build the pick core's row lane, `mc_row_lane` (section 8.1), on either core. Pumice passes it through `pumice_core`, `pumice_top` and `pumice_top_geared` (default 1 since 2026-11-27, pumice TASK-047); granite through `granite_core` and `granite_top_geared` (default 1 since 2026-11-16, MC-017); scoria and andesite leave it 0. The runtime enable is `dual_issue_en_i`. |
| `RUNTIME_PICK_MODES` | 1'b1 | Per-entry arbiter: 0 makes the `SCHED_POLICY` pick knobs (`sched_order_mode_i`, `sched_row_sel_i`, `sched_col_sel_i`, `sched_access_pref_i`, `sched_prio_sub_i`, `sched_qos_en_i`) their reset values and ignores the CSR inputs, so those selectors fold out (memory-controllers MC-009 step c). Passed only to `mc_cmd_arb_frfcfs` (`macro/mc_scheduler_plane.sv:102`; `fub/mc_cmd_arb_frfcfs.sv:247-254`, `434-443`). |
| `SCHED_CORE` | `MC_SCHED_BANK_PICK` | Pick core: `MC_SCHED_BANK_PICK` (1) = `mc_cmd_arb_bank` on the per-bank head records; `MC_SCHED_FRFCFS` (0) = `mc_cmd_arb_frfcfs` on the per-entry vectors. Pumice (default build), scoria and andesite select the per-entry arbiter; pumice's `HEAD_REC_STORE` configuration forces BANK_PICK (`macro/mc_scheduler_plane.sv:103-107`; `includes/mc_common_pkg.sv:136-137`). |
| `HEAD_EXACT` | 1'b0 | The store's head records are exact (`mc_bank_head_records` `HEAD_EXACT`): passed to `mc_cmd_arb_bank` as `EXACT_REC` (no pop shadow), and the MC-037 streak block is applied inside the store, so the plane exports its block mask on `wr_sch_blk_o` / `rd_sch_blk_o` / `sch_blk_act_o` / `sch_blk_chg_o` and stops masking the records itself (`macro/mc_scheduler_plane.sv:160-170`). |
| `CAM_LOOKUP` | `'0` | Bit mask over `MC_LU_*`: the CAM lookup lanes BANK_PICK consumes from `wr_lu_i` / `rd_lu_i` (section 8.3). Set it to the store's `CAM_LOOKUP`. BANK_PICK only; inert on the per-entry arbiter, whose classify already scans the CAM. |
| `DIR_ADAPT` | 1'b0 | `mc_cmd_arb_bank`: build the adaptive read / write switch (section 8.3), thresholds on the `dir_*` ports. BANK_PICK only (`macro/mc_scheduler_plane.sv:172-175`). |
| `DEMAND_PIPE` | 1'b0 | Per-entry arbiter builds: the open-row demand vector that vetoes the page policy's idle timeout takes one more register stage (section 9). Pumice builds 1 (pumice TASK-063 round 7) (`macro/mc_scheduler_plane.sv:176-184`). |
| `HAS_ZQ` | 1'b0 | Include ZQ calibration branch and tZQCS block. |
| `MAINT_EXTRA_WIDTH` | 1 | Width of `cmd_extra_o` / `maint_extra_i` (pumice=MRR, andesite=MPC[5:0]). |
| `HAS_INIT_SEQUENCER` | 1'b1 | Build the `mc_xddr2_init_sequencer` child; 0 takes the init stream from the `init_*_i` ports. |
| `HAS_MODE_REGISTER` | 1'b1 | Build the `mc_xddr2_mode_register` child (drives `cl_o`/`cwl_o`/`bl_o`). |
| `HAS_REFRESH_CTRL` | 1'b1 | Build the `mc_xddr2_refresh_ctrl` child; 0 takes refresh from the `refresh_*_i` ports. |
| `HAS_PAGE_POLICY` | 1'b1 | Build the `mc_page_policy` child; 0 takes the AP/timeout-PRE controls from the `ap_*_i` / `timeout_pre_*_i` ports and ties the page statistics to 0. |
| `PP_TIMEOUT_CLOSE` | 1'b1 | `mc_page_policy` `HAS_TIMEOUT_CLOSE` (pumice TASK-059): 0 compiles out the per-bank idle timers and the timeout-PRE request, so rows close only on drain (`macro/mc_scheduler_plane.sv:113`; `fub/mc_page_policy.sv:62-65`). |
| `PP_TELEMETRY` | 1'b1 | `mc_page_policy` `HAS_TELEMETRY`: 0 = the `stat_*_o` page counters read 0. Granite and gabbro build 0 (`macro/mc_scheduler_plane.sv:114`; `fub/mc_page_policy.sv:66-67`). |
| `BANK_TW` | 8 | Per-bank timer width (`mc_bank_timers` `TW`); 8 = the CSR field width. Narrower is safe for every CSR value through the out-of-range guard (section 6, memory-controllers ISSUE-010) (`macro/mc_scheduler_plane.sv:115`). |
| `BANK_EVT_REG` | `SCHED_CORE == MC_SCHED_BANK_PICK` | `mc_bank_timers` `EVT_REG`: the per-bank counters load one register after the core's fire strobe; readiness stays exact. On for the BANK_PICK core to take the counters off its fire cone (granite 100 MHz, 2026-10-28) (`macro/mc_scheduler_plane.sv:116-121`). |
| `HAS_STALL_STATS` | 1'b1 | `mc_cmd_arb_bank`: 0 = the `stall_*_o` counters read 0. Granite and gabbro build 0 (`macro/mc_scheduler_plane.sv:122`). |
| `HAS_CMD_HISTORY` | 1'b0 | Build the `mc_cmd_history_checker` child (simulation scoreboard). |
| `RESTART_QUIESCE` | 1'b0 | `mc_cmd_arb_bank` only: with no demand, close every open bank while `init_done` is low (gabbro TASK-001 runtime restart). Needs the BANK_PICK core and `HAS_INIT_SEQUENCER = 0`; and one rank; the plane refuses to elaborate otherwise. Gabbro builds 1 (`macro/mc_scheduler_plane.sv:126-131`, `374-377`). |
| `REF_HAS_POSTPONE`, `REF_HAS_PULLIN`, `REF_HAS_REFPB`, `REF_HAS_DRAIN_BURST` | 1'b1 | Feature reduction passed to `mc_xddr2_refresh_ctrl`. |
| `N_LU` | `NUM_BANKS` | Legacy lookup-width hint; kept for port compatibility with the pumice-era CAM lookup interface. |
| `RKW` | derived | `(NUM_RANKS>1) ? $clog2(NUM_RANKS) : 1`. |
| `NUM_CS` | `NUM_RANKS` | Chip-select count for rank-side tracking. |
| `CSW` | derived | `(NUM_CS>1) ? $clog2(NUM_CS) : 1`. |
| `BKW` | derived | `$clog2(NUM_BANKS)`. |
| `PTRW` | derived | `$clog2(NUM_ENTRIES)`. |
| `IW` | derived | `AXI_ID_WIDTH`. |
| `BGW_EFF` | derived | `(NUM_BG>1) ? $clog2(NUM_BG) : 1`. |

## 2. Top-level ports

Ports are declared at `macro/mc_scheduler_plane.sv:200-455`.

| Group | Signals | Direction | Width / type | Description |
|---|---|---|---|---|
| Clock/reset | `aclk`, `aresetn` | in | 1 | MC clock and active-low reset. |
| Config | `page_policy_i` | in | `page_policy_e` | OPEN / CLOSE selector (`2'h2`, the retired HAPPY_HYBRID, and `PAGE_POLICY_RSVD` are not CLOSE). |
| Config | `dual_issue_en_i` | in | 1 | Row-lane runtime enable (`DUAL_ISSUE` builds, both cores; ignored otherwise). The core gates it: DDR2, a row phase off both column phases, one column command per DFI word. |
| Config | `fast_rd_en_i` | in | 1 | Fast-release runtime enable (`FAST_RD_RELEASE` builds; ignored otherwise). Low gates the entry and clears fast mode, so the stream is the uniform-delay stream; it may change at any time. |
| Scheduler CSR | `sched_order_mode_i`, `sched_row_sel_i`, `sched_col_sel_i`, `sched_access_pref_i` | in | 2 each | ORDER mode, row/col select, class preference. |
| Scheduler CSR | `sched_wr_high_wm_i`, `sched_wr_batch_max_i`, `sched_wr_low_wm_i` | in | 8 each | Write-batch watermarks and max. |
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
| Maintenance | `maint_req_i`, `maint_grant_o`, `maint_op_i`, `maint_bank_i`, `maint_row_i`, `maint_col_i`, `maint_extra_i`, `maint_busy_i` | in/out | varies | Generic maintenance/training slot. |
| Init passthrough | `init_done_i`, `init_cmd_valid_i`, `init_cmd_op_i`, `init_cmd_bank_i`, `init_cmd_row_i` | in | varies | External init command stream; used only when `HAS_INIT_SEQUENCER=0`. |
| Init / MR child | `t_init_wait_i`, `t_dll_wait_i`, `t_mrd_wait_i`, `t_rp_wait_i`, `t_rfc_wait_i`, `mr0_i`..`mr3_i`, `init_restart_i`, `dfi_init_start_o`, `dfi_init_complete_i`, `init_done_o`, `cl_o`, `cwl_o`, `bl_o` | in/out | varies | CSRs and outputs of the built-in `mc_xddr2_init_sequencer` / `mc_xddr2_mode_register`. |
| Refresh child | `t_refi_i`, `refi_reload_i`, `refresh_burst_i`, `ref_postpone_i`, `ref_pullin_i`, `ref_mode_i`, `ref_trefi_pb_i`, `ref_trfc_pb_i` | in | varies | CSRs of the built-in `mc_xddr2_refresh_ctrl`. |
| Page-policy engine | `ap_mode_en_i`, `ap_close_i`, `timeout_pre_req_i`, `timeout_pre_bank_i` | in | 1/`[NUM_BANKS]`/1/`[BKW]` | External runtime AP and timeout-PRE controls; used only when `HAS_PAGE_POLICY=0`. |
| Write CAM | `wr_sch_valid_i`, `wr_sch_bank_i`, `wr_sch_row_i`, `wr_sch_col_i`, `wr_sch_older_i`, `wr_sch_age_exceed_i`, `wr_sch_qos_i`, `wr_sch_head_rel_i`, `wr_commit_ready_i`, `wr_commit_valid_o`, `wr_commit_slot_o` | in/out | varies | Write schedulable-entry vectors and commit handshake. |
| Read CAM | `rd_sch_valid_i`, `rd_sch_bank_i`, `rd_sch_row_i`, `rd_sch_col_i`, `rd_sch_older_i`, `rd_sch_age_exceed_i`, `rd_sch_qos_i`, `rd_sch_head_rel_i`, `rd_issue_ready_i`, `rd_issue_valid_o`, `rd_issue_slot_o` | in/out | varies | Read schedulable-entry vectors and issue handshake. |
| Head records | `wr_head_i`, `wr_head2_i`, `rd_head_i`, `rd_head2_i` | in | `mc_head_rec_t [NUM_BANKS]` each | The storage plane's registered per-bank records (chapter 3); read by BANK_PICK and by the BANK_PICK branch of the open-row demand. |
| CAM lookups | `wr_lu_i`, `rd_lu_i` | in | `mc_head_rec_t [MC_LU_N][NUM_BANKS]` each | `CAM_LOOKUP` lanes from the store; defaulted to 0. |
| Direction policy | `dir_adapt_en_i`, `dir_wr_hi_i`, `dir_wr_lo_i`, `dir_idle_i`, `dir_starve_i`, `dir_close_i`, `dir_close_excl_i` | in | 1, 6, 6, 8, 12, 4, 1 | `DIR_ADAPT` runtime thresholds (pumice: `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`); defaulted to 0, unread otherwise. The plane adds `t_rtw_i` / `t_wtr_i` as the turnaround costs. |
| Streak block | `wr_sch_blk_o`, `rd_sch_blk_o`, `sch_blk_act_o`, `sch_blk_chg_o` | out | `NUM_ENTRIES`, `NUM_ENTRIES`, 1, 1 | The MC-037 block mask for a `HEAD_EXACT` store (registers), and "the mask changes at the next edge"; all 0 without the streak cap. |
| Store push | `rd_push_bank_i`, `rd_push_row_i`, `wr_push_bank_i`, `wr_push_row_i` | in | `BKW`, `ROW_WIDTH` | Bank and row of an AR / AW allocation, one cycle before the slot is visible. Read only by `ROW_HIT_HELD` builds; defaulted to 0 so other consumers need not connect them. |
| Command output | `cmd_valid_o`, `cmd_ready_i`, `cmd_op_o`, `cmd_rank_o`, `cmd_bank_o`, `cmd_bg_o`, `cmd_row_o`, `cmd_col_o`, `cmd_ap_o`, `cmd_extra_o` | out/in | varies | DFI command descriptor. |
| Row lane | `cmd2_act_o`, `cmd2_pre_o`, `cmd2_bank_o`, `cmd2_row_o` | out | 1, 1, `BKW`, `ROW_WIDTH` | The second command of the same word (valid with `cmd_valid_o`); constant 0 without `DUAL_ISSUE`. With a row command alone in the word, `cmd_op_o` is `OP_NOP`. |
| Bank state | `bank_row_active_o`, `bank_open_row_o` | out | `[NUM_RANKS][NUM_BANKS]`, `[NUM_RANKS][NUM_BANKS][ROW_WIDTH-1:0]` | Registered bank-state image. |
| Status | `busy_o` | out | 1 | `!init_done \|\| refresh_req \|\| cmd_fifo_valid \|\| any_bank_active` (internal init/refresh when the children are built). |
| Pre-FIFO accept | `cmd_accept_o`, `cmd_accept_op_o` | out | 1, `dram_op_e` | Same-cycle accept pulse and opcode. |
| Debug taps (chapter 11) | `dbg_dir_flip_o`, `dbg_dir_o`, `dbg_dir_cause_o`, `dbg_dir_batch_o`, `dbg_ref_pending_o`, `dbg_accept_to_pre_o` | out | 1, 1, 2, 8, 4, 1 | `mc_cmd_arb_bank`'s direction turn (pulse), the direction, why it turned (0 old-direction fire, 1 drained, 2 batch cap) and the length of the batch that ended -- 0 on the per-entry arbiter; the refresh backlog (0 without `HAS_REFRESH_CTRL`); the accepted command is a page-timeout PRE. For `mc_ocelus_plane`; unconnected = pruned. |

## 3. Internal structure

The plane instantiates the blocks below in `macro/mc_scheduler_plane.sv`. The first four rows are the DDR2/LPDDR2-generation ("v2") children, each behind its `HAS_*` selector; with the selector at 0 the plane takes that function from its external ports instead. Until 2026-10-11 these children lived in pumice's `pumice_scheduler_plane` wrapper; they are now common-ip FUBs composed here, and pumice instantiates this plane directly with the defaults.

| Instance | Module | Built when | Key parameters | Role |
|---|---|---|---|---|
| `u_init` | `mc_xddr2_init_sequencer` | `HAS_INIT_SEQUENCER` | `NUM_BANKS`, `ROW_WIDTH` | DDR2/LPDDR2 JEDEC init; drives `dfi_init_start_o` and the init command stream; produces `init_done`. |
| `u_mode_reg` | `mc_xddr2_mode_register` | `HAS_MODE_REGISTER` | `NUM_RANKS` | MR shadow updated by init writes; decodes `cl_o` / `cwl_o` / `bl_o`. |
| `u_refresh` | `mc_xddr2_refresh_ctrl` | `HAS_REFRESH_CTRL` | `NUM_BANKS`, `REF_HAS_*` | tREFI accumulator, postpone/pull-in, REFab/REFpb selection; enabled after `init_done`. |
| `u_page_policy` | `mc_page_policy` | `HAS_PAGE_POLICY` | `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH` | Runtime page-policy engine and page telemetry. |
| `u_bank_timers` | `mc_bank_timers` | always | `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH`, `BANK_LA` (4 per-entry arbiter, 2 BANK_PICK) | Per-bank safe timers and open-row state. |
| `u_global_timers` | `mc_global_timers` | always | `NUM_BG`, `HAS_LS_PAIRS=(NUM_BG>1)` | Rank/global windows (tFAW, tRRD, tWTR, tRTW, tCCD, L/S pairs). |
| `g_bank_pick.u_bank_pick` | `mc_cmd_arb_bank` | `SCHED_CORE == MC_SCHED_BANK_PICK` (granite, gabbro, pumice `HEAD_REC_STORE`) | `LA`, `HAS_ZQ`, `DIR_OWNS_ROWS`, `HAS_RD_PRIO`, `DUAL_ISSUE`, `EXACT_REC` (= `HEAD_EXACT`), `CAM_LOOKUP`, `DIR_ADAPT` | BANK_PICK: the FR-FCFS pick over the per-bank head records (section 8.3). With `DUAL_ISSUE` it holds the row lane, `g_lane2.u_row_lane` (`mc_row_lane`, section 8.1). |
| `g_arbiter.u_arbiter` | `mc_cmd_arb_frfcfs` | `SCHED_CORE == MC_SCHED_FRFCFS` (pumice) | `NUM_BG`, `HAS_ZQ`, `MAINT_EXTRA_WIDTH`, `DUAL_ISSUE` | The per-entry arbiter: the FR-FCFS pick over every pool entry. With `DUAL_ISSUE` it holds the row lane, `g_lane2.u_row_lane` (`mc_row_lane`, section 8.1). |
| `u_cmd_fifo` | `gaxi_fifo_sync` | always | `DATA_WIDTH=CMD_W`, `DEPTH=CMD_FIFO_DEPTH` | Scheduler-to-DFI command FIFO. |
| `u_cmd_history` | `mc_cmd_history_checker` | `HAS_CMD_HISTORY && CMD_HISTORY_EN != 0` | `NUM_RANKS`, `NUM_BANKS`, `HIST_T_*` | Simulation-only JEDEC sequencing scoreboard. |

`busy_o` is `!init_done || refresh_req || w_cmd_rd_valid || (|w_bank_row_active[0])` (`macro/mc_scheduler_plane.sv:1393-1394`).

## 4. Schedulable-entry view and unified prospect pool

The arbiter folds the two CAMs into one `POOL = 2*NUM_ENTRIES` vector: upper half writes, lower half reads (`fub/mc_cmd_arb_frfcfs.sv:1093-1109`). Each entry carries `{valid, bank, row, col}` and is classified as column, activate, or precharge against the registered bank image (`fub/mc_cmd_arb_frfcfs.sv:1145-1358`). Column eligibility further requires row hit, per-bank `bank_rdwr_ready`, the forward tCCD guard, safe turnaround, sink-FIFO room, and clear in-flight guards. This unified-pool refactor (adopted from pumice Task 4.5) is bit-identical to the earlier split loops (`../../mc_scheduler_knobs.md` §4.1). With `ROW_HIT_HELD` (pumice, memory-controllers MC-033) an entry's row hit is the `rd_sch_hit_i` / `wr_sch_hit_i` bit that `mc_row_hit_track` in the plane holds per slot -- the same compare, kept as a flop, proven equal in `formal/mc_common/mc_row_hit_track` -- instead of a per-entry compare through the bank mux; the plane takes the AR / AW push fields (`rd_push_*_i`, `wr_push_*_i`, defaulted inputs) to load it.

Pumice builds `NUM_ENTRIES = 16` per direction, a 32-entry pool (memory-controllers MC-031, taking granite's MC-015 depth). Its per-entry select spans the whole pool, so the select was restructured to close 75 MHz at that depth: STAGE-1b returns the argmax one-hot, the pre-pick takes bank, row and column by AND-OR instead of an encode then an N:1 mux, and `PREPICK_AP_LAST = 0` drops the pre-pick's close-on-drain hint (section 8.2).

With `ROW_HIT_HELD` (memory-controllers MC-033 cut 1) the row-hit term of that classification is not a compare. `mc_row_hit_track`, in the plane, holds one bit per store slot: loaded from a compare of the AR / AW push the cycle before the slot becomes visible, cleared when the bank closes, and recomputed against the broadcast row when the bank opens one (`mc_bank_timers` opens at most two a cycle). The arbiter reads it on `rd_sch_hit_i` / `wr_sch_hit_i`, and the plane's open-row demand reads its next state. The held bit equals the compare (`formal/mc_common/mc_row_hit_track`, unbounded); the classify cone loses 2N row compares and bank muxes. The push carries the slot's row only without write combining, so it is built only with `WR_MERGE_EN = 0`.

## 5. Generic maintenance slot

Rock-specific training/init/ZQ requesters collapse to a generic maintenance slot: `{maint_req_i, maint_grant_o, maint_op_i, maint_bank_i, maint_row_i, maint_col_i, maint_extra_i, maint_busy_i}` (`macro/mc_scheduler_plane.sv:274-281`). `maint_extra_i` is rock-defined (pumice=MRR, andesite=MPC[5:0]) (`fub/mc_cmd_arb_frfcfs.sv:240`; `../../mc_scheduler_knobs.md` §6.3). ZQ keeps its own `zq_req_i`/`zq_grant_o`/`t_zqcs_i` because the tZQCS window must block every other command (`fub/mc_cmd_arb_frfcfs.sv:306-312`).

## 6. Bank and global timer parameterization

`mc_bank_timers` stamps one `mc_bank_timer` per `(rank,bank)` with advisory lookahead `BANK_LA`, which the plane sets to 4 for the per-entry arbiter and 2 for BANK_PICK (`macro/mc_scheduler_plane.sv:766-772`; `fub/mc_bank_timers.sv:41`; `fub/mc_bank_timer.sv:43`). Each timer is FSM-free — preset/decrement counters plus a row-open register — so a just-issued command is reflected one cycle later (`fub/mc_bank_timer.sv:12-17`).

The per-bank counters are `BANK_TW` bits (`mc_bank_timers` `TW`; 8 = the CSR width, granite and gabbro build 5). A narrow build is safe for every CSR value, not only the ones that fit (memory-controllers ISSUE-010): when any of the eight bank-timing CSRs exceeds `2^TW - 1`, the out-of-range guard (`g_ovf_guard` in `fub/mc_bank_timers.sv`) holds every bank's readiness, live and lookahead, for `G = 2 x max(t)` cycles after each command. `G` covers the longest window a command can start (the RDA/WRA self-close chain, recovery plus `tRP_AP`), so no window is enforced shorter than programmed; the cost is throughput, one command per `G + 1` cycles. In range the guard never arms and the outputs are the timers' own, identical to a `TW = 8` build (`formal/mc_common/mc_bank_timers`). Before the guard a narrow timer saturated the value, enforcing a programmed 40 as 31. The pick core's tRFC / tZQCS recovery counters (`mc_cmd_arb_bank`) are the full 16-bit CSR width; the `RFC_W` knob that narrowed them by the same saturation is retired.

`mc_global_timers` exposes DDR4 L/S windows via `NUM_BG`, `BGW`, and `HAS_LS_PAIRS` (`fub/mc_global_timers.sv:56-61`). The plane derives `HAS_LS_PAIRS = (NUM_BG > 1)` and takes the fired command's bank group from the upper bits of `evt_bank` (`macro/mc_scheduler_plane.sv:817-819`). When `HAS_LS_PAIRS=0` the L/S readiness outputs tie to 1 (`fub/mc_global_timers.sv:395-400`).

## 7. Output command descriptor

The FIFO write data is packed `{ap, col, row, bg, bank, rank, extra, op}` and unpacked in the same order at the output. A `DUAL_ISSUE` build prepends the row lane, `{act, pre, bank, row, ...}`. Both cores fire the lane only beside a main-lane column (section 8.1), so every word that carries a row command also carries a column. The per-entry branch still ORs the lane's fire into the push, and `mc_dfi_cmd_path` still drives nothing for a main `OP_NOP`; since MC-028 no core produces such a word. `CMD_DELAY` and `FAST_RD_RELEASE` treat the word as one command. The `extra` field carries the maintenance value for generic maintenance commands; otherwise it is zero. This is the scheduler-side seam; DFI-generation packing is described in [DFI Boundary Lineage](../../03_dfi_boundary_lineage.md).

## 8. Fire-stage authority

The output stage is the sole timing authority. A registered pick fires only when the live per-bank and global readiness agree:

```
ACT:  bank_act_ready_i && tfaw_ok_i && trrd_ok_i && w_trrd_ls_ok && !w_zq_busy && !maint_busy_i
      && !(REF_EARLY && w_rfc_busy)
RD/WR: bank_rdwr_ready_i && w_col_row_ok && w_tccd_ls_ok && !w_zq_busy && !maint_busy_i
PRE:  bank_pre_ready_i && !w_zq_busy && !maint_busy_i
```

These terms are at `fub/mc_cmd_arb_frfcfs.sv:596-610`; `w_col_row_ok` (`:572-574`) requires the column's row to be the live open row (pumice TASK-044). Upstream classify and STAGE-1b masks are advisory.

A pick that fails the live check is normally **dropped**, not held, because CAM commit/issue are qualified by `w_fire_out` and the entry stays schedulable. `w_out_hold` keeps a pick in the output register instead in these cases, each bounded by a timer:

- an ACT blocked only by the rank-global tFAW / tRRD windows;
- an ACT whose bank is closed but not yet act-ready, or is auto-precharging (`r_ap_closing`) and not yet act-ready;
- with `REF_EARLY`, an ACT behind a REF while tRFC is still counting;
- a column on the live open row whose bank is not rdwr-ready but will be within the lookahead;
- with `PRE_EARLY`, a PRE whose bank is open and whose tRTP / tWR / tRAS is still counting within the lookahead (`w_pre_hold`).

A PRE to a bank that is not open, or is auto-precharging, is still dropped. The first case, the ACT held on tFAW / tRRD, is measured history:

- **pumice BUG-021**: dropping such an ACT regressed close-page throughput from the accepted 30.77% calibration to 18.57%; holding recovered to 30.14% (`fub/mc_cmd_arb_frfcfs.sv:534-541`; `../../mc_scheduler_knobs.md` §6.4).
- **scoria BUG-001**: 3/3 seeds failed with a global tRRD violation ("ACT only 1 cyc after another ACT"), leading to the `tfaw_ok_i`/`trrd_ok_i` fire-stage re-check (`fub/mc_cmd_arb_frfcfs.sv:541-549`; `../../mc_scheduler_knobs.md` §6.4).
- **ISSUE-002**: moving tFAW/tRRD to the classify mask drained the 3-stage pipeline and dropped close-page throughput from 30.77% to ~18% (`fub/mc_cmd_arb_frfcfs.sv:1121-1135`; `../../mc_scheduler_knobs.md` §6.4).

Other proven guard terms:

- **ONE-CYCLE BLIND SPOT**: turnaround history registers load the cycle after a fire, so a command picked in the same cycle another fires sees stale history. The fix adds an in-flight fire term to the live turnaround equations (`fub/mc_cmd_arb_frfcfs.sv:1647-1668`; `fub/mc_global_timers.sv:109-134`).
- **Parked-victim PRE guard**: a PRE leaves the registered row image stale for up to three cycles; a column picked against it lands on the closed row and wedges the AR-order drain. The column mask includes `!w_pre_col_guard` (`fub/mc_cmd_arb_frfcfs.sv:929-944`).
- **BUG-002 / tZQCS fire-stage block**: the tZQCS counter loads on accepted fire, so a classify-time check is one cycle early. Every demand-class fire gate includes `!w_zq_busy` (`fub/mc_cmd_arb_frfcfs.sv:553-562`, `596-610`). Refresh is placed above ZQ in the priority cone because inside tZQCS the refresh branch cannot run; `w_zq_safe` carries `!w_rfc_busy`, while refresh is kept out of the ZQ window by cone priority rather than a term on `w_ref_safe`, and the code warns not to "tidy" this into symmetry (`fub/mc_cmd_arb_frfcfs.sv:2157-2160`, `2175-2177`, `2620-2629`).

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

| Input | `mc_cmd_arb_frfcfs` (pumice) | `mc_cmd_arb_bank` (granite) |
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

Between 2026-11-29 and 2026-12-05 the per-entry arbiter gained the options below, to bring pumice level with granite's BANK_PICK core on the same workloads (memory-controllers MC-031, MC-032, MC-033 cut 1, BUG-007, ISSUE-012). Each is a build parameter; 0 is the arbiter before, cycle for cycle. The common default leaves every one off except `CLOSE_ON_DRAIN` and `PREPICK_AP_LAST`, so scoria and andesite are unchanged; `pumice_core` sets them as below. The plane passes them through under the names in section 1 (`FR_*` where BANK_PICK has a parameter of the same name). The BANK_PICK core ignores them.

| Option (arbiter name) | Default | Pumice | Item | Rule |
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

: Per-entry arbiter pick options, defaults and pumice's build

**Auto-precharge and the AP column guard.** Under an auto-precharge page mode the AP column guard keeps a column away from a bank whose earlier column may close the row. Before `AP_GUARD_SAME_ROW` it refused every column while another column to the bank was in the pick pipeline, so a row's columns went one pipeline transit (4 cycles) apart. The fire stage drops the AP whenever a same-row sibling is live, and the refused candidate is that sibling, so the guard now applies only across rows, by a direct row compare against the pre-pick columns and the output register. `AP_ON_CONFLICT` makes the close that a queued row miss needs anyway at tRTP / tWR + tRP_AP instead of a demand PRE through the pick. A drained queue still leaves the row open, the open-page promise to a late same-row access. `AP_DRAIN_OPEN` would close on drain as well; it gained a little on random traffic but failed eight `pumice_core` cells, because a page-hit read stream under a 200-cycle read latency closes its row whenever the window runs dry, and `mc_page_policy` records a mode-0 auto-precharge as a predicted close and then vetoes the mode-3 timeout. Page mode 0's drain close is instead the page policy's predictor (`PP_OPEN_DRAIN_ARM`, MC-035).

**The row turn.** Three options shorten the gap between a row's last column and the next row's first.

- `AP_NEXT_ROW_EARLY` takes the read turn to tRTP + tRP_AP + tRCD by classifying the ACT one cycle before `r_ap_closing` sets and letting the new row's speculative column past the AP guard. Both terms are needed; each alone moved the cycle to the other. It applies to reads only: a write-side ACT that early waits out tWR + tRP_AP_WR at the fire stage and freezes the pipe. The fire stage's live-row check stays the authority for the speculative column (`a_col_live_row`).
- `ANRE_LANE` lets that ACT ride the row lane beside another bank's column, so `bank_interleave` reads reach each bank at tRC rather than tRC + 1.
- `PRE_EARLY` classifies the demand PRE while its bank's last column is still in the pipe. STAGE-1b keeps it out of the pre-pick while a column to that bank sits there, so it cannot overtake the column, and the fire stage holds it (`w_pre_hold`) rather than dropping it.

`PRE_HOLD_HIT` is the rule that keeps the early PRE from closing a row that is still wanted. The fire stage already demotes a column's auto-precharge while a same-row sibling is live, but the plain PRE classify checked only the column guards, so a younger row miss on the bank could take a PRE, usually on the row lane, while the sibling waited its turn in age order, and the sibling then re-opened the same row. On `bank_interleave` col_major AxLEN 16 the proxy showed 568 write-phase and 760 read-phase PREs each followed two cycles later by an ACT to the row they closed. The hold uses the same per-bank scan as `PRE_EARLY` (`w_bk_open_own`). A per-bank in-order core cannot make this mistake, because the miss queues behind the row's entries.

**The refresh turn.** `REF_EARLY` removes the four cycles a refresh cost the per-entry arbiter over BANK_PICK on a streaming row: the drain PRE is held at the fire stage for tWR / tRTP instead of being re-guarded behind the last column, and the ACT behind the REF classifies at three cycles of tRFC to go and is held for the rest. The fire stage checks tRFC itself. It needs `PRE_EARLY` for the PRE hold.

The row lane drops a held command when a refresh or ZQ request is pending (`w2_core_ok`, memory-controllers BUG-006). A refresh issues no columns, so a lane command held through it could never fire, and because the held command counts as a row command in flight it kept the refresh from ever becoming safe. The bank core already dropped its hold on refresh.

**Read priority.** `RD_PRIO` is BANK_PICK's MC-024 direction register on the per-entry pick. Only the owning direction's columns enter the pre-pick and fire; the other direction's ACT and PRE run only on banks where the owner has no live entry (`r_bk_rd_dmd`, `r_bk_wr_dmd`), so they prepare idle banks and never close the owner's rows. Reads own by default and run uncapped. The writes take the bus when a write has waited `RD_PRIO_WR_STARVE` cycles with no write column fired, when the reads run dry, or when the owner has fired no column for `RD_PRIO_IDLE` cycles with the other side queued. A write hold ends after `RD_PRIO_WR_BURST` columns (0 = no cap) with reads queued, or when the writes run dry. With it on the write-drain watermark CSRs (`sched_wr_*_wm_i`, `sched_wr_batch_max_i`) are inert. Before it a read whose row was closed needed a PRE on a bank the writers kept hitting, row hits beat it every cycle, and on a four-generator mixed run the reads waited out the whole write stream (read latency up to 2,960 cycles).

**Verification.** The arbiter's formal wrapper (`formal/mc_common/mc_cmd_arb_frfcfs`) builds each option set as a task: `prove_pal0` (`PREPICK_AP_LAST = 0`), `prove_anre` (MC-032), `prove_rhh` (MC-033), `prove_agsr` / `cover_agsr` (`AP_GUARD_SAME_ROW`), `prove_fr36` / `cover_fr36` (the BUG-007 set) and `prove_fr38` / `cover_fr38` (that set plus `PRE_HOLD_HIT`, pumice's build). `a_no_col_after_ap` (no column to a bank its auto-precharge closed until an ACT), `a_pre_live` and `a_ap_no_sibling` run in every task. `make equiv` and `make equiv_pumice` prove the MC-032 per-bank fold of the classify terms equal to a golden copy (yosys `equiv_induct`).

### 8.3 BANK_PICK on the head-record CAM store (`mc_cmd_arb_bank`)

BANK_PICK is the FR-FCFS pick over per-bank head records: per (bank, direction) pair it forms one candidate from the storage plane's registered records, classifies it against the bank image (column, ACT or PRE), picks one winner a cycle ahead of its fire, and re-qualifies it at the fire stage against the live timers. On granite and gabbro the records come from the per-bank FIFO store. Pumice TASK-063 put BANK_PICK on the head-record CAM store (chapter 3) and added two CAM-side features behind parameters that default off, so granite, gabbro and pumice's default build are bit-identical (formal `equiv` against the reference passes): the CAM lookup consumer (`CAM_LOOKUP`) and the adaptive read / write switch (`DIR_ADAPT`).

### Figure 4.2: BANK_PICK on the head-record CAM store

![BANK_PICK on the head-record CAM store](../assets/graphviz/10_mc_cmd_arb_bank.png)

**Source:** [10_mc_cmd_arb_bank.dot](../assets/graphviz/10_mc_cmd_arb_bank.dot)

| Parameter (`mc_cmd_arb_bank`) | Plane parameter | Default | Meaning |
|---|---|---|---|
| `EXACT_REC` | `HEAD_EXACT` | 0 | The records carry no one-cycle lag, so the pop shadow is not built: the candidate is always the head record (`cand_second_o` reads 0) |
| `CAM_LOOKUP` | `CAM_LOOKUP` | `'0` | Lookup kinds consumed from `wr_lu_i` / `rd_lu_i`; each kind is one override of the pair candidate |
| `DIR_ADAPT` | `DIR_ADAPT` | 0 | The adaptive read / write switch; runtime thresholds on the `dir_*` ports |

: BANK_PICK head-record CAM store parameters

*Parameter block:* `fub/mc_cmd_arb_bank.sv:238-298`.

#### The pair candidate

Stage 0 forms each pair's candidate from flops only (`fub/mc_cmd_arb_bank.sv:526-580`):

- **Lagged records** (`EXACT_REC = 0`, the per-bank FIFO store and pumice's board configuration). A record still shows a popped entry the cycle after its column fired. The pop shadow `r_shadow` (one-hot, the pair whose column fired last cycle) makes that pair's candidate `head2` for one cycle; no slot compare sits at the head of the fire cone.
- **Exact records** (`EXACT_REC = 1`). The record has already moved on, so `r_shadow` is never set and the candidate is always `head`.
- **Row-hit lookup** (`CAM_LOOKUP` with `MC_LU_ROW_HIT`). When the bank's lookup lane holds a row hit and the pair's head is either absent or neither a row hit nor age-exceeded, the lane's entry becomes the candidate (`w_cand_lu`): a column instead of a PRE, FR-FCFS inside the bank. An age-exceeded head is never overtaken, which is the starvation bound. The head-valid term matters: a record can carry `hit` or `age_exceed` with `vld = 0` (a resync, or the plane's streak mask), and must not then block the lane. The lane's hit is the record's (registered row image, one cycle stale); the fire stage re-qualifies it against the live bank timers exactly as it does the head's.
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

`r_shadow_lu` implies `r_shadow` (both mark the pair that fired last cycle), so the re-take row overrides the pop shadow. `r_shadow_lu` is set only on a lagged build with lookups (`(CAM_LOOKUP != 0) && !EXACT_REC`) when the fired pair's candidate was a lane's (`fub/mc_cmd_arb_bank.sv:2075-2082`). The decision table with its invariants is computed in the pumice signal-contracts workbook.

#### Waveform 4.2: CAM_LOOKUP lane fire and re-take on a lagged store (simulated)

![CAM_LOOKUP lane fire and re-take](../assets/wavedrom/04_cam_lookup_lane_retake.png)

**Source:** [04_cam_lookup_lane_retake.json](../assets/wavedrom/04_cam_lookup_lane_retake.json). Captured from a Verilator run of the real `mc_bank_head_records` (lagged, `CAM_LOOKUP` = `MC_LU_ROW_HIT`), `mc_bank_timers` and `mc_cmd_arb_bank` (`EXACT_REC` 0, `CAM_LOOKUP` 1, `DIR_ADAPT` 1, `CLOSE_ON_DRAIN` 1, tRCD 3, tRP 3) fed by a behavioural CAM; the head and foot of the figure carry the full settings.

Reads to bank 0 arrive at cycles 2-6: slot 0 on row 5, slot 1 on row 7, slots 2-4 on row 5. The ACT of row 5 fires at 6 and the head record shows "s0 hit" from 8; the lane shows s0 from 9, a cycle behind the head's `hit` because it ranks on the held per-slot hit. RD s0 fires at 10 from the head. At 11 the pop shadow (`r_shadow`) makes the candidate `head2` = s1, a miss, so nothing fires; the lane has already moved to s2 (formed without the popped s0), but the override is gated by `!r_shadow`. At 12 the head is "s1 miss", not age-exceeded, and the lane overrides it: RD s2 fires (`w_cand_lu` = 1). At 13 and 14 `r_shadow_lu` re-takes the fresh lane: RD s3, then RDA s4 (auto-precharged, nothing on row 5 behind it). Three lane columns issue on consecutive cycles; before the re-take the pair idled a cycle after each. Row 7 is then opened (ACT at 19) and RDA s1 fires at 23.

#### The adaptive read / write switch (`DIR_ADAPT`)

Without it BANK_PICK turns the bus the moment the current direction has no column pending, or holds a fixed `DIR_HOLD_IDLE`. On pumice's concurrent `col_major_interleaved` cell that rule turned the bus 97 times where the per-entry arbiter turned 10, and a fixed hold of 8 fixed that one cell only. The Micro Architect asked for an adaptive mechanism; `DIR_ADAPT` ports the per-entry arbiter's `RD_PRIO` register and its write-drain watermarks to BANK_PICK (`fub/mc_cmd_arb_bank.sv:261-298`, `:1855-1915`).

The bus leaves the owning direction `r_dir` only when the other side has a live head and one of the terms below holds (`w_adapt_go`). Every term is a flop or a registered compare, so nothing on the fire cone feeds it:

| Term | Register | Set when |
|---|---|---|
| owner dry | (records) | no schedulable head of the owner's direction in any bank (`!w_cur_live`) |
| owner stalled | `r_stalled` | `r_cur_idle >= max(dir_idle_i, turnaround)`: no column of its own for that many cycles; the turnaround is `dir_t_rtw_i` (tRTW) leaving reads, `dir_t_wtr_i` (tWTR) leaving writes, so a drought shorter than the switch would cost is waited out |
| other side starves | `r_starved` | `dir_starve_i != 0` and `r_oth_wait >= dir_starve_i`: the other side has waited that many cycles with no column of its own |
| write pressure (reads own) | `r_drain` | the write depth (schedulable `head` + `head2` records over all banks, the same measure on the CAM and the FIFO store) reached `dir_wr_hi_i` (0 = off); it releases at `dir_wr_lo_i` |
| batch cap (writes own, no pressure) | `r_batch_done` | the write hold reached `dir_batch_max` / the write burst, with no write pressure left |

: DIR_ADAPT switch terms

`r_cur_idle` clears on a turn and on a column fire of the owner's direction; `r_oth_wait` clears on a turn, when the other side has no live head, and on a column fire of the other direction. With `dir_adapt_en_i = 1` the permission replaces the old rule in `w_xdir_ok` and in the direction next state, where a turn needs `w_adapt_go` and a column of the other direction ready (`fub/mc_cmd_arb_bank.sv:1057-1059`, `:1930-1938`). Two branches still come first: a column fire of the other direction turns the bus (unless it is the leftover right after a turn), and the read-priority write-starvation term (`HAS_RD_PRIO`) hands the writes the bus. With `dir_adapt_en_i = 0` the register runs as before.

**The owner's close.** BANK_PICK's precharge courtesy withholds a PRE on a row the other direction's head hits. With the switch alone, concurrent `col_major_interleaved` ran exactly 64 columns per direction and turned 58 times: the injector's 8-burst window wraps to bank 0 after one bank pass, the waiting side has opened bank 0 for its queued hits, and the owner's only heads (banks 0 and 1) are misses on those rows, so the courtesy parked the owner until the stall term turned the bus. `DIR_ADAPT` lets a blocked owner close such a row: `w_own_blk` is set when the owner has had no column of its own for `dir_close_i` cycles while it has a live head, and, with `dir_close_excl_i`, only while it has no column request in any bank; the PRE classify then ignores the courtesy for the owner's pairs (`fub/mc_cmd_arb_bank.sv:757-762`, `:1903-1906`). `dir_close_i = 0` closes at once, as the per-entry arbiter's owner does: 9 turns where the per-entry arbiter turned 10, with read runs of 434-494 columns. One, two or four idle cycles first turned 19 times (0.89 / 0.85 / 0.81x). `dir_close_excl_i` helped windows mixed (0.889 to 0.915) but cost concurrent `col_major_interleaved` 0.980 to 0.933, so it resets off.

| Port | Pumice CSR field | Reset | Meaning |
|---|---|---|---|
| `dir_adapt_en_i` | `SCHED_DIR_ADAPT.en` (0x1D0 bit 0) | 1 | 1 = the adaptive switch; 0 = the register as before |
| `dir_close_excl_i` | `SCHED_DIR_ADAPT.close_excl` (bit 1) | 0 | close only while the owner has no column request anywhere |
| `dir_close_i` | `SCHED_DIR_ADAPT.close` (bits 7:4) | 0 | own-column drought before a blocked owner may close the other side's row |
| `dir_wr_hi_i` | `SCHED_DIR_ADAPT.wr_hi` (bits 13:8) | 0 | write depth that forces the writes; 0 = no watermark (pumice runs read priority) |
| `dir_wr_lo_i` | `SCHED_DIR_ADAPT.wr_lo` (bits 21:16) | 4 | write depth that releases a watermark drain |
| `dir_idle_i` | `SCHED_DIR_ADAPT.idle` (bits 31:24) | 32 | own-column drought before the switch (at least the turnaround) |
| `dir_starve_i` | `SCHED_DIR_STARVE.starve` (0x1D4) | 512 | the other side's wait bound; 0 = off |

: DIR_ADAPT ports and the pumice CSRs (resets are the measured recommended values)

The resets are the per-entry arbiter's values (`FR_DIR_IDLE` 32, `FR_WR_STARVE` 512). A `wr_hi` of 12 turned the bus every ~100 cycles on concurrent `col_major_interleaved` (0.69x in the proxy) and cost multigen 0.85x, so the watermark resets off. On the flip-bound test (`test_ddr2_char_perf_dir_flip`: one writer and one reader on the same banks, at most 16 turns per mixed segment, at most one per 8 columns, no same-direction gap over 768 cycles) the per-entry arbiter turns 10 times, BANK_PICK with exact records 11 and with lagged records 9; with `SCHED_DIR_ADAPT.en = 0` it turns 91 times and fails. The switch decision is mapped in the pumice signal-contracts workbook.

#### Waveform 4.3: DIR_ADAPT turn on a stalled owner, then on a dry owner (simulated)

![DIR_ADAPT turn on a stalled owner](../assets/wavedrom/03_dir_adapt_stall_turn.png)

**Source:** [03_dir_adapt_stall_turn.json](../assets/wavedrom/03_dir_adapt_stall_turn.json). The same bench as Waveform 4.2 with `CLOSE_ON_DRAIN` 0, tRP 6, tRCD 6 and runtime `dir_idle_i` 2, `dir_t_rtw_i` 6, `dir_t_wtr_i` 4, `dir_starve_i` 512, `dir_wr_hi_i` 0; the bench ties `twtr_ok` / `trtw_ok` high, so the turnaround appears only through the threshold.

Reads own the bus. RD s0 and RD s1 (bank 0, row 5) fire at 24 and 25 and clear `r_cur_idle`; the next read (slot 2, row 9) is a conflict, so the owner fires a PRE at 27 and then no column. Writes to bank 1 have been live since 25. `r_cur_idle` counts to 6 at 32; the threshold is max(`dir_idle_i` 2, tRTW 6) = 6, so `r_stalled` rises at 33 and `w_adapt_go` with it (the other side has a column ready). The owner's ACT of row 9 still fires at 33. `r_dir` turns to writes at 34; WR s0 and WR s1 fire at 34 and 35 (threshold now tWTR 4). The write queue empties, the owner is dry from 37 (`w_cur_live` low, one cycle of record lag), and when the read column is ready after tRCD the bus turns back at 39 and RD s2 fires. Because `r_stalled` is a register of last cycle's count, it stays high for one cycle after the owner resumes; at 25 it caused no turn only because no write column was ready that cycle. The lag is the design's (every term is a flop or a registered compare).

## 9. Page-policy context

The auto-precharge decision is `w_ap = (page_policy_i == PAGE_POLICY_CLOSE)` unless the runtime engine is enabled, in which case it is per-bank via `ap_close_i[b]`; both fold into the per-bank vector `w_ap_bank` (`fub/mc_cmd_arb_frfcfs.sv:446-454`). `PAGE_POLICY_HAPPY_HYBRID` was retired on 2026-08-25 and is no longer in `page_policy_e`: encoding `2'h2` is unnamed, and both cores test only `== PAGE_POLICY_CLOSE`, so `2'h2` gives no build-policy auto-precharge, the same as OPEN (`includes/mc_common_pkg.sv:97-105`; `fub/mc_cmd_arb_frfcfs.sv:448`; `fub/mc_cmd_arb_bank.sv:1118`, `1568`). The one difference is FR-FCFS `AP_DRAIN_OPEN`, which tests `== PAGE_POLICY_OPEN` exactly (`fub/mc_cmd_arb_frfcfs.sv:1089`); pumice builds it 0. With `HAS_PAGE_POLICY=1` the built-in `mc_page_policy` child supplies the AP-mode enable, per-bank close, and timeout-PRE controls; with it at 0 they come from `ap_mode_en_i`, `ap_close_i`, `timeout_pre_req_i`, and `timeout_pre_bank_i`.

**Open-row demand and `DEMAND_PIPE`.** The page policy's idle-timeout close is vetoed for a bank that still has queued demand for its open row (`w_open_row_demand`, registered once as `r_open_row_demand` before it reaches the policy). On BANK_PICK the demand is the head records' `hit` bits (`g_demand_rec`). On the per-entry arbiter it is every entry's row compared against its bank's open row (or the held hit with `ROW_HIT_HELD`) and OR-reduced per bank (`g_demand_vec`), a fan-out of the open-row image to 2 x `NUM_ENTRIES` compares in one cycle. With the per-AXI-ID return ring that cone became the pumice 75 MHz board build's worst path (+0.009 ns). `DEMAND_PIPE = 1` registers the per-entry demand bits together with their bank, then ORs them per bank, so the veto is two cycles old instead of one, which is as good for an idle timer (`macro/mc_scheduler_plane.sv:596-656`). Pumice builds it (round 7): the default bitstream closed at +0.169 ns, then +0.111 ns with the ring's release a cycle sooner, and the proxy is cycle-identical to the build without it on every cell. The default is 0, bit-identical; it has no effect on a BANK_PICK build.

On the per-entry arbiter that is the policy's part of the decision. `CLOSE_ON_DRAIN`, `AP_ON_CONFLICT` and the same-row sibling demotion decide which column carries the AP (section 8.2).

## 10. P1 init accept/ack gating

For DDR4 P1 init the product's scheduler wrapper (andesite) must ack its own init sequencer in the same cycle the arbiter accepts the command. Because the arbiter's registered pick re-arms every cycle, a held init request would be picked twice, producing MRS twins one cycle apart. The wrapper gates `init_cmd_valid_i` with a combinational accept pulse from `cmd_accept_o`/`cmd_accept_op_o` (`macro/mc_scheduler_plane.sv:362-363`; `../../../../research-ip/andesite-ddr4-lpddr4/rtl/macro/andesite_scheduler_plane.sv:257-271`; `../../mc_scheduler_knobs.md` §6.4).

## 11. Open questions

- The exact encodings of `page_mode_i` and `page_tr_init_i` belong to the `mc_page_policy` child, not to the plane's own logic; this chapter treats them as opaque forwarded CSRs.
- Multi-rank arbitration is fixed at `RK0 = 0` in `mc_cmd_arb_frfcfs.sv:444`; whether the same fire-stage authority scales to `NUM_RANKS > 1` is not exercised by the present core.

## References

- Rixner, Dally, Kapasi, Mattson, Owens, "Memory Access Scheduling," ISCA 2000. [PDF](../../../../references/MemoryAccessScheduling__Rixner2000.pdf)
- Mutlu, Moscibroda, "Stall-Time Fair Memory Access Scheduling for Chip Multiprocessors," MICRO 2007. [PDF](../../../../references/StallTimeFairMemoryScheduling__Mutlu2007.pdf)
- Tomasulo, "An Efficient Algorithm for Exploiting Multiple Arithmetic Units," IBM JRD 1967. [PDF](../../../../references/MultipleArithmeticUnits__Tomasulo1967.pdf) (conceptual convergence: schedulable-entry view)
