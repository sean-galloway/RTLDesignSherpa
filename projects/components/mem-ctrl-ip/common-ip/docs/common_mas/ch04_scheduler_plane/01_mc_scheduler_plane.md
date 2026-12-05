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

This chapter documents the common `mc_scheduler_plane` and its two pick cores, selected by `SCHED_CORE`: `mc_cmd_arb_frfcfs` (`MC_SCHED_FRFCFS`, pumice; FR-FCFS over every pool entry) and `mc_cmd_arb_bank` (`MC_SCHED_BANK_PICK`, granite; one pick among the per-bank FIFO heads). They do the same job in two ways. Both put their DUAL_ISSUE row lane through one block, `mc_row_lane` (memory-controllers MC-028, 2026-11-28; section 8.1). Until 2026-11-27 they were named `mc_cmd_arbiter` and `mc_bank_pick`; tracker items, dated reports and the formal history before that date use the old names. The surrounding plane-stack and descriptor-seam architecture are defined in the [Hardware Architecture Specification (HAS)](../../common_has/common_has_index.md); this chapter does not restate them.

![mc_scheduler_plane internal block diagram](../assets/graphviz/03_mc_scheduler_plane.png)

## 1. Top-level parameters

All parameters are declared at `macro/mc_scheduler_plane.sv:27-68`.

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
| `FAST_RD_RELEASE` | 0 | 1 = a command skips `CMD_DELAY` while no write is in the line: entered after the line has been empty for `CMD_DELAY` + the largest programmed spacing, left by a WR push (that WR takes the full delay). The parameter builds the path; `fast_rd_en_i` enables it at runtime. Granite sets 1 (`granite_pkg`) and ties the enable high; pumice builds it (`pumice_core` parameter, forwarded by `pumice_top` and `pumice_top_geared`) and drives the enable from `SCHED_POLICY.fast_rd_release`, which resets off (pumice BUG-033). |
| `DIR_OWNS_ROWS` | 1'b0 | `mc_cmd_arb_bank`: the direction holding the bus (`r_dir`) may close the other direction's open row until its batch cap; 0 keeps the courtesy that withholds a PRE while the other direction's head hits the row. From the cap on the courtesy holds again, so the owner cannot close the row the waiting direction opens for the column that flips the bus. Granite sets 1 (`granite_pkg`). |
| `DIR_HOLD_IDLE` | 0 | `mc_cmd_arb_bank`: the direction register also holds while the current direction has a queued head in any bank, for at most this many cycles without a command of its own (0 = off; the batch cap still bounds a run). Granite sets 8. With `DIR_OWNS_ROWS` it ends the one-bank-per-run lock of a mixed load (board, 100 MHz, 2026-11-01, six runs each: mixed window read 202 -> 283 or 319 MB/s at power-on, 202 -> 330 open page, 197 -> 236 fixed open). |
| `DUAL_ISSUE` | 1'b0 | Build the pick core's row lane, `mc_row_lane` (section 8.1), on either core. Pumice passes it through `pumice_core`, `pumice_top` and `pumice_top_geared` (default 1 since 2026-11-27, pumice TASK-047); granite through `granite_core` and `granite_top_geared` (default 1 since 2026-11-16, MC-017); scoria and andesite leave it 0. The runtime enable is `dual_issue_en_i`. |
| `HAS_ZQ` | 1'b0 | Include ZQ calibration branch and tZQCS block. |
| `MAINT_EXTRA_WIDTH` | 1 | Width of `cmd_extra_o` / `maint_extra_i` (pumice=MRR, andesite=MPC[5:0]). |
| `HAS_INIT_SEQUENCER` | 1'b1 | Build the `mc_xddr2_init_sequencer` child; 0 takes the init stream from the `init_*_i` ports. |
| `HAS_MODE_REGISTER` | 1'b1 | Build the `mc_xddr2_mode_register` child (drives `cl_o`/`cwl_o`/`bl_o`). |
| `HAS_REFRESH_CTRL` | 1'b1 | Build the `mc_xddr2_refresh_ctrl` child; 0 takes refresh from the `refresh_*_i` ports. |
| `HAS_PAGE_POLICY` | 1'b1 | Build the `mc_page_policy` child; 0 takes the AP/timeout-PRE controls from the `ap_*_i` / `timeout_pre_*_i` ports and ties the page statistics to 0. |
| `HAS_CMD_HISTORY` | 1'b0 | Build the `mc_cmd_history_checker` child (simulation scoreboard). |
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

Ports are declared at `macro/mc_scheduler_plane.sv:69-240`.

| Group | Signals | Direction | Width / type | Description |
|---|---|---|---|---|
| Clock/reset | `aclk`, `aresetn` | in | 1 | MC clock and active-low reset. |
| Config | `page_policy_i` | in | `page_policy_e` | OPEN / CLOSE / HAPPY_HYBRID selector. |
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
| Refresh | `refresh_req_i`, `refresh_drain_i`, `refresh_kind_i`, `refresh_bank_i`, `refresh_grant_o`, `t_rfc_i`, `t_rfc_pb_i` | in/out | `BKW`/`16`/`8` | Refresh request/grant/recovery; the request ports are used only when `HAS_REFRESH_CTRL=0`. |
| ZQ | `zq_req_i`, `zq_grant_o`, `t_zqcs_i` | in/out | 1/1/16 | ZQ calibration (present when `HAS_ZQ=1`). |
| Maintenance | `maint_req_i`, `maint_grant_o`, `maint_op_i`, `maint_bank_i`, `maint_row_i`, `maint_col_i`, `maint_extra_i`, `maint_busy_i` | in/out | varies | Generic maintenance/training slot. |
| Init passthrough | `init_done_i`, `init_cmd_valid_i`, `init_cmd_op_i`, `init_cmd_bank_i`, `init_cmd_row_i` | in | varies | External init command stream; used only when `HAS_INIT_SEQUENCER=0`. |
| Init / MR child | `t_init_wait_i`, `t_dll_wait_i`, `t_mrd_wait_i`, `t_rp_wait_i`, `t_rfc_wait_i`, `mr0_i`..`mr3_i`, `init_restart_i`, `dfi_init_start_o`, `dfi_init_complete_i`, `init_done_o`, `cl_o`, `cwl_o`, `bl_o` | in/out | varies | CSRs and outputs of the built-in `mc_xddr2_init_sequencer` / `mc_xddr2_mode_register`. |
| Refresh child | `t_refi_i`, `refi_reload_i`, `refresh_burst_i`, `ref_postpone_i`, `ref_pullin_i`, `ref_mode_i`, `ref_trefi_pb_i`, `ref_trfc_pb_i` | in | varies | CSRs of the built-in `mc_xddr2_refresh_ctrl`. |
| Page-policy engine | `ap_mode_en_i`, `ap_close_i`, `timeout_pre_req_i`, `timeout_pre_bank_i` | in | 1/`[NUM_BANKS]`/1/`[BKW]` | External runtime AP and timeout-PRE controls; used only when `HAS_PAGE_POLICY=0`. |
| Write CAM | `wr_sch_valid_i`, `wr_sch_bank_i`, `wr_sch_row_i`, `wr_sch_col_i`, `wr_sch_older_i`, `wr_sch_age_exceed_i`, `wr_sch_qos_i`, `wr_sch_head_rel_i`, `wr_commit_ready_i`, `wr_commit_valid_o`, `wr_commit_slot_o` | in/out | varies | Write schedulable-entry vectors and commit handshake. |
| Read CAM | `rd_sch_valid_i`, `rd_sch_bank_i`, `rd_sch_row_i`, `rd_sch_col_i`, `rd_sch_older_i`, `rd_sch_age_exceed_i`, `rd_sch_qos_i`, `rd_sch_head_rel_i`, `rd_issue_ready_i`, `rd_issue_valid_o`, `rd_issue_slot_o` | in/out | varies | Read schedulable-entry vectors and issue handshake. |
| Command output | `cmd_valid_o`, `cmd_ready_i`, `cmd_op_o`, `cmd_rank_o`, `cmd_bank_o`, `cmd_bg_o`, `cmd_row_o`, `cmd_col_o`, `cmd_ap_o`, `cmd_extra_o` | out/in | varies | DFI command descriptor. |
| Row lane | `cmd2_act_o`, `cmd2_pre_o`, `cmd2_bank_o`, `cmd2_row_o` | out | 1, 1, `BKW`, `ROW_WIDTH` | The second command of the same word (valid with `cmd_valid_o`); constant 0 without `DUAL_ISSUE`. With a row command alone in the word, `cmd_op_o` is `OP_NOP`. |
| Bank state | `bank_row_active_o`, `bank_open_row_o` | out | `[NUM_RANKS][NUM_BANKS]`, `[NUM_RANKS][NUM_BANKS][ROW_WIDTH-1:0]` | Registered bank-state image. |
| Status | `busy_o` | out | 1 | `!init_done \|\| refresh_req \|\| cmd_fifo_valid \|\| any_bank_active` (internal init/refresh when the children are built). |
| Pre-FIFO accept | `cmd_accept_o`, `cmd_accept_op_o` | out | 1, `dram_op_e` | Same-cycle accept pulse and opcode. |
| Debug taps (chapter 11) | `dbg_dir_flip_o`, `dbg_dir_o`, `dbg_dir_cause_o`, `dbg_dir_batch_o`, `dbg_ref_pending_o`, `dbg_accept_to_pre_o` | out | 1, 1, 2, 8, 4, 1 | `mc_cmd_arb_bank`'s direction turn (pulse), the direction, why it turned (0 old-direction fire, 1 drained, 2 batch cap) and the length of the batch that ended -- 0 on FR-FCFS; the refresh backlog (0 without `HAS_REFRESH_CTRL`); the accepted command is a page-timeout PRE. For `mc_ocelus_plane`; unconnected = pruned. |

## 3. Internal structure

The plane instantiates the blocks below in `macro/mc_scheduler_plane.sv`. The first four rows are the DDR2/LPDDR2-generation ("v2") children, each behind its `HAS_*` selector; with the selector at 0 the plane takes that function from its external ports instead. Until 2026-10-11 these children lived in pumice's `pumice_scheduler_plane` wrapper; they are now common-ip FUBs composed here, and pumice instantiates this plane directly with the defaults.

| Instance | Module | Built when | Key parameters | Role |
|---|---|---|---|---|
| `u_init` | `mc_xddr2_init_sequencer` | `HAS_INIT_SEQUENCER` | `NUM_BANKS`, `ROW_WIDTH` | DDR2/LPDDR2 JEDEC init; drives `dfi_init_start_o` and the init command stream; produces `init_done`. |
| `u_mode_reg` | `mc_xddr2_mode_register` | `HAS_MODE_REGISTER` | `NUM_RANKS` | MR shadow updated by init writes; decodes `cl_o` / `cwl_o` / `bl_o`. |
| `u_refresh` | `mc_xddr2_refresh_ctrl` | `HAS_REFRESH_CTRL` | `NUM_BANKS`, `REF_HAS_*` | tREFI accumulator, postpone/pull-in, REFab/REFpb selection; enabled after `init_done`. |
| `u_page_policy` | `mc_page_policy` | `HAS_PAGE_POLICY` | `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH` | Runtime page-policy engine and page telemetry. |
| `u_bank_timers` | `mc_bank_timers` | always | `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH`, `BANK_LA=4` | Per-bank safe timers and open-row state. |
| `u_global_timers` | `mc_global_timers` | always | `NUM_BG`, `HAS_LS_PAIRS=(NUM_BG>1)` | Rank/global windows (tFAW, tRRD, tWTR, tRTW, tCCD, L/S pairs). |
| `g_bank_pick.u_bank_pick` | `mc_cmd_arb_bank` | `SCHED_CORE == MC_SCHED_BANK_PICK` (granite) | `LA`, `HAS_ZQ`, `DIR_OWNS_ROWS`, `HAS_RD_PRIO`, `DUAL_ISSUE` | Pick core over the per-bank head records. With `DUAL_ISSUE` it holds the row lane, `g_lane2.u_row_lane` (`mc_row_lane`, section 8.1). |
| `g_arbiter.u_arbiter` | `mc_cmd_arb_frfcfs` | `SCHED_CORE == MC_SCHED_FRFCFS` (pumice) | `NUM_BG`, `HAS_ZQ`, `MAINT_EXTRA_WIDTH`, `DUAL_ISSUE` | FR-FCFS pick core over every pool entry. With `DUAL_ISSUE` it holds the row lane, `g_lane2.u_row_lane` (`mc_row_lane`, section 8.1). |
| `u_cmd_fifo` | `gaxi_fifo_sync` | always | `DATA_WIDTH=CMD_W`, `DEPTH=CMD_FIFO_DEPTH` | Scheduler-to-DFI command FIFO. |
| `u_cmd_history` | `mc_cmd_history_checker` | `HAS_CMD_HISTORY && CMD_HISTORY_EN != 0` | `NUM_RANKS`, `NUM_BANKS`, `HIST_T_*` | Simulation-only JEDEC sequencing scoreboard. |

`busy_o` is `!init_done || refresh_req || w_cmd_rd_valid || (|w_bank_row_active[0])` (`macro/mc_scheduler_plane.sv:1280-1281`).

## 4. Schedulable-entry view and unified prospect pool

The arbiter folds the two CAMs into one `POOL = 2*NUM_ENTRIES` vector: upper half writes, lower half reads (`fub/mc_cmd_arb_frfcfs.sv:491-501`). Each entry carries `{valid, bank, row, col}` and is classified as column, activate, or precharge against the registered bank image (`fub/mc_cmd_arb_frfcfs.sv:537-589`). Column eligibility further requires row hit, per-bank `bank_rdwr_ready`, the forward tCCD guard, safe turnaround, sink-FIFO room, and clear in-flight guards. This unified-pool refactor (adopted from pumice Task 4.5) is bit-identical to the earlier split loops (`../../mc_scheduler_knobs.md` §4.1). With `ROW_HIT_HELD` (pumice, memory-controllers MC-033) an entry's row hit is the `rd_sch_hit_i` / `wr_sch_hit_i` bit that `mc_row_hit_track` in the plane holds per slot -- the same compare, kept as a flop, proven equal in `formal/mc_common/mc_row_hit_track` -- instead of a per-entry compare through the bank mux; the plane takes the AR / AW push fields (`rd_push_*_i`, `wr_push_*_i`, defaulted inputs) to load it.

## 5. Generic maintenance slot

Rock-specific training/init/ZQ requesters collapse to a generic maintenance slot: `{maint_req_i, maint_grant_o, maint_op_i, maint_bank_i, maint_row_i, maint_col_i, maint_extra_i, maint_busy_i}` (`macro/mc_scheduler_plane.sv:185-192`). `maint_extra_i` is rock-defined (pumice=MRR, andesite=MPC[5:0]) (`fub/mc_cmd_arb_frfcfs.sv:45`; `../../mc_scheduler_knobs.md` §6.3). ZQ keeps its own `zq_req_i`/`zq_grant_o`/`t_zqcs_i` because the tZQCS window must block every other command (`fub/mc_cmd_arb_frfcfs.sv:96-101`).

## 6. Bank and global timer parameterization

`mc_bank_timers` stamps one `mc_bank_timer` per `(rank,bank)` with advisory lookahead `BANK_LA=4` (`fub/mc_bank_timers.sv:29-35`; `fub/mc_bank_timer.sv:41-44`). Each timer is FSM-free — preset/decrement counters plus a row-open register — so a just-issued command is reflected one cycle later (`fub/mc_bank_timer.sv:15-17`).

The per-bank counters are `BANK_TW` bits (`mc_bank_timers` `TW`; 8 = the CSR width, granite and gabbro build 5). A narrow build is safe for every CSR value, not only the ones that fit (memory-controllers ISSUE-010): when any of the eight bank-timing CSRs exceeds `2^TW - 1`, the out-of-range guard (`g_ovf_guard` in `fub/mc_bank_timers.sv`) holds every bank's readiness, live and lookahead, for `G = 2 x max(t)` cycles after each command. `G` covers the longest window a command can start (the RDA/WRA self-close chain, recovery plus `tRP_AP`), so no window is enforced shorter than programmed; the cost is throughput, one command per `G + 1` cycles. In range the guard never arms and the outputs are the timers' own, identical to a `TW = 8` build (`formal/mc_common/mc_bank_timers`). Before the guard a narrow timer saturated the value, enforcing a programmed 40 as 31. The pick core's tRFC / tZQCS recovery counters (`mc_cmd_arb_bank`) are the full 16-bit CSR width; the `RFC_W` knob that narrowed them by the same saturation is retired.

`mc_global_timers` exposes DDR4 L/S windows via `NUM_BG`, `BGW`, and `HAS_LS_PAIRS` (`fub/mc_global_timers.sv:33-44`). The plane derives `HAS_LS_PAIRS = (NUM_BG > 1)` and takes the fired command's bank group from the upper bits of `evt_bank` (`macro/mc_scheduler_plane.sv:517-519`). When `HAS_LS_PAIRS=0` the L/S readiness outputs tie to 1 (`fub/mc_global_timers.sv:341-346`).

## 7. Output command descriptor

The FIFO write data is packed `{ap, col, row, bg, bank, rank, extra, op}` and unpacked in the same order at the output. A `DUAL_ISSUE` build prepends the row lane, `{act, pre, bank, row, ...}`. Both cores fire the lane only beside a main-lane column (section 8.1), so every word that carries a row command also carries a column. The FR-FCFS branch still ORs the lane's fire into the push, and `mc_dfi_cmd_path` still drives nothing for a main `OP_NOP`; since MC-028 no core produces such a word. `CMD_DELAY` and `FAST_RD_RELEASE` treat the word as one command. The `extra` field carries the maintenance value for generic maintenance commands; otherwise it is zero. This is the scheduler-side seam; DFI-generation packing is described in [DFI Boundary Lineage](../../03_dfi_boundary_lineage.md).

## 8. Fire-stage authority

The output stage is the sole timing authority. A registered pick fires only when the live per-bank and global readiness agree:

```
ACT:  bank_act_ready_i && tfaw_ok_i && trrd_ok_i && w_trrd_ls_ok && !w_zq_busy && !maint_busy_i
RD/WR: bank_rdwr_ready_i && w_tccd_ls_ok && !w_zq_busy && !maint_busy_i
PRE:  bank_pre_ready_i && !w_zq_busy && !maint_busy_i
```

These terms are at `fub/mc_cmd_arb_frfcfs.sv:294-306`. Upstream classify and STAGE-1b masks are advisory.

A pick that fails the live check is normally **dropped**, not held, because CAM commit/issue are qualified by `w_fire_out` and the entry stays schedulable (`fub/mc_cmd_arb_frfcfs.sv:252-257`). The single exception is an ACT blocked **only** by the rank-global tFAW/tRRD windows: `w_out_hold` keeps that ACT in the output register (`fub/mc_cmd_arb_frfcfs.sv:307-311`). This exception is measured history:

- **pumice BUG-021**: dropping such an ACT regressed close-page throughput from the accepted 30.77% calibration to 18.57%; holding recovered to 30.14% (`fub/mc_cmd_arb_frfcfs.sv:259-265`; `../../mc_scheduler_knobs.md` §6.4).
- **scoria BUG-001**: 3/3 seeds failed with a global tRRD violation ("ACT only 1 cyc after another ACT"), leading to the `tfaw_ok_i`/`trrd_ok_i` fire-stage re-check (`fub/mc_cmd_arb_frfcfs.sv:267-268`; `../../mc_scheduler_knobs.md` §6.4).
- **ISSUE-002**: moving tFAW/tRRD to the classify mask drained the 3-stage pipeline and dropped close-page throughput from 30.77% to ~18% (`fub/mc_cmd_arb_frfcfs.sv:513-518`; `../../mc_scheduler_knobs.md` §6.4).

Other proven guard terms:

- **ONE-CYCLE BLIND SPOT**: turnaround history registers load the cycle after a fire, so a command picked in the same cycle another fires sees stale history. The fix adds an in-flight fire term to the live turnaround equations (`fub/mc_cmd_arb_frfcfs.sv:849-858`; `fub/mc_global_timers.sv:100-124`).
- **Parked-victim PRE guard**: a PRE leaves the registered row image stale for up to three cycles; a column picked against it lands on the closed row and wedges the AR-order drain. The column mask includes `!w_pre_col_guard` (`fub/mc_cmd_arb_frfcfs.sv:441-453`).
- **BUG-002 / tZQCS fire-stage block**: the tZQCS counter loads on accepted fire, so a classify-time check is one cycle early. Every demand-class fire gate includes `!w_zq_busy` (`fub/mc_cmd_arb_frfcfs.sv:278-284`). Refresh is placed above ZQ in the priority cone because inside tZQCS the refresh branch cannot run; `w_ref_safe` carries `!w_rfc_busy`, while refresh is kept out of the ZQ window by cone priority, and the code warns not to "tidy" this into symmetry (`fub/mc_cmd_arb_frfcfs.sv:1104-1116`, `1378-1386`).

### 8.1 The row lane, `mc_row_lane` (`DUAL_ISSUE`, both cores)

At DFI 1:2 with BL4 on x16, one column per MC cycle saturates the data bus, so
a single-issue scheduler spends a command slot of its own on every ACT and PRE:
9 slots per 8-column row on a bank walk even with bank preparation hiding tRCD.
The PHY takes a command on each DFI phase, so the second phase is free. Both
pick cores fill it through one block, `fub/mc_row_lane.sv` (memory-controllers
MC-014, pumice TASK-047; one block since MC-028). It has four stages.

![Row lane: one 8-column row at the board geometry, lane off and on](../assets/wavedrom/01_row_lane_slots.png)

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
lane pick reads the main select. The row address is not the lane's. The FR-FCFS
core latches it with the pick (`r2_row`); the bank core looks it up from the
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
direction. The FR-FCFS core's 8-entry pool cannot see the other direction's
coming stream, so an ACT for it opens a row the core closes again: mixed fell
20.8 % (367.5 to 291.2 MB/s) and PREs rose 59 %. The bank core's per-bank
queues do see that stream, and gating its ACTs to one direction cost it the open
row at the batch flip: mixed fell 4.8 % (557.1 to 530.3 MB/s). A PRE in either
direction cost the FR-FCFS core 1.8 % on mixed and the bank core nothing, so the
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

**Around the lane.** In the FR-FCFS core the lane's register counts as a row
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

## 9. Page-policy context

The auto-precharge decision is `w_ap = (page_policy_i == PAGE_POLICY_CLOSE)` unless the runtime engine is enabled, in which case it is per-bank via `ap_close_i[b]` (`fub/mc_cmd_arb_frfcfs.sv:197-202`). `PAGE_POLICY_HAPPY_HYBRID` was retired and maps to OPEN in the current build ([pumice scheduler MAS](../../../../research-ip/pumice-ddr2-lpddr2/docs/pumice_mas/ch02_blocks/07_scheduler.md), lines 200-201). With `HAS_PAGE_POLICY=1` the built-in `mc_page_policy` child supplies the AP-mode enable, per-bank close, and timeout-PRE controls; with it at 0 they come from `ap_mode_en_i`, `ap_close_i`, `timeout_pre_req_i`, and `timeout_pre_bank_i`.

## 10. P1 init accept/ack gating

For DDR4 P1 init the product's scheduler wrapper (andesite) must ack its own init sequencer in the same cycle the arbiter accepts the command. Because the arbiter's registered pick re-arms every cycle, a held init request would be picked twice, producing MRS twins one cycle apart. The wrapper gates `init_cmd_valid_i` with a combinational accept pulse from `cmd_accept_o`/`cmd_accept_op_o` (`macro/mc_scheduler_plane.sv:199-200`; `../../../../research-ip/andesite-ddr4-lpddr4/rtl/macro/andesite_scheduler_plane.sv:255-269`; `../../mc_scheduler_knobs.md` §6.4).

## 11. Open questions

- The exact encodings of `page_mode_i` and `page_tr_init_i` belong to the `mc_page_policy` child, not to the plane's own logic; this chapter treats them as opaque forwarded CSRs.
- Multi-rank arbitration is fixed at `RK0 = 0` in `mc_cmd_arb_frfcfs.sv:194`; whether the same fire-stage authority scales to `NUM_RANKS > 1` is not exercised by the present core.

## References

- Rixner, Dally, Kapasi, Mattson, Owens, "Memory Access Scheduling," ISCA 2000. [PDF](../../../../references/MemoryAccessScheduling__Rixner2000.pdf)
- Mutlu, Moscibroda, "Stall-Time Fair Memory Access Scheduling for Chip Multiprocessors," MICRO 2007. [PDF](../../../../references/StallTimeFairMemoryScheduling__Mutlu2007.pdf)
- Tomasulo, "An Efficient Algorithm for Exploiting Multiple Arithmetic Units," IBM JRD 1967. [PDF](../../../../references/MultipleArithmeticUnits__Tomasulo1967.pdf) (conceptual convergence: schedulable-entry view)
