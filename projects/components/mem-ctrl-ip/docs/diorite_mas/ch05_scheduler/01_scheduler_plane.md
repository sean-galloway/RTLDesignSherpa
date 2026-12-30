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

# The Scheduler: `mc_scheduler_plane` as diorite builds it

## Purpose

The scheduler plane picks one DRAM command per controller cycle from the head
records of the store and from four maintenance requesters (init, refresh, ZQ,
training), enforces the JEDEC timers, and releases the command word in order
through a short FIFO to the DFI plane. The internals (the pick core
`mc_cmd_arb_bank`, the bank timers, the page-policy engine, the release FIFO)
and the comparison of every controller's settings are in the shared chapter
[The scheduler plane](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md)
(section "Which controller sets what"). This chapter gives what diorite binds
on it and how the plane is wired in `diorite_core`.

diorite builds the same pick core as every other controller: BANK_PICK
(`CFG_SCHED_CORE` 1, `mc_cmd_arb_bank`), one candidate per bank and direction,
with the store's head and head2 records. It does not build the row lane.

## Block diagram

### Figure 9.1: the diorite scheduler plane: head records and maintenance requests in, one command per cycle out through the release FIFO, no row lane

![the diorite scheduler plane](../assets/graphviz/10_diorite_sched_plane.png)

**Source:** [10_diorite_sched_plane.dot](../assets/graphviz/10_diorite_sched_plane.dot)

Read the top row: the timing inputs, the head and head2 records of the 16
banks, and the four maintenance requesters (init MRS and ZQCL, the REF
request, the ZQCS request, the training MRS). All feed the pick core
(`mc_cmd_arb_bank` and its children inside `u_sched_plane`), which emits one
picked command. The command goes through the release FIFO
(`mc_cmd_release`, `CMD_DELAY` 7, fast read release built) in order, then the
bank-group output stage, to the DFI plane. The dashed row-lane box is not
built (`CFG_DUAL_ISSUE` 0).

## How `u_sched_plane` is instantiated

`u_sched_plane` is at `diorite_core.sv:978-1246`.

| Parameter or wiring | Value | Note |
|---|---|---|
| `NUM_RANKS`, `NUM_BANKS`, `NUM_BG` | 1, 16, 4 | the flat bank {BG, BA} (Chapter 5) |
| `ROW_WIDTH`, `COL_WIDTH`, `AXI_ID_WIDTH`, `AGE_WIDTH` | 15, 10, 8, 16 | |
| `CMD_DELAY` | `CMD_DELAY_EFF` = 7 | 5 + 2 x `BURST_WORDS` (`:396`) |
| `HAS_ZQ` | 1 | the ZQCS request port is on |
| `HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER`, `HAS_REFRESH_CTRL` | 0, 0, 0 | the init sequencer, mode register and refresh controller are outside the plane (external-init mode, andesite's form) |
| `MAINT_EXTRA_WIDTH` | 6 | the training plane's MPC opcode width |
| `HAS_CMD_HISTORY` | 0 | the command-history scoreboard is not built |
| every policy parameter | `.X(CFG_X)` | bound from `diorite_sched_cfg.svh`; see Table 22.4 |

: Table 9.1: `mc_scheduler_plane` as diorite instantiates it

The plane's policy parameters are not chosen in `diorite_core`: every one is
bound as `.X(CFG_X)` from the settings file (`diorite_core.sv:997-1055`). The
file has 57 settings; they equal granite's except two DRIFT lines. Chapter 22
lists all 57 with their values.

## What the plane gets from outside it

| Input group | Source | Detail |
|---|---|---|
| Head records | `u_fifo_store` | `wr_head_i`, `wr_head2_i`, `rd_head_i`, `rd_head2_i`: 16 banks each. The per-entry vectors (`wr_sch_*`, `rd_sch_*`) are tied 0 |
| JEDEC timers | `diorite_core` timing select | `t_rcd_i`, `t_rp_i`, `t_rp_ap_rd_i`, `t_rp_ap_wr_i`, `t_ras_i`, `t_rc_i`, `t_wr_i`, `t_rtp_i`, `t_faw_i`, `t_rrd_i`, `t_wtr_i`, `t_rtw_i`, `t_ccd_i` (the tCCD-floored value), `t_ccd_l_i`, `t_ccd_s_i`, `t_rrd_l_i`, `t_rrd_s_i` (`:1098-1106`) |
| Refresh | `u_refresh` | `refresh_req_i`, `refresh_drain_i`, `refresh_kind_i`, `refresh_bank_i`; the plane returns `refresh_grant_o`; the REF recovery time is `t_rfc_i` = the controller's selected tRFC (`w_ref_trfc`); `ref_postpone_i` and `ref_pullin_i` are tied 0, `ref_mode_i` 0 |
| Init | `u_init` | `init_cmd_valid_i`, `init_cmd_op_i` (`OP_MRS` or `OP_ZQCL`), `init_cmd_bank_i`, `init_cmd_row_i`; `init_done_i` = `init_done_o`; the plane's own init inputs (`t_init_wait_i` and so on) are unused in external-init mode |
| ZQ | `u_zq` | `zq_req_i`; the plane returns `zq_grant_o`; `t_zqcs_i` |
| Training | `u_train_plane` | the maintenance port: `maint_req_i`, `maint_op_i`, `maint_bank_i` (the MR index on the flat bank, as init), `maint_row_i`, `maint_col_i`, `maint_extra_i`; the plane closes the banks first, then issues and grants (`maint_grant_o`). `maint_busy_i` and `maint_hold_i` are tied 0 |
| Policy registers | the top | `sched_order_mode_i`, `sched_row_sel_i`, `sched_col_sel_i`, `sched_access_pref_i`, `sched_wr_high_wm_i`, `sched_wr_batch_max_i`, `sched_wr_low_wm_i`, `sched_rd_prio_en_i`, `sched_wr_starve_i`, `sched_wr_burst_i`, `sched_prio_sub_i`, `sched_qos_en_i`; `page_policy_i`, `page_mode_i`, `page_tr_init_i`; `fast_rd_en_i`, `fast_rearm_span_i` |
| Read-return busy | tie-off | `rd_ret_busy_i` 1'b0 (MC-066): `mc_dfi_4p0_plane` exports no aligner-busy; BANK_PICK reads it only under `REF_WAIT_RD_RETURN`, which is off |
| Row lane | tie-off | `dual_issue_en_i` = `CFG_DUAL_ISSUE` (0); `cmd2_act_o`, `cmd2_pre_o`, `cmd2_bank_o`, `cmd2_row_o` open |
| Auto-precharge and timeout inputs | tie-off | `ap_mode_en_i` 0, `ap_close_i` 0, `timeout_pre_req_i` 0, `timeout_pre_bank_i` 0 |

: Table 9.2: Inputs of `u_sched_plane` (`diorite_core.sv:1082-1246`)

## What the plane gives out

The command word `{ap, col, row, bg, bank, rank, op}` with valid / ready
(`cmd_valid_o`, `cmd_ready_i`, `cmd_op_o`, `cmd_rank_o`, `cmd_bank_o`,
`cmd_row_o`, `cmd_col_o`, `cmd_ap_o`; `cmd_bg_o` the bank group), to the DFI
plane (`:483`). To the store: `wr_commit_valid_o` and `wr_commit_slot_o`
(a write column is committed and its data may leave), `rd_issue_valid_o` and
`rd_issue_slot_o`, the candidate pair `wr_commit_cand_o`, `rd_issue_cand_o`,
`cand_bank_o`, `cand_second_o`. To the store and the observers:
`bank_row_active_o` and `bank_open_row_o` (the open-row state of each bank).
To the Ocelus and perf blocks: `cmd_accept_o`, `cmd_accept_op_o`, `pick_evt_o`,
`dbg_dir_flip_o`, `dbg_accept_to_pre_o`. The stall counters
(`stall_*_o`) and statistics (`stat_*_o`) are left open: `HAS_STALL_STATS` is 0.

## Bank groups on a flat bank

The plane's bank-group stand-in takes the group from the upper bank bits
(`cmd_bg_o = cmd_bank_o[3:2]`, `:1241-1242`). It does not implement DDR4's
split spacing (`tCCD_S` / `tCCD_L`, `tRRD_S` / `tRRD_L`) between banks in
different and in the same group. diorite passes all four values
(`t_ccd_s_i`, `t_ccd_l_i`, `t_rrd_s_i`, `t_rrd_l_i`) and the plane spaces every
command pair at max(plain, `_L`): the comment at `diorite_core.sv:1102` reads
"the bank-group stand-in spaces every pair at max(plain, _L)". At the reset
values that is `tCCD` max(1, 2) = 2 and `tRRD` max(1, 2) = 2 for every pair,
including the pairs in different groups, which a bank-group-aware scheduler
could space at 1. How much bandwidth this costs is not measured on diorite.

## Page policy

`HAS_PAGE_POLICY` 1 builds the run-time page-policy engine
(`mc_page_policy`) with the idle-timeout close (`PP_TIMEOUT_CLOSE` 1).
`PAGE_POLICY_CFG.policy_mode` resets to 4, hybrid (drain close plus idle
timeout); `PAGE_TIMEOUT_CFG.tr_init` resets to 2. `REFRESH_TUNING.page_policy_or`
overrides the build default of open (Chapter 4, Table 4.8). Out of reset the
close-on-drain (`CFG_CLOSE_ON_DRAIN` 1) closes a row with the last column of a
run, and the sibling hold (`CFG_BANK_AP_SIBLING_HOLD` 1) holds the close for a
same-row sibling. ZQCS under open-page paging is starved (ISSUE-038, Chapter
24); ZQ is checked at closed paging in the test suite.

## Command release and the one-command limit

The release FIFO (`mc_cmd_release`) carries the command word in order, with
`CMD_DELAY` 7 and the fast read release built (`CFG_FAST_RD_RELEASE` 1, with
`SCHED_POLICY.fast_rd_release` reset 1 and `fast_rearm_span` reset 1). Because
`mc_dfi_4p0_plane` has no row-lane port and accepts one command per DFI cycle,
the scheduler is built without the row lane (`CFG_DUAL_ISSUE` 0, a DRIFT line
against granite's 1), and the register field `SCHED_POLICY.dual_issue` resets
to 0 and has no effect (MC-066).

## Open questions and stale comments

- The row lane for DDR4 (MC-066, a later step) needs a second command port in
  `mc_dfi_4p0_plane`; until then diorite is one command per DFI cycle.
- Bank-group spacing is a stand-in. A bank-group-aware plane is not designed.
- A runtime restart (`CTRL.init_force_restart`) drops RESET_n at once with no
  quiesce while banks may be open and reads in flight, because the DDR4 init
  sequencer has no restart quiesce and `CFG_RESTART_QUIESCE` stays 0
  (`diorite_core.sv:776-783`, MC-066).
