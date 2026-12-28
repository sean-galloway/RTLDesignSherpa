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


# The Scheduler Plane, `andesite_scheduler_plane`

`andesite_scheduler_plane`
(`research-ip/andesite-ddr4-lpddr4/rtl/macro/andesite_scheduler_plane.sv`)
is a wrapper. It instantiates the family's common scheduler core,
`mc_scheduler_plane`, and puts andesite's own DDR4 blocks around it: the
init sequencer, the mode register, the refresh control, the ZQ control and
the page-policy counters. `andesite_core` builds it as `u_sched_plane`
(`andesite_core.sv:710-903`) with `REC_STORE` 1.

### Figure 9.1: andesite_scheduler_plane (REC_STORE 1): andesite's blocks around the common scheduler core

![andesite_scheduler_plane (REC_STORE 1): andesite's blocks around the common scheduler core](../assets/graphviz/10_andesite_sched_plane.png)

**Source:** [10_andesite_sched_plane.dot](../assets/graphviz/10_andesite_sched_plane.dot)

Figure 9.1 reads top to bottom. The head records of the store enter the
common core in the centre. Four requesters reach the core beside them: the
init sequencer (which owns the bus until `init_done`), the refresh control,
the ZQ control and the training plane. The bank-group adapter on the left
reduces the bank-group timing ports to one tCCD and one tRRD for the core.
Below the core, the bank group of each command is derived from its bank;
the page-policy counters and the optional command-history checker watch the
issued stream.

## Parameters

| Parameter | Module default | Value from `andesite_core` | Meaning |
|---|---|---|---|
| `REC_STORE` | 0 (`andesite_scheduler_plane.sv:62`) | 1 (`andesite_core.sv:725`) | 1: the core picks from the store's exact head records (see "The `REC_STORE` parameter") |
| `CMD_DELAY` | 6 | `CMD_DELAY_EFF` (`andesite_core.sv:724`) | Delay of the command release line |
| `CMD_FIFO_DEPTH` | 16 | not passed | Depth of the command release FIFO |
| `CMD_HISTORY_EN` | 0 | the core's `CMD_HISTORY_EN` | Nonzero builds the checker |
| `NUM_ENTRIES` | `CFG_NUM_ENTRIES`, 16 (`andesite_scheduler_plane.sv:58`); 8 until 2026-12-28 | the core's `NUM_ENTRIES`, also `CFG_NUM_ENTRIES`, 16 | Records per direction of the store the plane schedules from |
| The scheduler settings, `CFG_*` | `andesite_sched_cfg.svh`, included at the head of the parameter list (`andesite_scheduler_plane.sv:41-42`) | not passed: the plane and the core include the same file | The 29 settings of "The scheduler settings file" below |
| `HIST_T_RFC` | 8 (`andesite_scheduler_plane.sv:48`) | `HIST_T_RFC_CORE` | A window of the checker; the other `HIST_T_*` values are described under the checker |
| Geometry (`NUM_RANKS`, `NUM_BANKS`, `NUM_BG`, `ROW_WIDTH`, `COL_WIDTH`, ...) | | the core's values | |

: Table 9.1: Parameters of `andesite_scheduler_plane` (`andesite_scheduler_plane.sv:41-70`)

## The `REC_STORE` parameter

`REC_STORE` selects which storage the plane schedules from. `andesite_core`
passes 1. With 1:

| What changes | Where |
|---|---|
| The common core is built with `SCHED_CORE` = BANK_PICK, exact head records, the streak cap and the record lock | `andesite_scheduler_plane.sv:552-555` |
| The core's bank-drain options take their value from the settings file: `BANK_AP_DRAIN_ARMED`, `BANK_DRAIN_CLOSE_ARMED`, `BANK_AP_SIBLING_HOLD`, `BANK_ROW_FIRE_STALE` are each `REC_STORE && CFG_*`, and all four `CFG_*` values are 1 | `:559-562` |
| The direction settings are pumice's: the read-priority register (`HAS_RD_PRIO`), the adaptive read / write switch (`DIR_ADAPT`), the demand veto one stage later (`DEMAND_PIPE`) and the drain-close predictor armed in page mode 0 (`PP_OPEN_DRAIN_ARM`) are each `REC_STORE && CFG_*` with the `CFG_*` value 1 (2026-12-28). `DIR_OWNS_ROWS` and `DIR_HOLD_IDLE` are gated the same way and their values are 0 | `:563-568`, `:639-648` |
| The bank timers load one register after the fire strobe: `BANK_EVT_REG` is `REC_STORE && CFG_BANK_EVT_REG` (1) | `:576` |
| The streak cap input `fair_cap_i` is `CFG_FAIR_CAP` (32 columns); with `REC_STORE` 0 it is 0 | `:629` |
| The init command is offered to the core without the acceptance gate of the vector form | `:325-331` |
| Refresh and ZQ demand is "a head record is valid" | `:336-344` |
| The bank-group adapter is built when `NUM_BG` is above 1 | `:349-361` |

: Table 9.2: Effect of `REC_STORE` = 1

Eight settings of the file are passed without the `REC_STORE` gate, so they
apply in both forms: `CLOSE_ON_DRAIN`, `RESTART_QUIESCE`, `DUAL_ISSUE`,
`FAST_RD_RELEASE`, `FAST_REARM_SPAN`, `LANE_AGED`, `PRE_COURTESY_AGED` and
`BANK_TW` (`:558`, `:569-575`), with the inputs `dual_issue_en_i`,
`fast_rd_en_i` and `fast_rearm_span_i` (`:626-628`) and the four thresholds
of the adaptive switch (`:643-646`).

With `REC_STORE` 0 the plane builds the core in its first-ready
first-come-first-served form over per-slot vectors. No andesite top builds
that form; the plane's own macro test still does (the configuration and
verification chapter).

## The init sequencer, `andesite_init_sequencer`

Instance `u_init` (`andesite_scheduler_plane.sv:366-415`). It runs the DDR4
power-up sequence and is the only source of commands until it reports
`init_done`.

### Figure 9.2: andesite_init_sequencer: wait counter, MR order, the power-up state machine and its outputs

![andesite_init_sequencer: wait counter, MR order, the power-up state machine and its outputs](../assets/graphviz/62_andesite_init_sequencer.png)

**Source:** [62_andesite_init_sequencer.dot](../assets/graphviz/62_andesite_init_sequencer.dot)

| State | What happens | Leaves when |
|---|---|---|
| `ST_POR` | Start state | `csr_memtype` is DDR4: next state. Any other memory type: `ST_ERROR` (`andesite_init_sequencer.sv:150-153`) |
| `ST_RESET_ASSERT` | DRAM RESET_n low | the tINIT1 wait ends |
| `ST_RESET_DEASSERT_WAIT` | RESET_n high, CKE low | the tINIT3 wait ends |
| `ST_CKE_ENABLE`, `ST_CKE_WAIT` | CKE high | the tINIT4 wait ends |
| `ST_MRS_REQ` | Requests one MRS; `cmd_bank` carries the MR number, `cmd_addr` the image | the core accepts the command |
| `ST_MRS_GAP` | Waits tMOD after MR0, tMRD after any other (`:203`) | the wait ends; back to `ST_MRS_REQ` until seven are done |
| `ST_ZQCL_REQ` | Requests ZQCL (address `18'h000400`, A10 set, `:289`) | the core accepts the command |
| `ST_DLLK_ZQINIT_WAIT` | Waits the larger of tDLLK and tZQinit (`:204`) | the wait ends |
| `ST_GEARDOWN_ENTRY`, `ST_GEAR_SYNC_WAIT` | Gear-down entry; reached only with the gear-down enable, which the plane ties to 0 (`andesite_scheduler_plane.sv:375`) | |
| `ST_READY` | `init_done` | a restart trigger |
| `ST_ERROR` | `init_err` | a restart trigger |

: Table 9.3: States of the init sequencer (`andesite_init_sequencer.sv:103-117`)

The seven mode registers are written in the order MR3, MR6, MR5, MR4, MR2,
MR1, MR0 (`MR_ORDER`, `:101`). A watchdog counts the time spent in one
state and sends the machine to `ST_ERROR` when the counter fills
(`:186-190`).

The module also holds a command-address parity recovery machine with the
states `RCV_IDLE`, `RCV_ALERT_SEEN` and `RCV_RESENDING` (`:318-381`). The
plane ties its alert input and its recovery inputs to 0
(`andesite_scheduler_plane.sv:392-395`) and the parity enable to 0
(`:376`), so it stays in `RCV_IDLE`.

Wiring facts of the instance:

- The tINIT3 wait is driven from `t_rp_wait_i` (`:378`).
- `cmd_bank` of the sequencer is 3 bits and carries the MR number, not a
  bank (`andesite_init_sequencer.sv:73`).

## The mode register, `andesite_mode_register`

Instance `u_mode_reg` (`andesite_scheduler_plane.sv:419-445`). It keeps the
image of every mode register the init sequencer writes, and derives the
policy outputs of the core from fixed bit positions of those images.

### Figure 9.3: andesite_mode_register: one write port from the init sequencer, two image banks, bit-select outputs

![andesite_mode_register: one write port from the init sequencer, two image banks, bit-select outputs](../assets/graphviz/63_andesite_mode_register.png)

**Source:** [63_andesite_mode_register.dot](../assets/graphviz/63_andesite_mode_register.dot)

The write address is `{3'b000, init_cmd_bank}` (`:417`), the write enable
is the sequencer's `mr_load`, and the rank input is 0. The read port is
tied off (`rd_en_i` 0).

| Output | Bits | Used by |
|---|---|---|
| `rtt_nom_o`, `rtt_wr_o`, `rtt_park_o` | MR1[10:8], MR2[11:9], MR5[8:6] | outputs of the core |
| `wrlvl_en_o` | MR1[7] (`andesite_mode_register.sv:163`) | the training plane's write-leveling enable (`andesite_core.sv:787`, `:913`) |
| `rd_dbi_en_o`, `wr_dbi_en_o` | MR5[12], MR5[11] | outputs of the core |
| `fgr_factor_o` | MR3[8:6], clamped (`andesite_mode_register.sv:156`) | open at the core; the refresh control takes the port `fgr_factor_i` instead |
| `mpr_page_o`, `ca_parity_lat_o`, `lpddr4_odt_o` | | open at the core (`andesite_core.sv:825-828`) |

: Table 9.4: Derived outputs of the mode register (`andesite_mode_register.sv:146-164`)

Four of the bit positions are marked in the source as placeholders to be
confirmed (`:82-93`): the read-DBI bit, the write-DBI bit, the MPR page
field and the LPDDR4 ODT image number.

## The refresh control, `andesite_refresh_ctrl`

Instance `u_refresh` (`andesite_scheduler_plane.sv:447-485`). It counts
tREFI, keeps a backlog of owed refreshes and a credit of refreshes done
early, and raises one request to the common core.

### Figure 9.4: andesite_refresh_ctrl: the tREFI countdown, the backlog and pull-in credit, the request rule and the drain burst

![andesite_refresh_ctrl: the tREFI countdown, the backlog and pull-in credit, the request rule and the drain burst](../assets/graphviz/17_andesite_refresh_ctrl.png)

**Source:** [17_andesite_refresh_ctrl.dot](../assets/graphviz/17_andesite_refresh_ctrl.dot)

- **Interval.** The reload value is `t_refi_i` shifted right by the
  fine-granularity factor, then by the temperature derate when
  `tcr_en_i` is set, minus 1 (`andesite_refresh_ctrl.sv:126-159`). The
  factor also selects the tRFC value the core uses: `t_rfc_i`,
  `t_rfc_2x_i` or `t_rfc_4x_i` (`:164-166`).
- **Backlog and credit.** Each expiry of the countdown adds one owed
  refresh, up to `MAX_PENDING` = 8 (`:117`). A granted refresh retires one
  owed refresh, or, when nothing is owed, banks one credit (`:230-300`).
- **Idle.** The controller is idle after 16 cycles without demand, or
  after `pullin_idle_streak_i` cycles when that value is nonzero
  (`:216-228`).
- **Request rule** (`:372-377`). Idle: request when a refresh is owed, or
  when the credit is below the pull-in limit. Under demand: request when
  the backlog is above the postpone limit, which is at most
  `MAX_PENDING - 2` = 6 (`:194`). With the elastic mode on, a short burst
  of demand does not postpone.
- **Drain.** Once a refresh is granted, up to `refresh_burst_i` refreshes
  follow back to back (`:308-334`).
- **Per-bank refresh.** A bank rotor exists (`:340-363`). The plane enables
  it only when `ref_mode_i` is 2 and the memory type is `MEMTYPE_LPDDR3`
  (`andesite_scheduler_plane.sv:289`), which andesite's init sequencer
  never reaches.

`enable_i` is `init_done`; demand is "a head record is valid"
(`:336-344`).

## The ZQ control, `andesite_zq_ctrl`

Instance `u_zq` (`andesite_scheduler_plane.sv:487-507`), with one child,
`andesite_zq_mpc_lpddr4` `u_mpc` (`andesite_zq_ctrl.sv:107-120`).

### Figure 9.5: andesite_zq_ctrl: interval countdown, the DDR4 request and hold machine, the LPDDR4 MPC child

![andesite_zq_ctrl: interval countdown, the DDR4 request and hold machine, the LPDDR4 MPC child](../assets/graphviz/64_andesite_zq_ctrl.png)

**Source:** [64_andesite_zq_ctrl.dot](../assets/graphviz/64_andesite_zq_ctrl.dot)

| State | What happens |
|---|---|
| `ZQ_IDLE` | The 32-bit interval counter runs down from `t_zqcs_interval_i` |
| `ZQ_DEFER` | The interval has expired, the placement mode asks to wait for a quiet moment, and there is demand. Waits at most `overdue_max_i` cycles |
| `ZQ_REQ` | Raises `zq_req_o`, a ZQCS request to the common core; waits for the grant |
| `ZQ_HOLD` | Holds for `t_zqcs_i`, then reloads the interval |

: Table 9.5: States of the ZQ control (`andesite_zq_ctrl.sv:75-80`, `:122-227`)

The plane enables the block when `zq_enable_i` is set, init is done, and
the memory type is DDR4 or LPDDR4 (`andesite_scheduler_plane.sv:293-294`).
For LPDDR4 the outputs come from the child, which walks `MPC_IDLE`,
`MPC_ISSUE`, `MPC_WAIT` (for `t_zq_i`) and `MPC_DONE`
(`andesite_zq_mpc_lpddr4.sv:68-129`); its `mpc_issuing_o` and `mpc_op_o`
are open at the instance (`andesite_scheduler_plane.sv:501-502`).

## The page-policy counters, `andesite_page_policy`

Instance `u_page_policy` (`andesite_scheduler_plane.sv:509-537`).

### Figure 9.6: andesite_page_policy in andesite: counters on the issued command stream; the close decisions are not consumed

![andesite_page_policy in andesite: counters on the issued command stream; the close decisions are not consumed](../assets/graphviz/18_andesite_page_policy.png)

**Source:** [18_andesite_page_policy.dot](../assets/graphviz/18_andesite_page_policy.dot)

The block watches the issued command stream and the row image and counts
page hits, misses and empties, ACT, PRE and REF, refreshes issued under
demand, and row hits per bank (`andesite_page_policy.sv:244-295`). These
are the `stat_*_o` outputs of the core.

The block also computes close decisions: `ap_mode_en_o`, `ap_close_o` and
a timed precharge request (`:139-141`, `:187-224`), for the modes 0
(default), 1 (static open), 2 (static close) and 3 (fixed open)
(`:92-95`). The plane wires them to `ap_mode_en_i`, `ap_close_i` and
`timeout_pre_req_i` of the common core
(`andesite_scheduler_plane.sv:738-741`). The common core reads those
inputs only when it is built without its own page policy
(`common-ip/rtl/macro/mc_scheduler_plane.sv:917-921`); andesite builds it
with `HAS_PAGE_POLICY` 1 (`andesite_scheduler_plane.sv:608`). So the row
close decisions in andesite are made by the common `mc_page_policy` inside
the core, and `andesite_page_policy` supplies the counters only.

## The command-history checker, `andesite_cmd_history_checker`

Built as `g_cmd_history.u_cmd_history` only when `CMD_HISTORY_EN` is
nonzero (`andesite_scheduler_plane.sv:817-839`). It is a simulation
checker: it keeps the last 32 cycles of the issued stream and stops the
simulation with `$fatal` on a timing violation. It drives nothing.

### Figure 9.7: andesite_cmd_history_checker: shift-register history of the issued stream and the assertions on it

![andesite_cmd_history_checker: shift-register history of the issued stream and the assertions on it](../assets/graphviz/65_andesite_cmd_history.png)

**Source:** [65_andesite_cmd_history.dot](../assets/graphviz/65_andesite_cmd_history.dot)

| Check | Window parameter | State in andesite |
|---|---|---|
| REFab with a row open | none | on |
| tRCD, tRP, tRAS (per bank) | `T_RCD`, `T_RP`, `T_RAS` | on when the plane's `HIST_T_*` value is nonzero; `andesite_core` does not pass these three |
| tRFC | `T_RFC` | from `HIST_T_RFC_CORE` |
| tWTR, tRTW (rank-wide) | `T_WTR`, `T_RTW` | from `HIST_T_WTR_CORE`, `HIST_T_RTW_CORE` |
| tRRD, tFAW | `T_RRD`, `T_FAW` | `andesite_core` does not pass them |
| tCCD_L, tCCD_S, tRRD_L, tRRD_S (by bank group) | `T_CCD_L`, `T_CCD_S`, `T_RRD_L`, `T_RRD_S` | the plane's instance does not pass these four, so they are 0 and the checks are off |

: Table 9.6: Checks of the command-history checker (`andesite_cmd_history_checker.sv:275-355`)

A window of 0 switches its check off. The checker receives the bank group
of each command from `cmd_bg_o` (`andesite_scheduler_plane.sv:837`).

The common core has its own command-history scoreboard behind
`HAS_CMD_HISTORY` (`mc_scheduler_plane.sv:214`, `:1972`); andesite does not
build it.

## The bank-group adapter

DDR4 groups its banks. Two column commands, or two ACTs, need a longer
spacing when they go to the same bank group (tCCD_L, tRRD_L) than when they
go to different groups (tCCD_S, tRRD_S). The pick core andesite uses,
BANK_PICK, keeps one tCCD and one tRRD and has no notion of a bank group.
The adapter is the logic in `andesite_scheduler_plane` that bridges the
two. It is built when `REC_STORE` is 1 and `NUM_BG` is above 1
(`REC_BG`, `andesite_scheduler_plane.sv:349`).

**This behaviour is an open ruling.** It is described here exactly as the
RTL builds it, and it is the first item of the last chapter.

### Figure 9.8: Bank-group adapter (REC_STORE 1, NUM_BG above 1): one tCCD and one tRRD for the pick core, and the bank group taken from the bank

![Bank-group adapter: one tCCD and one tRRD for the pick core, and the bank group taken from the bank](../assets/graphviz/66_andesite_bg_adapter.png)

**Source:** [66_andesite_bg_adapter.dot](../assets/graphviz/66_andesite_bg_adapter.dot)

What the RTL does, precisely:

1. **Column spacing.** The core's `t_ccd_i` is `w_t_ccd_core`: `t_ccd_l_i`
   when `t_ccd_l_i` is larger than the plane's `t_ccd_i`, otherwise the
   plane's `t_ccd_i` (`:352`, `:682`). The plane's `t_ccd_i` is itself
   `w_t_ccd_eff` from `andesite_core`: the core port `t_ccd_i`, raised to
   `BURST_WORDS` if it is smaller (`andesite_core.sv:364-365`, `:760`).
2. **ACT spacing.** The core's `t_rrd_i` is `w_t_rrd_core`: `t_rrd_l_i`
   when it is larger than `t_rrd_i`, otherwise `t_rrd_i` (`andesite_scheduler_plane.sv:353`, `:679`).
3. **The short values are not used.** `t_ccd_s_i` and `t_rrd_s_i` are not
   in either compare. All four bank-group values are still passed to the
   common core (`:683-686`), where `mc_global_timers` builds per-group
   windows from them (`mc_scheduler_plane.sv:1008`, `:1012-1053`). In the
   BANK_PICK branch nothing reads those windows: `w_tccd_ok`,
   `w_tccd_l_ok` and `w_trrd_l_ok` are in the branch's unused list
   (`:1669-1672`), and the branch ties the timers' bank-group input,
   `a_cmd_bg`, to 0 (`:1667`).
4. **The bank group on the pin.** `cmd_bg_o` is the upper `BGW` bits of
   the issued command's bank, `cmd_bank_o[BKW-1 -: BGW_EFF]` (`andesite_scheduler_plane.sv:357`). With
   8 banks and 4 groups that is bank bits [2:1]. The core's own bank-group
   output is 0 and is discarded.

The result: every pair of column commands and every pair of ACTs is spaced
at the same-group value, whether or not the two commands are in the same
group. That is safe against the DRAM and gives up the shorter
different-group spacing.

What the adapter does not settle, and the ruling has to:

- whether the long value everywhere is the intended permanent behaviour,
  or the pick core should learn the two spacings;
- which address bits form the bank group. The address map carves its own
  2-bit bank-group field and drops it (the chapter "`mc_axi4_plane` as
  andesite builds it", section "The bank-group field"); the adapter then
  derives a group from the bank. A DDR4 device has 2 bank-address bits and
  up to 2 bank-group bits, 4 bits in all; andesite drives 3 bank bits and
  2 group bits that repeat two of them.

When `REC_BG` is 0 the plane passes `t_ccd_i` and `t_rrd_i` through and
takes `cmd_bg_o` from the common core (`:360`).

## The common scheduler core as andesite configures it

Instance `u_core`, `mc_scheduler_plane`
(`andesite_scheduler_plane.sv:542-810`). The module is the one pumice
builds; its internals (the pick core `mc_cmd_arb_bank`, the record lock,
the streak cap, the bank and global timers, `mc_page_policy`, the command
release) are described in the pumice MAS, scheduler chapter. This section
gives andesite's settings.

### The scheduler settings file

andesite's scheduler settings are in one file,
`research-ip/andesite-ddr4-lpddr4/rtl/includes/andesite_sched_cfg.svh`. It
declares 29 `CFG_*` localparams, the same names in the same order as the
file of every other controller, and is included at the head of the
parameter list of `andesite_core` (`andesite_core.sv:49-50`) and of
`andesite_scheduler_plane` (`andesite_scheduler_plane.sv:41-42`). The
instance `u_core` reads `CFG_*`; no setting is written as a literal in the
wrapper except the two `dir_close` inputs. How the files are compared, the
drift rule and every controller's values side by side are in the shared
chapter, section
[Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what)
(Tables SP.2a, SP.2b and SP.2).

andesite is in the research class, and its reference is pumice. On
2026-12-28 every value of the file was set to pumice's. One value differs
and carries a `DRIFT` comment: `CFG_DUAL_ISSUE` is 0 where pumice has 1,
because `mc_dfi_4p0_plane` has no row lane
(`andesite_sched_cfg.svh:14`).

### Figure 9.9: mc_scheduler_plane as andesite configures it (REC_STORE 1)

![mc_scheduler_plane as andesite configures it (REC_STORE 1)](../assets/graphviz/11_andesite_sched_core.png)

**Source:** [11_andesite_sched_core.dot](../assets/graphviz/11_andesite_sched_core.dot)

| Setting | Value | Lines |
|---|---|---|
| `SCHED_CORE` | BANK_PICK when `REC_STORE`, otherwise FR-FCFS | `andesite_scheduler_plane.sv:552` |
| `HEAD_EXACT`, `HAS_STREAK_CAP`, `REC_LOCK` | `REC_STORE` (1) | `:553-555` |
| `CAM_LOOKUP` | the row-hit lookup | `:556` |
| `CLOSE_ON_DRAIN` | `CFG_CLOSE_ON_DRAIN`: 1 | `:558` |
| `BANK_AP_DRAIN_ARMED`, `BANK_DRAIN_CLOSE_ARMED`, `BANK_AP_SIBLING_HOLD`, `BANK_ROW_FIRE_STALE` | `REC_STORE && CFG_*`: 1, 1, 1, 1 | `:559-562` |
| `HAS_RD_PRIO` | `REC_STORE && CFG_HAS_RD_PRIO`: 1; 0 until 2026-12-28 | `:563` |
| `DIR_OWNS_ROWS`, `DIR_HOLD_IDLE` | `CFG_DIR_OWNS_ROWS`, `CFG_DIR_HOLD_IDLE` under `REC_STORE`: 0, 0 | `:564-565` |
| `DIR_ADAPT`, `DEMAND_PIPE`, `PP_OPEN_DRAIN_ARM` | `REC_STORE && CFG_*`: 1, 1, 1; 0 until 2026-12-28 | `:566-568` |
| `RESTART_QUIESCE` | `CFG_RESTART_QUIESCE`: 0 | `:569` |
| `DUAL_ISSUE` | `CFG_DUAL_ISSUE`: 0. Declared drift: pumice builds the row lane (1); `mc_dfi_4p0_plane` has no row lane | `:570` |
| `FAST_RD_RELEASE`, `FAST_REARM_SPAN` | `CFG_FAST_RD_RELEASE`, `CFG_FAST_REARM_SPAN`: 1, 1; not passed (the module's 0) until 2026-12-28 | `:571-572` |
| `LANE_AGED`, `PRE_COURTESY_AGED` | `CFG_LANE_AGED`, `CFG_PRE_COURTESY_AGED`: 1, 1 | `:573-574` |
| `BANK_TW` | `CFG_BANK_TW`: 8 bits | `:575` |
| `BANK_EVT_REG` | `REC_STORE && CFG_BANK_EVT_REG`: 1 | `:576` |
| `NUM_ENTRIES` | the plane's `NUM_ENTRIES`: `CFG_NUM_ENTRIES`, 16; 8 until 2026-12-28 | `:592` |
| `HAS_ZQ` | 1 | `:596` |
| `HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER`, `HAS_REFRESH_CTRL` | 0: andesite's own blocks replace the common ones | `:605-607` |
| `HAS_PAGE_POLICY` | 1: the common `mc_page_policy` | `:608` |
| `MAINT_EXTRA_WIDTH` | 6: the MPC opcode of a training command | `:609` |
| `dual_issue_en_i` | `CFG_DUAL_ISSUE`: 0, no row lane | `:626` |
| `fast_rd_en_i`, `fast_rearm_span_i` | `CFG_FAST_RD_RELEASE`, `CFG_FAST_REARM_SPAN`: 1, 1. The fast read release is built and enabled, and it re-arms on the span rule; `fast_rd_en_i` was 0 and `fast_rearm_span_i` was not connected until 2026-12-28 | `:627-628` |
| `fair_cap_i` | `CFG_FAIR_CAP` under `REC_STORE`: 32 columns. Not connected until 2026-12-28; the module's port default under the record lock is also 32 (`mc_scheduler_plane.sv:247`) | `andesite_scheduler_plane.sv:629` |
| `fair_en_i` | not connected: the module's port default, `REC_LOCK` (1) (`mc_scheduler_plane.sv:246`) | |
| `sched_rd_prio_en_i`, `sched_wr_starve_i`, `sched_wr_burst_i` | `CFG_RD_PRIO_EN`, `CFG_WR_STARVE`, `CFG_WR_BURST` under `REC_STORE`: 1, 512 cycles, 128 columns; no andesite register | `andesite_scheduler_plane.sv:639-641` |
| `dir_adapt_en_i`, `dir_wr_hi_i`, `dir_wr_lo_i`, `dir_idle_i`, `dir_starve_i` | `REC_STORE && CFG_DIR_ADAPT`, `CFG_DIR_WR_HI`, `CFG_DIR_WR_LO`, `CFG_DIR_IDLE`, `CFG_DIR_STARVE`: 1, 0, 4, 32 cycles, 128 cycles; no andesite register | `:642-646` |
| `dir_close_i`, `dir_close_excl_i` | 0, 0: literals in the wrapper, not settings of the file | `:647-648` |
| `t_rp_ap_rd_i`, `t_rp_ap_wr_i` | both `t_rp_i` | `:672-673` |
| Maintenance request | the training plane's command (`trn_cmd_*`) | `:720-730` |
| `maint_busy_i`, `maint_hold_i` | 0 | `:731-732` |
| `head_rel` inputs | 0 at the core (`andesite_core.sv:847`, `:849`) | |

: Table 9.7: Settings of `u_core`

**The DDR4 values are pumice's and are unmeasured.** They were tuned on
pumice, a DDR2 controller, with its model and its board. There is no DDR4
model and no DDR4 board, so no throughput or latency figure exists for any
of them on andesite. What was run on the final RTL of 2026-12-28, from
clean, is simulation: andesite's top suite, 6 passed, and its macro suite,
18 passed; lint reports 0 errors on the core. Those runs show the
controller works with the settings; they do not show that the settings are
the right ones for DDR4.

| What changed on 2026-12-28 | Before | Now |
|---|---|---|
| `NUM_ENTRIES` (records per direction), core and plane default | 8 | 16 |
| `HAS_RD_PRIO`, with the enable, the write starvation bound and the write hold cap | 0; enable 0, 0 cycles, 0 columns | 1; enable 1, 512 cycles, 128 columns |
| `DIR_ADAPT`, with the write-queue high and release thresholds, the idle count and the starvation bound | 0; the inputs not connected | 1; 0, 4, 32 cycles, 128 cycles |
| `DEMAND_PIPE` | 0 | 1 |
| `PP_OPEN_DRAIN_ARM` | 0 | 1 |
| `FAST_RD_RELEASE` and `fast_rd_en_i` | 0, 0 | 1, 1 |
| `FAST_REARM_SPAN` and `fast_rearm_span_i` | 0, not connected | 1, 1 |
| `fair_cap_i` | not connected (port default 32 columns) | `CFG_FAIR_CAP`, 32 columns |

: Table 9.8: Settings of andesite changed to pumice's values on 2026-12-28

The core's `cmd_extra_o`, which would carry the MPC opcode of a training
command to the pins, is collected into the plane's unused list
(`andesite_scheduler_plane.sv:793`, `:841`). The command word that leaves
the plane has no field for it.

## Outputs left open at the core

`andesite_core` leaves these outputs of the plane open
(`andesite_core.sv:816-828`, `:902`): the ZQ calibration start, gear-down,
CA-training start, MPR page, the fine-granularity factor from the mode
register, the CA parity latency, the LPDDR4 ODT value, and `busy_o`.

## Open questions

The open items of this chapter are collected in the last chapter. The
bank-group adapter is the first.
