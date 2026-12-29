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
(`andesite_core.sv:710-902`). The wrapper has one form: the `REC_STORE`
parameter and the first-ready first-come-first-served branch it selected
were removed on 2026-12-28 (MC-063, "What MC-063 changed in the wrapper"
below).

### Figure 9.1: andesite_scheduler_plane: andesite's blocks around the common scheduler core

![andesite_scheduler_plane: andesite's blocks around the common scheduler core](../assets/graphviz/10_andesite_sched_plane.png)

**Source:** [10_andesite_sched_plane.dot](../assets/graphviz/10_andesite_sched_plane.dot)

Figure 9.1 reads top to bottom. The head records of the store enter the
common core in the centre. Four requesters reach the core beside them: the
init sequencer (which owns the bus until `init_done`), the refresh control,
the ZQ control and the training plane. The bank-group timing ports go
straight to the common core, which holds the bank-group stand-in: it
reduces them to one tCCD and one tRRD and derives the bank group of each
command from its bank ("The bank-group stand-in" below). The wrapper has no
bank-group logic of its own. The page-policy counters and the optional
command-history checker watch the issued stream.

## Parameters

| Parameter | Module default | Value from `andesite_core` | Meaning |
|---|---|---|---|
| The scheduler settings, `CFG_*` | `andesite_sched_cfg.svh`, included at the head of the parameter list (`andesite_scheduler_plane.sv:47-48`) | not passed: the plane and the core include the same file | The 57 settings of "The scheduler settings file" below |
| `NUM_RANKS` | 1 (`:49`) | the core's `NUM_RANKS` | Ranks |
| `CMD_HISTORY_EN` | 0 (`:50`) | the core's `CMD_HISTORY_EN` | Nonzero builds the checker |
| `HIST_T_RCD`, `HIST_T_RP`, `HIST_T_RAS`, `HIST_T_RRD`, `HIST_T_FAW` | 0 (`:51-53`, `:56-57`) | not passed | Windows of the checker; 0 switches the check off |
| `HIST_T_RFC`, `HIST_T_WTR`, `HIST_T_RTW` | 8, 0, 0 (`:54-55`, `:58`) | `HIST_T_RFC_CORE`, `HIST_T_WTR_CORE`, `HIST_T_RTW_CORE` (`andesite_core.sv:721-723`) | Windows of the checker |
| `NUM_BANKS`, `NUM_BG` | 8, 4 (`:59-60`) | the core's values | Banks and bank groups |
| `ROW_WIDTH`, `COL_WIDTH`, `AXI_ID_WIDTH` | 14, 10, 8 (`:61-63`) | the core's values | Address and id widths |
| `NUM_ENTRIES` | `CFG_NUM_ENTRIES`, 16 (`:64`); 8 until 2026-12-28 | the core's `NUM_ENTRIES`, also `CFG_NUM_ENTRIES`, 16 | Records per direction of the store the plane schedules from |
| `AGE_WIDTH` | 16 (`:65`) | the core's `AGE_WIDTH`, 16 (`andesite_core.sv:719`) | Width of a record age |
| `CMD_FIFO_DEPTH` | 16 (`:66`) | not passed | Depth of the command release FIFO |
| `CMD_DELAY` | 6 (`:67`) | `CMD_DELAY_EFF` (`andesite_core.sv:724`) | Delay of the command release line |
| `N_LU`, `NUM_CS` | `NUM_BANKS`, `NUM_RANKS` (`:68`, `:70`) | the core's `N_LU` and `NUM_CS` (`andesite_core.sv:725`, `:712`) | Lookup lanes of the store; chip selects |
| `RKW`, `CSW`, `BKW`, `BGW_EFF`, `PTRW`, `IW` | derived (`:69`, `:71-75`) | not passed | Widths derived from the parameters above |

: Table 9.1: Parameters of `andesite_scheduler_plane` (`andesite_scheduler_plane.sv:47-75`)

The module has no `REC_STORE` parameter. Until 2026-12-28 it had one
(default 0, `andesite_core` passed 1).

## What MC-063 changed in the wrapper

Until 2026-12-28 `REC_STORE` selected between two builds of the common
core: BANK_PICK on the store's exact head records (1, the only form any
andesite top built) and the first-ready first-come-first-served per-entry
arbiter over per-slot vectors (0, the module default, built only by the
plane's own macro test). MC-063 removed the parameter and the per-entry
branch. The wrapper now builds one form, and every policy parameter of the
common core is bound `.X(CFG_X)` from the settings file.

| What | Before 2026-12-28 | Now | Where |
|---|---|---|---|
| `REC_STORE` | parameter, default 0; `andesite_core` passed 1 | removed | parameter list, `andesite_scheduler_plane.sv:47-75` |
| Binding of the common core's policy parameters | 11 gated on `REC_STORE` (`REC_STORE && CFG_*`), 5 derived from `REC_STORE` alone (`SCHED_CORE`, `HEAD_EXACT`, `HAS_STREAK_CAP`, `REC_LOCK`, `CAM_LOOKUP`), 8 plain `CFG_*`; the others, the per-entry core's among them, not bound | 50 lines `.X(CFG_X)`, in the settings file's order, and `NUM_ENTRIES` through the wrapper's parameter, itself `CFG_NUM_ENTRIES`: 51 policy parameters | `:598-656` |
| `RUNTIME_POLICY_KNOBS` | not bound: the module's 0, no knob latch | `CFG_RUNTIME_POLICY_KNOBS`, 1: the knob latch `g_knob_latch` is built (`mc_scheduler_plane.sv:1134`) | `:639` |
| `knobs_i` | not connected | `w_knobs`, every field tied to its `CFG_*` setting | `:346-369`, `:676` |
| `RD_PRIO_EN`, `WR_STARVE`, `WR_BURST` (new parameters of the common core: the reset values of the latched read priority) | did not exist | `CFG_RD_PRIO_EN`, `CFG_WR_STARVE`, `CFG_WR_BURST`: 1, 512 cycles, 128 columns | `:619-621` |
| Init command to the core | gated on the acceptance in the per-entry form, ungated in the BANK_PICK form | ungated, one form | `:329-331` |
| Refresh and ZQ demand | "a slot is valid" in the per-entry form, "a head record is valid" in the BANK_PICK form | "a head record is valid", one form | `:336-341` |
| Bank-group stand-in | in the wrapper (`REC_BG`, `w_t_ccd_core`, `w_t_rrd_core`, `cmd_bg_o` from the bank) | in `mc_scheduler_plane` (`BP_BG_STANDIN`, `g_bg_standin`); the wrapper passes the ports through | `:727`, `:730`, `:836`; `mc_scheduler_plane.sv:1029-1032`, `:2006-2014` |

: Table 9.2: What MC-063 changed in `andesite_scheduler_plane`

Binding the per-entry core's parameters gave eleven of them a new value.
They were the module defaults of `mc_scheduler_plane` before and are
pumice's values now.

| Parameter | Before 2026-12-28 (module default) | Now (`CFG_*`, pumice's value) |
|---|---|---|
| `RUNTIME_PICK_MODES` | 1 | 0 |
| `PREPICK_AP_LAST` | 1 | 0 |
| `AP_NEXT_ROW_EARLY` | 0 | 1 |
| `AP_GUARD_SAME_ROW` | 0 | 1 |
| `PRE_EARLY` | 0 | 1 |
| `AP_ON_CONFLICT` | 0 | 1 |
| `FR_ANRE_LANE` | 0 | 1 |
| `FR_REF_EARLY` | 0 | 1 |
| `FR_PRE_HOLD_HIT` | 0 | 1 |
| `FR_RD_PRIO` | 0 | 1 |
| `ROW_HIT_HELD` | 0 | 1 |

: Table 9.3: Per-entry-core parameters whose value changed with MC-063 (`andesite_scheduler_plane.sv:641-656`)

These eleven are parameters of the per-entry core `mc_cmd_arb_frfcfs`.
andesite builds BANK_PICK (`CFG_SCHED_CORE` 1), so that core is not built
and the eleven values select no logic in andesite; they are bound so that
the instance has one line per setting. The values that do select logic in
andesite are in Table 9.8.

The knob latch is built, and andesite has no register map to feed it. Its
inputs are tied to the settings: `knobs_i` to `w_knobs`, and
`sched_rd_prio_en_i`, `sched_wr_starve_i` and `sched_wr_burst_i` to
`CFG_RD_PRIO_EN`, `CFG_WR_STARVE` and `CFG_WR_BURST` (`:687-689`). The
latch therefore resets to the settings and re-latches the same values; the
values the pick core reads never change at run time. The latch itself is
described in the shared chapter, section
[The policy knob latch](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#the-policy-knob-latch-g_knob_latch).

## The init sequencer, `andesite_init_sequencer`

Instance `u_init` (`andesite_scheduler_plane.sv:378-427`). It runs the DDR4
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
| `ST_GEARDOWN_ENTRY`, `ST_GEAR_SYNC_WAIT` | Gear-down entry; reached only with the gear-down enable, which the plane ties to 0 (`andesite_scheduler_plane.sv:387`) | |
| `ST_READY` | `init_done` | a restart trigger |
| `ST_ERROR` | `init_err` | a restart trigger |

: Table 9.4: States of the init sequencer (`andesite_init_sequencer.sv:103-117`)

The seven mode registers are written in the order MR3, MR6, MR5, MR4, MR2,
MR1, MR0 (`MR_ORDER`, `:101`). A watchdog counts the time spent in one
state and sends the machine to `ST_ERROR` when the counter fills
(`:186-190`).

The module also holds a command-address parity recovery machine with the
states `RCV_IDLE`, `RCV_ALERT_SEEN` and `RCV_RESENDING` (`:318-381`). The
plane ties its alert input and its recovery inputs to 0
(`andesite_scheduler_plane.sv:404-407`) and the parity enable to 0
(`:388`), so it stays in `RCV_IDLE`.

Wiring facts of the instance:

- The tINIT3 wait is driven from `t_rp_wait_i` (`:390`).
- `cmd_bank` of the sequencer is 3 bits and carries the MR number, not a
  bank (`andesite_init_sequencer.sv:73`).

## The mode register, `andesite_mode_register`

Instance `u_mode_reg` (`andesite_scheduler_plane.sv:431-457`). It keeps the
image of every mode register the init sequencer writes, and derives the
policy outputs of the core from fixed bit positions of those images.

### Figure 9.3: andesite_mode_register: one write port from the init sequencer, two image banks, bit-select outputs

![andesite_mode_register: one write port from the init sequencer, two image banks, bit-select outputs](../assets/graphviz/63_andesite_mode_register.png)

**Source:** [63_andesite_mode_register.dot](../assets/graphviz/63_andesite_mode_register.dot)

The write address is `{3'b000, init_cmd_bank}` (`:429`), the write enable
is the sequencer's `mr_load`, and the rank input is 0. The read port is
tied off (`rd_en_i` 0).

| Output | Bits | Used by |
|---|---|---|
| `rtt_nom_o`, `rtt_wr_o`, `rtt_park_o` | MR1[10:8], MR2[11:9], MR5[8:6] | outputs of the core |
| `wrlvl_en_o` | MR1[7] (`andesite_mode_register.sv:163`) | the training plane's write-leveling enable (`andesite_core.sv:786`, `:912`) |
| `rd_dbi_en_o`, `wr_dbi_en_o` | MR5[12], MR5[11] | outputs of the core |
| `fgr_factor_o` | MR3[8:6], clamped (`andesite_mode_register.sv:156`) | open at the core; the refresh control takes the port `fgr_factor_i` instead |
| `mpr_page_o`, `ca_parity_lat_o`, `lpddr4_odt_o` | | open at the core (`andesite_core.sv:824-827`) |

: Table 9.5: Derived outputs of the mode register (`andesite_mode_register.sv:146-164`)

Four of the bit positions are marked in the source as placeholders to be
confirmed (`:82-93`): the read-DBI bit, the write-DBI bit, the MPR page
field and the LPDDR4 ODT image number.

## The refresh control, `andesite_refresh_ctrl`

Instance `u_refresh` (`andesite_scheduler_plane.sv:459-497`). It counts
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
  (`andesite_scheduler_plane.sv:293`), which andesite's init sequencer
  never reaches.

`enable_i` is `init_done`; demand is "a head record is valid"
(`:336-341`).

## The ZQ control, `andesite_zq_ctrl`

Instance `u_zq` (`andesite_scheduler_plane.sv:499-519`), with one child,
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

: Table 9.6: States of the ZQ control (`andesite_zq_ctrl.sv:75-80`, `:122-227`)

The plane enables the block when `zq_enable_i` is set, init is done, and
the memory type is DDR4 or LPDDR4 (`andesite_scheduler_plane.sv:297-298`).
For LPDDR4 the outputs come from the child, which walks `MPC_IDLE`,
`MPC_ISSUE`, `MPC_WAIT` (for `t_zq_i`) and `MPC_DONE`
(`andesite_zq_mpc_lpddr4.sv:68-129`); its `mpc_issuing_o` and `mpc_op_o`
are open at the instance (`andesite_scheduler_plane.sv:513-514`).

## The page-policy counters, `andesite_page_policy`

Instance `u_page_policy` (`andesite_scheduler_plane.sv:521-549`).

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
(`andesite_scheduler_plane.sv:786-789`). The common core reads those
inputs only when it is built without its own page policy
(`common-ip/rtl/macro/mc_scheduler_plane.sv:932-936`); andesite builds it
with `HAS_PAGE_POLICY` 1 (`andesite_scheduler_plane.sv:629`). So the row
close decisions in andesite are made by the common `mc_page_policy` inside
the core, and `andesite_page_policy` supplies the counters only.

## The command-history checker, `andesite_cmd_history_checker`

Built as `g_cmd_history.u_cmd_history` only when `CMD_HISTORY_EN` is
nonzero (`andesite_scheduler_plane.sv:864-886`). It is a simulation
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

: Table 9.7: Checks of the command-history checker (`andesite_cmd_history_checker.sv:275-355`)

A window of 0 switches its check off. The checker receives the bank group
of each command from `cmd_bg_o` (`andesite_scheduler_plane.sv:884`).

The common core has its own command-history scoreboard behind
`HAS_CMD_HISTORY` (`mc_scheduler_plane.sv:229`, `:2040`). The wrapper
passes `CMD_HISTORY_EN` and the `HIST_T_*` windows to the common core
(`andesite_scheduler_plane.sv:565-573`) and does not set
`HAS_CMD_HISTORY`, so andesite does not build it.

## The bank-group stand-in

DDR4 groups its banks. Two column commands, or two ACTs, need a longer
spacing when they go to the same bank group (tCCD_L, tRRD_L) than when they
go to different groups (tCCD_S, tRRD_S). The pick core andesite uses,
BANK_PICK, keeps one tCCD and one tRRD and has no notion of a bank group.
The stand-in is the logic that bridges the two.

Until 2026-12-28 this logic was in `andesite_scheduler_plane` (it was
called the bank-group adapter). MC-063 moved it into the common plane,
`mc_scheduler_plane`, unchanged in behaviour. It is built there when the
pick core is BANK_PICK and `NUM_BG` is above 1 (`BP_BG_STANDIN`,
`mc_scheduler_plane.sv:1029`); andesite builds it (`NUM_BG` 4,
`andesite_scheduler_plane.sv:575`). The wrapper passes `t_rrd_i` and
`t_ccd_i` through (`:727`, `:730`) and takes `cmd_bg_o` from the common
core (`:836`).

**This behaviour is an open ruling** (tracker ISSUE-030, open). It is
described here exactly as the RTL builds it, and it is the first item of
the last chapter.

### Figure 9.8: Bank-group stand-in inside mc_scheduler_plane (BANK_PICK, NUM_BG above 1): one tCCD and one tRRD for the pick core, and the bank group taken from the bank

![Bank-group stand-in inside mc_scheduler_plane: one tCCD and one tRRD for the pick core, and the bank group taken from the bank](../assets/graphviz/66_andesite_bg_adapter.png)

**Source:** [66_andesite_bg_adapter.dot](../assets/graphviz/66_andesite_bg_adapter.dot)

What the RTL does, precisely:

1. **Column spacing.** The plane enforces `w_t_ccd`: `t_ccd_l_i` when
   `t_ccd_l_i` is larger than `t_ccd_i`, otherwise `t_ccd_i`
   (`mc_scheduler_plane.sv:1031`). `w_t_ccd` goes to the global timers, the
   pick core and the release line (`:1049`, `:1681`, `:1997`). The
   plane's `t_ccd_i` is itself `w_t_ccd_eff` from `andesite_core`: the
   core port `t_ccd_i`, raised to `BURST_WORDS` if it is smaller
   (`andesite_core.sv:364-365`, `:759`).
2. **ACT spacing.** The plane enforces `w_t_rrd`: `t_rrd_l_i` when it is
   larger than `t_rrd_i`, otherwise `t_rrd_i`
   (`mc_scheduler_plane.sv:1032`, `:1046`, `:1996`).
3. **The short values are not used.** `t_ccd_s_i` and `t_rrd_s_i` are not
   in either compare. All four bank-group values are still passed to the
   common core (`andesite_scheduler_plane.sv:731-734`), where
   `mc_global_timers` builds per-group windows from them
   (`mc_scheduler_plane.sv:1036-1077`). In the BANK_PICK branch nothing
   reads those windows: `w_tccd_ok`, `w_tccd_l_ok` and `w_trrd_l_ok` are
   in the branch's unused list (`:1727-1730`), and the branch ties the
   timers' bank-group input, `a_cmd_bg`, to 0 (`:1725`).
4. **The bank group on the pin.** `cmd_bg_o` is the upper `BGW_EFF` bits
   of the issued command's bank, `cmd_bank_o[BKW-1 -: BGW_EFF]`
   (`g_bg_standin`, `mc_scheduler_plane.sv:2006-2011`). With 8 banks and 4
   groups that is bank bits [2:1]. The bank group carried in the command
   word is 0 and is discarded.

The result: every pair of column commands and every pair of ACTs is spaced
at the same-group value, whether or not the two commands are in the same
group. That is safe against the DRAM and gives up the shorter
different-group spacing.

What the stand-in does not settle, and the ruling has to:

- whether the long value everywhere is the intended permanent behaviour,
  or the pick core should learn the two spacings;
- which address bits form the bank group. The address map carves its own
  2-bit bank-group field and drops it (the chapter "`mc_axi4_plane` as
  andesite builds it", section "The bank-group field"); the stand-in then
  derives a group from the bank. A DDR4 device has 2 bank-address bits and
  up to 2 bank-group bits, 4 bits in all; andesite drives 3 bank bits and
  2 group bits that repeat two of them.

When `BP_BG_STANDIN` is 0 (one bank group, or the per-entry core) the
plane enforces `t_ccd_i` and `t_rrd_i` as given and takes `cmd_bg_o` from
the command word (`g_bg_word`, `mc_scheduler_plane.sv:2012-2014`).

The stand-in is checked by the `bg` checker of
`test_andesite_store_sched_planes.py` (`cmd_bg_o` equals the upper bits of
the command's bank); see the configuration and verification chapter.

## The common scheduler core as andesite configures it

Instance `u_core`, `mc_scheduler_plane`
(`andesite_scheduler_plane.sv:554-857`). The module is the one pumice
builds; its internals (the pick core `mc_cmd_arb_bank`, the record lock,
the streak cap, the bank and global timers, `mc_page_policy`, the command
release) are described in the pumice MAS, scheduler chapter. This section
gives andesite's settings.

### The scheduler settings file

andesite's scheduler settings are in one file,
`research-ip/andesite-ddr4-lpddr4/rtl/includes/andesite_sched_cfg.svh`. It
declares 57 `CFG_*` localparams (29 until MC-063), the same names in the
same order as the file of every other controller, and is included at the
head of the parameter list of `andesite_core` (`andesite_core.sv:49-50`)
and of `andesite_scheduler_plane` (`andesite_scheduler_plane.sv:47-48`).
Of the 57, 51 are policy parameters of `mc_scheduler_plane` and the
instance `u_core` binds each as `.X(CFG_X)` (`:598-656`, with
`NUM_ENTRIES` through the wrapper's parameter); the other six
(`CFG_DIR_WR_HI`, `CFG_DIR_WR_LO`, `CFG_DIR_IDLE`, `CFG_DIR_STARVE`,
`CFG_FAIR_CAP`, `CFG_REC_FAIR_AGE`) are values of run-time inputs. No
setting is written as a literal in the wrapper except the two `dir_close`
inputs. How the files are compared, the drift rule and every controller's
values side by side are in the shared chapter, section
[Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what)
(Tables 8.2a, 8.2b, 8.2c, 8.2, 8.2d and 8.2e of the common-ip MAS).

andesite is in the research class, and its reference is pumice. Every
value of the file is pumice's. One value differs and carries a `DRIFT`
comment: `CFG_DUAL_ISSUE` is 0 where pumice has 1, because
`mc_dfi_4p0_plane` has no row lane (`andesite_sched_cfg.svh:23`).

### Figure 9.9: mc_scheduler_plane as andesite configures it

![mc_scheduler_plane as andesite configures it](../assets/graphviz/11_andesite_sched_core.png)

**Source:** [11_andesite_sched_core.dot](../assets/graphviz/11_andesite_sched_core.dot)

| Setting | Value | Lines |
|---|---|---|
| `HAS_ZQ` | 1 | `andesite_scheduler_plane.sv:582` |
| `HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER`, `HAS_REFRESH_CTRL` | 0: andesite's own blocks replace the common ones | `:583-585` |
| `MAINT_EXTRA_WIDTH` | 6: the MPC opcode of a training command | `:586` |
| `NUM_ENTRIES` | the plane's `NUM_ENTRIES`: `CFG_NUM_ENTRIES`, 16; 8 until 2026-12-28 | `:598` |
| `SCHED_CORE` | `CFG_SCHED_CORE`: 1, BANK_PICK (`mc_cmd_arb_bank`) | `:599` |
| `HEAD_EXACT`, `CAM_LOOKUP`, `REC_LOCK`, `GATED_ROW` | `CFG_*`: 1, 1 (the row-hit lookup), 1, 0 | `:600-603` |
| `DUAL_ISSUE` | `CFG_DUAL_ISSUE`: 0. Declared drift: pumice builds the row lane (1); `mc_dfi_4p0_plane` has no row lane | `:605` |
| `FAST_RD_RELEASE`, `FAST_REARM_SPAN` | `CFG_*`: 1, 1 | `:606-607` |
| `CLOSE_ON_DRAIN` | `CFG_CLOSE_ON_DRAIN`: 1 | `:609` |
| `BANK_AP_DRAIN_ARMED`, `BANK_DRAIN_CLOSE_ARMED`, `BANK_AP_SIBLING_HOLD`, `BANK_ROW_FIRE_STALE` | `CFG_*`: 1, 1, 1, 1 | `:610-613` |
| `LANE_AGED`, `PRE_COURTESY_AGED` | `CFG_*`: 1, 1 | `:614-615` |
| `RESTART_QUIESCE` | `CFG_RESTART_QUIESCE`: 0 | `:616` |
| `HAS_RD_PRIO` | `CFG_HAS_RD_PRIO`: 1 | `:618` |
| `RD_PRIO_EN`, `WR_STARVE`, `WR_BURST` | `CFG_*`: 1, 512 cycles, 128 columns; the reset values of the latched read priority | `:619-621` |
| `DIR_OWNS_ROWS`, `DIR_HOLD_IDLE` | `CFG_*`: 0, 0 | `:622-623` |
| `DIR_ADAPT` | `CFG_DIR_ADAPT`: 1 | `:624` |
| `HAS_STREAK_CAP`, `STREAK_COL_N` | `CFG_*`: 1, 2048 columns | `:626-627` |
| `HAS_PAGE_POLICY` | `CFG_HAS_PAGE_POLICY`: 1, the common `mc_page_policy` | `:629` |
| `PP_TIMEOUT_CLOSE`, `PP_TELEMETRY`, `PP_OPEN_DRAIN_ARM` | `CFG_*`: 1, 1, 1 | `:630-632` |
| `DEMAND_PIPE` | `CFG_DEMAND_PIPE`: 1 | `:633` |
| `BANK_TW`, `BANK_EVT_REG`, `HAS_STALL_STATS` | `CFG_*`: 8 bits, 1, 1 | `:635-637` |
| `RUNTIME_POLICY_KNOBS` | `CFG_RUNTIME_POLICY_KNOBS`: 1, the knob latch is built | `:639` |
| The per-entry core's parameters (`RUNTIME_PICK_MODES` to `ROW_HIT_HELD`, 16 lines) | `CFG_*`, pumice's values (Table 9.3 and Table 8.2c of the common-ip MAS); the per-entry core is not built | `:641-656` |
| `dual_issue_en_i` | `CFG_DUAL_ISSUE`: 0, no row lane | `:673` |
| `fast_rd_en_i`, `fast_rearm_span_i` | `CFG_FAST_RD_RELEASE`, `CFG_FAST_REARM_SPAN`: 1, 1. The fast read release is built and enabled, and it re-arms on the span rule | `:674-675` |
| `knobs_i` | `w_knobs`: every field tied to its `CFG_*` setting (`:346-369`); no andesite register | `:676` |
| `fair_cap_i` | `CFG_FAIR_CAP`: 32 columns. The module's port default under the record lock is also 32 (`mc_scheduler_plane.sv:262`) | `andesite_scheduler_plane.sv:677` |
| `fair_en_i` | not connected: the module's port default, `REC_LOCK` (1) (`mc_scheduler_plane.sv:261`) | |
| `sched_rd_prio_en_i`, `sched_wr_starve_i`, `sched_wr_burst_i` | `CFG_RD_PRIO_EN`, `CFG_WR_STARVE`, `CFG_WR_BURST`: 1, 512 cycles, 128 columns; no andesite register | `andesite_scheduler_plane.sv:687-689` |
| `dir_adapt_en_i`, `dir_wr_hi_i`, `dir_wr_lo_i`, `dir_idle_i`, `dir_starve_i` | `CFG_DIR_ADAPT`, `CFG_DIR_WR_HI`, `CFG_DIR_WR_LO`, `CFG_DIR_IDLE`, `CFG_DIR_STARVE`: 1, 0, 4, 32 cycles, 128 cycles; no andesite register | `:690-694` |
| `dir_close_i`, `dir_close_excl_i` | 0, 0: literals in the wrapper, not settings of the file | `:695-696` |
| `t_rp_ap_rd_i`, `t_rp_ap_wr_i` | both `t_rp_i` | `:720-721` |
| `t_rrd_i`, `t_ccd_i` and the four bank-group values | passed through; the stand-in is inside the common core | `:727`, `:730-734` |
| Maintenance request | the training plane's command (`trn_cmd_*`) | `:768-778` |
| `maint_busy_i`, `maint_hold_i` | 0 | `:779-780` |
| `head_rel` inputs | 0 at the core (`andesite_core.sv:846`, `:848`) | |

: Table 9.8: Settings of `u_core`

**The DDR4 values are pumice's and are unmeasured.** They were tuned on
pumice, a DDR2 controller, with its model and its board. There is no DDR4
model and no DDR4 board, so no throughput or latency figure exists for any
of them on andesite. What exists is simulation: the suites and their
results are in the configuration and verification chapter, section
"Verification suites". Those runs show the controller works with the
settings; they do not show that the settings are the right ones for DDR4.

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
| `RUNTIME_POLICY_KNOBS` and `knobs_i` (MC-063) | 0, not connected: no knob latch | 1, tied to the settings: the latch is built and holds the settings |

: Table 9.9: Settings of andesite that select built logic, changed to pumice's values on 2026-12-28

The core's `cmd_extra_o`, which would carry the MPC opcode of a training
command to the pins, is collected into the plane's unused list
(`andesite_scheduler_plane.sv:840`, `:888`). The command word that leaves
the plane has no field for it.

## Outputs left open at the core

`andesite_core` leaves these outputs of the plane open
(`andesite_core.sv:815-827`, `:901`): the ZQ calibration start, gear-down,
CA-training start, MPR page, the fine-granularity factor from the mode
register, the CA parity latency, the LPDDR4 ODT value, and `busy_o`.

## Open questions

The open items of this chapter are collected in the last chapter. The
bank-group stand-in is the first.
