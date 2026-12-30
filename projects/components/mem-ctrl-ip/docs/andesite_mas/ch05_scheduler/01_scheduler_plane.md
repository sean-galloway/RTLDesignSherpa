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
`mc_scheduler_plane`, and wires the four DDR4 technology blocks around it:
the init sequencer, the mode register, the refresh control and the ZQ
control. Those four are common-ip modules (`mc_xddr4_init_sequencer`,
`mc_xddr4_mode_register`, `mc_xddr4_refresh_ctrl`, `mc_xddr4_zq_ctrl`),
described once in the shared chapter
[DDR4 init and mode registers](../../shared_mas/ch_xddr4_init_refresh/01_xddr4_init_mode.md) and
[DDR4 refresh and ZQ](../../shared_mas/ch_xddr4_init_refresh/02_xddr4_refresh_zq.md).
The wrapper also builds andesite's own page-policy counters and, optionally,
its command-history checker. `andesite_core` builds the wrapper as
`u_sched_plane` (`andesite_core.sv:832-1042`).

### Figure 9.1: andesite_scheduler_plane: the common-ip DDR4 blocks and andesite's counters around the common scheduler core

![andesite_scheduler_plane: the common-ip DDR4 blocks and andesite's counters around the common scheduler core](../assets/graphviz/10_andesite_sched_plane.png)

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
| The scheduler settings, `CFG_*` | `andesite_sched_cfg.svh`, included at the head of the parameter list (`andesite_scheduler_plane.sv:49-50`) | not passed: the plane and the core include the same file | The 57 settings of "The scheduler settings file" below |
| `NUM_RANKS` | 1 (`:51`) | the core's | Ranks |
| `CMD_HISTORY_EN` | 0 (`:52`) | the core's | Nonzero builds the checker |
| `HIST_T_RCD`, `HIST_T_RP`, `HIST_T_RAS`, `HIST_T_RRD`, `HIST_T_FAW` | 0 (`:53-55`, `:58-59`) | not passed | Windows of the checker; 0 switches the check off |
| `HIST_T_RFC`, `HIST_T_WTR`, `HIST_T_RTW` | 8, 0, 0 (`:56-57`, `:60`) | `HIST_T_RFC_CORE`, `HIST_T_WTR_CORE`, `HIST_T_RTW_CORE` (`andesite_core.sv:843-845`) | Windows of the checker |
| `NUM_BANKS`, `NUM_BG` | 16, 4 (`:61-62`) | the core's values | The flat bank index `{BG, BA}` and the groups |
| `ROW_WIDTH`, `COL_WIDTH`, `AXI_ID_WIDTH` | 14, 10, 8 (`:63-65`) | the core's values | Address and id widths |
| `NUM_ENTRIES` | `CFG_NUM_ENTRIES`, 16 (`:66`) | the core's, also 16 | Records per direction of the store |
| `AGE_WIDTH` | 16 (`:67`) | the core's | Width of a record age |
| `CMD_FIFO_DEPTH` | 16 (`:68`) | not passed | Depth of the command release FIFO |
| `CMD_DELAY` | 6 (`:69`) | `CMD_DELAY_EFF` (`andesite_core.sv:846`) | Delay of the command release line |
| `N_LU`, `NUM_CS` | `NUM_BANKS`, `NUM_RANKS` (`:70`, `:72`) | the core's | Lookup lanes of the store; chip selects |
| `RKW`, `CSW`, `BKW`, `BGW_EFF`, `PTRW`, `IW` | derived (`:71`, `:73-77`) | not passed | Widths derived from the parameters above |

: Table 9.1: Parameters of `andesite_scheduler_plane` (`andesite_scheduler_plane.sv:49-77`)

The wrapper has one form: a BANK_PICK core on the store's exact head
records. The earlier `REC_STORE` parameter and the per-entry
first-ready first-come-first-served branch were removed by MC-063
(2026-12-28).

## The DDR4 technology blocks as andesite wires them

The four blocks are described, with their state machines and figures, in the
shared chapter linked above. Table 9.2 gives only what is andesite-specific:
the instance, the parameters andesite passes, and the connections that differ
from a default.

| Block (instance) | Lines | What andesite passes or connects |
|---|---|---|
| `mc_xddr4_init_sequencer` `u_init` | `:405-454` | `TINIT_WIDTH` 17 (`TINIT_W`, `:312`), `ADDR_WIDTH` 18, `DATA_WIDTH` 16. `csr_memtype` is the memory type; `csr_init_trigger` is `init_restart_i`. Gear-down and parity are tied off (`csr_geardown_en` 0, `csr_parity_en` 0, `:406-407`), and the parity-alert recovery inputs are 0 (`:423-426`), so the recovery machine stays idle. tINIT1 is `t_init_wait_i` (`:416`), tINIT3 is `w_tinit3` = `{t_init_wait_i, 1'b0}`, 2 x `t_init_wait_i` (`:314`, `:417`; the reset 50000 gives 100000 cycles, 500 us at 200 MHz; BUG-032, closed), tINIT4 `t_cke_wait_i`, tDLLK `t_dll_wait_i`, tZQinit `t_zqinit_wait_i`, tMRD `t_mrd_wait_i`, tMOD `t_mod_wait_i` (`:416-422`). The shared `mc_scheduler_plane`'s own `t_rp_wait_i` is tied `8'd0` (`:771`) and `INIT_TIMING1.t_rfc_wait` reaches only its unbuilt DDR2 init (open item, the open-questions chapter). The MR images come from `mr0_i` to `mr6_i`, with two edits (next table). The MRS target index is `w_init_cmd_idx`, 3 bits, zero-extended onto the flat bank (`:299`, `:448`) |
| `mc_xddr4_mode_register` `u_mode_reg` | `:451-477` | `DATA_WIDTH` 16, `RANKS` `NUM_RANKS`. Write port from the sequencer (`mr_load`, `{3'b000, idx}`, image; `:449`, `:459-461`); read port tied off. Its decoded outputs: `rtt_*_o`, `rd_dbi_en_o`, `wr_dbi_en_o` go to ports of the core; `wrlvl_en_o` (MR1[7]) goes to the training plane; `fgr_factor_o`, `mpr_page_o`, `ca_parity_lat_o`, `lpddr4_odt_o` are open at the core (`andesite_core.sv:955-966`), and the refresh control takes `fgr_factor_i` from the port instead |
| `mc_xddr4_refresh_ctrl` `u_refresh` | `:479-517` | `NUM_BANKS` 16. `enable_i` is `init_done`; `demand_i` is "a head record is valid" (`:363-370`); `refpb_mode_i` is `ref_mode_i == 2` and the memory type `MEMTYPE_LPDDR3` (`:322`), which the init sequencer never reaches; the 1x, 2x and 4x tRFC values are the ports `t_rfc_i`, `t_rfc_2x_i`, `t_rfc_4x_i`. Its request and grant go to the common core (`refresh_req_i`, `refresh_grant_o`, `:781-786`) |
| `mc_xddr4_zq_ctrl` `u_zq` | `:519-539` | `enable_i` is `zq_enable_i && init_done` and the memory type is DDR4 or LPDDR4 (`:324-327`); the interval is `zq_interval_i`, the hold `t_zqcs_i`, the LPDDR4 MPC wait `t_zq_i`, `mpc_opcode_i` `zq_mpc_opcode_i`. `mpc_issuing_o` and `mpc_op_o` are open. Its request and grant go to the common core (`zq_req_i`, `zq_grant_o`, `:788-789`) |

: Table 9.2: The common-ip DDR4 blocks as `andesite_scheduler_plane` wires them

The two edits to the mode-register images the init sequencer writes
(`andesite_scheduler_plane.sv:383-395`):

| Image | Edit | Why |
|---|---|---|
| MR0 | `mr0_i` ORed with `16'h0100`: A8 (DLL reset) is ORed on the wire (`:391`, `:394`) | JESD79-4 requires DLL reset in the init MR0 and the device clears it; the register image does not carry it, so reset 0x0210 goes out as 0x0310 (BUG-029) |
| MR5 | `mr5_i` ANDed with `~16'h1800`: A12 (read DBI) and A11 (write DBI) forced to 0 (`:392`, `:395`) | DBI is not supported: no write DBI is computed and read data is never re-inverted, so a device must never be told to use it (BUG-028) |

: Table 9.3: Edits to the init MRS images

The mode-register reset set, identical on andesite and diorite (BUG-027,
BUG-029), is MR0 0x0210, MR1 0x0001, MR2 0, MR3 0, MR4 0, MR5 0x0400 (data
mask on), MR6 0x0400 (tCCD_L 5). It is a simulation design point at 200 MHz
and DDR4-1600; the values are in the CSR map chapter.

The training plane's MRS and MPC commands are not issued by these blocks:
they enter the common core through its maintenance port (next sections).

## The page-policy counters, `andesite_page_policy`

Instance `u_page_policy` (`andesite_scheduler_plane.sv:541-569`).

### Figure 9.6: andesite_page_policy in andesite: counters on the issued command stream; the close decisions are not consumed

![andesite_page_policy in andesite: counters on the issued command stream; the close decisions are not consumed](../assets/graphviz/18_andesite_page_policy.png)

**Source:** [18_andesite_page_policy.dot](../assets/graphviz/18_andesite_page_policy.dot)

The block watches the issued command stream and the row image and counts
page hits, misses and empties, ACT, PRE and REF, refreshes issued under
demand, and row hits per bank (`andesite_page_policy.sv:244-295`). These
are the `stat_*_o` outputs of the core and the counter registers of the CSR
map. The per-bank row-hit counters are `NUM_BANKS` = 16 wide: the register
block carries them as `OBS_ROW_HIT[8]` (banks 0 to 7) and
`OBS_ROW_HIT_HI[8]` (banks 8 to 15).

The block also computes close decisions: `ap_mode_en_o`, `ap_close_o` and
a timed precharge request (`andesite_page_policy.sv:139-141`, `:187-224`),
for the modes 0 (default), 1 (static open), 2 (static close) and 3 (fixed
open) (`:92-95`). The plane wires them to `ap_mode_en_i`, `ap_close_i`
and `timeout_pre_req_i` of the common core
(`andesite_scheduler_plane.sv:809-812`). The common core reads those
inputs only when it is built without its own page policy
(`common-ip/rtl/macro/mc_scheduler_plane.sv:932-936`); andesite builds it
with `HAS_PAGE_POLICY` 1 (`andesite_scheduler_plane.sv:649`). So the row
close decisions in andesite are made by the common `mc_page_policy` inside
the core, and `andesite_page_policy` supplies the counters only.

## The command-history checker, `andesite_cmd_history_checker`

Built as `g_cmd_history.u_cmd_history` only when `CMD_HISTORY_EN` is
nonzero (`andesite_scheduler_plane.sv:887-909`). It is a simulation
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
of each command from `cmd_bg_o` (`andesite_scheduler_plane.sv:907`).

The common core has its own command-history scoreboard behind
`HAS_CMD_HISTORY` (`mc_scheduler_plane.sv:229`, `:2040`). The wrapper
passes `CMD_HISTORY_EN` and the `HIST_T_*` windows to the common core
(`andesite_scheduler_plane.sv:585-593`) and does not set
`HAS_CMD_HISTORY`, so andesite does not build it.

## The bank-group stand-in

DDR4 groups its banks. Two column commands, or two ACTs, need a longer
spacing when they go to the same bank group (tCCD_L, tRRD_L) than when they
go to different groups (tCCD_S, tRRD_S). The pick core andesite uses,
BANK_PICK, keeps one tCCD and one tRRD and has no notion of a bank group.
The stand-in is the logic that bridges the two. It is in the common plane,
`mc_scheduler_plane`, built when the pick core is BANK_PICK and `NUM_BG`
is above 1 (`BP_BG_STANDIN`, `mc_scheduler_plane.sv:1029`); andesite builds
it (`NUM_BG` 4, `andesite_scheduler_plane.sv:595`). The wrapper passes
`t_rrd_i` and `t_ccd_i` through (`:750`, `:753`) and takes `cmd_bg_o`
from the common core (`:859`).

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
   (`andesite_core.sv:461-462`, `:899`).
2. **ACT spacing.** The plane enforces `w_t_rrd`: `t_rrd_l_i` when it is
   larger than `t_rrd_i`, otherwise `t_rrd_i`
   (`mc_scheduler_plane.sv:1032`, `:1046`, `:1996`).
3. **The short values are not used.** `t_ccd_s_i` and `t_rrd_s_i` are not
   in either compare. All four bank-group values are still passed to the
   common core (`andesite_scheduler_plane.sv:754-757`), where
   `mc_global_timers` builds per-group windows from them
   (`mc_scheduler_plane.sv:1036-1077`). In the BANK_PICK branch nothing
   reads those windows: `w_tccd_ok`, `w_tccd_l_ok` and `w_trrd_l_ok` are
   in the branch's unused list (`:1727-1730`), and the branch ties the
   timers' bank-group input, `a_cmd_bg`, to 0 (`:1725`).
4. **The bank group on the pin.** `cmd_bg_o` is the upper `BGW_EFF` bits
   of the issued command's bank, `cmd_bank_o[BKW-1 -: BGW_EFF]`
   (`g_bg_standin`, `mc_scheduler_plane.sv:2006-2011`). With 16 flat banks
   `{BG, BA}` and 4 groups that is bank bits [3:2], which is the real
   bank group of the flat index. The bank group carried in the command word
   is 0 and is discarded.

The result: every pair of column commands and every pair of ACTs is spaced
at the same-group value, whether or not the two commands are in the same
group. That is safe against the DRAM and gives up the shorter
different-group spacing. Since BUG-026 the group is the real one, so the
open point is only the spacing: whether the long value everywhere is the
intended permanent behaviour, or the pick core should learn the two
spacings.

When `BP_BG_STANDIN` is 0 (one bank group, or the per-entry core) the
plane enforces `t_ccd_i` and `t_rrd_i` as given and takes `cmd_bg_o` from
the command word (`g_bg_word`, `mc_scheduler_plane.sv:2012-2014`).

The stand-in is checked by the `bg` checker of
`test_andesite_store_sched_planes.py` (`cmd_bg_o` equals the upper bits of
the command's bank); see the configuration and verification chapter.

## The training command port

The training plane (the next chapter) requests its MRS and MPC commands from
the common core's maintenance port: `maint_req_i` is `trn_cmd_req_i`,
`maint_op_i`, `maint_bank_i` (the MR index on the flat bank, as init),
`maint_row_i`, `maint_col_i` and `maint_extra_i` (the 6-bit MPC opcode)
are its other fields, and `maint_grant_o` returns as `trn_cmd_ack_o`
(`andesite_scheduler_plane.sv:791-801`, `:338`). `maint_busy_i` and
`maint_hold_i` are 0 (`:802-803`). Like refresh and ZQ, a training command
first has the common core close the banks, then issue and grant.

The core's `cmd_extra_o`, which would carry the MPC opcode to the pins, is
collected into the plane's unused list (`:863`, `:911`). The command word
that leaves the plane has no field for it.

## The common scheduler core as andesite configures it

Instance `u_core`, `mc_scheduler_plane`
(`andesite_scheduler_plane.sv:574-880`). The module is the one pumice
builds; its internals (the pick core `mc_cmd_arb_bank`, the record lock,
the streak cap, the bank and global timers, `mc_page_policy`, the command
release) are described in the shared chapter
[The scheduler plane](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md).
This section gives andesite's settings.

### The scheduler settings file

andesite's scheduler settings are in one file,
`research-ip/andesite-ddr4-lpddr4/rtl/includes/andesite_sched_cfg.svh`. It
declares 57 `CFG_*` localparams, the same names in the same order as the
file of every other controller, and is included at the head of the parameter
list of `andesite_core` (`andesite_core.sv:69-70`) and of
`andesite_scheduler_plane` (`andesite_scheduler_plane.sv:49-50`). Of the
57, 51 are policy parameters of `mc_scheduler_plane` and the instance
`u_core` binds each as `.X(CFG_X)` (`:618-676`, with `NUM_ENTRIES`
through the wrapper's parameter); the other six (`CFG_DIR_WR_HI`,
`CFG_DIR_WR_LO`, `CFG_DIR_IDLE`, `CFG_DIR_STARVE`, `CFG_FAIR_CAP`,
`CFG_REC_FAIR_AGE`) are values of run-time inputs. How the files are
compared, the drift rule and every controller's values side by side are in
the shared chapter, section
[Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what).

andesite is in the research class, and its reference is pumice. Every
value of the file is pumice's. One value differs and carries a `DRIFT`
comment: `CFG_DUAL_ISSUE` is 0 where pumice has 1, because
`mc_dfi_4p0_plane` has no row lane (`andesite_sched_cfg.svh:23`; MC-066).

These settings are also the **reset values of the registers** that drive
the corresponding run-time inputs (`SCHED_KNOBS` resets to 0x00070FBD, and
so on; the CSR map chapter, "Knob resets"). A core built without the
register block (the core testbench) leaves the 37 inputs unconnected and
runs the settings.

### Figure 9.9: mc_scheduler_plane as andesite configures it

![mc_scheduler_plane as andesite configures it](../assets/graphviz/11_andesite_sched_core.png)

**Source:** [11_andesite_sched_core.dot](../assets/graphviz/11_andesite_sched_core.dot)

| Setting | Value | Lines |
|---|---|---|
| `HAS_ZQ` | 1 | `andesite_scheduler_plane.sv:602` |
| `HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER`, `HAS_REFRESH_CTRL` | 0: the common-ip DDR4 blocks above replace the common core's own | `:603-605` |
| `MAINT_EXTRA_WIDTH` | 6: the MPC opcode of a training command | `:606` |
| `NUM_ENTRIES` | the plane's: `CFG_NUM_ENTRIES`, 16 | `:618` |
| `SCHED_CORE` | `CFG_SCHED_CORE`: 1, BANK_PICK (`mc_cmd_arb_bank`) | `:619` |
| `HEAD_EXACT`, `CAM_LOOKUP`, `REC_LOCK`, `GATED_ROW` | `CFG_*`: 1, 1 (the row-hit lookup), 1, 0 | `:620-623` |
| `DUAL_ISSUE` | `CFG_DUAL_ISSUE`: 0. Declared drift: pumice builds the row lane (1); `mc_dfi_4p0_plane` has no row lane | `:625` |
| `FAST_RD_RELEASE`, `FAST_REARM_SPAN` | `CFG_*`: 1, 1 | `:626-627` |
| `CLOSE_ON_DRAIN` | `CFG_CLOSE_ON_DRAIN`: 1 | `:629` |
| `BANK_AP_DRAIN_ARMED`, `BANK_DRAIN_CLOSE_ARMED`, `BANK_AP_SIBLING_HOLD`, `BANK_ROW_FIRE_STALE` | `CFG_*`: 1, 1, 1, 1 | `:630-633` |
| `LANE_AGED`, `PRE_COURTESY_AGED` | `CFG_*`: 1, 1 | `:634-635` |
| `RESTART_QUIESCE` | `CFG_RESTART_QUIESCE`: 0 | `:636` |
| `HAS_RD_PRIO` | `CFG_HAS_RD_PRIO`: 1 | `:638` |
| `RD_PRIO_EN`, `WR_STARVE`, `WR_BURST` | `CFG_*`: 1, 512 cycles, 128 columns; the reset values of the latched read priority | `:639-641` |
| `DIR_OWNS_ROWS`, `DIR_HOLD_IDLE` | `CFG_*`: 0, 0 | `:642-643` |
| `DIR_ADAPT` | `CFG_DIR_ADAPT`: 1 | `:644` |
| `HAS_STREAK_CAP`, `STREAK_COL_N` | `CFG_*`: 1, 2048 columns | `:646-647` |
| `HAS_PAGE_POLICY` | `CFG_HAS_PAGE_POLICY`: 1, the common `mc_page_policy` | `:649` |
| `PP_TIMEOUT_CLOSE`, `PP_TELEMETRY`, `PP_OPEN_DRAIN_ARM` | `CFG_*`: 1, 1, 1 | `:650-652` |
| `DEMAND_PIPE` | `CFG_DEMAND_PIPE`: 1 | `:653` |
| `BANK_TW`, `BANK_EVT_REG`, `HAS_STALL_STATS` | `CFG_*`: 8 bits, 1, 1 | `:655-657` |
| `RUNTIME_POLICY_KNOBS` | `CFG_RUNTIME_POLICY_KNOBS`: 1, the knob latch is built (`mc_scheduler_plane.sv:1134`) | `:659` |
| The per-entry core's parameters (`RUNTIME_PICK_MODES` to `ROW_HIT_HELD`, 16 lines) | `CFG_*`, pumice's values; the per-entry core is not built at BANK_PICK, so they select no logic | `:661-676` |
| `dual_issue_en_i` | the port `dual_issue_en_i` (register `SCHED_POLICY.dual_issue`); no effect: no row lane | `:697` |
| `fast_rd_en_i`, `fast_rearm_span_i` | the ports, registers `SCHED_POLICY.fast_rd_release` and `.fast_rearm_span` | `:698-699` |
| `knobs_i` | the port `knobs_i`, `w_knobs` of the core, from `SCHED_KNOBS` and `SCHED_FR_DIR` | `:700` |
| `fair_en_i`, `fair_cap_i` | the ports (register `SCHED_FAIR_CFG`); reset on, 32 columns | `:680-681` |
| `sched_rd_prio_en_i`, `sched_wr_starve_i`, `sched_wr_burst_i` | the ports (`SCHED_POLICY.dir_mode`, `SCHED_DIR_RP`) | `:710-712` |
| `dir_adapt_en_i`, `dir_wr_hi_i`, `dir_wr_lo_i`, `dir_idle_i`, `dir_starve_i`, `dir_close_i`, `dir_close_excl_i` | the ports (`SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`) | `:713-719` |
| `t_rp_ap_rd_i`, `t_rp_ap_wr_i` | the ports (`TIMINGS_RP_AP`), reset 3 and 3 | `:743-744` |
| `t_rrd_i`, `t_ccd_i` and the four bank-group values | passed through; the stand-in is inside the common core | `:750`, `:753-757` |
| Maintenance request | the training plane's command (`trn_cmd_*`) | `:791-801` |
| `maint_busy_i`, `maint_hold_i` | 0 | `:802-803` |

: Table 9.8: Settings of `u_core`

**The DDR4 values are pumice's and are unmeasured.** They were tuned on
pumice, a DDR2 controller, with its model and its board. There is no DDR4
model and no DDR4 board, so no throughput or latency figure exists for any
of them on andesite. What exists is simulation: the suites and their
results are in the configuration and verification chapter, section
"Verification suites". Those runs show the controller works with the
settings; they do not show that the settings are the right ones for DDR4.

## Outputs left open at the core

`andesite_core` leaves these outputs of the plane open
(`andesite_core.sv:955-967`, `:1041`): the ZQ calibration start,
gear-down, CA-training start, MPR page, the fine-granularity factor from the
mode register, the CA parity latency, the LPDDR4 ODT value, and `busy_o`.

## Open questions

The open items of this chapter are collected in the last chapter. The
bank-group stand-in (ISSUE-030) is the first.
