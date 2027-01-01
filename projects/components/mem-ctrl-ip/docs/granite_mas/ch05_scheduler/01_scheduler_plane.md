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

# The Scheduler Plane in granite, `mc_scheduler_plane`

This chapter covers `u_sched_plane`, the one `mc_scheduler_plane` that
`granite_core` instantiates. It lists every parameter granite gives the
plane, every child the plane builds (or does not build) for those
parameters, down to the leaf modules, and every CSR field that reaches the
plane. The way the shared blocks work inside is the common MAS's
([common MAS, the scheduler plane](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md)).
This chapter says what granite builds of them.

## Block diagram

### Figure 9.1: granite scheduler plane on the board SKU: head records in from the store, the pick, the timers and row image, maintenance requests, the command word through the release line to the DFI plane, commit and issue back to the store

![granite scheduler plane on the board SKU: head records in from the store, the pick, the timers and row image, maintenance requests, the command word through the release line to the DFI plane, commit and issue back to the store](../assets/graphviz/10_granite_sched_plane.png)

**Source:** [10_granite_sched_plane.dot](../assets/graphviz/10_granite_sched_plane.dot)

The figure reads top to bottom. The interfaces are across the top: the per-bank FIFO store (head and head2 records for each direction, the slot tables, sink room), the init plane and the training plane. Below them, on the left, the plane registers a per-bank open-row demand bit from the head records and gives it to the page policy; the refresh controller sits inside the plane. Everything meets at the pick, the wide trapezium: `mc_cmd_arb_bank`, with the row lane `mc_row_lane` inside it. Under the pick are the state its fires feed and read back: the eight bank timers with the row image, and the global timers. The heavy edge is the command: the pick's fire is packed into one command word, pushed into the 16-word release line, and leaves at the plane-edge bar to the DFI plane.

The registered boundaries are the store's records (flopped in the store), every timer and page-policy output, and the command FIFO at the plane edge. The fire itself is combinational from registers: the commit or issue slot going back to the store, the event strobes into the timers and the push into the command FIFO all leave in the cycle the pick fires (Figures 9.2 and 9.11).

The figure draws the board SKU (Nexys A7, `granite_char_top`): `ROW_WIDTH` 13, so a 53-bit command word, and `CMD_DELAY_EFF` 7. At the `granite_core` defaults the structure is the same with `ROW_WIDTH` 14, a 55-bit word and a delay of 13 (the note in the figure; section "`mc_cmd_release` and its FIFO"). On the board SKU the training plane is built with `HAS_LPDDR2` 0, so it has no clients and its maintenance request never rises; the port and the override branch are still there. The dashed note lists what granite does not build.

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`. Every file is cited at commit `ae51a748f` with the fixes of 2026-12-27, the scheduler settings file of 2026-12-28 and the scheduler convergence of 2026-12-28 (memory-controllers MC-063) applied (the documented tree, [Document information](../ch00_front_matter/00_document_info.md)). Three files are
outside `mem-ctrl-ip` and are cited from the repository root:
`rtl/amba/gaxi/gaxi_fifo_sync.sv`, `rtl/common/counter_bin.sv` and
`rtl/common/fifo_control.sv`.

Short path names used in this chapter:

- GC = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv`
- GT = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv`
- GP = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv`
- CFG = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_sched_cfg.svh`
- RDL = `perf-efficient-ip/granite-ddr2-lpddr2/regs/granite_csr.rdl`
- SP = `common-ip/rtl/macro/mc_scheduler_plane.sv`
- AB = `common-ip/rtl/fub/mc_cmd_arb_bank.sv`

## Per controller, not shared

This chapter is granite's own. gabbro builds the same module, `mc_scheduler_plane`, with different structure around it, so each book keeps its own scheduler chapter (the Micro Architect, 2026-12-27). granite's `u_sched_plane` differs from gabbro's in: `HAS_ZQ` 0 (gabbro 1: ZQCS on the scheduler's ZQ port); `RESTART_QUIESCE` 0 (gabbro 1, the one declared drift in `gabbro_sched_cfg.svh`: a DDR3 restart drops RESET#, so the banks must be closed first); `HAS_REFRESH_CTRL` at its default 1, the plane's own refresh controller, built with `REF_HAS_POSTPONE`, `REF_HAS_PULLIN`, `REF_HAS_REFPB` and `REF_HAS_DRAIN_BURST` all 0 (gabbro 0: its refresh controller is outside the plane, and it leaves the four `REF_HAS_*` at their defaults); and the device geometry and timing defaults (`ROW_WIDTH`, `DFI_RATE`, the `T_*` constants). Every policy setting comes from the controller's settings file, `granite_sched_cfg.svh` here and `gabbro_sched_cfg.svh` there, and the two files hold the same value for every setting except `CFG_RESTART_QUIESCE` (`granite_core.sv:762-844` against `gabbro_core.sv:978-1055`). The close-page sibling hold is one of them: `BANK_AP_SIBLING_HOLD` is 1 in both. gabbro left it at the plane default 0 until 2026-12-28 and now builds it with granite's value; on the Genesys2 at 100 MHz its mean total over 189 cells went from 2,611.0 to 3,501.4 MB/s and its mean read latency from 122.3 to 71.9 cycles, 65 cells up by 2 percent or more and none down (the gabbro book has the per-profile numbers).

## Purpose in granite

The scheduler plane turns the storage plane's per-bank head records into
DRAM commands. It sends at most one main command per MC cycle into an
in-order command FIFO, and that FIFO feeds the DFI plane (SP:1918-2015).
With the row lane built and enabled, the same command word can also carry one
demand ACT or PRE to a different bank (SP:1941-1950, AB:83-115).

granite builds the BANK_PICK pick core, `mc_cmd_arb_bank`. The plane's
`SCHED_CORE` is bound to the setting `CFG_SCHED_CORE` = 1, `MC_SCHED_BANK_PICK`
(GC:786, CFG:17); it is not a parameter of granite_core or of
granite_top_geared, so no build overrides it, and the plane elaborates `g_bank_pick`
(SP:1569-1737). The FR-FCFS core `mc_cmd_arb_frfcfs` is not built. The pick
reads the per-bank head records `{head, head2}` for each direction from
the storage-plane `mc_store_bank_fifo`, whose store core
`mc_bank_fifo_store` produces them (GC:681-684, GC:943-944, GC:957-958). The FIFO store requires
BANK_PICK and refuses to elaborate when `CFG_SCHED_CORE` is anything else (GC:615-617).

The row lane (DUAL_ISSUE) is built: `DUAL_ISSUE = CFG_DUAL_ISSUE = 1` (GC:76). It runs only
when the effective enable `w_dual_en` is true. That needs the build, the CSR
`SCHED_POLICY.dual_issue`, DDR2 memtype, a `row_phase` different from both
`rd_phase` and `wr_phase`, and one column command per DFI word (GC:425-428).
Inside the core the lane fires only beside a main-lane column (AB:2083-2092).

The plane runs in external-init mode. `HAS_INIT_SEQUENCER = 0` and
`HAS_MODE_REGISTER = 0` (GC:774-775). `u_init_plane` owns the JEDEC init
sequence and injects its commands through `init_cmd_*_i` (GC:920-924).
The plane passes them straight to the core (SP:776-789). `init_done_i` gates
all demand (AB:1975-1976).

Maintenance has priority over demand. The core forms one override command
each cycle, in this order (AB:1758-1817):

1. Init commands, while `init_done_i` is low (AB:1764-1777).
2. Refresh: the drain PREs that close open banks, then REF once every bank
   is ACT-ready (AB:1778-1800). granite builds REFab only (section "`mc_xddr2_refresh_ctrl`").
3. ZQCS, which is not built (`HAS_ZQ = 0`, GC:773, so the AB:1801 branch is
   constant false).
4. Generic maintenance from the training plane (LPDDR2 ZQ MRW and the DQ
   calibration MRR): the drain PREs first (AB:1804-1809), then the command
   itself once every bank is idle and the column spacing has run out
   (AB:1810-1816).

When an override is valid, the fire stage serves it instead of the demand
winner. The page policy's idle-timeout PRE fires only when neither the
override nor a demand command fires (AB:2065-2081).

## Instance parameters

The plane is instantiated as `u_sched_plane` at GC:762-1023. The full
instance path from the top is `u_core.u_sched_plane` (GT:565). The instance
has one binding form since memory-controllers MC-063: the geometry and wiring
parameters are bound by the core (GC:766-781, Table 9.1), and every one of
the plane's 51 policy parameters is bound by name, in the settings file's
order (GC:785-843, Table 9.2). A policy parameter `X` is bound in one of two
forms. The direct form is `.X(CFG_X)`. The test form is a `granite_core`
parameter `X` whose default is `CFG_X`, bound `.X(X)`, so that a test or a
board top can override it; granite uses the test form for seven parameters:
`NUM_ENTRIES`, `DUAL_ISSUE`, `FAST_REARM_SPAN`, `HAS_PAGE_POLICY`,
`PP_TIMEOUT_CLOSE`, `BANK_TW` and `BANK_EVT_REG`. No policy parameter is a
literal in the instance, none is left at the plane's default, and none is
bound through a renamed alias. `test_granite_sched_binding.py` and
`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` hold the form. The
values are granite's build defaults; granite_top_geared passes through only
the geometry and the granite_core parameters it names (GT:516-564).

| Parameter | granite value | Bound at (GC line) | Meaning |
|---|---|---|---|
| `NUM_RANKS` | 1 | GC:766 (GC:35) | One rank |
| `NUM_BANKS` | 8 | GC:767 (GC:36) | Eight banks, 16 pairs |
| `ROW_WIDTH` | 14 (13 on the board SKU) | GC:768 (GC:37) | Row address width |
| `COL_WIDTH` | 10 | GC:769 (GC:38) | Column address width |
| `AXI_ID_WIDTH` | 8 (`IW`) | GC:770 (GC:33, GC:157) | AXI ID width (streak cap only; not built) |
| `AGE_WIDTH` | 16 | GC:771 (GC:46) | Passed; not read by the BANK_PICK path |
| `CMD_DELAY` | `CMD_DELAY_EFF` = 5 + 2 x `BURST_WORDS` when `CMD_DELAY` is 0 (the default) | GC:772 (GC:320, GC:45) | Command release delay, pick to DFI, so a write's data leads its command. 13 at the DV default geometry (`DFI_RATE` 2, BL8, beat = device width, so `BURST_WORDS` 4, GC:147-149); 7 on the board SKU (`DFI_RATE` 2, `DRAM_BL` 4, a 32-bit beat over 16-bit devices, so `BURST_WORDS` 1) |
| `HAS_ZQ` | 0 | GC:773 | No ZQCS port; the tZQCS counter never loads (AB:866-879) |
| `HAS_INIT_SEQUENCER` | 0 | GC:774 | External init: pass-through from `u_init_plane` (SP:776-789) |
| `HAS_MODE_REGISTER` | 0 | GC:775 | No MR shadow here; `cl_o`, `cwl_o`, `bl_o` read 0 (SP:816-820) |
| `MAINT_EXTRA_WIDTH` | 1 | GC:776 | One sideband bit with a maintenance command (the MRR flag, GC:993, GC:1004) |
| `HAS_CMD_HISTORY` | 0 | GC:777 | No command-history scoreboard |
| `REF_HAS_POSTPONE` | 0 | GC:778 | Refresh postpone credit not built (strict) |
| `REF_HAS_PULLIN` | 0 | GC:779 | Refresh pull-in credit not built |
| `REF_HAS_REFPB` | 0 | GC:780 | REFab only |
| `REF_HAS_DRAIN_BURST` | 0 | GC:781 | No refresh drain-burst counter |

: Table 9.1: Geometry and wiring parameters granite_core binds on `u_sched_plane`

| Parameter | Bound to | granite value | Bound at | Setting at | Meaning |
|---|---|---|---|---|---|
| `NUM_ENTRIES` | the core parameter `NUM_ENTRIES`, default `CFG_NUM_ENTRIES` (test form, GC:43) | 8 | GC:785 | CFG:16 | Store slots per direction; sets the commit / issue slot width. 8 since 2026-12-29 (memory-controllers MC-065), 16 before |
| `SCHED_CORE` | `CFG_SCHED_CORE` | 1 | GC:786 | CFG:17 | BANK_PICK pick core, `MC_SCHED_BANK_PICK` (`common-ip/rtl/includes/mc_common_pkg.sv:137`). A setting, no longer a `granite_core` parameter (GC:52) |
| `HEAD_EXACT` | `CFG_HEAD_EXACT` | 0 | GC:787 | CFG:18 | Records lag the store by one cycle; the core's `EXACT_REC` = `HEAD_EXACT` or `GATED_ROW` = 0 (SP:1591), so the pop shadow is built |
| `CAM_LOOKUP` | `CFG_CAM_LOOKUP` | 0 | GC:788 | CFG:19 | No CAM lookup lanes |
| `REC_LOCK` | `CFG_REC_LOCK` | 0 | GC:789 | CFG:20 | No record lock |
| `GATED_ROW` | `CFG_GATED_ROW` | 0 | GC:790 | CFG:21 | Records' `gated` bit not read (the store that used it is archived) |
| `DUAL_ISSUE` | the core parameter `DUAL_ISSUE`, default `CFG_DUAL_ISSUE` (test form, GC:76) | 1 | GC:792 | CFG:23 | Row lane built |
| `FAST_RD_RELEASE` | `CFG_FAST_RD_RELEASE` | 1 | GC:793 | CFG:24 | Build the zero-delay release while no write is in the line; enabled at run time by `SCHED_POLICY.fast_rd_release`, reset 1 |
| `FAST_REARM_SPAN` | the core parameter `FAST_REARM_SPAN`, default `CFG_FAST_REARM_SPAN` (test form, GC:53) | 1 | GC:794 | CFG:25 | Build the span re-arm of the fast release; selected at run time by `SCHED_POLICY.fast_rearm_span`, reset 1 (GC:857) |
| `CLOSE_ON_DRAIN` | `CFG_CLOSE_ON_DRAIN` | 1 | GC:796 | CFG:27 | Exact close-on-drain auto-precharge (AB:80-81, AB:2211) |
| `BANK_AP_DRAIN_ARMED` | `CFG_BANK_AP_DRAIN_ARMED` | 0 | GC:797 | CFG:28 | No predictor-armed AP under the runtime policy |
| `BANK_DRAIN_CLOSE_ARMED` | `CFG_BANK_DRAIN_CLOSE_ARMED` | 0 | GC:798 | CFG:29 | Close-on-drain in mode 0 is not gated by the predictor |
| `BANK_AP_SIBLING_HOLD` | `CFG_BANK_AP_SIBLING_HOLD` | 1 | GC:799 | CFG:30 | Close-page AP withheld while a same-row entry is live behind the column in either direction (AB:187-194) |
| `BANK_ROW_FIRE_STALE` | `CFG_BANK_ROW_FIRE_STALE` | 0 | GC:800 | CFG:31 | Main-lane row command not held stale the extra cycle |
| `LANE_AGED` | `CFG_LANE_AGED` | 0 | GC:801 | CFG:32 | The row lane's tie-break ignores the store's age (MC-058; section "Order across bank queues"). A setting, no longer a `granite_core` parameter (GC:94-97) |
| `PRE_COURTESY_AGED` | `CFG_PRE_COURTESY_AGED` | 0 | GC:802 | CFG:33 | An aged candidate does not lift the precharge courtesy (MC-058). A setting, no longer a `granite_core` parameter (GC:98-102) |
| `RESTART_QUIESCE` | `CFG_RESTART_QUIESCE` | 0 | GC:803 | CFG:34 | No close-all on a runtime init restart; demand still waits for `init_done_i` (AB:1969-1976) |
| `HAS_RD_PRIO` | `CFG_HAS_RD_PRIO` | 1 | GC:805 | CFG:36 | Build the read-priority direction mode; selected at run time by `SCHED_POLICY.dir_mode` (AB:2346-2375) |
| `RD_PRIO_EN` | `CFG_RD_PRIO_EN` | 0 | GC:806 | CFG:37 | Read priority out of reset: seeds the knob latch, which granite does not build, so the parameter is unread (SP:1204). The value is the reset of `SCHED_POLICY.dir_mode` |
| `WR_STARVE` | `CFG_WR_STARVE` | 512 | GC:807 | CFG:38 | Same: unread parameter; the value is the reset of `SCHED_DIR_RP.wr_starve` |
| `WR_BURST` | `CFG_WR_BURST` | 128 | GC:808 | CFG:39 | Same: unread parameter; the value is the reset of `SCHED_DIR_RP.wr_burst` |
| `DIR_OWNS_ROWS` | `CFG_DIR_OWNS_ROWS` | 1 | GC:809 | CFG:40 | The direction holding the bus may close the other direction's row until the batch cap (AB:222-245, AB:945-948) |
| `DIR_HOLD_IDLE` | `CFG_DIR_HOLD_IDLE` | 8 | GC:810 | CFG:41 | Direction register holds up to 8 idle cycles while it has a queued head (AB:1321-1324) |
| `DIR_ADAPT` | `CFG_DIR_ADAPT` | 0 | GC:811 | CFG:42 | No adaptive switch; the `dir_*` thresholds are unread (AB:2475-2481) |
| `HAS_STREAK_CAP` | `CFG_HAS_STREAK_CAP` | 0 | GC:813 | CFG:48 | No row-hit streak cap; records pass straight through (SP:1550-1567) |
| `STREAK_COL_N` | `CFG_STREAK_COL_N` | 2048 | GC:814 | CFG:49 | Streak cap column backstop; unread, no streak cap |
| `HAS_PAGE_POLICY` | the core parameter `HAS_PAGE_POLICY`, default `CFG_HAS_PAGE_POLICY` (test form, GC:91) | 1 | GC:816 | CFG:53 | Build `mc_page_policy` (SP:876-931) |
| `PP_TIMEOUT_CLOSE` | the core parameter `PP_TIMEOUT_CLOSE`, default `CFG_PP_TIMEOUT_CLOSE` (test form, GC:103) | 1 | GC:817 | CFG:54 | Page policy idle-timeout close built (SP:882) |
| `PP_TELEMETRY` | `CFG_PP_TELEMETRY` | 0 | GC:818 | CFG:55 | Page-policy stat counters not built; granite's map has no `*_STATS` registers |
| `PP_OPEN_DRAIN_ARM` | `CFG_PP_OPEN_DRAIN_ARM` | 0 | GC:819 | CFG:56 | The drain-close predictor arms in the timer modes only |
| `DEMAND_PIPE` | `CFG_DEMAND_PIPE` | 0 | GC:820 | CFG:57 | Per-entry demand vector only; inert |
| `BANK_TW` | the core parameter `BANK_TW`, default `CFG_BANK_TW` (test form, GC:104) | 5 | GC:822 | CFG:59 | Per-bank timer width; a CSR value above 31 arms the out-of-range guard (SP:979) |
| `BANK_EVT_REG` | the core parameter `BANK_EVT_REG`, default `CFG_BANK_EVT_REG` (test form, GC:105) | 1 | GC:823 | CFG:60 | Bank timer counters load one register after the fire strobe (SP:980) |
| `HAS_STALL_STATS` | `CFG_HAS_STALL_STATS` | 0 | GC:824 | CFG:61 | The core's eight stall counters read 0 (AB:2808-2825) |
| `RUNTIME_POLICY_KNOBS` | `CFG_RUNTIME_POLICY_KNOBS` | 0 | GC:826 | CFG:63 | The knob latch is not built: `knobs_i` is unread and the read-priority inputs pass straight through (SP:1199-1205) |
| `RUNTIME_PICK_MODES` to `ROW_HIT_HELD`, 16 parameters | `CFG_` and the parameter name, each | 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 128, 32, 0 | GC:828-843 | CFG:65-80 | Per-entry pick core only; that core is not built at BANK_PICK, so all 16 are inert. The `FR_*` values also seed the knob latch, which granite does not build |

: Table 9.2: Policy parameters of `u_sched_plane`, each bound from granite's settings file

### The settings file

The policy values in Table 9.2 come from granite's scheduler settings file,
CFG, which is included at the head of the parameter lists of `granite_core`
(GC:31-32) and `granite_top_geared` (GT:30-31). It declares 57 `CFG_*`
constants (CFG:16-80), the same names in the same order as every other
controller's file; before MC-063 it declared 29. The 57 are the 51 policy
parameters of Table 9.2 and six run-time ties that are not plane parameters:

- `CFG_DIR_WR_HI`, `CFG_DIR_WR_LO`, `CFG_DIR_IDLE` and `CFG_DIR_STARVE` (all
  0, CFG:43-46) drive the adaptive switch's threshold inputs, which the plane
  does not read at `DIR_ADAPT` 0 (GC:850-855).
- `CFG_REC_FAIR_AGE` and `CFG_FAIR_CAP` (both 0, CFG:50-51) are declared for
  the common name list and read by nothing in granite, which builds no record
  lock and no streak cap.

No setting that existed before MC-063 changed value in granite's file; the 28
added lines carry the values the instance had as literals or as plane
defaults.

**Drift: none.** granite is the reference controller of the perf-efficient
class (CFG:7). gabbro's and diorite's files are compared against this one, and
`test_mc_sched_cfg_alignment.py` holds that a value that differs from the
reference carries a `DRIFT` comment and that a register reset equals the
file. This chapter does not restate the 57 values of the other controllers:
they are in the shared scheduler chapter, section
["Which controller sets what"](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md),
Tables 8.2a to 8.2e of the common-ip MAS.

**The knob latch is not built.** `RUNTIME_POLICY_KNOBS` is
`CFG_RUNTIME_POLICY_KNOBS` = 0 (GC:826, CFG:63). The latch (`g_knob_latch`,
SP:1134) takes the pick knobs and the read-priority values from registers at
a quiescent point; only the research class (pumice, scoria, andesite) builds
it. In granite the plane takes the `g_knob_params` branch (SP:1199-1205):
`sched_rd_prio_en_i`, `sched_wr_starve_i` and `sched_wr_burst_i` pass
straight from `SCHED_POLICY.dir_mode` and `SCHED_DIR_RP` to the pick core,
and the plane parameters `RD_PRIO_EN`, `WR_STARVE` and `WR_BURST`, which only
seed the latch, are unread. granite's map therefore has no `SCHED_KNOBS` and
no `SCHED_FR_DIR` register; their offsets, 0x1A0 and 0x1A4, are holes.

**Registers.** The scheduler registers granite builds are `SCHED_POLICY`
(0x068), `SCHED_WR_WM` (0x06C), `PAGE_POLICY_CFG` (0x070),
`PAGE_TIMEOUT_CFG` (0x074), `TIMINGS_RP_AP` (0x078) and `SCHED_DIR_RP`
(0x194), all from the shared block `common-ip/regs/mc_sched_csr.rdl`. They
are in Table 9.7 here, in the register chapter of this book, and in the
shared chapter
[The scheduler register block](../../shared_mas/ch_sched_registers/01_sched_registers.md).

### Plane parameters granite does not bind

The parameters granite does not bind are not policy parameters. They take the
plane's defaults.

| Parameter | Default | Default at | Effect in granite |
|---|---|---|---|
| `CMD_HISTORY_EN`, `HIST_T_*` | 0, 0..8 | SP:37-45 | No history checker (SP:2040) |
| `NUM_BG` | 1 | SP:47 | No bank groups: the plane's bank-group stand-in is built only for a BANK_PICK build with `NUM_BG` above 1, so granite does not build it. `cmd_bg_o` is the one-bit bank-group field of the command word, which BANK_PICK holds at 0, and nothing in granite reads it (SP:1023, SP:1029, SP:2006-2014) |
| `CMD_FIFO_DEPTH` | 16 | SP:53 | Depth of the command FIFO in `mc_cmd_release` |
| `HAS_REFRESH_CTRL` | 1 | SP:128 | The plane's own `mc_xddr2_refresh_ctrl` is built |

: Table 9.3: Plane parameters granite leaves at their defaults

`FIXED_TIMINGS`, `HEAD2_EN` and `STORE_BACKEND` are granite_core
parameters, not plane parameters. `FIXED_TIMINGS` (GC:136, default 0)
selects what the plane's `t_*_i` inputs carry (section "JEDEC timing enforcement"). `HEAD2_EN`
(GC:78, default 1) is a FIFO-store parameter: with it at 1 the store
presents a real `head2` record, which the pop shadow and the sibling hold
read (section "The pick in granite").

## Child instances

### Hierarchy

Table 9.4 lists every instance inside `u_sched_plane` at granite's
parameters, down to the leaf modules. Paths are relative to
`u_core.u_sched_plane`.

| Instance path | Module | File | Built in granite |
|---|---|---|---|
| `g_hit_track.u_hit_track` | `mc_row_hit_track` | `common-ip/rtl/fub/mc_row_hit_track.sv` | No: needs `ROW_HIT_HELD` and FR-FCFS (SP:622-624) |
| `g_init.u_init` | `mc_xddr2_init_sequencer` | `common-ip/rtl/fub/mc_xddr2_init_sequencer.sv` | No: `HAS_INIT_SEQUENCER = 0` (SP:735) |
| `g_mode_reg.u_mode_reg` | `mc_xddr2_mode_register` | `common-ip/rtl/fub/mc_xddr2_mode_register.sv` | No: `HAS_MODE_REGISTER = 0` (SP:793) |
| `g_refresh.u_refresh` | `mc_xddr2_refresh_ctrl` | `common-ip/rtl/fub/mc_xddr2_refresh_ctrl.sv` | Yes: `HAS_REFRESH_CTRL = 1` (SP:824) |
| `g_page_policy.u_page_policy` | `mc_page_policy` | `common-ip/rtl/fub/mc_page_policy.sv` | Yes: `HAS_PAGE_POLICY = 1` (SP:877) |
| `u_bank_timers` | `mc_bank_timers` | `common-ip/rtl/fub/mc_bank_timers.sv` | Yes, always (SP:973) |
| `u_bank_timers.g_rank[0].g_bank[0..7].u_bt` | `mc_bank_timer` (x8) | `common-ip/rtl/fub/mc_bank_timer.sv` | Yes (mc_bank_timers.sv:179-187) |
| `u_bank_timers.g_ovf_guard` | (logic in `mc_bank_timers`) | `common-ip/rtl/fub/mc_bank_timers.sv` | Yes: `TW = 5 < 8` (mc_bank_timers.sv:263) |
| `u_global_timers` | `mc_global_timers` | `common-ip/rtl/fub/mc_global_timers.sv` | Yes, always (SP:1036); `g_no_ls_pairs` (mc_global_timers.sv:395) |
| `g_streak_cap.u_blk_mask` | `mc_sched_blk_mask` | `common-ip/rtl/fub/mc_sched_blk_mask.sv` | No: `HAS_STREAK_CAP = 0` (SP:1210) |
| `g_bank_pick.u_bank_pick` | `mc_cmd_arb_bank` | `common-ip/rtl/fub/mc_cmd_arb_bank.sv` | Yes: BANK_PICK (SP:1569) |
| `g_bank_pick.u_bank_pick.g_lane2.u_row_lane` | `mc_row_lane` | `common-ip/rtl/fub/mc_row_lane.sv` | Yes: `DUAL_ISSUE = 1` (AB:2106-2110) |
| `g_arbiter.u_arbiter` | `mc_cmd_arb_frfcfs` | `common-ip/rtl/fub/mc_cmd_arb_frfcfs.sv` | No: `SCHED_CORE` is BANK_PICK (SP:1738, SP:1747-1778) |
| `u_cmd_release` | `mc_cmd_release` | `common-ip/rtl/fub/mc_cmd_release.sv` | Yes, always (SP:1968) |
| `u_cmd_release.u_cmd_fifo` | `gaxi_fifo_sync` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` (repo root) | Yes (mc_cmd_release.sv:72) |
| `u_cmd_release.u_cmd_fifo.write_pointer_inst`, `.read_pointer_inst` | `counter_bin` (x2) | `rtl/common/counter_bin.sv` (repo root) | Yes (`rtl/amba/gaxi/gaxi_fifo_sync.sv:83-105`) |
| `u_cmd_release.u_cmd_fifo.fifo_control_inst` | `fifo_control` | `rtl/common/fifo_control.sv` (repo root) | Yes (`rtl/amba/gaxi/gaxi_fifo_sync.sv:111-117`) |
| `g_cmd_history.u_cmd_history` | `mc_cmd_history_checker` | `common-ip/rtl/fub/mc_cmd_history_checker.sv` | No: `HAS_CMD_HISTORY = 0` (SP:2040) |

: Table 9.4: Every instance in granite's scheduler plane

`mc_cmd_arb_bank`, `mc_row_lane`, `mc_bank_timer`, `mc_global_timers`,
`mc_page_policy`, `mc_xddr2_refresh_ctrl`, `counter_bin` and `fifo_control`
have no child instances. The plane also contains logic that is not a child
module: the demand vector (SP:663-671), the `rd_ret_busy_i` synchronizer
(SP:1085-1096; it gates nothing in granite, see below), the knob-latch tie-off (SP:1199-1205), the streak-cap
pass-through (SP:1550-1567), the command-word pack (SP:1918-1950) and the
output unpack and event taps (SP:2004-2037).

The `rd_ret_busy_i` synchronizer is two flops on aclk in front of the core's
`rd_ret_busy_i` port (SP:1657). The core uses the signal only to hold a
refresh while a read is in flight, and only when `REF_WAIT_RD_RETURN` is 1
(`w_rdret_gate`, AB:1729). granite leaves that parameter at 0 (AB:213), so the
two flops and the core's `r_rd_pipe_busy` (AB:1706-1713) drive nothing. On the
board SKU the DFI plane is on aclk as well (`DFI_CDC_EN` 0), so there is no
crossing to synchronize either (open question 3).

### `mc_cmd_arb_bank`, the pick core

#### Figure 9.2: granite mc_cmd_arb_bank on the board SKU, stages 1 and 2: the candidate per pair, the decode to a registered request, the class select and round-robin, the winner register

![granite mc_cmd_arb_bank on the board SKU, stages 1 and 2: the candidate per pair, the decode to a registered request, the class select and round-robin, the winner register](../assets/graphviz/11_granite_sched_arb_pick.png)

**Source:** [11_granite_sched_arb_pick.dot](../assets/graphviz/11_granite_sched_arb_pick.dot)

The centre column is the pick, top to bottom. The head and head2 records of the 16 pairs come in from the store; a combinational select takes head2 for the one pair whose column fired in the previous cycle (the pop shadow). The decode classifies each pair's candidate against the lookahead timer bits and the per-bank demand blocks and registers a request, a class, a column flag and an aged flag per pair: this is the first registered boundary. The request sets are formed from those registers with the sink room and the stale mask, the trapezium selects a class, keeps the aged members and round-robins from the rotor, and the result loads the winner register, the second registered boundary. The short-hop speculation beside it can load the winner's own next command instead.

The left column is feedback from the fire stage, all registers: the pop shadow, the stale mask, the next-op hint, the rotor and the last-was-row flag. The right column is what steers the select from the side: the sink room from the store, the direction register (Figure 9.12) and the row lane (Figure 9.3). The bar at the bottom is the hand-off to the fire stage of the same module, drawn in Figure 9.11. Nothing in this figure depends on the row width, so it is the same on the board SKU and at the core defaults.

What it does in granite: each cycle it classifies the candidate of each of
the 16 (bank, direction) pairs as COL, PRE or ACT. It picks one winner with
a round-robin search and class alternation, under the direction register.
It fires the winner when the live timers allow, or fires a maintenance
override in its place (AB:14-53). On a column fire it tells the store to
commit (writes) or issue (reads) the record's slot (AB:2255-2258). The full
mechanism is in common MAS, sections 8 and 8.3.

Instance: `g_bank_pick.u_bank_pick` (SP:1570-1598). Parameters as granite
builds it: `NUM_RANKS` 1, `NUM_BANKS` 8, `ROW_WIDTH` 14, `COL_WIDTH` 10,
`NUM_ENTRIES` 8, `HAS_ZQ` 0, `AP_DRAIN_ARMED` 0, `DRAIN_CLOSE_ARMED` 0,
`AP_SIBLING_HOLD` 1, `ROW_FIRE_STALE` 0, `CLOSE_ON_DRAIN` 1,
`MAINT_EXTRA_WIDTH` 1, `LA` 2 (`BANK_LA_EFF`, SP:972), `HAS_STALL_STATS` 0,
`DIR_OWNS_ROWS` 1, `DIR_HOLD_IDLE` 8, `HAS_RD_PRIO` 1, `DUAL_ISSUE` 1,
`RESTART_QUIESCE` 0, `RUNTIME_POLICY_KNOBS` 0, `EXACT_REC` 0, `CAM_LOOKUP`
'0, `DIR_ADAPT` 0, `REC_LOCK` 0, `GATED_ROW` 0, `LANE_AGED` 0, `PRE_COURTESY_AGED` 0 (SP:1571-1597).
`REF_WAIT_RD_RETURN` is not passed and stays 0 (AB:213).

Generate branches at these values: `g_no_rec_x` (AB:731-737), `g_no_zq`
(AB:879), `g_lane2_pick` / `g_lane2` / `g_lane2_out` (AB:1644, AB:2106,
AB:2180), `g_ovr_now` (AB:1910-1918), `g_rd_prio` (AB:2346), `g_no_dir_adapt`
(AB:2475), `g_no_rec_lock` (AB:2656) and `g_no_stall_stats` (AB:2825).

Inputs from CSRs (through the plane): `page_policy_i`, `dual_issue_en_i`
(already gated by GC:425-428), the page policy's outputs, the timing CSRs
`t_rfc_i`, `t_ccd_i`, `t_rcd_i`, `t_rp_i`, `t_wr_i`, `t_rtp_i` and
`ref_trfc_pb_i`, `sched_wr_batch_max_i` as `dir_batch_max_i`, and
`sched_rd_prio_en_i`, `sched_wr_starve_i` and `sched_wr_burst_i`
(SP:1601-1689). With `RUNTIME_POLICY_KNOBS = 0` the last three pass
straight through (SP:1200-1202). The `dir_t_rtw_i` and `dir_t_wtr_i` ports
are wired to `t_rtw_i` and `t_wtr_i` (SP:1625-1626), but only `DIR_ADAPT`
reads them, so they are inert in granite.

### `mc_row_lane`, the DUAL_ISSUE row lane

#### Figure 9.3: Row lane: one demand ACT or PRE to another bank, picked from the registered requests, held in the lane register and fired only beside a main-lane column

![Row lane: one demand ACT or PRE to another bank, picked from the registered requests, held in the lane register and fired only beside a main-lane column](../../shared_mas/assets/graphviz/sched_row_lane.png)

**Source:** [sched_row_lane.dot](../../shared_mas/assets/graphviz/sched_row_lane.dot)

The figure is shared with the gabbro book: both controllers build `mc_row_lane` with `NUM_BANKS` 8 and `ACT_SAME_DIR` 0. It reads top to bottom. The pick core's registered requests enter at the top, split into column requests and row requests. A bank with a column pending in either direction is masked out; what is left is the rideable ACT set (either direction) and the rideable PRE set (the direction holding the bus only). The class select takes the ACT set when it has a member, the trapezium round-robins from the main select's rotor, and the pick loads the lane register, the lane's one registered stage.

The live gate under the register is combinational: it checks the held pair against the live bank state and the global ACT windows, and fires only in a cycle in which the core's main lane fires a column (`core_fire_i`). The fire leaves at the bar in the same cycle as the main fire and rides in the same command word. The two dashed lanes on the right go back to the core: `ride_any` tells the main select that a row command can ride, so the main slot keeps taking columns, and the pick's one-hot masks that pair out of the main pick. The age tie-break input is tied off (`LANE_AGED` 0).

What it does in granite: from the core's registered requests it picks one
demand ACT or PRE whose bank has no column pending. ACT goes before PRE,
then the age tie-break, then the rotor. It holds the pick in a register and
fires it beside a main-lane column fire, never to the main winner's bank
(`common-ip/rtl/fub/mc_row_lane.sv:14-31`, AB:2096-2105). The lane's ACT row
comes from the same slot lookup as the main lane's (AB:2179-2186). The
lane's fire feeds the bank timers' second event set (SP:1000-1003) and the
global timers' ACT strobe (SP:1054-1056).

Instance: `g_bank_pick.u_bank_pick.g_lane2.u_row_lane` (AB:2107-2146).
Parameters: `NUM_BANKS` 8, `ACT_SAME_DIR` 0, so an ACT may be in either
direction. This is the bank core's measured choice
(`common-ip/rtl/fub/mc_row_lane.sv:40-48`). Its runtime enable is
`w_dual = DUAL_ISSUE && dual_issue_en_i` (AB:1055). The PRE rides only in
the direction that holds the bus (`ride_wr_i = r_dir`, AB:2117). CSR inputs:
`SCHED_POLICY.dual_issue` together with the `DFI_PHASE` and memtype gate in
granite_core (GC:425-428, GT:629-630).

### `mc_bank_timers` and `mc_bank_timer`

#### Figure 9.4: granite bank timers on the board SKU, block level: eight per-bank timers, the shared load values and the out-of-range guard

![granite bank timers on the board SKU, block level: eight per-bank timers, the shared load values and the out-of-range guard](../assets/graphviz/14_granite_sched_bank_timers.png)

**Source:** [14_granite_sched_bank_timers.dot](../assets/graphviz/14_granite_sched_bank_timers.dot)

Three columns. On the left the eight bank-timing CSRs are saturated to `TW` = 5 bits and turned, once for all banks, into registered load values and registered compares. In the centre the main-lane fire and the row-lane fire, both combinational from the pick core, are decoded to per-bank set strobes that go to the eight `mc_bank_timer` instances with the row. On the right is the out-of-range guard, built because `TW` is below 8: when the largest CSR is above 31 each fire loads a guard counter that holds every bank not-ready.

The outputs leave at the bar: the row image (row open, open row) straight from the timers, and the ready bits through the guard gate, live and two cycles early. The registered boundary is inside the timers: the fire strobes arrive combinationally and the first flops they meet are the timers' own. The row is 13 bits on the board SKU and 14 at the core defaults.

#### Figure 9.5: granite bank timer on the board SKU, one of eight: the row image, five countdowns, the auto-precharge self-close, live and lookahead readiness

![granite bank timer on the board SKU, one of eight: the row image, five countdowns, the auto-precharge self-close, live and lookahead readiness](../assets/graphviz/14b_granite_sched_bank_timer_one.png)

**Source:** [14b_granite_sched_bank_timer_one.dot](../assets/graphviz/14b_granite_sched_bank_timer_one.dot)

One `mc_bank_timer`. The set strobes enter at the top. On the left they load the bank state on the live strobe: the row-valid bit and the open row, and the auto-precharge pending bits. In the centre the same strobes pass through the set-lag registers (`SET_LAG` 1), so the five countdowns load one cycle after the fire, with the shared load values from the right. Under the countdowns the flag registers (`ZF_REG` 1) hold "count is 0" and "count is at most 2", computed from the next count.

The pending-load resolve covers the cycle in which a lagged load has not landed yet: the flag then reads the loaded value's compare. The readiness block at the bottom combines the bank state with the flags into `safe_act`, `safe_rd` / `safe_wr`, `safe_pre` and their lookahead twins. The self-close runs back up the middle: auto-precharge pending with the preblk and tRAS counts at 0 closes the row and loads the tRP countdown with the AP-path value.

What it does in granite: one `mc_bank_timer` per bank keeps the bank's open
row and its tRCD, tRAS, tRC, tRP and tRTP/tWR (preblk) countdown timers.
It also keeps the auto-precharge pending bit, which closes the row
internally and loads the AP-path tRP (mc_bank_timer.sv:19-28,
mc_bank_timer.sv:229). It drives `safe_act`, `safe_rd/wr` and `safe_pre`
live (mc_bank_timer.sv:330-335), plus a lookahead twin for each, `LA`
cycles early (mc_bank_timer.sv:424-427). The core reads the lookahead at
decode and the live bits at fire (AB:925-972, AB:1998-2006).

Instance: `u_bank_timers` (SP:973-1021). Parameters: `NUM_RANKS` 1,
`NUM_BANKS` 8, `ROW_WIDTH` 14, `BANK_LA` 2, `BANK_LA_AP` 1 (BANK_PICK,
SP:978), `TW` 5, `EVT_REG` 1. Each `u_bt` therefore builds `SET_LAG = 1` and
`ZF_REG = 1` (mc_bank_timers.sv:186-187). `TW = 5 < 8` builds `g_ovf_guard`.
If any of the eight bank-timing CSRs exceeds 31, the guard holds every bank
not-ready for twice the largest value after each command
(mc_bank_timers.sv:263-326). A large CSR is therefore enforced long, never
short.

CSR inputs: `t_rcd_i`, `t_rp_i`, `t_ras_i`, `t_rc_i`, `t_wr_i`, `t_rtp_i`,
`t_rp_ap_rd_i` and `t_rp_ap_wr_i` (SP:984-991). Events come from the core's
`evt_*` strobes (SP:992-999) and the row lane's `a2_*` (SP:1000-1003).

### `mc_global_timers`

#### Figure 9.6: Scheduler plane global timers: tFAW, tRRD, tWTR, tRTW and tCCD across all eight banks

![Scheduler plane global timers: tFAW, tRRD, tWTR, tRTW and tCCD across all eight banks](../../shared_mas/assets/graphviz/sched_global_timers.png)

**Source:** [sched_global_timers.dot](../../shared_mas/assets/graphviz/sched_global_timers.dot)

The figure is shared with the gabbro and pumice books: all three controllers build `mc_global_timers` with one rank, eight banks and no L/S pairs. It is five independent columns, one per constraint. The fire strobes enter at the top, combinational from the pick core: an ACT (main lane or row lane) loads the tFAW window and the tRRD countdown, a write column loads tWTR and tCCD, a read column loads tCCD and tRTW. Each column ends in a registered ok flag, computed from the next count so that a programmed N is enforced as exactly N cycles.

Four flags go to the pick core's fire stage at the bar. The fifth, the tCCD flag, ends in the dashed note: the BANK_PICK core enforces tCCD with its own forward counter and does not read it.

What it does in granite: the cross-bank windows. tFAW is a four-slot
sliding window per rank, tRRD a countdown per rank, and tWTR, tRTW and tCCD
are single global countdowns (mc_global_timers.sv:7-32,
mc_global_timers.sv:281-289). A programmed N is enforced as exactly N MC
cycles (mc_global_timers.sv:13-25). An ACT from the row lane counts toward
tFAW and tRRD (SP:1054-1056).

Instance: `u_global_timers` (SP:1036-1077). Parameters: `NUM_RANKS` 1,
`NUM_BANKS` 8, `NUM_BG` 1, `BGW` 1, `HAS_LS_PAIRS` 0 (SP:1023, SP:1036-1041).
The BANK_PICK core uses `tfaw_ok`, `trrd_ok`, `twtr_ok` and `trtw_ok`
(SP:1677-1680). The global `tccd_window_ok` output is computed but not read:
it is in the BANK_PICK branch's unused list (SP:1730). The core enforces
tCCD with its own forward counter (section "JEDEC timing enforcement"), so the global tCCD countdown `r_tccd_cnt` and its flag are logic nothing reads in this build (open question 2). CSR inputs: `t_faw_i`,
`t_rrd_i`, `t_wtr_i`, `t_rtw_i` and `t_ccd_i` (SP:1045-1049). The four L/S
pair inputs are tied to 0 by granite_core (GC:890-893).

### `mc_xddr2_refresh_ctrl`

#### Figure 9.7: granite refresh controller inside the scheduler plane: the tREFI countdown and the pending count, REFab only, strict

![granite refresh controller inside the scheduler plane: the tREFI countdown and the pending count, REFab only, strict](../assets/graphviz/17_granite_sched_refresh_ctrl.png)

**Source:** [17_granite_sched_refresh_ctrl.dot](../assets/graphviz/17_granite_sched_refresh_ctrl.dot)

One column. The tREFI countdown reloads with tREFI - 1 while the controller is not enabled, on `refi_reload_i` and when it reaches 0. Each expiry adds one to the pending count, up to 8; each REF grant from the pick core's fire takes one off. The request rule is combinational, enabled and pending above 0, and the request and the backlog both leave through output registers, so the pick core sees the request one cycle after the count changes. The grant returns dashed on the right, combinational from the fire. The dashed note lists the four features granite compiles out and the outputs that are therefore constant. The figure is the same on the board SKU and at the core defaults.

What it does in granite: a tREFI countdown that adds one pending refresh
each time it expires, up to 8 (mc_xddr2_refresh_ctrl.sv:191-226). While a
refresh is pending the request to the core stays high
(mc_xddr2_refresh_ctrl.sv:358-377). It is enabled by `init_done`
(SP:839). The core's grant takes one pending refresh off.

Instance: `g_refresh.u_refresh` (SP:825-863). Parameters: `NUM_BANKS` 8 and
`HAS_POSTPONE`, `HAS_PULLIN`, `HAS_REFPB` and `HAS_DRAIN_BURST` all 0
(GC:778-781). Branches built: `g_refpb_off`, `g_post_off`, `g_pull_off`,
`g_grant_early_off`, `g_drain_off`, `g_rotor_off` and `g_idle_off`. So
granite has REFab only, a strict request (no postpone under demand), no
pull-in, and no drain-burst window: `refresh_drain_active_o` is constant 0
(mc_xddr2_refresh_ctrl.sv:134-351).

CSR inputs: `t_refi_i` (`TIMINGS_RFC_REFI.tREFI`) and `refi_reload_i` (a
top-level pin, GT:140, GT:607). The `refresh_burst_i` input
(`PHY_TIMING.refresh_burst`, GT:609) is unused under `g_drain_off`
(mc_xddr2_refresh_ctrl.sv:265-271). `ref_trefi_pb_i` is tied 0 at the top
(GT:612). `ref_postpone_i`, `ref_pullin_i` and `ref_mode_i` are tied 0 by
granite_core (GC:898-900).

### `mc_page_policy`

#### Figure 9.8: Page policy in granite on the board SKU: the row predictor, the per-bank idle timers and the timeout-close scan, with the policy-mode decode

![Page policy in granite on the board SKU: the row predictor, the per-bank idle timers and the timeout-close scan, with the policy-mode decode](../assets/graphviz/15_granite_sched_page_policy.png)

**Source:** [15_granite_sched_page_policy.dot](../assets/graphviz/15_granite_sched_page_policy.dot)

Three parts. On the right the mode decode is combinational from `PAGE_POLICY_CFG.policy_mode`; its three auto-precharge controls go straight to the bar, and the table beside it gives the outputs per mode. On the left is the close-on-drain predictor: the fired command is registered once (`PRED_CMD_REG` 1), so the predictor state sees each command one cycle after the fire, and `drain_close_ok_o` is a register on top of that. In the centre are the eight idle timers: they reload on any command to the bank, taken live and not from the registered copy, and on open-row demand, and the timeout scan (the trapezium) picks the lowest bank that has expired, is open, has no demand and is not marked keep-open. The request and its bank are registered.

The inputs across the top are the fired commands (a combinational crossing from the pick's fire), the bank row image from the bank timers, the two CSRs and the plane's registered open-row demand. Rows are 13 bits on the board SKU and 14 at the core defaults.

What it does in granite: it decodes `PAGE_POLICY_CFG.policy_mode` into the
core's auto-precharge controls. It keeps the per-bank drain-close history
(`drain_close_ok_o`) and runs the per-bank idle timers that raise the
background timeout PRE request (mc_page_policy.sv:11-37,
mc_page_policy.sv:271-297). Queued demand for a bank's open row vetoes that
bank's timeout close. The BANK_PICK demand comes from the head records'
`hit` bits (SP:663-671), registered once (SP:658-662).

| `policy_mode` | `ap_mode_en_o` | `ap_close_o` | `ap_conflict_only_o` | Idle timeout |
|---|---|---|---|---|
| 0 build default | 0 | 0 | 0 | off |
| 1 static_open | 1 | 0 | 0 | off |
| 2 static_close | 1 | all 1 | 0 | off |
| 3 fixed_open | 1 | 0 | 0 | on |
| 4 hybrid (reset) | 0 | 0 | 1 | on |

: Table 9.5: Page-policy outputs per mode (mc_page_policy.sv:196-236, mc_page_policy.sv:271-297)

Instance: `g_page_policy.u_page_policy` (SP:878-931). Parameters:
`NUM_RANKS` 1, `NUM_BANKS` 8, `ROW_WIDTH` 14, `HAS_TIMEOUT_CLOSE` 1,
`HAS_TELEMETRY` 0, `OPEN_DRAIN_ARM` 0, `RUNTIME_OPEN_DRAIN_ARM` 0 and
`PRED_CMD_REG` 1 (BANK_PICK, SP:889). `DRAIN_ARM_MAX_COLS` stays at 8
(mc_page_policy.sv:61). It watches the fire-side command stream
(`a_cmd_valid && a_cmd_ready`) and the row lane (SP:903-912). With
`PRED_CMD_REG` 1 the predictor reads a registered copy of that stream
(`r_pc_*`, mc_page_policy.sv:312-347), one cycle after the fire; the idle
timers and the timeout scan read the live strobes (mc_page_policy.sv:565-567). CSR inputs:
`policy_mode_i` = `PAGE_POLICY_CFG.policy_mode` and `tr_init_i` =
`PAGE_TIMEOUT_CFG.tr_init` (GT:572-573). Its `stat_*` outputs read 0 and
are left open (GC:869-876).

### `mc_cmd_release` and its FIFO

#### Figure 9.9: Command release line in granite on the board SKU: the 53-bit command word, the 16-entry in-order FIFO and the token delay that releases each command 7 cycles after the pick

![Command release line in granite on the board SKU: the 53-bit command word, the 16-entry in-order FIFO and the token delay that releases each command 7 cycles after the pick](../assets/graphviz/16_granite_sched_cmd_release.png)

**Source:** [16_granite_sched_cmd_release.dot](../assets/graphviz/16_granite_sched_cmd_release.dot)

The centre column is the command. The pick core's fire, a combinational crossing, is packed into the command word (the table gives every field and its bits), pushed into the 16-entry FIFO, read at the head, unpacked and handed to the DFI plane at the bar. The right half is the release: every accepted push that is not fast puts one token into the delay line `r_tok_shift`, the token comes out `CMD_DELAY` cycles later into the matured-token count `r_tok_cnt`, and the release gate raises `cmd_valid` only when the FIFO head is valid and a token is available. A fast push matures its token in the push cycle. The registered boundary to the DFI plane is the FIFO; the head word is read combinationally from the flop array.

The figure draws the board SKU: 53 bits and 7 cycles. At the core defaults the word is 55 bits (rows of 14) and the delay 13.

#### Figure 9.10: Fast read release in granite on the board SKU: a push skips the delay once every spacing started by an earlier command has run out

![Fast read release in granite on the board SKU: a push skips the delay once every spacing started by an earlier command has run out](../assets/graphviz/16b_granite_sched_cmd_release_fast.png)

**Source:** [16b_granite_sched_cmd_release_fast.dot](../assets/graphviz/16b_granite_sched_cmd_release_fast.dot)

This is the box "Fast read release" of Figure 9.9. On the left a serial scan visits one of 16 timing values per cycle and keeps the largest, and the per-op span registers hold, for each kind of command, the longest spacing a command of that kind starts. When a command pops, its span is selected by the head's op, registered, and loaded into the span wait `r_wait`, which counts down; `r_wait_z` says every spacing started so far has run out. The re-arm `w_arm` needs that, no pop in the previous cycle, an empty FIFO, no token in the delay line, no hold and `init_done`. It sets `r_fast`; a write push clears it. `w_fast_now`, the output at the bar, is `r_fast` or `w_arm` and never a write push.

The dashed box in the middle is the idle-run rule: built, and not selected in granite (see below).

What it does in granite: this is the in-order command FIFO between the pick
and the DFI command path. It holds each command `CMD_DELAY` cycles so a
write's data reaches the DFI first, using a token per command
(mc_cmd_release.sv:84-126). `FAST_RD_RELEASE` lets commands bypass the
delay while no write is in the line (mc_cmd_release.sv:89-102). The module
has two rules for entering that mode, selected by `fast_rearm_span_i`
(mc_cmd_release.sv:198, mc_cmd_release.sv:302). The idle-run rule enters it
only after the line has idled for `CMD_DELAY` plus the largest programmed
spacing (`r_idle >= r_smax`); a serial scan over the timing CSRs computes
that spacing (mc_cmd_release.sv:141-162). The span rule (`FAST_REARM_SPAN`)
enters it once every spacing an earlier command started has expired
(`w_arm`, mc_cmd_release.sv:302-304, GP:71-75). Since MC-063
`fast_rearm_span_i` is the register field `SCHED_POLICY.fast_rearm_span`
(GT:632, GC:857), reset 1 = `CFG_FAST_REARM_SPAN`, so granite uses the span
rule out of reset and software selects the idle-run rule by writing 0. While
the field is 1, `r_idle` and `r_smax`
(mc_cmd_release.sv:144, mc_cmd_release.sv:185-188) feed
nothing (open question 1). The scan's result `r_gm` is used by the
span registers. `hold_i` (the LPDDR2 ZQ hold, never raised on the board SKU,
which has no LPDDR2 clients) blocks the fast re-arm while it is high and for
`CMD_DELAY` cycles after it falls (`w_hold_blk`, mc_cmd_release.sv:174-181);
it does not stop the release of commands already in the FIFO.

Instance: `u_cmd_release` (SP:1968-2002). Parameters: `CMD_W` = 55 at the
default geometry and 53 on the board SKU, `CMD_FIFO_DEPTH` 16, `CMD_DELAY` =
`CMD_DELAY_EFF` (13 at the default geometry, 7 on the board SKU),
`FAST_RD_RELEASE` 1, `FAST_REARM_SPAN` 1. `CMD_W` is the 5-bit op + RKW 1 +
BKW 3 + BGW 1 + row 14 + col 10 + AP 1 + extra 1 = 36 bits, plus the row
lane's act, pre, bank and row = 19 bits (SP:1925-1927,
`common-ip/rtl/includes/mc_common_pkg.sv:59-78`); with the board's 13-bit
rows it is 35 + 18 = 53. Branches built:
`g_cmd_delay`, `g_fast`, `g_span` and `g_tok_bal`.

This is the scheduler plane's word. The DFI plane's command FIFO carries a
different word, packed in granite_core from the plane's outputs: `CMD_DW`
(GC:314-315) has no bank-group bit and is 54 bits at the default geometry,
52 on the board SKU (the core chapter, "Command word packing").

Leaves: `u_cmd_fifo`, a `gaxi_fifo_sync` with `DATA_WIDTH` = `CMD_W` and
`DEPTH` 16 (mc_cmd_release.sv:72). `MEM_STYLE` and `REGISTERED` stay at
their defaults (FIFO_AUTO, 0), so the FIFO builds `gen_auto` / `g_mux`, a
flop array with a combinational read (`rtl/amba/gaxi/gaxi_fifo_sync.sv:27-30`,
`rtl/amba/gaxi/gaxi_fifo_sync.sv:194-214`). Inside it are two `counter_bin`
pointers and one `fifo_control`.

CSR inputs: `fast_rd_en_i` is `SCHED_POLICY.fast_rd_release` and
`fast_rearm_span_i` is `SCHED_POLICY.fast_rearm_span` (GT:631-632,
GC:856-857). Both reset to 1, the values of `CFG_FAST_RD_RELEASE` and
`CFG_FAST_REARM_SPAN`, which were hard ties in granite_core before MC-063.
The scan reads all the timing CSRs (SP:1993-2001). `t_rfc_pb_i` and
`t_zqcs_i` are 0 in granite (GT:613, GC:1022).

### Children granite does not build

- `mc_cmd_arb_frfcfs` (SP:1747): the research FR-FCFS core. It is not built
  because `CFG_SCHED_CORE` is BANK_PICK. Its parameters (`PRE_EARLY` ..
  `FR_FAST_CLASSIFY`, `ROW_HIT_HELD`, `RUNTIME_PICK_MODES`) are inert in
  granite.
- `mc_row_hit_track` (SP:625): FR-FCFS only (SP:622).
- `mc_xddr2_init_sequencer` (SP:736) and `mc_xddr2_mode_register` (SP:794):
  granite's init is in `u_init_plane` (GC:773-775).
- `mc_sched_blk_mask` (SP:1539): needs `HAS_STREAK_CAP`.
- `mc_cmd_history_checker` (SP:2041): needs `HAS_CMD_HISTORY` and
  `CMD_HISTORY_EN`.
- The knob latch `g_knob_latch` (SP:1134): needs `RUNTIME_POLICY_KNOBS`.

## The pick in granite

### Pairs, head and head2

A pair is p = 2 x bank + dir, with dir 0 for reads and 1 for writes
(AB:20). Pair 2b takes `rd_head_i[b]` and `rd_head2_i[b]`; pair 2b+1 takes
`wr_head_i[b]` and `wr_head2_i[b]` (AB:638-646). The candidate of a pair is
its head record, or its `head2` record in the one cycle after that pair's
column fired (AB:647-648). With `CAM_LOOKUP` '0 there is no lookup-lane
override (AB:636, AB:657). The record's `hit` is classified by the store
against the scheduler's registered row image, so it is one cycle stale
(AB:672-676, `common-ip/rtl/fub/mc_bank_fifo_store.sv:1680`,
`common-ip/rtl/fub/mc_bank_fifo_store.sv:1714`). The command's row and
column are looked up by the record's slot from the store's slot fields, not
read from the record (AB:430-439, AB:2233-2240).

### The pop shadow

The pop shadow is the dashed edge from the fire feedback registers into the candidate select of Figure 9.2.

The records lag the store by one cycle (`EXACT_REC = 0`). In the cycle
after a column fires, the pair's head record still shows the popped entry.
The fire stage therefore remembers that pair, one-hot in `r_shadow`, and
serves it from `head2` for that cycle (AB:56-64, AB:625-630). The register
loads on every column fire (AB:2764-2766). This is what sustains one column
per cycle on a single bank. The fire stage re-checks the candidate's hit
for the same reason: the entry it fires may be two pops past the one the
decode classified (AB:59-62). `cand_second_o` exports the shadow bit to
the store with the candidate's coordinates (AB:2259-2262).

### Decode, arbiter and fire

#### Figure 9.11: granite mc_cmd_arb_bank on the board SKU, the fire: the maintenance override, the live JEDEC gate, auto-precharge and the command out

![granite mc_cmd_arb_bank on the board SKU, the fire: the maintenance override, the live JEDEC gate, auto-precharge and the command out](../assets/graphviz/12_granite_sched_arb_fire.png)

**Source:** [12_granite_sched_arb_fire.dot](../assets/graphviz/12_granite_sched_arb_fire.dot)

The decode and the arbiter are Figure 9.2. This figure is the third stage, and all of it is combinational: every input across the top is a register (the maintenance sources, the live timer bits, the winner register, the winner's candidate record, the page policy, the store's slot tables), and there is no registered fire. The command, the commit or issue slot to the store and the event strobes to the timers all leave in the cycle the winner register presents the winner.

On the left the maintenance override is formed in priority order: init, then refresh with its drain PREs, then the training plane's command with its drain PREs. In the centre the live gate re-checks the demand winner against the live JEDEC state, with the column history registers (the forward tCCD counter and the last cycle's fires) beside it. The fire select, the trapezium, serves the override when one is valid, else the demand winner when its gate is open, else the page policy's timeout PRE, and only when the command FIFO is ready. On the right the auto-precharge rule decides the AP bit, and the command mux takes the row and column from the store's slot tables by the record's slot. The row lane fires its held command beside a main-lane column. The slot tables hold 13-bit rows on the board SKU, 14 at the core defaults.

Decode (AB:912-990) registers, per pair, a request and a class:

- **COL**: a row hit whose bank's lookahead `rdwr` is ready (AB:926-940).
- **PRE**: a miss on an open row whose lookahead `pre` is ready, under the
  precharge courtesy below (AB:941-949).
- **ACT**: a closed bank, or an auto-precharging row whose self-close plus
  tRP lands within the pipe, with no tRFC or maintenance block
  (AB:950-972).

A pair whose bank is under a refresh or tRFC demand block requests nothing
(AB:924-925).

The arbiter (AB:1001-1439) alternates classes: after a row command it
prefers columns, after a column it prefers row commands (AB:1400-1437).
Within a class it takes the next-op hint first, then the current direction's
columns, then any column the direction register allows. It searches
round-robin from past the effective winner's pair, with the age flag as the
tie-break (AB:1122-1138, AB:1417-1420). A row command that can ride the row
lane does not take the main slot (AB:1421-1424). Write-column requests need
the store's `wr_commit_ready_now_i` (AB:1150-1152), and read-column requests
need `rd_issue_ready_i` (AB:1295-1296).

The fire stage (AB:1965-2081) is combinational from the winner register
(`w_fire`, AB:2076). It re-checks the winner against the live state:

- For a column: the record is still valid and still a hit, the write sink
  has room, the bank is live `rdwr`-ready, the forward tCCD counter is 0,
  and the turnaround is clear: `trtw_ok` and no read fired last cycle for a
  write, `twtr_ok` and no write fired last cycle for a read (AB:1981-2000).
- For an ACT: the bank is closed, live ACT-ready, and `tfaw_ok` and
  `trrd_ok` are both true (AB:2001-2003).
- For a PRE: the row is open, the candidate is not a hit, and the bank is
  live PRE-ready (AB:2004-2006).

A winner that misses only on a timer that opens within the pipe holds.
Otherwise it is released and the decode re-presents it (AB:2022-2042).

### Order across bank queues

The aged flag is registered per pair in the decode (`r_aged`) and used inside the class select of Figure 9.2; it has no block of its own.

Within one bank queue, requests issue in arrival order: only the head (and
`head2`, the next entry, in the pop shadow) is a candidate. Across queues,
granite takes the oldest first as a tie-break (memory-controllers MC-058, the
Micro Architect 2026-12-25). `HAS_AGE = 1` (GC:93) builds the store's pool
age, and each head record carries `age_exceed`
([Chapter 8](../../shared_mas/ch_store_bank_fifo/01_store.md), "The pool age"):

- The store keeps one pool age over all 16 queues: an entry lands at the
  largest live age plus one (the largest when a retirement lands at the same
  edge), at 0 into an empty pool; every retirement steps every live age
  toward 0, so the oldest entries sit at age 0, and over time several can.
- A head is aged once it has sat at age 0 for `SCHED_POLICY.age_thresh` - 1
  cycles; the field resets to 4 (RDL:624) and 0 turns ageing off.
- Inside the class set the arbiter has selected, the pick keeps only the
  aged members when it has any and round-robins among them (`age_refine`
  before `rr_onehot`, AB:767-790, AB:1418-1420). With several aged, the
  rotor decides; with none, the round-robin is plain.

The age is the tie-break only. Two plane parameters, both new with MC-058 and
both 0 in granite (the settings `CFG_LANE_AGED` and `CFG_PRE_COURTESY_AGED`, CFG:32-33, bound at GC:801-802; SP:215-219,
SP:1596-1597; AB:353-369), keep it out of the two places where it cost
bandwidth in the A/B:

- `LANE_AGED = 0`: the row lane's tie-break does not read the aged set
  (AB:1277). The lane shares the main row select's rotor and cannot fire to
  the main winner's bank, so with ages on both picked the same aged ACT and
  the lane stopped firing (model: lane ACTs 723,600 to 0 on bank-interleave
  `col_major_bl8`).
- `PRE_COURTESY_AGED = 0`: an aged candidate does not lift the precharge
  courtesy (AB:946). With the age as the tie-break every oldest head is
  aged, so the courtesy vanished and the oldest miss closed rows the other
  stream was using (concurrent `col_major_bl8`: demand PRE 12 to 1,568,
  356 to 154 MB/s).

Measured in simulation on the 285-cell characterization suite (MC-058; the
component perf CSVs `granite_char_perf_mc058_a0`, `_c1`, `_c_t4`, `_c_t16`
and `_c_t64`), as the mean over the 285 cells of the total bandwidth and of
the mean read latency: age off 619.7 MB/s and 56.52 cycles; `age_thresh` 4
(the reset) 619.1 MB/s and 54.36 cycles; 1 gives 612.9 MB/s and 53.34 cycles
(single-direction column streams lose a cycle at each bank change); 16 gives
619.7 MB/s and 55.83 cycles; at 64 the age almost never fires (619.8 MB/s,
56.52 cycles, 282 of 285 cells identical to age off). The latency gain holds
end to end: the AR stall count does not rise (bank-interleave
`col_major_interleaved_bl8`: 15,171 cycles with the age off, 15,055 at 4).
The age had been dropped on 2026-10-29 (granite TASK-003 item 5), when at
`age_thresh` 1, with the lane and the courtesy reading it, it lost bandwidth
on every 8-thread stream.

### The direction register

#### Figure 9.12: Direction register of the pick core: which of reads or writes holds the bus, and when it turns

![Direction register of the pick core: which of reads or writes holds the bus, and when it turns](../../shared_mas/assets/graphviz/sched_arb_bank_direction.png)

**Source:** [sched_arb_bank_direction.dot](../../shared_mas/assets/graphviz/sched_arb_bank_direction.dot)

The figure is shared with the gabbro book: both controllers build the direction logic with `DIR_OWNS_ROWS` 1, `DIR_HOLD_IDLE` 8, `HAS_RD_PRIO` 1, `DIR_ADAPT` 0 and a batch cap of 255. The inputs across the top are the CSRs, the fire stage and the arbiter stage's registered requests. Two registered helpers sit under them: the write-starvation counter (read-priority mode only) and the idle hold `r_dir_idle`. The trapezium is the next-direction rule, first match wins, in the order of the list below. Its result loads the direction register, `r_dir` with the batch counter, the flip flag and `r_batch_done`.

The lower right box is what the register gates, all combinational: whether the other direction's columns may be taken (`w_xdir_ok`), the row-command order, the precharge courtesy lift for the holder, and the direction of the row lane's PRE. These go back to the decode, the arbiter stage and the row lane.

`r_dir` (0 = reads, 1 = writes) holds the bus for one direction. Its next
state (AB:2484-2544) checks these conditions in order:

1. A column of the other direction fires: the register flips to it
   (AB:2493-2495). The exception is the leftover fire in the cycle right
   after a flip, which leaves the register as it is (AB:2491-2492).
2. Read-priority mode is on and a write head has waited `wr_starve` cycles:
   the register turns to the writes (AB:2496-2500, AB:2346-2375).
3. The current direction has drained: no column is pending, the other
   direction has a column, the `DIR_HOLD_IDLE` hold has expired, and no row
   command of the current direction is live. The register turns
   (AB:2510-2536).
4. The batch cap is reached and the other direction has a column: the
   register turns (AB:2537-2539).

The cap is `dir_batch_max_i` in symmetric mode. In read-priority mode there
is no cap on reads and `wr_burst_i` caps writes (AB:2756-2762). granite
drives `dir_batch_max_i` from the build constant `DIR_BATCH_MAX` = 255
(GT:80, GT:582, GP:60).

`DIR_HOLD_IDLE = 8` keeps the bus with a direction that has a queued head,
for up to 8 cycles without a command of its own (AB:1303-1324, AB:2546-2553).
Other-direction columns may fire only when `w_xdir_ok` is true. That needs
the current direction to have no pending column and no idle hold, or the
batch cap to be done (AB:1325-1327).

### Direction ownership of rows (`DIR_OWNS_ROWS = 1`)

The courtesy is part of the decode in Figure 9.2, and the holder's lift is the "PRE courtesy" line of the gate box in Figure 9.12.

The precharge courtesy: a pair does not PRE a row that the other
direction's candidate hits. The exception is the owner's lift below; an
aged candidate is not one in granite, `PRE_COURTESY_AGED = 0` (AB:941-949,
AB:946). With `DIR_OWNS_ROWS = 1`, the pair of the
direction holding the bus may close the other direction's row, until
`r_batch_done`. From the cap on, the courtesy applies again (AB:232-238,
AB:947). Row-command preference follows the direction too: the holder's row
commands go first until the cap, then the other direction's (`w_row_yield`,
AB:1234-1239, AB:1356-1366).

### Auto-precharge rules

The rule is the "Auto-precharge rule" box of Figure 9.11.

AP is decided at the fire stage for a column (AB:2192-2215, AB:2245-2248).
The sibling term is `w_sel_sib`: a same-row entry behind the column in its
own queue (`behind_same_row`) or a hit at the other direction's candidate
(AB:2199).

- **Runtime policy on** (`ap_mode_en_i` = 1, page modes 1, 2 and 3): AP is
  set when the policy closes the bank (`ap_close_i`, mode 2 only) and, with
  `AP_SIBLING_HOLD = 1`, no sibling is live (AB:2204). The `AP_DRAIN_ARMED`
  term is 0 in granite. So modes 1 and 3 never auto-precharge.
- **Runtime policy off** (page modes 0 and 4): AP is set in either of two
  cases (AB:2210-2215):
  - `page_policy_i` is CLOSE (`REFRESH_TUNING.page_policy_or` = 2) and no
    sibling is live.
  - Close-on-drain: no same-row entry is behind the column in its own queue.
    In hybrid mode 4 (`ap_conflict_only_i`), a column whose queue is empty
    behind it closes only where `drain_close_ok_i` has armed the bank.

  The close-on-drain term does not look at the other direction's head.
  Only the CLOSE term applies the sibling hold.

The same expression is computed at the arbiter for the short-hop
speculation, so a PRE can be speculated behind a column that will not
auto-precharge (AB:1519-1531).

### What a column fire does to the store

When a write column fires, `wr_commit_valid_o` pulses with
`wr_commit_slot_o` set to the candidate's slot. When a read column fires,
`rd_issue_valid_o` pulses with `rd_issue_slot_o` (AB:2255-2258). The slot
is the record's, which is `head2`'s slot under the pop shadow. The core
also exports the column the fire stage holds this cycle, as coordinates:
`wr_commit_cand_o` or `rd_issue_cand_o`, `cand_bank_o` and `cand_second_o`.
These come from registers (AB:464-477, AB:2259-2262). In the store they
mark the entry the pick holds so the store's merge searches skip it
(`common-ip/rtl/fub/mc_bank_fifo_store.sv:271-277`, `:1770-1773`); granite
builds the store with no combining (`MERGE_EN` 0,
`common-ip/rtl/macro/mc_store_bank_fifo.sv:250`), so nothing searches.
granite_core wires all of these to the storage-plane (GC:668-678,
GC:945-948, GC:965-971).

### Next-op hint and short-hop speculation

The hint is `r_hint` in the fire feedback registers of Figure 9.2, and the speculation is the box beside the winner register there.

A fire raises a one-cycle hint for its pair's next command when that hop's
timer is within the pipe depth: ACT to COL (tRCD), PRE to ACT (tRP), or a
last-of-row COL with no AP to PRE (tWR or tRTP) (AB:2290-2324). A hop shorter
than the pipe (t at most `LA - 1` = 1) is instead speculated from the held
winner at the winner register's D input (AB:1057-1064, AB:1510-1539). The
row lane's fire raises its own hint when the main lane raised none
(AB:2325-2335).

## JEDEC timing enforcement

The blocks that enforce the timings are drawn in Figures 9.4 and 9.5 (per-bank), 8.6 (global), 8.7 (refresh) and 8.11 (the live gate and the core's own tCCD and tRFC counters). This section is the table of which one enforces what.

granite_core drives every plane timing input through a mux (GC:322-345).
With `FIXED_TIMINGS = 0` (the default, GC:136) the input is the CSR. With
`FIXED_TIMINGS = 1`, the board build, it is the `T_*` constant, the two
AP-path tRPs included; tREFI stays the register. The tCCD the plane sees is floored to `BURST_WORDS`
(GC:344-345): 4 at the default geometry, 1 on the board SKU. The tRTW the core sees is floored at the top to
`t_rddata_en + ceil(DRAM_BL / DFI_RATE) - t_phy_wrlat`, formed as a 9-bit sum
and clamped to 0 through 255 (GT:496-513).

| Constraint | Enforced by | Where | CSR (FIXED_TIMINGS = 0) | Constant (FIXED_TIMINGS = 1) |
|---|---|---|---|---|
| tRCD | `mc_bank_timer` rcd timer gates `safe_rd/wr` | mc_bank_timer.sv:20, mc_bank_timer.sv:332 | `TIMINGS_RC_RCD_RP_RAS.tRCD` (RDL:198) | `T_RCD` = 2 |
| tRP | `mc_bank_timer` rp timer gates `safe_act` | mc_bank_timer.sv:23, mc_bank_timer.sv:330 | `TIMINGS_RC_RCD_RP_RAS.tRP` (RDL:199) | `T_RP` = 2 |
| tRAS | `mc_bank_timer` ras timer gates `safe_pre` and the AP self-close | mc_bank_timer.sv:21, mc_bank_timer.sv:335 | `TIMINGS_RC_RCD_RP_RAS.tRAS` (RDL:200) | `T_RAS` = 4 |
| tRC | `mc_bank_timer` rc timer gates `safe_act` | mc_bank_timer.sv:22, mc_bank_timer.sv:330 | `TIMINGS_RC_RCD_RP_RAS.tRC` (RDL:197) | `T_RC` = 5 |
| tWR | `mc_bank_timer` preblk timer (WR) gates `safe_pre` | mc_bank_timer.sv:24, mc_bank_timer.sv:335 | `TIMINGS_CL_CWL_WR.tWR` (RDL:233) | `T_WR` = 3 |
| tRTP | `mc_bank_timer` preblk timer (RD) gates `safe_pre` | mc_bank_timer.sv:24, mc_bank_timer.sv:335 | `TIMINGS_RTP_RTW.tRTP` (RDL:244) | `T_RTP` = 1 |
| tRP after RDA / WRA | `mc_bank_timer` rp timer, loaded with the path's value at the self-close | mc_bank_timer.sv:229, mc_bank_timers.sv:154-161 | `TIMINGS_RP_AP.tRP_AP_RD` / `tRP_AP_WR` (0x078; RDL:250-253, fields in `common-ip/regs/mc_sched_csr.rdl`) | `T_RP_AP_RD` = 1 / `T_RP_AP_WR` = 2 |
| tFAW | `mc_global_timers` four-slot window gates the ACT fire (`tfaw_ok`) | mc_global_timers.sv:7-11, mc_global_timers.sv:281, AB:2003 | `TIMINGS_RRD_FAW_WTR_CCD.tFAW` (RDL:221) | `T_FAW` = 4 |
| tRRD | `mc_global_timers` counter gates the ACT fire (`trrd_ok`) | mc_global_timers.sv:27-28, mc_global_timers.sv:284-285, AB:2003 | `TIMINGS_RRD_FAW_WTR_CCD.tRRD` (RDL:220) | `T_RRD` = 1 |
| tWTR | `mc_global_timers` counter (`twtr_ok`) plus the core's one-cycle write-fire history gate a read column | mc_global_timers.sv:287, AB:2000 | `TIMINGS_RRD_FAW_WTR_CCD.tWTR` (RDL:222) | `T_WTR` = 3 |
| tRTW | `mc_global_timers` counter (`trtw_ok`) plus the core's one-cycle read-fire history gate a write column | mc_global_timers.sv:288, AB:1999 | `TIMINGS_RTP_RTW.tRTW`, floored at the top (RDL:245, GT:511-513) | `T_RTW` = 21 |
| tCCD | The core's forward counter `r_tccd_fwd`, loaded with tCCD - 1 on a column fire (the global tCCD window is unused) | AB:1940-1963, SP:1730 | `TIMINGS_RRD_FAW_WTR_CCD.tCCD`, floored to `BURST_WORDS` (RDL:223, GC:345) | `T_CCD` = 1, floored |
| tREFI | `mc_xddr2_refresh_ctrl` countdown, reloaded with tREFI - 1 | mc_xddr2_refresh_ctrl.sv:148-204 | `TIMINGS_RFC_REFI.tREFI` (RDL:212) | none (always the CSR) |
| tRFC | The core's 16-bit `r_rfc_cnt`, loaded at the REF grant. While it runs it blocks demand to the refreshed banks, and REF is held until it is idle | AB:828-865, AB:1731 | `TIMINGS_RFC_REFI.tRFC` (RDL:211) | `T_RFC` = 10 |

: Table 9.6: Which block enforces each JEDEC constraint in granite

The lookahead twins (`*_la`) of the bank timers let a request reach the
fire stage exactly as the live gate opens. They are advisory, and the fire
stage reads only the live bits (AB:22-26, AB:39-41). The refresh override
issues REF only when every bank is live ACT-ready, which covers tRP and tRC
before the REF (AB:1721-1732). The `T_*` defaults are the Nexys A7 DDR2
part at the 75 MHz board clock (GC:127-135).

## CSR inputs the plane consumes

Table 9.7 lists every CSR field that reaches `u_sched_plane`, its effect in
granite and its reset value (RDL). Wiring is at GT:570-630 and, where a
field is gated or tied, in granite_core. The timing CSRs are in Table 9.6.

| Field | Plane port | Effect in granite | Reset |
|---|---|---|---|
| `PAGE_POLICY_CFG.policy_mode` | `page_mode_i` | Page-policy mode, Table 9.5 | 4, hybrid (RDL:636) |
| `PAGE_TIMEOUT_CFG.tr_init` | `page_tr_init_i` | Idle MC cycles before the timeout PRE in modes 3 and 4; 0 disables it | 2 (RDL:640) |
| `REFRESH_TUNING.page_policy_or` | `page_policy_i` (decoded at GT:487-494) | 1 = OPEN, 2 = CLOSE, otherwise OPEN. Read by the AP rule when the runtime policy is off (AB:2210) | 0 (RDL:394) |
| `SCHED_POLICY.dual_issue` | `dual_issue_en_i` (as `w_dual_en`, GC:425-428) | Row-lane enable | 1 (RDL:621, `CFG_DUAL_ISSUE`) |
| `SCHED_POLICY.fast_rd_release` | `fast_rd_en_i` (GT:631, GC:856) | Fast read release enable; 0 = every command waits `CMD_DELAY`. A field since MC-063 | 1 (RDL:622, `CFG_FAST_RD_RELEASE`) |
| `SCHED_POLICY.fast_rearm_span` | `fast_rearm_span_i` (GT:632, GC:857) | Re-arm rule of the fast release: 1 = span rule, 0 = idle-run rule. A field since MC-063 | 1 (RDL:623, `CFG_FAST_REARM_SPAN`) |
| `DFI_PHASE.row_phase`, `rd_phase`, `wr_phase` | (gate in GC:425-428) | The lane runs only with `row_phase` off both column phases | 0, 0, 0 (RDL:266-289): lane inert at reset |
| `PHY_TIMING.memtype` | `memtype_i` | Gates the lane (DDR2 only) | 0, DDR2 (RDL:315) |
| `SCHED_POLICY.dir_mode` | `sched_rd_prio_en_i` | 0 = symmetric direction register, 1 = read priority | 0 (RDL:625, `CFG_RD_PRIO_EN`) |
| `SCHED_DIR_RP.wr_starve` | `sched_wr_starve_i` | Read-priority mode: write-starvation bound, cycles (0 = never) | 512 (RDL:667, `CFG_WR_STARVE`) |
| `SCHED_DIR_RP.wr_burst` | `sched_wr_burst_i` | Read-priority mode: write hold cap, columns (0 = none) | 128 (RDL:668, `CFG_WR_BURST`) |
| `SCHED_WR_WM.wr_batch_max` | `sched_wr_batch_max_i` | Symmetric-mode batch cap. The field is read-only; the plane gets the build constant `DIR_BATCH_MAX` (GT:582) | 255 (RDL:630-631) |
| `SCHED_WR_WM.wr_high_wm`, `wr_low_wm` | `sched_wr_high_wm_i`, `sched_wr_low_wm_i` | Inert: FR-FCFS only (SP:1727-1728) | 2, 1 (RDL:628-629) |
| `SCHED_POLICY.order_mode`, `prio_sub`, `row_sel`, `col_sel`, `access_pref`, `qos_en` | `sched_order_mode_i` .. `sched_qos_en_i` | Inert: FR-FCFS only (SP:1727-1729) | all 0 (the types' own resets, `common-ip/regs/mc_sched_csr.rdl:49-106`) |
| `PHY_TIMING.refresh_burst` | `refresh_burst_i` | Inert: `REF_HAS_DRAIN_BURST = 0` (mc_xddr2_refresh_ctrl.sv:265-271) | 1 (RDL:317) |
| `TIMINGS_CL_CWL_WR.tRFCpb` | (not wired; `ref_trfc_pb_i` tied 0, GT:613) | None | 70 (RDL:234) |
| `INIT_TIMING0/1.*`, `MR0..MR3.VAL` | `t_*_wait_i`, `mr*_i` | Unread by the plane: `HAS_INIT_SEQUENCER = 0` (SP:786-788). `u_init_plane` reads them | RDL:465-477, RDL:337-364 |

: Table 9.7: CSR fields that reach the scheduler plane

`SCHED_POLICY.age_thresh` (RDL:624, reset 4) goes to the store, not to
the plane (GC:667). The store turns it into each record's `age_exceed`,
which the core reads as its tie-break inside a class (section "Order across
bank queues"). The registers of Table 9.7 are instances of the shared scheduler register
block; the RDL lines cited are granite's instances with their reset
parameters, and the field definitions are in
`common-ip/regs/mc_sched_csr.rdl`. The plane's non-CSR control inputs are tied in
granite_core: the adaptive switch's enable and four thresholds to the `CFG_DIR_*`
constants, all 0 (GC:850-855),
the external page-policy and refresh pass-throughs to 0 (GC:925-932),
`zq_req_i` and `t_zqcs_i` to 0 (GC:1020-1022), and `rd_sch_pend_i` to 0
(GC:939). The maintenance port comes from `u_train_plane`: `maint_busy_i`
is `cal_busy` and `maint_hold_i` is `zq_busy_o` (GC:998-1006).

## Open questions and stale comments

Each entry below was checked against the RTL of the documented tree. Each is
logic that is built and read by nothing in granite.

1. **The idle-run rule of the fast release is built and not selected at
   reset.** Until MC-063 granite_core tied `fast_rearm_span_i` to
   `CFG_FAST_REARM_SPAN` (1), so `w_span_sel` was constant 1 and the set term
   of `r_fast` was always `w_arm`
   (mc_cmd_release.sv:198, mc_cmd_release.sv:302). MC-063 made the select the
   register field `SCHED_POLICY.fast_rearm_span` (GC:857), reset 1, so the
   idle-run rule is now reachable from software, and the registers `r_idle` and
   `r_smax` (mc_cmd_release.sv:144, mc_cmd_release.sv:185-188), 17 bits each,
   are read when the field is 0. No granite test or board run selects the idle-run
   rule. Is the runtime select wanted on granite, or should the field be
   inert and the idle-run rule fold away when `FAST_REARM_SPAN` is 1?
2. **The global tCCD countdown is unread.** `mc_global_timers` keeps
   `r_tccd_cnt` and `tccd_window_ok_o` (mc_global_timers.sv:147,
   mc_global_timers.sv:227, mc_global_timers.sv:289,
   mc_global_timers.sv:313-322); the BANK_PICK branch lists the output as
   unused (SP:1730) and enforces tCCD with `r_tccd_fwd` in the core. Dead
   logic in every BANK_PICK build.
3. **The `rd_ret_busy_i` synchronizer gates nothing.** The two flops at
   SP:1085-1096 feed the core (SP:1657), where the signal matters only under
   `REF_WAIT_RD_RETURN` (AB:1729), 0 in granite (AB:213). `r_rd_pipe_busy`
   (AB:1706-1713) is unread for the same reason. If a refresh must wait for
   the read return on some build, the parameter is not passed down by the
   plane; if it need not, the flops can go. On the board SKU aclk and the DFI
   clock are one clock, so the synchronizer has nothing to cross.
4. **`dir_t_rtw_i` and `dir_t_wtr_i` are wired and unread.** The plane
   connects them (SP:1625-1626), but only `DIR_ADAPT` reads them and granite
   builds `DIR_ADAPT` 0.

