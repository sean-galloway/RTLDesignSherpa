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

# The Scheduler Plane in gabbro, `mc_scheduler_plane`

## Block diagram

### Figure 9.1: gabbro scheduler plane: head records in from the store, the pick, the timers and row image, maintenance requests, the command word through the release line to the DFI plane, commit and issue back to the store

![gabbro scheduler plane: head records in from the store, the pick, the timers and row image, maintenance requests, the command word through the release line to the DFI plane, commit and issue back to the store](../assets/graphviz/10_gabbro_sched_plane.png)

**Source:** [10_gabbro_sched_plane.dot](../assets/graphviz/10_gabbro_sched_plane.dot)

The figure draws the plane as the Genesys2 board build elaborates it; the plane's parameters are the same in the `gabbro_core` default. Everything is on `aclk`. Read it top to bottom. The four interfaces across the top are the plane's sources: the per-bank FIFO store with its head records and slot tables, the init sequencer, the elastic refresh controller and the training plane. The last three are in `gabbro_core`, outside the plane, and reach the DRAM only through the pick.

The left column is demand: the per-bank open-row demand register, then the page policy. The wide trapezium is the pick core `mc_cmd_arb_bank`, with the row lane inside it. Below it, on dashed sideband edges, are the bank timers with the row image and the global timers: each takes the pick's fires and returns readiness. The heavy edge is the one command per cycle: out of the pick's narrow edge, through the 57-bit command word pack, into the 16-word release line and across the plane-edge bar to the DFI 3.1 plane.

Registered boundaries: every input is a flop in its source block, the demand vector is registered once in the plane, and the plane leaves through the command FIFO. The two crossings that are not registered are the store's commit / issue strobes, which are combinational from the pick's fire (the double-headed edge at the store), and the push into the command FIFO. The note at the lower right lists what the plane can build and gabbro does not.

This chapter covers `u_sched_plane`, the one `mc_scheduler_plane` that
`gabbro_core` instantiates. It lists every parameter gabbro gives the
plane, every child the plane builds (or does not build) for those
parameters, down to the leaf modules, and every CSR field that reaches the
plane. The way the shared blocks work inside is the common MAS's
([common MAS, the scheduler plane](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md)).
This chapter says what gabbro builds of them.

gabbro builds the same plane as its DDR2 sibling granite, with the same
pick core and the same policy knobs. It differs in what surrounds the
pick: the DDR3 init sequencer, the mode-register shadow and the elastic
refresh controller sit outside the plane in `gabbro_core` (Chapters 10 and
11), the plane's ZQ port is built and driven by the DDR3 training plane
(Chapter 12), the generic maintenance port is tied off, and the runtime
init restart quiesces the plane first. Since 2026-12-28 gabbro builds the
close-page sibling hold, as granite does; the builds up to 2026-12-27 did
not.

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`. Every file is read from the RTL at
commit ae51a748f with the fixes of 2026-12-27 applied and the scheduler settings file and the scheduler convergence (memory-controllers MC-063) of 2026-12-28 added. Three files are
outside `mem-ctrl-ip` and are cited from the repository root:
`rtl/amba/gaxi/gaxi_fifo_sync.sv`, `rtl/common/counter_bin.sv` and
`rtl/common/fifo_control.sv`.

Short path names used in this chapter:

- GC = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv`
- GT = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv`
- GP = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv`
- GS = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_sched_cfg.svh`
- RDL = `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl`
- SP = `common-ip/rtl/macro/mc_scheduler_plane.sv`
- AB = `common-ip/rtl/fub/mc_cmd_arb_bank.sv`

## Per controller, not shared

This chapter is gabbro's own. granite builds the same module, `mc_scheduler_plane`, with different parameter values, so each book keeps its own scheduler chapter (the Micro Architect, 2026-12-27). gabbro's `u_sched_plane` differs from granite's in: `HAS_ZQ` 1 (granite 0); `RESTART_QUIESCE` 1 (granite's setting is 0); `HAS_REFRESH_CTRL` 0, because gabbro's refresh controller `u_refresh` is outside the plane (granite leaves the default 1 and sets the four `REF_HAS_*` options to 0; gabbro does not pass them); and the device geometry and timing defaults (`ROW_WIDTH`, `DFI_RATE`, the `T_*` constants). The policy parameters are bound the same way in both: every policy parameter `X` of the plane is bound from the setting `CFG_X` of the controller's own settings file (memory-controllers MC-063), and gabbro's file differs from granite's in two values, `CFG_RESTART_QUIESCE` and, since 2026-12-29, `CFG_NUM_ENTRIES` (`gabbro_core.sv:978-1055` against `granite_core.sv:762-844`; next section). Up to the build of 2026-12-27 gabbro also left `BANK_AP_SIBLING_HOLD` at the plane's default 0 against granite's 1; since 2026-12-28 both pass 1.

## Scheduler settings file

gabbro's scheduler settings are in one file, `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_sched_cfg.svh` (GS). It declares 57 `CFG_*` localparams (GS:16-80), the same names in the same order as every other controller's file: one `CFG_X` for each of the 51 policy parameters `X` of `mc_scheduler_plane`, and six values the core ties to run-time inputs of the plane (`CFG_DIR_WR_HI`, `CFG_DIR_WR_LO`, `CFG_DIR_IDLE`, `CFG_DIR_STARVE`, `CFG_REC_FAIR_AGE` and `CFG_FAIR_CAP`). The file is included at the head of the parameter lists of `gabbro_core` (GC:59-60) and `gabbro_top_geared` (GT:47-48). The 57 values are not repeated in this book: Table 8.2c of the common-ip MAS lists every setting with its value in each controller, Table 8.2a of the common-ip MAS the files and Table 8.2b of the common-ip MAS the declared drift ([Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what)).

**One binding.** The `u_sched_plane` instance binds every policy parameter of the plane as `.X(CFG_X)`, in the settings file's order (GC:993-1054). Seven parameters are bound in the test form instead: the core has a parameter of the plane's own name whose default is the setting, `parameter X = CFG_X`, and the instance binds `.X(X)`, so a test or a top can override it. In gabbro these are `NUM_ENTRIES`, `DUAL_ISSUE`, `FAST_REARM_SPAN`, `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE`, `BANK_TW` and `BANK_EVT_REG` (Table 8.2d of the common-ip MAS). No alias stands between a setting and the plane: `SCHED_CORE`, `LANE_AGED` and `PRE_COURTESY_AGED` are no longer `gabbro_core` parameters, and the elaboration check on the pick core reads `CFG_SCHED_CORE` (GC:706-709). The 13 geometry and wiring parameters are bound by the core from its own geometry (GC:980-992, Table 8.2 of the common-ip MAS). Table 9.1 gives the line of each binding. The tests `common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` and `perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tests/macro/test_gabbro_sched_binding.py` fail if a policy parameter is bound in any other form (Chapter 17, "Verification suites").

**Drift.** gabbro is in the perf-efficient class, whose reference is granite. Two values differ from granite's and each carries a `DRIFT` comment. `CFG_RESTART_QUIESCE` is 1 against granite's 0; the file's reason is "DDR3 restart drops RESET#: the banks must be closed first" (GS:34). `CFG_NUM_ENTRIES` is 16 against granite's 8 since 2026-12-29, by the Micro Architect's ruling "Pool 16, queues 8 deep" (memory-controllers MC-065); the file's reason is that the DDR3 write-to-reopen is 11 controller cycles against granite's 8, and that a pool of 8 leaves each bank queue one deep, so the head sees no follower and every command closes its row (GS:16; the board numbers are in the store chapter, section "Pool size and queue depth (MC-065, 2026-12-29)"). The other 55 settings equal granite's. `CFG_BANK_AP_SIBLING_HOLD` went from 0 to 1 on 2026-12-28, granite's value (GS:30).

**Run-time values.** gabbro does not build the knob latch (`CFG_RUNTIME_POLICY_KNOBS` 0, GS:63, bound at GC:1037): the plane's `knobs_i` is left at its default and the pick knobs are the parameters. The run-time inputs the plane does take come from gabbro's registers and are listed in Table 9.7 and in Table 8.2e of the common-ip MAS: the row-lane enable, the fast read release enable and its re-arm select (`SCHED_POLICY.dual_issue`, `fast_rd_release`, `fast_rearm_span`), the read-priority mode and its two bounds (`SCHED_POLICY.dir_mode`, `SCHED_DIR_RP`), and the page policy (`PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG`). Where a setting is described as "out of reset" the register's reset equals it: `CFG_DUAL_ISSUE`, `CFG_FAST_RD_RELEASE`, `CFG_FAST_REARM_SPAN`, `CFG_RD_PRIO_EN`, `CFG_WR_STARVE` and `CFG_WR_BURST` (1, 1, 1, 0, 512, 128). The scheduler registers are one block shared by every controller, described in [The scheduler register block](../../shared_mas/ch_sched_registers/01_sched_registers.md); gabbro's map holds six of its registers and leaves the five research-class offsets (0x1A0, 0x1A4, 0x1AC, 0x1D0, 0x1D4) as holes (Chapter 16). `gabbro_pkg` no longer holds `GABBRO_FAST_RD_RELEASE`, `GABBRO_FAST_REARM_SPAN`, `GABBRO_SCHED_DIR_OWNS_ROWS`, `GABBRO_SCHED_DIR_HOLD_IDLE` or `GABBRO_SCHED_RD_PRIO` (GP:77, GP:83, GP:94-96 are now comments that name the file).

## Purpose in gabbro

The scheduler plane turns the store's per-bank head records into DRAM
commands. It sends at most one main command per MC cycle into an in-order
command FIFO, and that FIFO feeds the DFI 3.1 plane (SP:1918-2015). With
the row lane built and enabled, the same command word can also carry one
demand ACT or PRE to a different bank (SP:1941-1950, AB:83-115).

gabbro builds the BANK_PICK pick core, `mc_cmd_arb_bank`. The plane's
`SCHED_CORE` is bound from the setting `CFG_SCHED_CORE` = 1,
`MC_SCHED_BANK_PICK` (GS:17, GC:997); it is not a parameter of
`gabbro_core` or of `gabbro_top_geared`, and the plane elaborates
`g_bank_pick` (SP:1569-1737). The FR-FCFS core `mc_cmd_arb_frfcfs` is not built. The pick
reads the per-bank head records `{head, head2}` for each direction from
the storage-plane `mc_store_bank_fifo`, whose core `mc_bank_fifo_store`
produces them (GC:773-776, GC:1157-1158, GC:1171-1172). The FIFO store requires
BANK_PICK and refuses to elaborate otherwise (GC:706-709).

The row lane (DUAL_ISSUE) is built: `DUAL_ISSUE = 1` (GC:88, GT:73). It
runs only when the effective enable `w_dual_en` is true. That needs the
build, the CSR `SCHED_POLICY.dual_issue`, a `row_phase` different from both
`rd_phase` and `wr_phase`, and one column command per DFI word
(GC:518-521). gabbro has no memtype term in this gate: it is DDR3 only
(GC:513-517). Inside the core the lane fires only beside a main-lane column
(AB:2083-2092). `SCHED_POLICY.dual_issue` resets to 1, the setting
`CFG_DUAL_ISSUE` (RDL:508, GS:23); it reset to 0 until MC-063. The lane is
still off at reset, because the three `DFI_PHASE` fields all reset to 0
(RDL:216-230) and `row_phase` then equals both column phases: software
must move the column phases off `row_phase` before the lane does anything (GP:102-107 gives the board values).

The plane runs with external init and external refresh.
`HAS_INIT_SEQUENCER = 0`, `HAS_MODE_REGISTER = 0` and
`HAS_REFRESH_CTRL = 0` (GC:988-990):

- `u_init` (`mc_xddr3_init_sequencer`, GC:857-893, Chapter 10) owns the
  JESD79-3 sequence and injects its commands through `init_cmd_*_i`
  (GC:1134-1137). The plane passes them straight to the core
  (SP:776-789). `init_done_i` gates all demand (AB:1969-1976).
- `u_refresh` (`mc_xddr3_refresh_ctrl`, GC:936-973, Chapter 11) owns the
  tREFI countdown and the elastic refresh credits. It drives the plane's
  `refresh_req_i`, `refresh_drain_i`, `refresh_kind_i` and
  `refresh_bank_i` and takes `refresh_grant_o` (GC:1138-1142). The plane
  passes the four inputs straight to the core (SP:864-868) and returns the
  core's grant (SP:590, SP:1654).

Maintenance has priority over demand. The core forms one override command
each cycle, in this order (AB:1758-1817):

1. While `init_done_i` is low: an init command when the sequencer presents
   one (AB:1764-1769); otherwise, with the restart quiesce built, a PRE to
   an open bank (AB:1770-1777, section "Restart quiesce").
2. Refresh: the drain PREs that close open banks, then REF once every bank
   is ACT-ready (AB:1778-1800). gabbro issues REFab only: `refresh_kind_i`
   is constant 0 because `u_refresh` is built with `refpb_mode_i = 0`
   (GC:944, `common-ip/rtl/fub/mc_xddr3_refresh_ctrl.sv:396`).
3. ZQCS, on the plane's ZQ port: `HAS_ZQ = 1` (GC:987). It is issued when
   `zq_req_i` is high and every bank is ACT-ready with no tRFC or tZQCS
   window running (AB:1801-1803, AB:1742).
4. Generic maintenance (AB:1804-1816). This port is tied off in gabbro
   (`maint_req_i = 0`, GC:1213-1221), so the branch never fires.

When an override is valid, the fire stage serves it instead of the demand
winner. The page policy's idle-timeout PRE fires only when neither the
override nor a demand command fires (AB:2062-2081).

## Instance parameters

The plane is instantiated as `u_sched_plane` at GC:978-1378. The full
instance path from the top is `u_core.u_sched_plane` (GT:707). Table 9.1
lists every parameter `gabbro_core` binds: first the 13 geometry and
wiring parameters, then the 51 policy parameters in the settings file's
order. The "Bound as" column gives the form of the binding (section
"Scheduler settings file") and its lines. Table 9.2 lists the parameters
gabbro leaves at the plane's default. `gabbro_top_geared` passes through
only the geometry and the `gabbro_core` parameters it names (GT:659-706);
of the seven test-form parameters it exposes six and not
`FAST_REARM_SPAN`, so a build through the top takes `gabbro_core`'s
default for that one.

| Parameter | gabbro value | Bound as | Meaning |
|---|---|---|---|
| `NUM_RANKS` | 1 | bound by the core, GC:980 (GC:63, GP:31) | One rank |
| `NUM_BANKS` | 8 | bound by the core, GC:981 (GC:67, GP:32) | Eight banks, 16 pairs |
| `ROW_WIDTH` | 15 | bound by the core, GC:982 (GC:68, GP:33) | Row address width |
| `COL_WIDTH` | 10 | bound by the core, GC:983 (GC:69, GP:34) | Column address width |
| `AXI_ID_WIDTH` | 8 (`IW`) | bound by the core, GC:984 (GC:61, GC:184) | AXI ID width (streak cap only; not built) |
| `AGE_WIDTH` | 16 | bound by the core, GC:985 (GC:77) | Passed; not read by the BANK_PICK path |
| `CMD_DELAY` | `CMD_DELAY_EFF` = 5 + 2 x `BURST_WORDS` when `CMD_DELAY` is 0 (the default) | bound by the core, GC:986 (GC:407, GC:76) | Command release delay, pick to DFI, so a write's data leads its command. 7 at the board geometry (`DFI_RATE` 4, BL8, 64-bit DFI phase on a 32-bit DQ bus, so `BURST_WORDS` 1, GC:162-166) |
| `HAS_ZQ` | 1 | bound by the core, GC:987 | ZQCS port built: the tZQCS counter loads at each grant (AB:866-878) |
| `HAS_INIT_SEQUENCER` | 0 | bound by the core, GC:988 | External init: pass-through from `u_init` (SP:776-789) |
| `HAS_MODE_REGISTER` | 0 | bound by the core, GC:989 | No MR shadow here; the plane's `cl_o`, `cwl_o`, `bl_o` read 0 (SP:816-820) and are left open (GC:1130-1132) |
| `HAS_REFRESH_CTRL` | 0 | bound by the core, GC:990 | External refresh: pass-through from `u_refresh` (SP:864-872) |
| `MAINT_EXTRA_WIDTH` | 1 | bound by the core, GC:991 | One sideband bit with a maintenance command. Unused in gabbro: `maint_extra_i` is 0 and `cmd_extra_o` is open (GC:1207, GC:1219) |
| `HAS_CMD_HISTORY` | 0 | bound by the core, GC:992 | No command-history scoreboard |
| `NUM_ENTRIES` | 16 | test form: core parameter `NUM_ENTRIES` = `CFG_NUM_ENTRIES` (GC:74, GS:16), bound `.NUM_ENTRIES(NUM_ENTRIES)` at GC:996 | Store slots per direction; sets the commit / issue slot width. 16 against granite's 8 since 2026-12-29 (memory-controllers MC-065), with a `DRIFT` comment |
| `SCHED_CORE` | 1 (`MC_SCHED_BANK_PICK`, `common-ip/rtl/includes/mc_common_pkg.sv:137`) | `.SCHED_CORE(CFG_SCHED_CORE)` at GC:997, GS:17 | BANK_PICK pick core |
| `HEAD_EXACT` | 0 | `.HEAD_EXACT(CFG_HEAD_EXACT)` at GC:998, GS:18 | Records lag the store by one cycle; the core's `EXACT_REC` = `HEAD_EXACT` or `GATED_ROW` = 0 (SP:1591), so the pop shadow is built |
| `CAM_LOOKUP` | 0 | `.CAM_LOOKUP(CFG_CAM_LOOKUP)` at GC:999, GS:19 | No CAM lookup lanes |
| `REC_LOCK` | 0 | `.REC_LOCK(CFG_REC_LOCK)` at GC:1000, GS:20 | No record lock; the override is combinational (`g_ovr_now`, AB:1910-1918) |
| `GATED_ROW` | 0 | `.GATED_ROW(CFG_GATED_ROW)` at GC:1001, GS:21 | Records' `gated` bit not read |
| `DUAL_ISSUE` | 1 | test form: core parameter `DUAL_ISSUE` = `CFG_DUAL_ISSUE` (GC:88, GS:23), bound `.DUAL_ISSUE(DUAL_ISSUE)` at GC:1003 | Row lane built |
| `FAST_RD_RELEASE` | 1 | `.FAST_RD_RELEASE(CFG_FAST_RD_RELEASE)` at GC:1004, GS:24 | Build the zero-delay release while no write is in the line |
| `FAST_REARM_SPAN` | 1 | test form: core parameter `FAST_REARM_SPAN` = `CFG_FAST_REARM_SPAN` (GC:80, GS:25), bound `.FAST_REARM_SPAN(FAST_REARM_SPAN)` at GC:1005 | Build the span re-arm of the fast release |
| `CLOSE_ON_DRAIN` | 1 | `.CLOSE_ON_DRAIN(CFG_CLOSE_ON_DRAIN)` at GC:1007, GS:27 | Exact close-on-drain auto-precharge (AB:80-81, AB:2217) |
| `BANK_AP_DRAIN_ARMED` | 0 | `.BANK_AP_DRAIN_ARMED(CFG_BANK_AP_DRAIN_ARMED)` at GC:1008, GS:28 | No predictor-armed AP under the runtime policy. Equal to the plane's default (SP:68) |
| `BANK_DRAIN_CLOSE_ARMED` | 0 | `.BANK_DRAIN_CLOSE_ARMED(CFG_BANK_DRAIN_CLOSE_ARMED)` at GC:1009, GS:29 | Close-on-drain in mode 0 is not gated by the predictor. Equal to the plane's default (SP:69) |
| `BANK_AP_SIBLING_HOLD` | 1 | `.BANK_AP_SIBLING_HOLD(CFG_BANK_AP_SIBLING_HOLD)` at GC:1010, GS:30 | The close-page sibling hold is built: a close-page AP is withheld while a same-row entry is live behind the column in its own queue or at the other direction's head (AB:187-194, AB:601, AB:2204-2205, AB:2210, AB:2216). 1 since 2026-12-28, granite's value; the plane's default 0 (SP:70) up to the build of 2026-12-27 |
| `BANK_ROW_FIRE_STALE` | 0 | `.BANK_ROW_FIRE_STALE(CFG_BANK_ROW_FIRE_STALE)` at GC:1011, GS:31 | Main-lane row command not held stale the extra cycle. Equal to the plane's default (SP:71) |
| `LANE_AGED` | 0 | `.LANE_AGED(CFG_LANE_AGED)` at GC:1012, GS:32 | The row lane's tie-break ignores the store's age (section "Order across bank queues") |
| `PRE_COURTESY_AGED` | 0 | `.PRE_COURTESY_AGED(CFG_PRE_COURTESY_AGED)` at GC:1013, GS:33 | An aged candidate does not lift the precharge courtesy |
| `RESTART_QUIESCE` | 1 | `.RESTART_QUIESCE(CFG_RESTART_QUIESCE)` at GC:1014, GS:34; one of the two settings that differ from granite's (the other is `NUM_ENTRIES`) | While `init_done_i` is low the core closes every open bank with a PRE (AB:117-130, AB:1770-1777). Needs external init and one rank, which gabbro has (SP:528-531) |
| `HAS_RD_PRIO` | 1 | `.HAS_RD_PRIO(CFG_HAS_RD_PRIO)` at GC:1016, GS:36 | Build the read-priority direction mode; selected at run time by `SCHED_POLICY.dir_mode` (AB:2346-2375) |
| `RD_PRIO_EN` | 0 | `.RD_PRIO_EN(CFG_RD_PRIO_EN)` at GC:1017, GS:37 | Reset of the knob latch's read-priority enable. Read only with the knob latch, which gabbro does not build (SP:159-165); the run-time value is `sched_rd_prio_en_i` |
| `WR_STARVE` | 512 | `.WR_STARVE(CFG_WR_STARVE)` at GC:1018, GS:38 | Reset of the knob latch's write starvation bound; read only with the knob latch. The run-time value is `sched_wr_starve_i` |
| `WR_BURST` | 128 | `.WR_BURST(CFG_WR_BURST)` at GC:1019, GS:39 | Reset of the knob latch's write hold cap; read only with the knob latch. The run-time value is `sched_wr_burst_i` |
| `DIR_OWNS_ROWS` | 1 | `.DIR_OWNS_ROWS(CFG_DIR_OWNS_ROWS)` at GC:1020, GS:40 | The direction holding the bus may close the other direction's row until the batch cap (AB:222-245, AB:947) |
| `DIR_HOLD_IDLE` | 8 | `.DIR_HOLD_IDLE(CFG_DIR_HOLD_IDLE)` at GC:1021, GS:41 | Direction register holds up to 8 idle cycles while it has a queued head (AB:1324) |
| `DIR_ADAPT` | 0 | `.DIR_ADAPT(CFG_DIR_ADAPT)` at GC:1022, GS:42 | No adaptive switch; the `dir_*` thresholds are unread (AB:2475-2481). Equal to the plane's default (SP:203) |
| `HAS_STREAK_CAP` | 0 | `.HAS_STREAK_CAP(CFG_HAS_STREAK_CAP)` at GC:1024, GS:48 | No row-hit streak cap; records pass straight through (SP:1550-1567) |
| `STREAK_COL_N` | 2048 | `.STREAK_COL_N(CFG_STREAK_COL_N)` at GC:1025, GS:49 | Column backstop of the streak cap, which is not built; inert |
| `HAS_PAGE_POLICY` | 1 | test form: core parameter `HAS_PAGE_POLICY` = `CFG_HAS_PAGE_POLICY` (GC:107, GS:53), bound `.HAS_PAGE_POLICY(HAS_PAGE_POLICY)` at GC:1027 | Build `mc_page_policy` (SP:876-931) |
| `PP_TIMEOUT_CLOSE` | 1 | test form: core parameter `PP_TIMEOUT_CLOSE` = `CFG_PP_TIMEOUT_CLOSE` (GC:118, GS:54), bound `.PP_TIMEOUT_CLOSE(PP_TIMEOUT_CLOSE)` at GC:1028 | Page policy idle-timeout close built (SP:882) |
| `PP_TELEMETRY` | 0 | `.PP_TELEMETRY(CFG_PP_TELEMETRY)` at GC:1029, GS:55 | Page-policy stat counters not built; gabbro wires no `*_STATS` CSRs |
| `PP_OPEN_DRAIN_ARM` | 0 | `.PP_OPEN_DRAIN_ARM(CFG_PP_OPEN_DRAIN_ARM)` at GC:1030, GS:56 | The drain-close predictor arms in the timer modes only. Equal to the plane's default (SP:107) |
| `DEMAND_PIPE` | 0 | `.DEMAND_PIPE(CFG_DEMAND_PIPE)` at GC:1031, GS:57 | FR-FCFS demand vector only; inert. Equal to the plane's default (SP:228) |
| `BANK_TW` | 5 | test form: core parameter `BANK_TW` = `CFG_BANK_TW` (GC:121, GS:59), bound `.BANK_TW(BANK_TW)` at GC:1033 | Per-bank timer width; a CSR value above 31 arms the out-of-range guard (SP:979) |
| `BANK_EVT_REG` | 1 | test form: core parameter `BANK_EVT_REG` = `CFG_BANK_EVT_REG` (GC:122, GS:60), bound `.BANK_EVT_REG(BANK_EVT_REG)` at GC:1034 | Bank timer counters load one register after the fire strobe (SP:980) |
| `HAS_STALL_STATS` | 0 | `.HAS_STALL_STATS(CFG_HAS_STALL_STATS)` at GC:1035, GS:61 | The core's eight stall counters read 0 (AB:2808-2825) |
| `RUNTIME_POLICY_KNOBS` | 0 | `.RUNTIME_POLICY_KNOBS(CFG_RUNTIME_POLICY_KNOBS)` at GC:1037, GS:63 | Policy knobs are the parameters; `knobs_i` unread (SP:1199-1205) |
| `RUNTIME_PICK_MODES`, `PREPICK_AP_LAST`, `AP_NEXT_ROW_EARLY`, `AP_GUARD_SAME_ROW`, `PRE_EARLY`, `AP_ON_CONFLICT`, `FR_AP_DRAIN_OPEN`, `FR_ANRE_LANE`, `FR_REF_EARLY`, `FR_PRE_HOLD_HIT`, `FR_FAST_CLASSIFY`, `FR_RD_PRIO`, `FR_WR_STARVE`, `FR_WR_BURST`, `FR_DIR_IDLE`, `ROW_HIT_HELD` | granite's values (Table 8.2c of the common-ip MAS) | each `.X(CFG_X)` at GC:1039-1054, GS:65-80 | The 16 settings of the per-entry (FR-FCFS) pick core, which gabbro does not build: inert. `mc_row_hit_track` is not built (it is FR-FCFS only, SP:622). The `FR_*` values also seed the knob latch, which gabbro does not build |

: Table 9.1: Parameters gabbro_core binds on `u_sched_plane`

The parameters gabbro does not bind take the plane's defaults; none of
them is a policy parameter. The effect column describes what that default
means for gabbro. Since MC-063 every policy parameter is bound from the
settings file and is in Table 9.1, including those that sit at the plane's
default value.

| Parameter | Default | Default at | Effect in gabbro |
|---|---|---|---|
| `CMD_HISTORY_EN`, `HIST_T_*` | 0, 0..8 | SP:37-45 | No history checker (SP:2040) |
| `NUM_BG` | 1 | SP:47 | No bank-group L/S pairs (SP:1023) |
| `CMD_FIFO_DEPTH` | 16 | SP:53 | Depth of the command FIFO in `mc_cmd_release` |
| `REF_HAS_POSTPONE`, `REF_HAS_PULLIN`, `REF_HAS_REFPB`, `REF_HAS_DRAIN_BURST` | 1 | SP:231-234 | Inert: they parameterize the plane's own refresh controller, which `HAS_REFRESH_CTRL = 0` does not build (SP:824-830) |

: Table 9.2: Plane parameters gabbro leaves at their defaults

The plane inputs that `gabbro_core` leaves unconnected take their declared
defaults: `restart_quiesce_en_i` = 1 (SP:258), so the restart quiesce is
always enabled when built; `knobs_i` = 0 (SP:254), unread because the knob latch is not built; `fair_en_i` = 0 and
`fair_cap_i` = 0, both following `REC_LOCK` = 0 (SP:261-262); the push-id,
push-bank and push-row inputs, the CAM-lookup records, the slot extras and
`ins_hold_i`, all 0 (SP:263-264, SP:427-469); and `rd_sch_old_i` / `wr_sch_old_i`, all ones
(SP:421-422). The adaptive-direction inputs `dir_adapt_en_i`, `dir_wr_hi_i`,
`dir_wr_lo_i`, `dir_idle_i` and `dir_starve_i` are connected since
2026-12-28, to `CFG_DIR_ADAPT` and the four `CFG_DIR_*` thresholds, all 0
(GC:1061-1066, GS:42-46); the plane does not read them while `DIR_ADAPT`
is 0.

`FIXED_TIMINGS`, `HEAD2_EN`, `STORE_BACKEND` and `HAS_AGE` are
`gabbro_core` parameters, not plane parameters. `FIXED_TIMINGS` (GC:154,
default 0) selects what the plane's `t_*_i` inputs carry (section "JEDEC
timing enforcement"). `HEAD2_EN` (GC:98, default 1) is a FIFO-store
parameter: with it at 1 the store presents a real `head2` record, which the
pop shadow reads. `HAS_AGE` (GC:112, default 1) builds the store's pool
age, whose flag the pick reads as its tie-break.

## Child instances

### Hierarchy

Table 9.3 lists every instance inside `u_sched_plane` at gabbro's
parameters, down to the leaf modules. Paths are relative to
`u_core.u_sched_plane`.

| Instance path | Module | File | Built in gabbro |
|---|---|---|---|
| `g_hit_track.u_hit_track` | `mc_row_hit_track` | `common-ip/rtl/fub/mc_row_hit_track.sv` | No: needs `ROW_HIT_HELD` and FR-FCFS (SP:622-624) |
| `g_init.u_init` | `mc_xddr2_init_sequencer` | `common-ip/rtl/fub/mc_xddr2_init_sequencer.sv` | No: `HAS_INIT_SEQUENCER = 0` (SP:735). gabbro's sequencer is `u_core.u_init`, Chapter 10 |
| `g_mode_reg.u_mode_reg` | `mc_xddr2_mode_register` | `common-ip/rtl/fub/mc_xddr2_mode_register.sv` | No: `HAS_MODE_REGISTER = 0` (SP:793). gabbro's shadow is `u_core.u_mode_reg`, Chapter 10 |
| `g_refresh.u_refresh` | `mc_xddr2_refresh_ctrl` | `common-ip/rtl/fub/mc_xddr2_refresh_ctrl.sv` | No: `HAS_REFRESH_CTRL = 0` (SP:824). gabbro's controller is `u_core.u_refresh`, Chapter 11 |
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

: Table 9.3: Every instance in gabbro's scheduler plane

`mc_cmd_arb_bank`, `mc_row_lane`, `mc_bank_timer`, `mc_global_timers`,
`mc_page_policy`, `counter_bin` and `fifo_control` have no child instances.
The plane also contains logic that is not a child module: the demand
vector (SP:663-671), the external-init and external-refresh pass-throughs
(SP:776-789, SP:864-872), the `rd_ret_busy_i` synchronizer (SP:1085-1096),
the knob-latch tie-off (SP:1199-1205), the streak-cap pass-through
(SP:1550-1567), the command-word pack (SP:1918-1950) and the output unpack
and event taps (SP:2002-2037).

### `mc_cmd_arb_bank`, the pick core

### Figure 9.2: gabbro mc_cmd_arb_bank, stages 1 and 2: candidate per pair, decode to a registered request, class select and round-robin, the winner register

![gabbro mc_cmd_arb_bank, stages 1 and 2: candidate per pair, decode to a registered request, class select and round-robin, the winner register](../assets/graphviz/11_gabbro_sched_arb_pick.png)

**Source:** [11_gabbro_sched_arb_pick.dot](../assets/graphviz/11_gabbro_sched_arb_pick.dot)

The centre column runs top to bottom through the first two stages of the pick. The store's head and head2 records arrive for 16 pairs (8 banks, read and write). One candidate is chosen per pair: head, or head2 while the pop shadow says the head's column fired last cycle. The decode turns each candidate into a registered request with a class (`r_req`, `r_cls`, `r_is_col`, `r_aged`), using the bank timers' lookahead readiness. The request sets are then formed combinationally and the class-select trapezium picks one pair: class order first, then the aged pairs, then round-robin from the rotor. The winner is loaded into the winner register, or replaced by the short-hop speculation of its own next command.

The left column holds the registers the fire stage feeds back: the pop shadow, the stale mask, the next-op hint, the rotor and the last-was-row bit. The right column is sideband into the pick: the store's sink room, the direction register (Figure 9.11) and the row lane (Figure 9.3). The bar at the bottom is the hand-off to the fire stage of the same module (Figure 9.10). There are two registered boundaries inside these stages: the decode register and the winner register.

What it does in gabbro: each cycle it classifies the candidate of each of
the 16 (bank, direction) pairs as COL, PRE or ACT. It picks one winner with
a round-robin search and class alternation, under the direction register.
It fires the winner when the live timers allow, or fires a maintenance
override in its place (AB:14-53). On a column fire it tells the store to
commit (writes) or issue (reads) the record's slot (AB:2255-2258). The full
mechanism is in common MAS chapter 4.

Instance: `g_bank_pick.u_bank_pick` (SP:1570-1598). Parameters as gabbro
builds it: `NUM_RANKS` 1, `NUM_BANKS` 8, `ROW_WIDTH` 15, `COL_WIDTH` 10,
`NUM_ENTRIES` 16, `HAS_ZQ` 1, `AP_DRAIN_ARMED` 0, `DRAIN_CLOSE_ARMED` 0,
`AP_SIBLING_HOLD` 1, `ROW_FIRE_STALE` 0, `CLOSE_ON_DRAIN` 1,
`MAINT_EXTRA_WIDTH` 1, `LA` 2 (`BANK_LA_EFF`, SP:972), `HAS_STALL_STATS` 0,
`DIR_OWNS_ROWS` 1, `DIR_HOLD_IDLE` 8, `HAS_RD_PRIO` 1, `DUAL_ISSUE` 1,
`RESTART_QUIESCE` 1, `RUNTIME_POLICY_KNOBS` 0, `EXACT_REC` 0, `CAM_LOOKUP`
'0, `DIR_ADAPT` 0, `REC_LOCK` 0, `GATED_ROW` 0, `LANE_AGED` 0,
`PRE_COURTESY_AGED` 0 (SP:1571-1597). `REF_WAIT_RD_RETURN` is not passed
and stays 0 (AB:213).

Generate branches at these values: `g_no_rec_x` (AB:731-737), `g_zq`
(AB:866-878), `g_lane2_pick` / `g_lane2` / `g_lane2_out` (AB:1644, AB:2106,
AB:2180), `g_ovr_now` (AB:1910-1918), `g_rd_prio` (AB:2346),
`g_no_dir_adapt` (AB:2475), `g_no_rec_lock` (AB:2656) and
`g_no_stall_stats` (AB:2825).

Inputs from CSRs (through the plane): `page_policy_i`, `dual_issue_en_i`
(already gated by GC:518-521), the page policy's outputs, the timing CSRs
`t_rfc_i`, `t_ccd_i`, `t_rcd_i`, `t_rp_i`, `t_wr_i`, `t_rtp_i` and
`t_zqcs_i`, `sched_wr_batch_max_i` as `dir_batch_max_i`, and
`sched_rd_prio_en_i`, `sched_wr_starve_i` and `sched_wr_burst_i`
(SP:1601-1701). With `RUNTIME_POLICY_KNOBS = 0` the last three pass
straight through (SP:1200-1202). `t_rfc_pb_i` is 0 in gabbro (GC:1115):
there is no per-bank refresh on DDR3. The `dir_t_rtw_i` and `dir_t_wtr_i`
ports are wired to `t_rtw_i` and `t_wtr_i` (SP:1625-1626), but only
`DIR_ADAPT` reads them, so they are inert in gabbro. `rd_ret_busy_i`
arrives through the plane's two-flop synchronizer (SP:1085-1096,
SP:1657); the core reads it only under `REF_WAIT_RD_RETURN`, which is 0
(AB:1729), so in gabbro it gates nothing (GP:74-76).

### `mc_row_lane`, the DUAL_ISSUE row lane

### Figure 9.3: Row lane: one demand ACT or PRE to another bank, picked from the registered requests, held in the lane register and fired only beside a main-lane column

![Row lane: one demand ACT or PRE to another bank, picked from the registered requests, held in the lane register and fired only beside a main-lane column](../../shared_mas/assets/graphviz/sched_row_lane.png)

**Source:** [sched_row_lane.dot](../../shared_mas/assets/graphviz/sched_row_lane.dot)

The figure is the same for gabbro and granite. Read it top to bottom. The inputs are the pick core's registered requests, split into pending columns and row requests, and the direction register. A bank with a column pending in either direction is masked out. The rideable ACT set and PRE set are formed, ACT is preferred over PRE, and the trapezium picks one pair round-robin from the main select's rotor.

The pick is held in the lane register, the one registered boundary. Below it the live gate fires the held ACT or PRE only in a cycle where a main-lane column fires, to a bank other than the main winner's, with the bank's live timers and the global tFAW and tRRD windows open. The lane's command leaves on the bar in the same cycle as the main fire. The dashed edges on the right go back to the main select: `ride_any` keeps it on columns while a row can ride, and the picked pair is stale-masked out of the main pick.

What it does in gabbro: from the core's registered requests it picks one
demand ACT or PRE whose bank has no column pending. ACT goes before PRE,
then the rotor (the age tie-break is tied off in gabbro, `LANE_AGED = 0`,
AB:1277). It holds the pick in a register and fires it beside a main-lane
column fire, never to the main winner's bank
(`common-ip/rtl/fub/mc_row_lane.sv:14-31`, AB:2096-2105). The lane's ACT row
comes from the same slot lookup as the main lane's (AB:2179-2186). The
lane's fire feeds the bank timers' second event set (SP:1000-1003) and the
global timers' ACT strobe (SP:1055-1056). On the DFI side the lane's
command is placed on `DFI_PHASE.row_phase` by the DFI 3.1 plane's second
formatter (GC:28-30, Chapter 13).

Instance: `g_bank_pick.u_bank_pick.g_lane2.u_row_lane` (AB:2107-2146).
Parameters: `NUM_BANKS` 8, `ACT_SAME_DIR` 0 (AB:2109), so an ACT may be in
either direction (`common-ip/rtl/fub/mc_row_lane.sv:40-48`). Its runtime
enable is `w_dual = DUAL_ISSUE && dual_issue_en_i` (AB:1055). The PRE rides
only in the direction that holds the bus (`ride_wr_i = r_dir`, AB:2117).
CSR inputs: `SCHED_POLICY.dual_issue` (reset 1) together with the
`DFI_PHASE` gate in `gabbro_core` (GC:518-521, GT:785-788).

### `mc_bank_timers` and `mc_bank_timer`

### Figure 9.4: gabbro bank timers, block level: eight per-bank timers, the shared load values and the out-of-range guard

![gabbro bank timers, block level: eight per-bank timers, the shared load values and the out-of-range guard](../assets/graphviz/14_gabbro_sched_bank_timers.png)

**Source:** [14_gabbro_sched_bank_timers.dot](../assets/graphviz/14_gabbro_sched_bank_timers.dot)

Three columns. On the left the eight bank-timing CSRs are saturated to 5 bits and registered once as shared load values and compares. In the centre the main-lane fire and the row-lane fire are decoded to per-bank set strobes and drive the eight `mc_bank_timer` instances (Figure 9.5). On the right is the out-of-range guard: if a CSR is above 31 it holds every bank not-ready after each fire. The outputs, live and two cycles early, leave on the bar through the guard gate, and the row image leaves beside them. The fire inputs are combinational from the pick; the timers are the registered boundary.

### Figure 9.5: gabbro bank timer, one of eight: row image, five countdowns, auto-precharge self-close, live and lookahead readiness

![gabbro bank timer, one of eight: row image, five countdowns, auto-precharge self-close, live and lookahead readiness](../assets/graphviz/14b_gabbro_sched_bank_timer_one.png)

**Source:** [14b_gabbro_sched_bank_timer_one.dot](../assets/graphviz/14b_gabbro_sched_bank_timer_one.dot)

The centre column is the timing path of one bank. The set strobes are registered once (`SET_LAG` 1), so the five countdowns load one cycle after the fire with values already reduced to match. The flag registers (`ZF_REG` 1) are loaded from each counter's next value, and the pending-load resolve covers the one cycle in which a lagged load has not yet reached the counter. The readiness logic at the bottom combines the flags with the bank state.

The left block is the bank state, which the live strobes update in the fire cycle itself: the open row, and the auto-precharge pending bit that closes the row and loads tRP when the preblk and tRAS counts reach zero. The row image leaves down the left edge.

What it does in gabbro: one `mc_bank_timer` per bank keeps the bank's open
row and its tRCD, tRAS, tRC, tRP and tRTP/tWR (preblk) countdown timers.
It also keeps the auto-precharge pending bit, which closes the row
internally and loads the AP-path tRP (mc_bank_timer.sv:19-28,
mc_bank_timer.sv:229). It drives `safe_act`, `safe_rd/wr` and `safe_pre`
live (mc_bank_timer.sv:330-335), plus a lookahead twin for each, `LA`
cycles early (mc_bank_timer.sv:424-427). The core reads the lookahead at
decode and the live bits at fire (AB:925-972, AB:1998-2006).

The row image these timers keep is also gabbro's quiesce evidence:
`bank_row_active_o` leaves the plane (SP:2017, GC:1222) and
`gabbro_core` holds the init sequencer's RESET# until no bank is open in
it (GC:849-850).

Instance: `u_bank_timers` (SP:973-1021). Parameters: `NUM_RANKS` 1,
`NUM_BANKS` 8, `ROW_WIDTH` 15, `BANK_LA` 2, `BANK_LA_AP` 1 (BANK_PICK,
SP:978), `TW` 5, `EVT_REG` 1. Each `u_bt` therefore builds `SET_LAG = 1` and
`ZF_REG = 1` (mc_bank_timers.sv:186-187). `TW = 5 < 8` builds `g_ovf_guard`.
If any of the eight bank-timing CSRs exceeds 31, the guard holds every bank
not-ready for twice the largest value after each command
(mc_bank_timers.sv:263-326). A large CSR is therefore enforced long, never
short. gabbro's reset values and `T_*` constants are all at most 6 for
these eight timings (Table 9.6), inside the 5-bit range (GC:119-121).

CSR inputs: `t_rcd_i`, `t_rp_i`, `t_ras_i`, `t_rc_i`, `t_wr_i`, `t_rtp_i`,
`t_rp_ap_rd_i` and `t_rp_ap_wr_i` (SP:984-991). Events come from the core's
`evt_*` strobes (SP:992-999) and the row lane's `a2_*` (SP:1000-1003).

### `mc_global_timers`

### Figure 9.6: Scheduler plane global timers: tFAW, tRRD, tWTR, tRTW and tCCD across all eight banks

![Scheduler plane global timers: tFAW, tRRD, tWTR, tRTW and tCCD across all eight banks](../../shared_mas/assets/graphviz/sched_global_timers.png)

**Source:** [sched_global_timers.dot](../../shared_mas/assets/graphviz/sched_global_timers.dot)

The figure is the same for granite, gabbro and pumice. Each column is one window: the fire strobe that starts it at the top, the countdown (four slots for tFAW), then the registered `ok` output that the pick's fire stage reads. An ACT from either lane starts tFAW and tRRD; a write column starts tWTR; a read column starts tRTW; either column starts tCCD. The tCCD output ends at a dashed note because nothing reads it in this build.

What it does in gabbro: the cross-bank windows. tFAW is a four-slot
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
tCCD with its own forward counter (section "JEDEC timing enforcement"). CSR
inputs: `t_faw_i`, `t_rrd_i`, `t_wtr_i`, `t_rtw_i` and `t_ccd_i`
(SP:1045-1049). The four L/S pair inputs are tied to 0 by `gabbro_core`
(GC:1101-1104).

### `mc_page_policy`

### Figure 9.7: Page policy in gabbro: the row predictor, the per-bank idle timers and the timeout-close scan, with the policy-mode decode

![Page policy in gabbro: the row predictor, the per-bank idle timers and the timeout-close scan, with the policy-mode decode](../assets/graphviz/15_gabbro_sched_page_policy.png)

**Source:** [15_gabbro_sched_page_policy.dot](../assets/graphviz/15_gabbro_sched_page_policy.dot)

Three independent columns share the bar at the bottom. On the left is the close-on-drain predictor: the fired command is registered once (`PRED_CMD_REG` 1), updates the per-bank predictor state and produces the registered `drain_close_ok_o`. In the centre are the eight idle timers and the timeout scan, a lowest-bank pick over the expired banks, whose request and bank are registered. On the right the mode decode is combinational from `PAGE_POLICY_CFG.policy_mode`; the table beside it lists the outputs per mode.

The two halves see the fired command at different times. The predictor reads the registered copy, one cycle after the fire. The idle timers reload from the live fire, in the fire cycle. Two lines cross others in this figure: the live "any command to the bank" lane crosses the open-row lane on its way to the idle timers, and the mode decode's timeout-on line crosses the demand veto.

What it does in gabbro: it decodes `PAGE_POLICY_CFG.policy_mode` into the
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

: Table 9.4: Page-policy outputs per mode (mc_page_policy.sv:196-236, mc_page_policy.sv:271-297)

Instance: `g_page_policy.u_page_policy` (SP:878-931). Parameters:
`NUM_RANKS` 1, `NUM_BANKS` 8, `ROW_WIDTH` 15, `HAS_TIMEOUT_CLOSE` 1,
`HAS_TELEMETRY` 0, `OPEN_DRAIN_ARM` 0, `RUNTIME_OPEN_DRAIN_ARM` 0 and
`PRED_CMD_REG` 1 (BANK_PICK, SP:889). `DRAIN_ARM_MAX_COLS` stays at 8
(mc_page_policy.sv:61). It watches the fire-side command stream
(`a_cmd_valid && a_cmd_ready`) and the row lane (SP:903-912). The two
halves of the block see that stream at different times. With
`PRED_CMD_REG = 1` the predictor reads a registered copy, `r_pc_*` and
`r_pc2_*`, one cycle after the fire (mc_page_policy.sv:312-354). The idle
timers and the timeout-close request read the live inputs in the fire
cycle (mc_page_policy.sv:302-303, mc_page_policy.sv:565-571). CSR inputs:
`policy_mode_i` = `PAGE_POLICY_CFG.policy_mode` and `tr_init_i` =
`PAGE_TIMEOUT_CFG.tr_init` (GT:714-715). Its `stat_*` outputs read 0 and
are left open (GC:1080-1087). The plane's external page-policy inputs
(`ap_mode_en_i`, `ap_close_i`, `timeout_pre_req_i`, `timeout_pre_bank_i`)
are for a build without the policy block and are tied 0 (GC:1143-1146).

### `mc_cmd_release` and its FIFO

### Figure 9.8: Command release line in gabbro: the 57-bit command word, the 16-entry in-order FIFO and the token delay that releases each command 7 cycles after the pick

![Command release line in gabbro: the 57-bit command word, the 16-entry in-order FIFO and the token delay that releases each command 7 cycles after the pick](../assets/graphviz/16_gabbro_sched_cmd_release.png)

**Source:** [16_gabbro_sched_cmd_release.dot](../assets/graphviz/16_gabbro_sched_cmd_release.dot)

The left column is the command itself: the pick's fire, the 57-bit word packed in the plane (the table gives each field's bits), the command FIFO, the unpack of the head word, and the bar to the DFI 3.1 plane. The right side is the release control. Each accepted push that is not fast puts a token into the 7-stage delay line; a token leaving the line increments the matured-token count; the release gate shows the FIFO head as valid only while a token is available, and a pop spends one. A fast push (Figure 9.9) matures its token in the push cycle.

The FIFO is the registered boundary: the push side is combinational from the pick's fire and `push_ready` returns to it, and the head word is read combinationally from the FIFO's memory array. The fast-release tap (the head op going to the fast-release block) crosses the dashed pop and head-valid lines and the token-out line.

### Figure 9.9: Fast read release in gabbro: a push skips the delay once every spacing started by an earlier command has run out

![Fast read release in gabbro: a push skips the delay once every spacing started by an earlier command has run out](../assets/graphviz/16b_gabbro_sched_cmd_release_fast.png)

**Source:** [16b_gabbro_sched_cmd_release_fast.dot](../assets/graphviz/16b_gabbro_sched_cmd_release_fast.dot)

Read it left to right, then down to the bar. On the left a serial scan visits one timing CSR per cycle and keeps the largest; from it and the CSRs the per-op span registers hold the longest spacing a command of each op starts. When a command pops, its span is selected by its op and loaded into the span wait counter, which counts down and keeps the larger of its value and each new span. `w_arm` is true when that counter is at zero, nothing popped last cycle, the FIFO and the delay line are empty and init is done. It sets `r_fast`; a write push clears it and is never fast itself.

Two blocks are dashed because gabbro builds them and does not use them out of reset: the idle-run rule (not selected while `SCHED_POLICY.fast_rearm_span` is at its reset 1) and the hold tail (never loaded, because `hold_i` is tied 0).

What it does in gabbro: this is the in-order command FIFO between the pick
and the DFI command path. It holds each command `CMD_DELAY` cycles so a
write's data reaches the DFI first, using a token per command
(mc_cmd_release.sv:84-108). `FAST_RD_RELEASE` lets commands bypass the
delay while no write is in the line (mc_cmd_release.sv:89-104). The module
holds two rules for entering that mode; `SCHED_POLICY.fast_rearm_span`
selects between them and resets to the span rule. The rule gabbro runs out
of reset is the span re-arm (`FAST_REARM_SPAN = 1`, `g_span`): the
bypass is armed once every spacing started by a command that has already
popped has run out, the FIFO and the delay line are empty and nothing
popped in the previous cycle (mc_cmd_release.sv:236,
mc_cmd_release.sv:302-304, GP:78-83). A serial scan over the timing CSRs
keeps the largest programmed spacing, and the per-op span registers are
built from it (mc_cmd_release.sv:128-160). The other rule, the idle run
(the line empty for `CMD_DELAY` plus the largest spacing), is built and
is selected only when software clears `SCHED_POLICY.fast_rearm_span`:
`fast_rearm_span_i` is the register field (GT:790, GC:273, GC:1068), reset
1 = `CFG_FAST_REARM_SPAN`, so out of reset `w_span_sel` is 1 and the set
term of `r_fast` takes `w_arm` only
(mc_cmd_release.sv:198, mc_cmd_release.sv:302, GC:1068). Its counters
`r_idle` and `r_smax` still run (mc_cmd_release.sv:185-188). A write push
clears the mode and is never fast itself (mc_cmd_release.sv:182). A ZQCS contributes its own span,
tZQCS (mc_cmd_release.sv:263, mc_cmd_release.sv:280). `hold_i` is the
plane's `maint_hold_i`, tied 0 in gabbro (SP:1992, GC:1221), so the hold
tail `r_hold_tail` never loads (mc_cmd_release.sv:174-181).

Instance: `u_cmd_release` (SP:1968-2000). Parameters: `CMD_W` = 57 at the
board geometry, `CMD_FIFO_DEPTH` 16, `CMD_DELAY` = `CMD_DELAY_EFF` = 7,
`FAST_RD_RELEASE` 1, `FAST_REARM_SPAN` 1. `CMD_W` is the 5-bit op + RKW 1 +
BKW 3 + BGW 1 + row 15 + col 10 + AP 1 + extra 1 = 37 bits, plus the row
lane's act, pre, bank and row = 20 bits (SP:1925-1927,
`common-ip/rtl/includes/mc_common_pkg.sv:59-78`). Branches built:
`g_cmd_delay`, `g_fast`, `g_span` and `g_tok_bal`
(mc_cmd_release.sv:108, mc_cmd_release.sv:128, mc_cmd_release.sv:236,
mc_cmd_release.sv:344).

Leaves: `u_cmd_fifo`, a `gaxi_fifo_sync` with `DATA_WIDTH` = `CMD_W` and
`DEPTH` 16 (mc_cmd_release.sv:72). `MEM_STYLE` and `REGISTERED` stay at
their defaults (FIFO_AUTO, 0), so the FIFO builds `gen_auto` / `g_mux`, a
memory array with a combinational read, mapped to distributed RAM on the
board (Table 9.8) (`rtl/amba/gaxi/gaxi_fifo_sync.sv:27-30`,
`rtl/amba/gaxi/gaxi_fifo_sync.sv:194-214`). Inside it are two `counter_bin`
pointers and one `fifo_control`.

CSR inputs: `fast_rd_en_i` is `SCHED_POLICY.fast_rd_release` and
`fast_rearm_span_i` is `SCHED_POLICY.fast_rearm_span` (GT:789-790,
GC:272-273, GC:1067-1068), both reset 1, the values the core tied them to
before MC-063. Clearing `fast_rd_release` returns every command to the
uniform `CMD_DELAY`. The scan and the span rule read the timing CSRs
(SP:1993-1999). `t_rfc_pb_i` is 0 (GC:1115); `t_zqcs_i` is
`ZQ_CFG.t_zqcs` (GC:1238, GT:800).

### Children gabbro does not build

- `mc_cmd_arb_frfcfs` (SP:1747): the research FR-FCFS core. It is not built
  because `SCHED_CORE` is BANK_PICK. Its parameters (`PRE_EARLY` ..
  `FR_FAST_CLASSIFY`, `ROW_HIT_HELD`, `RUNTIME_PICK_MODES`) are inert in
  gabbro.
- `mc_row_hit_track` (SP:625): FR-FCFS only (SP:622).
- `mc_xddr2_init_sequencer` (SP:736), `mc_xddr2_mode_register` (SP:794) and
  `mc_xddr2_refresh_ctrl` (SP:825): the plane's internal children are the
  DDR2 blocks. gabbro builds the DDR3 blocks outside the plane instead
  (GC:857-973) and uses the plane's external ports.
- `mc_sched_blk_mask` (SP:1539): needs `HAS_STREAK_CAP`.
- `mc_cmd_history_checker` (SP:2041): needs `HAS_CMD_HISTORY` and
  `CMD_HISTORY_EN`.
- The knob latch `g_knob_latch` (SP:1134): needs `RUNTIME_POLICY_KNOBS`.

## Ports as gabbro wires them

Table 9.5 groups the plane's ports by what `gabbro_core` connects them to.

| Group | Plane ports | Connected to (GC line) |
|---|---|---|
| Clock, reset | `aclk`, `aresetn` | The core's `aclk` / `aresetn` (GC:1057-1058) |
| Policy configuration | `page_policy_i`, `page_mode_i`, `page_tr_init_i`, `sched_*_i` | Core inputs, driven by `gabbro_csr` in the top (GC:1059-1071, GC:1187-1198) |
| Row-lane enable | `dual_issue_en_i` | `w_dual_en` (GC:1060, GC:518-521) |
| Adaptive direction switch | `dir_adapt_en_i`, `dir_wr_hi_i`, `dir_wr_lo_i`, `dir_idle_i`, `dir_starve_i` | The settings file's `CFG_DIR_ADAPT` and `CFG_DIR_WR_HI` / `_WR_LO` / `_IDLE` / `_STARVE`, all 0 (GC:1061-1066); unread, `DIR_ADAPT` is 0 |
| Fast release selects | `fast_rd_en_i`, `fast_rearm_span_i` | Core inputs, driven by `SCHED_POLICY.fast_rd_release` and `fast_rearm_span` in the top; both reset 1 (GC:1067-1068, GC:272-273, GT:789-790) |
| Memory type | `memtype_i` | Constant `MEMTYPE_DDR3` (GC:397, GC:1069). The plane reads it only to enable REFpb for LPDDR2 (SP:600), so it has no effect here |
| JEDEC timings | `t_rcd_i` .. `t_ccd_i`, `t_rfc_i` | The `FIXED_TIMINGS` mux outputs (GC:1088-1100, GC:1109); the bank-group pairs `t_ccd_l/s_i`, `t_rrd_l/s_i` are 0 (GC:1101-1104) |
| Internal-refresh configuration | `t_refi_i`, `refi_reload_i`, `refresh_burst_i`, `ref_postpone_i`, `ref_pullin_i`, `ref_mode_i`, `ref_trefi_pb_i`, `ref_trfc_pb_i` | Wired or tied 0 (GC:1107-1115); unread except `ref_trfc_pb_i`, which is 0 (SP:870-872, SP:1656) |
| Internal-init configuration | `t_init_wait_i`, `t_dll_wait_i`, `t_mrd_wait_i`, `t_rp_wait_i`, `t_rfc_wait_i`, `mr0_i`..`mr3_i`, `init_restart_i`, `dfi_init_complete_i` | Wired or tied 0 (GC:1117-1128); unread (SP:786-788). The plane's `dfi_init_start_o`, `init_done_o`, `cl_o`, `cwl_o`, `bl_o` are open (GC:1127-1132) |
| External init | `init_done_i`, `init_cmd_valid_i`, `init_cmd_op_i`, `init_cmd_bank_i`, `init_cmd_row_i` | `u_init` (GC:1133-1137) |
| External refresh | `refresh_req_i`, `refresh_drain_i`, `refresh_kind_i`, `refresh_bank_i`, `refresh_grant_o` | `u_refresh` (GC:1138-1142) |
| ZQ | `zq_req_i`, `zq_grant_o`, `t_zqcs_i` | `u_train_plane` and `ZQ_CFG.t_zqcs` (GC:1236-1238) |
| Generic maintenance | `maint_req_i` .. `maint_hold_i`, `maint_grant_o` | Tied off: request 0, op `OP_NOP`, busy 0, hold 0; grant open (GC:1212-1221) |
| Head records | `wr_head_i`, `wr_head2_i`, `rd_head_i`, `rd_head2_i` | The FIFO store (GC:1157-1158, GC:1171-1172) |
| Slot rows and columns | `wr_sch_row_i`, `wr_sch_col_i`, `rd_sch_row_i`, `rd_sch_col_i` | The FIFO store's slot fields (GC:1149-1150, GC:1165-1166) |
| Per-entry vectors | `*_sch_valid_i`, `*_sch_bank_i`, `*_sch_older_i`, `*_sch_age_exceed_i`, `*_sch_qos_i`, `*_sch_head_rel_i`, `wr_sch_pend_i` | 0 on the FIFO store (GC:793-805); FR-FCFS only, sunk by the plane (SP:1726-1736). `rd_sch_pend_i` is 0 (GC:1153) |
| Commit / issue | `wr_commit_valid_o`, `wr_commit_slot_o`, `wr_commit_ready_i`, `wr_commit_ready_now_i`, `rd_issue_valid_o`, `rd_issue_slot_o`, `rd_issue_ready_i`, `wr_commit_cand_o`, `rd_issue_cand_o`, `cand_bank_o`, `cand_second_o` | The FIFO store (GC:1159-1162, GC:1179-1185; store side GC:760-770) |
| Read return busy | `rd_ret_busy_i` | The DFI 3.1 plane's read aligner (GC:1186, GC:1348) |
| Command stream | `cmd_valid_o`, `cmd_ready_i`, `cmd_op_o`, `cmd_rank_o`, `cmd_bank_o`, `cmd_row_o`, `cmd_col_o`, `cmd_ap_o`, `cmd2_*_o` | Packed into the DFI 3.1 plane's command word (GC:1199-1211, GC:505-512). `cmd_extra_o` and `cmd_bg_o` are open (GC:1207, GC:1235) |
| Bank image | `bank_row_active_o`, `bank_open_row_o` | The store (hit classification), the quiesce condition, the perf counters (GC:1222-1223, GC:771-772, GC:849, GC:1489) |
| Events | `cmd_accept_o`, `cmd_accept_op_o`, `pick_evt_o`, `dbg_dir_*_o`, `dbg_accept_to_pre_o` | The ocelus plane and the perf counters (GC:1225-1234). `dbg_ref_pending_o` is 0 with external refresh and open (GC:1232-1233) |
| Statistics | `stall_*_o`, `stat_*_o`, `busy_o` | Open (GC:1072-1087, GC:1224); the counters are not built |
| Streak-block export, record lock | `wr_sch_blk_o` .. `sch_blk_chg_wr_bank_o`, `rd_opening_o` | Open (GC:1056, GC:1173-1178) |

: Table 9.5: Plane port groups as gabbro_core connects them

## The pick in gabbro

### Pairs, head and head2

A pair is p = 2 x bank + dir, with dir 0 for reads and 1 for writes
(AB:20). Pair 2b takes `rd_head_i[b]` and `rd_head2_i[b]`; pair 2b+1 takes
`wr_head_i[b]` and `wr_head2_i[b]` (AB:638-646). The candidate of a pair is
its head record, or its `head2` record in the one cycle after that pair's
column fired (AB:647-648). With `CAM_LOOKUP` '0 there is no lookup-lane
override (AB:636, AB:657). The record's `hit` is classified by the store
against the scheduler's registered row image, so it is one cycle stale
(AB:672-676; the store is Chapter 8). The command's row and column are
looked up by the record's slot from the store's slot fields, not read from
the record (AB:430-439, AB:2233-2240).

### The pop shadow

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

### Figure 9.10: gabbro mc_cmd_arb_bank, the fire: maintenance override, the live JEDEC gate, auto-precharge and the command out

![gabbro mc_cmd_arb_bank, the fire: maintenance override, the live JEDEC gate, auto-precharge and the command out](../assets/graphviz/12_gabbro_sched_arb_fire.png)

**Source:** [12_gabbro_sched_arb_fire.dot](../assets/graphviz/12_gabbro_sched_arb_fire.dot)

This is the third stage of the pick core; stages 1 and 2 are Figure 9.2. Every input across the top is a flop, and everything below is combinational: gabbro has no registered fire. On the left the maintenance override is formed in priority order: the init command, else a restart-quiesce PRE, while `init_done` is low; then refresh with its drain PREs; then ZQCS. In the centre the live gate tests the winner against the live bank and global timers and the column history. The fire-select trapezium takes the override when one is valid, else the demand winner when its gate is open, else the page policy's timeout PRE, and only when the command FIFO is ready.

On the right the auto-precharge rule decides the AP bit of a column, and the command mux reads the row and column from the store's slot tables by the record's slot. The row lane fires beside a main-lane column. The bar lists where the fire goes: the command word, the store's commit and issue, the timers, the grants, and the feedback to the arbiter stage.

Decode (AB:912-990) registers, per pair, a request and a class:

- **COL**: a row hit whose bank's lookahead `rdwr` is ready (AB:926-940).
- **PRE**: a miss on an open row whose lookahead `pre` is ready, under the
  precharge courtesy below (AB:941-949).
- **ACT**: a closed bank, or an auto-precharging row whose self-close plus
  tRP lands within the pipe, with no tRFC, tZQCS or maintenance block
  (AB:950-972).

A pair whose bank is under a refresh, tRFC or tZQCS demand block requests
nothing (AB:924-925, AB:810-815, AB:860-865).

The arbiter (AB:1001-1439) alternates classes: after a row command it
prefers columns, after a column it prefers row commands (AB:1400-1437).
Within a class it takes the next-op hint first, then the current direction's
columns, then any column the direction register allows. It searches
round-robin from past the effective winner's pair, with the age flag as the
tie-break (AB:1122-1138, AB:1417-1420). A row command that can ride the row
lane does not take the main slot (AB:1421-1424). Write-column requests need
the store's `wr_commit_ready_now_i` (AB:1150-1152), and read-column requests
need `rd_issue_ready_i` (AB:1295-1296).

The fire stage (AB:1965-2081) re-checks the winner against the live state:

- For a column: the record is still valid and still a hit, the write sink
  has room, the bank is live `rdwr`-ready, the forward tCCD counter is 0,
  and the turnaround is clear: `trtw_ok` and no read fired last cycle for a
  write, `twtr_ok` and no write fired last cycle for a read (AB:1981-2000).
- For an ACT: the bank is closed, live ACT-ready, no tRFC or tZQCS window
  is running, and `tfaw_ok` and `trrd_ok` are both true (AB:2001-2003).
- For a PRE: the row is open, the candidate is not a hit, and the bank is
  live PRE-ready (AB:2004-2006).

A winner that misses only on a timer that opens within the pipe holds.
Otherwise it is released and the decode re-presents it (AB:2022-2042).
No demand command fires while `init_done_i` is low (AB:1969-1976).

### Order across bank queues

Within one bank queue, requests issue in arrival order: only the head (and
`head2`, the next entry, in the pop shadow) is a candidate. Across queues,
gabbro takes the oldest first as a tie-break. This is the same pool age
granite builds (memory-controllers MC-058; GC:109-112). `HAS_AGE = 1` (GC:112) builds the
store's pool age, and each head record carries `age_exceed`
([Chapter 8](../../shared_mas/ch_store_bank_fifo/01_store.md), "The pool age"):

- The store keeps one pool age over all 16 queues: an entry lands at the
  largest live age plus one (the largest when a retirement lands at the same
  edge), at 0 into an empty pool; every retirement steps every live age
  toward 0, so the oldest entries sit at age 0, and over time several can.
- A head is aged once it has sat at age 0 for `SCHED_POLICY.age_thresh` - 1
  cycles; the field resets to 4 and 0 turns ageing off (RDL:511). The field
  goes to the store, not to the plane (GC:759).
- Decode registers the flag per pair as `r_aged` (AB:977). Inside the class
  set the arbiter has selected, the pick keeps only the aged members when
  it has any and round-robins among them (`age_refine` before `rr_onehot`,
  AB:767-790, AB:1418-1420). With several aged, the rotor decides; with
  none, the round-robin is plain.

The age is the tie-break only. Two settings, both 0 in gabbro
(`CFG_LANE_AGED` and `CFG_PRE_COURTESY_AGED`, GS:32-33, bound at
GC:1012-1013; the comment at GC:113-117; SP:215-219, SP:1596-1597;
AB:353-369), keep it out of two other places:

- `LANE_AGED = 0`: the row lane's tie-break does not read the aged set
  (AB:1277). The lane shares the main row select's rotor and cannot fire to
  the main winner's bank, so with ages on both would pick the same aged ACT
  and the lane would stop firing (AB:353-359).
- `PRE_COURTESY_AGED = 0`: an aged candidate does not lift the precharge
  courtesy (AB:946). With the age as the tie-break every oldest head is
  aged, so the courtesy would vanish and the oldest miss would close rows
  the other direction is using (AB:361-368).

The values (`age_thresh` reset 4, both parameters 0) are carried from
granite, where they were chosen by measurement on DDR2. Their effect on
bandwidth and read latency has not been measured on gabbro. The measurements
quoted in the RTL comments and in the `age_thresh` field description are
granite's (section "Open questions and stale comments").

### The direction register

### Figure 9.11: Direction register of the pick core: which of reads or writes holds the bus, and when it turns

![Direction register of the pick core: which of reads or writes holds the bus, and when it turns](../../shared_mas/assets/graphviz/sched_arb_bank_direction.png)

**Source:** [sched_arb_bank_direction.dot](../../shared_mas/assets/graphviz/sched_arb_bank_direction.dot)

The figure is the same for gabbro and granite. Inputs across the top are the CSRs, the fire stage and the arbiter stage's registered requests. The write-starvation counter and the idle-hold counter are the two registered blocks above the trapezium; the per-direction reduction is combinational. The trapezium is the next-direction decision, first match wins, in the order the list below gives. Its result loads the direction register (`r_dir`, the batch count, the flip bit). The box at the lower right is what the register gates: the other direction's columns, the row order, the PRE courtesy and the row lane's PRE direction.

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
is no cap on reads and `wr_burst_i` caps writes (AB:2756-2762). gabbro
drives `dir_batch_max_i` from the build constant `DIR_BATCH_MAX` = 255
(GT:102, GT:722, GP:68).

`DIR_HOLD_IDLE = 8` keeps the bus with a direction that has a queued head,
for up to 8 cycles without a command of its own (AB:1303-1324,
AB:2546-2553). Other-direction columns may fire only when `w_xdir_ok` is
true. That needs the current direction to have no pending column and no
idle hold, or the batch cap to be done (AB:1325-1327).

### Direction ownership of rows (`DIR_OWNS_ROWS = 1`)

The precharge courtesy: a pair does not PRE a row that the other
direction's candidate hits. The exception is the bus holder's lift below; an
aged candidate is not one in gabbro, `PRE_COURTESY_AGED = 0` (AB:941-949,
AB:946). With `DIR_OWNS_ROWS = 1`, the pair of the direction holding the
bus may close the other direction's row, until `r_batch_done`. From the cap
on, the courtesy applies again (AB:232-238, AB:947). Row-command preference
follows the direction too: the holder's row commands go first until the
cap, then the other direction's (`w_row_yield`, AB:1234-1239,
AB:1356-1366).

### Auto-precharge rules

AP is decided at the fire stage for a column (AB:2198-2221, AB:2245-2248).
The sibling term `w_sel_sib` is true when a same-row entry is behind the
column in its own queue, or the other direction's candidate hits the same
row (AB:2204-2205). gabbro builds `AP_SIBLING_HOLD` = 1 since 2026-12-28,
and with `RUNTIME_POLICY_KNOBS` 0 the effective knob `k_ap_sibling_hold` is
that parameter (AB:601). So the sibling term withholds a close-page AP in
both branches below. It does not enter the close-on-drain term.

- **Runtime policy on** (`ap_mode_en_i` = 1, page modes 1, 2 and 3): AP is
  set when the policy closes the bank (`ap_close_i`, mode 2 only) and the
  column has no sibling (AB:2210). The `AP_DRAIN_ARMED` term is 0 in
  gabbro. So mode 2 sets AP on every column that has no same-row sibling,
  and modes 1 and 3 never auto-precharge.
- **Runtime policy off** (page modes 0 and 4): AP is set in either of two
  cases (AB:2216-2221):
  - `page_policy_i` is CLOSE (`REFRESH_TUNING.page_policy_or` = 2): every
    column that has no same-row sibling.
  - Close-on-drain: no same-row entry is behind the column in its own queue.
    In hybrid mode 4 (`ap_conflict_only_i`), a column whose queue is empty
    behind it closes only where `drain_close_ok_i` has armed the bank.

  The close-on-drain term does not look at the other direction's head.

With the sibling hold, a close-page setting (mode 2, or
`page_policy_or` = 2) leaves the row open behind a column while the next
entry of the same queue, or the other direction's head, targets the same
row; the last column of the same-row run carries the AP. Without the hold
every such column closed its row and the follower paid a new ACT. That was
gabbro up to the build of 2026-12-27, where `BANK_AP_SIBLING_HOLD` was
left at the plane's default 0. On the Genesys2 at 100 MHz the cell
`every` / `close_page` / `row_major_bl8` went from 597.3 to 6,100.1 MB/s
total, and its mean read latency from 478.0 to 62.3 cycles, between the
build without the hold (`sku100axi1`, 2026-12-27) and the build with it
(`sku100align`, 2026-12-28); Chapter 18 has the whole pass. At the reset
page mode, 4, with no page-policy override, neither close-page term is
active and the hold changes nothing.

The same expression, with the same sibling term, is computed at the
arbiter for the short-hop speculation, so a PRE can be speculated behind a
column that will not auto-precharge (AB:1525-1536).

### What a column fire does to the store

When a write column fires, `wr_commit_valid_o` pulses with
`wr_commit_slot_o` set to the candidate's slot. When a read column fires,
`rd_issue_valid_o` pulses with `rd_issue_slot_o` (AB:2255-2258). The slot
is the record's, which is `head2`'s slot under the pop shadow. The core
also exports the column the fire stage holds this cycle, as coordinates:
`wr_commit_cand_o` or `rd_issue_cand_o`, `cand_bank_o` and `cand_second_o`.
These come from registers, so the store's search never waits on the fire
(AB:464-477, AB:2259-2262). `gabbro_core` wires all of these to the FIFO
store (GC:760-770, GC:1159-1162, GC:1179-1185). It also counts the two
pulses for the restart quiesce: `r_rd_infl` and `r_wr_infl`.

### Next-op hint and short-hop speculation

A fire raises a one-cycle hint for its pair's next command when that hop's
timer is within the pipe depth: ACT to COL (tRCD), PRE to ACT (tRP), or a
last-of-row COL with no AP to PRE (tWR or tRTP) (AB:2290-2324). A hop shorter
than the pipe (t at most `LA - 1` = 1) is instead speculated from the held
winner at the winner register's D input (AB:1057-1064, AB:1510-1539). The
row lane's fire raises its own hint when the main lane raised none
(AB:2325-2335). At gabbro's reset timings tRCD and tRP are 3 (Table 9.6),
longer than the pipe depth of 2, so those two hops are landed by the
lookahead decode; tRTP is 2, so the read-side COL to PRE hop takes the
hint.

## Maintenance in gabbro

### Init command injection

While `init_done_i` is low, a command the sequencer presents on
`init_cmd_valid_i` is the override, with its op, bank and row
(AB:1764-1769). With `REC_LOCK = 0` the override is combinational
(`g_ovr_now`, AB:1910-1918): the init command fires into the command FIFO
in the cycle it is presented, when the FIFO has room (AB:2076). The init
commands (MRS, ZQCL) then pass the release line and the DFI 3.1 plane like
any other command. `refresh_grant_o` is gated by `init_done_i`
(AB:2272-2273), and `u_refresh` is itself enabled by `init_done_o`
(GC:946), so no refresh is requested or credited during init.

### Refresh with the external controller

`u_refresh` raises `refresh_req_i`; `refresh_drain_i` is its drain-burst
window (`PHY_TIMING.refresh_burst` REFs per request, Chapter 11). While
either is high the core:

- blocks demand to every bank (`refresh_kind_i` = 0 selects all banks,
  AB:810-815), so no new ACT or column fires;
- closes the open banks one PRE per cycle, each when its registered
  pre-ready is up, and re-checks the live gate at the fire
  (AB:1791-1796, AB:1691-1701);
- issues REF once every bank is live ACT-ready, no ACT fired in the
  previous cycle, and no tRFC or tZQCS window is running (`w_ref_safe`,
  AB:1731-1732, AB:1797-1799).

The grant pulses in the cycle the REF is pushed into the command FIFO
(AB:2272-2273). It loads the 16-bit tRFC counter from `t_rfc_i`
(AB:828-841), and while that runs, demand to every bank stays blocked and
no further REF or ZQCS is granted (AB:855-865, AB:1731, AB:1742). Pending
demand does not block a refresh: the override has priority
(AB:1721-1726). Whether a refresh is requested early, late or in a burst
is `u_refresh`'s decision (the elastic postpone and pull-in credits of
`REF_CTRL`, Chapter 11); the plane only executes the request it is given.

The demand term `u_refresh` reads is formed in `gabbro_core` from the head
records (GC:929-934), the same expression as the plane's own `w_demand`
(SP:663-671).

### ZQCS grant

`u_train_plane` raises `zq_req_i` when a periodic ZQCS is due (Chapter 12).
The core issues ZQCS when no init or refresh override is ahead of it and
`w_maint_safe` holds: every bank live ACT-ready, no tRFC window and no
tZQCS window running (AB:1801-1803, AB:1742). `zq_grant_o` pulses in the
cycle the ZQCS fires (AB:2274) and loads the 16-bit tZQCS counter from
`t_zqcs_i` (AB:866-878). While the counter runs, `w_zq_busy` blocks every
demand command to every bank, every ACT request, and any REF
(AB:794-799, AB:860-865, AB:951-952, AB:1731).

The ZQ branch has no drain PREs of its own: unlike a refresh or a generic
maintenance request, a ZQ request does not block demand and does not close
open banks (AB:810-815 has no `zq_req_i` term; AB:1801 has no PRE arm). A
ZQCS is therefore granted only when every bank is already closed and
ACT-ready: when the controller is idle with its rows closed, or in the
window right after a refresh, where the REF's drain closed every bank and
the tRFC window has just ended. This matches the register description
("requests the bus, never preempts", RDL:401-403). How long a request can
wait under continuous open-row traffic is an open question (section "Open
questions and stale comments"); the training plane reports a late ZQCS as
`zq_overdue_o` (GC:295, Chapter 12).

### Restart quiesce

`CTRL.init_force_restart` re-runs the JESD79-3 sequence from RESET# with
the controller live (GT:777, GC:816-829). `RESTART_QUIESCE`, set from
`CFG_RESTART_QUIESCE` (1) on both the
init sequencer (GC:860) and the plane (GC:1014), makes that safe. The
plane's part is in the pick core (AB:117-130):

- When the sequencer drops `init_done_i`, no demand command fires: ACT,
  column, demand PRE and the timeout PRE are all gated by `init_done_i`
  (AB:1976, AB:2070), and the row lane fires only beside a column.
- In each cycle the sequencer has no init command, the override closes one
  open bank with a PRE: the refresh drain's pick, an open bank whose
  registered pre-ready is up, when no tRFC or tZQCS window is running
  (AB:1770-1777). The PRE goes through the normal path, so the bank timers
  clear their row image with the device.
- `gabbro_core` holds RESET# until the plane's row image shows no open
  bank, every issued read has returned, every committed write has handed
  over its data and every accepted command has reached the DFI plane
  (`w_quiesce_done`).

DDR3 init sends no PREA, and RESET# closes every bank behind the timers'
back; without the close the row image would stay open across the restart.
At power-up nothing is open and nothing is queued, so the quiesce is a
no-op there (AB:127-128). The plane refuses to elaborate the quiesce with
an internal init sequencer or more than one rank (SP:528-531). The
sequencer's side of the handshake is Chapter 10.

## JEDEC timing enforcement

`gabbro_core` drives every plane timing input through a mux (GC:409-429).
With `FIXED_TIMINGS = 0` (the default, GC:154) the input is the CSR. With
`FIXED_TIMINGS = 1`, the board build, it is the `T_*` constant, the two
AP-path tRPs included; tREFI stays the register. The tCCD the plane sees is floored to `BURST_WORDS`,
which is 1 at the board geometry (GC:433-434). The tRTW the core sees is
floored at the top to `t_rddata_en + RD_EN_CYC_TOP - t_phy_wrlat`, clamped
to 0..255 (GT:617-636, GT:746).

| Constraint | Enforced by | Where | CSR (FIXED_TIMINGS = 0), reset | Constant (FIXED_TIMINGS = 1) |
|---|---|---|---|---|
| tRCD | `mc_bank_timer` rcd timer gates `safe_rd/wr` | mc_bank_timer.sv:20, mc_bank_timer.sv:332 | `TIMINGS_RC_RCD_RP_RAS.tRCD`, 3 (RDL:132) | `T_RCD` = 3 |
| tRP | `mc_bank_timer` rp timer gates `safe_act` | mc_bank_timer.sv:23, mc_bank_timer.sv:330 | `TIMINGS_RC_RCD_RP_RAS.tRP`, 3 (RDL:133) | `T_RP` = 3 |
| tRAS | `mc_bank_timer` ras timer gates `safe_pre` and the AP self-close | mc_bank_timer.sv:21, mc_bank_timer.sv:335 | `TIMINGS_RC_RCD_RP_RAS.tRAS`, 5 (RDL:134) | `T_RAS` = 5 |
| tRC | `mc_bank_timer` rc timer gates `safe_act` | mc_bank_timer.sv:22, mc_bank_timer.sv:330 | `TIMINGS_RC_RCD_RP_RAS.tRC`, 6 (RDL:131) | `T_RC` = 6 |
| tWR | `mc_bank_timer` preblk timer (WR) gates `safe_pre` | mc_bank_timer.sv:24, mc_bank_timer.sv:335 | `TIMINGS_CL_CWL_WR.tWR`, 5 (RDL:169) | `T_WR` = 5 |
| tRTP | `mc_bank_timer` preblk timer (RD) gates `safe_pre` | mc_bank_timer.sv:24, mc_bank_timer.sv:335 | `TIMINGS_RTP_RTW.tRTP`, 2 (RDL:187) | `T_RTP` = 2 |
| tRP after RDA / WRA | `mc_bank_timer` rp timer, loaded with the path's value at the self-close | mc_bank_timer.sv:229, mc_bank_timers.sv:154-161 | `TIMINGS_RP_AP.tRP_AP_RD` / `tRP_AP_WR`, 3 / 3 (RDL:175-178) | `T_RP_AP_RD` = 3 / `T_RP_AP_WR` = 3 |
| tFAW | `mc_global_timers` four-slot window gates the ACT fire (`tfaw_ok`) | mc_global_timers.sv:7-11, mc_global_timers.sv:281, AB:2003 | `TIMINGS_RRD_FAW_WTR_CCD.tFAW`, 6 (RDL:153) | `T_FAW` = 6 |
| tRRD | `mc_global_timers` counter gates the ACT fire (`trrd_ok`) | mc_global_timers.sv:27-28, mc_global_timers.sv:284-285, AB:2003 | `TIMINGS_RRD_FAW_WTR_CCD.tRRD`, 2 (RDL:152) | `T_RRD` = 2 |
| tWTR | `mc_global_timers` counter (`twtr_ok`) plus the core's one-cycle write-fire history gate a read column | mc_global_timers.sv:287, AB:2000 | `TIMINGS_RRD_FAW_WTR_CCD.tWTR`, 4 (RDL:154) | `T_WTR` = 4 |
| tRTW | `mc_global_timers` counter (`trtw_ok`) plus the core's one-cycle read-fire history gate a write column | mc_global_timers.sv:288, AB:1999 | `TIMINGS_RTP_RTW.tRTW`, 8, floored at the top (RDL:188, GT:633-635) | `T_RTW` = 8 |
| tCCD | The core's forward counter `r_tccd_fwd`, loaded with tCCD - 1 on a column fire (the global tCCD window is unused) | AB:1940-1963, SP:1730 | `TIMINGS_RRD_FAW_WTR_CCD.tCCD`, 1, floored to `BURST_WORDS` (RDL:155, GC:434) | `T_CCD` = 1, floored |
| tRFC | The core's 16-bit `r_rfc_cnt`, loaded at the REF grant. While it runs it blocks demand to every bank, and REF and ZQCS are held until it is idle | AB:828-865, AB:1731, AB:1742 | `TIMINGS_RFC_REFI.tRFC`, 27 (RDL:143) | `T_RFC` = 27 |
| tZQCS | The core's 16-bit `r_zqcs_cnt`, loaded at the ZQCS grant. While it runs it blocks every demand command, REF and a further ZQCS | AB:866-878, AB:794-799, AB:860-865 | `ZQ_CFG.t_zqcs`, 16 (RDL:407) | none (always the CSR, GC:1238) |
| tREFI | Not in the plane: `mc_xddr3_refresh_ctrl` (Chapter 11) | GC:941 | `TIMINGS_RFC_REFI.tREFI`, 624 (RDL:144) | none (always the CSR) |

: Table 9.6: Which block enforces each JEDEC constraint in gabbro

The lookahead twins (`*_la`) of the bank timers let a request reach the
fire stage exactly as the live gate opens. They are advisory, and the fire
stage reads only the live bits (AB:22-26, AB:39-41). The refresh override
issues REF only when every bank is live ACT-ready, which covers tRP and tRC
before the REF (AB:1721-1732). The constants in Table 9.6 are the
RTL defaults, equal to the register resets; the board build passes the set
its host derives (Table 4.2). No board has run it yet. Bank groups do not
exist on DDR3; the four L/S timing inputs are 0 (GC:1101-1104).

## CSR inputs the plane consumes

Table 9.7 lists every CSR field that reaches `u_sched_plane`, its effect in
gabbro and its reset value (RDL). Wiring is at GT:713-800 and, where a
field is gated or tied, in `gabbro_core`. The timing CSRs are in Table 9.6.

| Field | Plane port | Effect in gabbro | Reset |
|---|---|---|---|
| `PAGE_POLICY_CFG.policy_mode` | `page_mode_i` | Page-policy mode, Table 9.4 | 4, hybrid (RDL:522-524) |
| `PAGE_TIMEOUT_CFG.tr_init` | `page_tr_init_i` | Idle MC cycles before the timeout PRE in modes 3 and 4; 0 disables it | 2 (RDL:526-528) |
| `REFRESH_TUNING.page_policy_or` | `page_policy_i` (decoded at GT:607-615) | 1 = OPEN, 2 = CLOSE, otherwise OPEN. Read by the AP rule when the runtime policy is off (AB:2210) | 0 (RDL:329-332) |
| `SCHED_POLICY.dual_issue` | `dual_issue_en_i` (as `w_dual_en`, GC:518-521) | Row-lane enable | 1 = `CFG_DUAL_ISSUE` (RDL:508); 0 until MC-063. The lane is still inert at reset (next row) |
| `SCHED_POLICY.fast_rd_release` | `fast_rd_en_i` (GT:789, GC:1067) | Fast read release enable; 0 = every command takes the uniform `CMD_DELAY` | 1 = `CFG_FAST_RD_RELEASE` (RDL:509). New with MC-063 |
| `SCHED_POLICY.fast_rearm_span` | `fast_rearm_span_i` (GT:790, GC:1068) | Re-arm rule of the fast release: 1 = span rule, 0 = idle-run rule | 1 = `CFG_FAST_REARM_SPAN` (RDL:510). New with MC-063 |
| `DFI_PHASE.row_phase`, `rd_phase`, `wr_phase` | (gate in GC:518-521) | The lane runs only with `row_phase` off both column phases | 0, 0, 0 (RDL:216, RDL:217, RDL:230): lane inert at reset |
| `SCHED_POLICY.dir_mode` | `sched_rd_prio_en_i` | 0 = symmetric direction register, 1 = read priority | 0 = `CFG_RD_PRIO_EN` (RDL:512) |
| `SCHED_DIR_RP.wr_starve` | `sched_wr_starve_i` | Read-priority mode: write-starvation bound, cycles (0 = never) | 512 = `CFG_WR_STARVE` (RDL:596) |
| `SCHED_DIR_RP.wr_burst` | `sched_wr_burst_i` | Read-priority mode: write hold cap, columns (0 = none) | 128 = `CFG_WR_BURST` (RDL:597) |
| `SCHED_WR_WM.wr_batch_max` | `sched_wr_batch_max_i` | Symmetric-mode batch cap. The field is read-only; the plane gets the build constant `DIR_BATCH_MAX` (GT:722) | 255 (RDL:518-519) |
| `SCHED_WR_WM.wr_high_wm`, `wr_low_wm` | `sched_wr_high_wm_i`, `sched_wr_low_wm_i` | Inert: FR-FCFS only (SP:1727-1728) | 2, 1 (RDL:516-517) |
| `SCHED_POLICY.order_mode`, `prio_sub`, `row_sel`, `col_sel`, `access_pref`, `qos_en` | `sched_order_mode_i` .. `sched_qos_en_i` | Inert: FR-FCFS only (SP:1727-1729) | all 0 (the shared type's defaults, `common-ip/regs/mc_sched_csr.rdl:50-55`) |
| `ZQ_CFG.t_zqcs` | `t_zqcs_i` | tZQCS: the window the core holds after a ZQCS grant; also the release line's ZQCS span | 16 (RDL:407) |
| `PHY_TIMING.refresh_burst` | `refresh_burst_i` | Unread by the plane (SP:870); `u_refresh` reads it (GC:943) | 1 (RDL:263) |
| `TIMINGS_RFC_REFI.tREFI`, `refi_reload_i` pin | `t_refi_i`, `refi_reload_i` | Unread by the plane (SP:870); `u_refresh` reads them (GC:941, GC:945) | 624 (RDL:144) |
| `INIT_TIMING0/1.*`, `MR0..MR3.VAL`, `CTRL.init_force_restart` | `t_*_wait_i`, `mr*_i`, `init_restart_i` | Unread by the plane: `HAS_INIT_SEQUENCER = 0` (SP:786-788). `u_init` reads them (GC:867-878) | Chapter 16 |

: Table 9.7: CSR fields that reach the scheduler plane

`SCHED_POLICY.age_thresh` (RDL:511, reset 4) goes to the store, not to the
plane (GC:759). The store turns it into each record's `age_exceed`, which
the core reads as its tie-break inside a class (section "Order across bank
queues"). `PHY_TIMING.memtype` is a read-only constant 0 in the register
block (RDL:261) and is not wired to the plane; the plane's `memtype_i` is
the core's `MEMTYPE_DDR3` constant (GC:397, GC:1069). The periodic-ZQ
fields `ZQ_CFG.zq_enable`, `placement`, `overdue_max` and
`ZQ_INTERVAL.zq_interval` go to the training plane, which turns them into
`zq_req_i` (GT:798-802, Chapter 12).

The scheduler registers are instances of the shared register types of
`common-ip/regs/mc_sched_csr.rdl`; the RDL lines cited in Table 9.7 for
them are gabbro's instance lines, which carry the reset values. The fields
and their descriptions are in
[The scheduler register block](../../shared_mas/ch_sched_registers/01_sched_registers.md).

The plane's non-CSR control inputs are tied in `gabbro_core`: the external
page-policy pass-throughs to 0 (GC:1143-1146), the plane's own refresh
credit and mode inputs to 0 (GC:1111-1115), the bank-group timings to 0
(GC:1101-1104), `rd_sch_pend_i` to 0 (GC:1153), and the whole generic
maintenance port to its idle value (GC:1212-1221).

## Measured results

The routed area of the plane is in Chapter 18 (Table 18.2), from the
100 MHz Genesys2 build of 2026-12-04
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/fpga/reports/utilization_hier.txt:105-111`).
Table 9.8 repeats the plane's rows. That build is older than the documented
commit in three ways that touch this plane: it has no pool age (the pick
had no aged set to refine), the release line was still logic inside the
plane and had the idle-run rule only (`mc_cmd_release` and the span re-arm
came with memory-controllers BUG-009 on 2026-12-08), and the pick core has
taken fixes since. The numbers are that build's and not a measurement of
the documented commit.

| Instance | Module | LUT | LUTRAM | FF |
|---|---|---|---|---|
| `u_sched_plane` | `mc_scheduler_plane` | 2,367 | 40 | 1,241 |
| `g_bank_pick.u_bank_pick` | `mc_cmd_arb_bank` | 930 | 0 | 199 |
| `u_bank_timers` | `mc_bank_timers` | 735 | 0 | 556 |
| `g_page_policy.u_page_policy` | `mc_page_policy` | 396 | 0 | 321 |
| `u_global_timers` | `mc_global_timers` | 166 | 0 | 62 |
| `u_cmd_fifo` | `gaxi_fifo_sync` | 89 | 40 | 12 |
| plane logic outside the children | | 51 | 0 | 91 |

: Table 9.8: Routed area of `u_sched_plane` and its children, Genesys2 build of 2026-12-04

The 40 LUTRAM are the command FIFO: its storage array is mapped to
distributed RAM on the board. The plane uses no block RAM and no DSP. The
plane has no timing figure of its own; Chapter 18 has the build's timing.

The scheduler knobs are carried from granite and, by the package's own
statement, "have not been re-measured on DDR3" (GP:15-17). The pool-age
tie-break has no gabbro measurement, in simulation or on the board; the
board results for the gabbro controller as a whole, in Chapter 18, are
from builds without it.

## Open questions and stale comments

1. **ZQCS has no drain and no demand block** (AB:810-815, AB:1801-1803).
   A ZQ request is granted only when every bank is already ACT-ready. A
   refresh closes every bank, so a pending ZQCS can follow a REF's tRFC
   window, but the RTL has no term that forces it: under continuous
   open-row traffic with refresh postponed (`REF_CTRL.postpone_limit`), the
   wait is bounded only by the next refresh. At the end of the tRFC window
   the override outranks demand in the fire select (AB:2076), so a request
   already pending then is served first. `ZQ_CFG.overdue_max` and
   `zq_overdue_o` (Chapter 12) report the lateness; they do not shorten it
   in the pick. Consequence: a periodic ZQCS can be late by up to the
   refresh postpone window.
2. **The age measurements quoted for gabbro are granite's.** The
   `SCHED_POLICY.age_thresh` field description (now in the shared register
   block, `common-ip/regs/mc_sched_csr.rdl:121-124`) and the
   `LANE_AGED` / `PRE_COURTESY_AGED` parameter comments (AB:353-369) quote
   bandwidth, latency and command counts from granite's DDR2
   characterization suite and model. The RDL text says "the perf-efficient
   class" and does not name the controller, and a
   reader of the gabbro register reference would take them as gabbro's.
3. **Stale RESTART_QUIESCE descriptions.** The pick core's header
   (AB:117-130) and the plane's parameter comment (SP:144-149) describe the
   knob as what stops demand while `init_done_i` is low. Since
   memory-controllers BUG-016 demand is gated on `init_done_i` on every
   build (AB:1969-1976); the knob now decides only whether open banks are
   closed first. The RTL is followed here.
4. **Why the sibling hold was left out up to 2026-12-27 is not recorded.**
   Since 2026-12-28 `BANK_AP_SIBLING_HOLD` is 1 (GS:30, bound at GC:1010),
   and `perf-efficient-ip/gabbro-ddr3-lpddr3/config/product_config.md`
   ("Parameters / knobs") says the same: the scheduler settings are in
   `gabbro_sched_cfg.svh` and equal granite's, the hold included. Why the
   builds up to 2026-12-27 left the hold out is not recorded in the RTL or
   in that note.
5. **`MAINT_EXTRA_WIDTH = 1` with the maintenance port tied off**
   (GC:991, GC:1207, GC:1219). The extra bit is carried through the
   16-deep command FIFO (SP:1925) and never used: `maint_extra_i` is 0 and
   `cmd_extra_o` is open. Harmless; one FIFO bit per entry.
6. **Dead wiring into the plane.** The plane's internal-init and
   internal-refresh configuration inputs are connected to live CSR nets
   (GC:1107-1110, GC:1117-1126) although `HAS_INIT_SEQUENCER = 0` and
   `HAS_REFRESH_CTRL = 0` leave them unread (SP:786-788, SP:870-872). The
   comment at GC:1105-1106 says so for refresh. No functional effect; a
   reader tracing `mr0_i` or `t_refi_i` finds two consumers where only one
   is real.
7. **`rd_ret_busy_i` is synchronized but never used** (SP:1085-1096,
   AB:1729, GP:74-76). `REF_WAIT_RD_RETURN` is 0, so the two-flop
   synchronizer and the core's `r_rd_pipe_busy` register (AB:1707-1713)
   feed nothing in gabbro.
8. **The idle-run rule of the fast read release is built and not
   selected out of reset** (mc_cmd_release.sv:144, mc_cmd_release.sv:185-188,
   mc_cmd_release.sv:198, GC:1068). Since MC-063 `fast_rearm_span_i` is
   `SCHED_POLICY.fast_rearm_span`, reset 1, so `r_fast` is set by the span
   re-arm unless software clears the field. The 17-bit `r_idle` and
   `r_smax` registers and the compare `r_idle >= r_smax` run in every
   build. The module's comment block (mc_cmd_release.sv:90-102) still
   describes the idle-run rule as the way `r_fast` is set and does not say
   which rule a build with `FAST_REARM_SPAN = 1` runs out of reset.
9. **The global tCCD window is computed and not read**
   (mc_global_timers.sv:94, mc_global_timers.sv:147, SP:1067,
   SP:1730). The BANK_PICK branch lists `w_tccd_ok` as unused; the core
   enforces tCCD with its own forward counter `r_tccd_fwd`. The countdown
   and its output flop have no reader in gabbro, so synthesis is free to
   trim them.
10. **The hold tail of the release line never loads**
    (mc_cmd_release.sv:174-181, SP:1992, GC:1221). `hold_i` is 0, so
    `r_hold_tail` stays 0 and `w_hold_blk` is constant 0. Harmless.
11. **The page policy's predictor and idle timers see the fired command
    one cycle apart** (mc_page_policy.sv:312-354 against
    mc_page_policy.sv:565-571, SP:889). The predictor's copy is one cycle
    late by design (the slot lookup of the command row is at the end of
    the fire cone). It is an open question whether a timeout PRE that
    fires in the cycle between the two views is classified against a stale
    predictor state; the consequence would be a wrong drain-close arm for
    that bank, a performance effect and not a JEDEC one.
12. **`gabbro_top_geared` cannot override `FAST_REARM_SPAN`**
    (GT:659-706): it is a `gabbro_core` parameter with no counterpart on
    the top. `SCHED_CORE`, `LANE_AGED` and `PRE_COURTESY_AGED` are no
    longer parameters at all since MC-063: they are the settings
    `CFG_SCHED_CORE`, `CFG_LANE_AGED` and `CFG_PRE_COURTESY_AGED`, and no
    build can override a setting without editing the settings file. An A/B
    of the age options needs an edit of the settings file.
