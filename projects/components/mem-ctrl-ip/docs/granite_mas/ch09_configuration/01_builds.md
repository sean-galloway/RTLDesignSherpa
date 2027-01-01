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

# Configuration and Builds

## Block diagram

Figure 16.1 shows where the values in a Nexys A7 granite bitstream come
from. Environment variables given to `make` become Verilog defines in
`create_project.tcl`; the board top `granite_char_top` turns each define into
a parameter override on the harness; the parameters then pass down through
the harness and the macro to `granite_top_geared` and `granite_core`.
`granite_pkg` and the scheduler settings file `granite_sched_cfg.svh` supply
the constants that no build knob reaches; the settings file also holds the
defaults of `NUM_ENTRIES`, `DUAL_ISSUE`, `BANK_TW`, `BANK_EVT_REG`,
`HAS_PAGE_POLICY` and `PP_TIMEOUT_CLOSE`. The
sections below follow the figure from the package upward to the board knobs.

### Figure 16.1: granite build chain on the Nexys A7: environment variables, Verilog defines, the board top, the harness, the macro, the controller top and the core, with granite_pkg and granite_sched_cfg.svh

![granite build chain](../assets/graphviz/90_granite_build_chain.png)

**Source:** [90_granite_build_chain.dot](../assets/graphviz/90_granite_build_chain.dot)

## Sources

This chapter states what each granite build contains and where every value
comes from. All files are read at commit ae51a748f with the fixes of
2026-12-27, the scheduler settings file of 2026-12-28 and the scheduler
convergence of 2026-12-28 (memory-controllers MC-063) applied (the documented tree,
[Document information](../ch00_front_matter/00_document_info.md)). Table 16.1 gives the
short names used in this chapter's tables; prose citations give full paths.
Paths beginning `perf-efficient-ip/` are relative to
`projects/components/mem-ctrl-ip/`; paths beginning `projects/` are
repo-relative.

| Short name | File |
|---|---|
| `pkg` | `perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv` |
| `sched_cfg` | `perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_sched_cfg.svh` |
| `core` | `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv` |
| `geared` | `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv` |
| `cfg` | `perf-efficient-ip/granite-ddr2-lpddr2/config/product_config.md` |
| `char_top` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv` |
| `harness` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_harness.sv` |
| `macro` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_macro.sv` |
| `tcl` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/fpga/tcl/create_project.tcl` |

: Table 16.1: Source files for this chapter

## `granite_pkg`

`granite_pkg` holds the SKU's structural choices; its header calls it the
single place they live
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv:7-12`),
which was true until 2026-12-28, when the scheduler settings moved to
`granite_sched_cfg.svh` (next section).
It declares only `parameter` constants; it has no types and no functions.
`granite_core` and `granite_top_geared` import it
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:29`;
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:27`).
No other controller reads it: the gabbro package carries its own literals,
`GABBRO_SEAM_N` and `GABBRO_DIR_BATCH_MAX`
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:59`,
`:68`), so a change to a granite constant does not move gabbro.

| Constant | Value | Meaning | Read by |
|---|---|---|---|
| `GRANITE_SEAM_N` | 8 | Store slots per direction (8 until 2026-11-16; 16 from then, memory-controllers MC-015 / MC-017; 8 again since 2026-12-29 (memory-controllers MC-065)) (`pkg:27-33`; the comment above the constant still describes the move to 16). It was the default of `NUM_ENTRIES` until 2026-12-28 | nothing: `NUM_ENTRIES` now defaults to `CFG_NUM_ENTRIES`, also 8 (`core:43`, `geared:47`) |
| `GRANITE_ENTRY_STORE_DEPTH` | 8 | Recorded depth of the entry store, which is archived (`pkg:34`) | nothing |
| `GRANITE_WR_DATA_BUF_WORDS` | 16 | Write-data staging words (`pkg:36-41`) | `core:634`; a port-compatibility parameter the stores do not use (`common-ip/rtl/fub/mc_bank_fifo_store.sv:163`) |
| `GRANITE_DIR_BATCH_MAX` | 255 | Column fires in one direction before the pick hands the bus over while the other waits; the field maximum (`pkg:43-60`) | `geared:80`, then the core port `sched_wr_batch_max_i` |
| `GRANITE_RD_RET_BYPASS` | 1 | Return-ring head bypass: next in-order beat skips the RAM round trip (`pkg:76-79`) | `core:505`, the axi4-plane's `RD_RET_BYPASS` |
| `GRANITE_RD_RET_FALLTHRU` | 1 | Return-ring fall-through: a bypass beat that finds the output skid empty goes out in its own cycle (`pkg:81-87`) | `core:506`, the axi4-plane's `RD_RET_FALLTHRU` |
| `GRANITE_STORE_HEAD_BYPASS` | 1 | FIFO store: a read entering an empty bank queue is that bank's head a cycle sooner (`pkg:83-88`) | `core:635` |
| `GRANITE_DFI_CMD_FALLTHRU` | 1 | DFI command FIFO fall-through when empty, same-clock form (`pkg:89-92`) | `core:1125` |
| `GRANITE_STORE_AR_DIRECT` | 1 | FIFO store: an AR that finds the AR hold empty enters its bank queue in the push cycle (`pkg:93-95`) | `core:636` |
| `GRANITE_RD_AR_STAGE_REG` | 1 | Was the former plane's read-intake address-decode register (`pkg:96-101`) | nothing: the single axi4-plane has no such parameter and `granite_core` no longer reads the constant |
| `GRANITE_RD_MERGE_MARK_REG` | 1 | Was the return ring's shadow-marking register for read combining (`pkg:102-105`) | nothing: the axi4-plane builds the ring with `MERGE_MARK_REG` 0 (`common-ip/rtl/macro/mc_axi4_plane.sv:620`) and `granite_core` no longer reads the constant |
| `GRANITE_STORE_POP_REG` | 0 | FIFO store registered pop, timing only; off (`pkg:106-109`; memory-controllers MC-058 re-measured 1 on an earlier form of the pool age: the same simulated results in all 285 cells, and 100 MHz timing failed at WNS -1.570 ns) | `core:637` |
| `GRANITE_ACLK_MHZ` | 75 | Recorded system clock plan (`pkg:141-147`) | nothing |
| `GRANITE_DFI_MHZ` | 300 | Recorded DRAM data rate, MT/s (`pkg:148`) | nothing |

: Table 16.2: `granite_pkg` constants

## `granite_sched_cfg.svh`

The scheduler settings are not in the package and are not literals in the
core. They are the 57 `CFG_*` constants of granite's scheduler settings file,
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_sched_cfg.svh`
(`sched_cfg:16-80`), which is included at the head of the parameter lists of
`granite_core` (`core:31-32`) and `granite_top_geared` (`geared:30-31`);
`granite.f` adds its directory to the include path (Table 16.9). Every
controller has one such file with the same names in the same order, so a
`diff` of two files shows the drift between two controllers. granite's file is
the perf-efficient class reference: gabbro's and diorite's files are compared
against it, a value that differs must carry a `DRIFT` comment, and a setting
that is a register reset must equal the reset in the register map.
`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` holds those rules.
granite, being the reference, has no drift.
The shared scheduler chapter, section
["Which controller sets what"](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md)
(Tables 8.2a to 8.2e of the common-ip MAS), compares the controllers; the values of the other
controllers are not restated here.

The move was made on 2026-12-28 and changed no granite value. Until then
`GRANITE_FAST_RD_RELEASE`, `GRANITE_FAST_REARM_SPAN`,
`GRANITE_SCHED_DIR_OWNS_ROWS`, `GRANITE_SCHED_DIR_HOLD_IDLE`,
`GRANITE_SCHED_RD_PRIO` and `GRANITE_AP_SIBLING_HOLD` were `granite_pkg`
constants, `NUM_ENTRIES` defaulted to `GRANITE_SEAM_N`, and `CLOSE_ON_DRAIN`,
`DUAL_ISSUE`, `LANE_AGED`, `PRE_COURTESY_AGED`, `BANK_TW` and `BANK_EVT_REG`
were literals in `granite_core` and `granite_top_geared`. The package keeps
the comment blocks that record why each value was chosen, each ending in a
pointer to the settings file.

The scheduler convergence of 2026-12-28 (memory-controllers MC-063) took the
file from 29 lines to 57 and again changed no granite value: the 28 new lines
carry the values the plane instance had as literals or as plane defaults.
The 57 are one line for each of the 51 policy parameters of
`mc_scheduler_plane` and six run-time ties (`CFG_DIR_WR_HI`, `CFG_DIR_WR_LO`,
`CFG_DIR_IDLE`, `CFG_DIR_STARVE`, `CFG_FAIR_CAP`, `CFG_REC_FAIR_AGE`). The
instance binds every policy parameter `X` as `.X(CFG_X)` (`core:785-843`), or
as `.X(X)` where `X` is a `granite_core` parameter whose default is `CFG_X`:
`NUM_ENTRIES`, `DUAL_ISSUE`, `FAST_REARM_SPAN`, `HAS_PAGE_POLICY`,
`PP_TIMEOUT_CLOSE`, `BANK_TW` and `BANK_EVT_REG`. With the same change
`SCHED_CORE`, `LANE_AGED` and `PRE_COURTESY_AGED` stopped being
`granite_core` parameters (they are settings only), the defaults of
`HAS_PAGE_POLICY` and `PP_TIMEOUT_CLOSE` in the core and the top became
`CFG_HAS_PAGE_POLICY` and `CFG_PP_TIMEOUT_CLOSE` in place of the literal 1,
and `CFG_FAST_RD_RELEASE` and `CFG_FAST_REARM_SPAN` became the resets of two
new `SCHED_POLICY` fields in place of hard ties in the core. granite does not
build the knob latch (`CFG_RUNTIME_POLICY_KNOBS` 0).

| Setting | Line | Value | Meaning | Read by |
|---|---|---|---|---|
| `CFG_NUM_ENTRIES` | `sched_cfg:16` | 8 | Records (research) or seam entries (perf-efficient) per direction. 8 since 2026-12-29 (memory-controllers MC-065), 16 before. | `core:43`, `geared:47` |
| `CFG_SCHED_CORE` | `sched_cfg:17` | 1 | Pick core, `mc_common_pkg` `MC_SCHED_*`: 1 = `BANK_PICK` (`mc_cmd_arb_bank`), 0 = the per-entry core. | `core:615`, `core:616`, `core:786` |
| `CFG_HEAD_EXACT` | `sched_cfg:18` | 0 | The store's head records are exact (`mc_cmd_arb_bank` `EXACT_REC`). | `core:787` |
| `CFG_CAM_LOOKUP` | `sched_cfg:19` | 0 | CAM lookups the pick core consumes, `mc_common_pkg` `MC_LU_*` bit mask (1 = `MC_LU_ROW_HIT`). | `core:788` |
| `CFG_REC_LOCK` | `sched_cfg:20` | 0 | `mc_cmd_arb_bank` `REC_LOCK`: the record lock (MC-043). | `core:789` |
| `CFG_GATED_ROW` | `sched_cfg:21` | 0 | `mc_cmd_arb_bank` `GATED_ROW`: a gated record is a row candidate only (MC-051). | `core:790` |
| `CFG_DUAL_ISSUE` | `sched_cfg:23` | 1 | Build the row lane. The reset of `SCHED_POLICY.dual_issue` | `core:76`, `geared:79` |
| `CFG_FAST_RD_RELEASE` | `sched_cfg:24` | 1 | Build the fast read release. Also the reset of `SCHED_POLICY.fast_rd_release` and the default of the core port `fast_rd_en_i` (history in the comment at `pkg:62-70`) | `core:217`, `core:793`, `core:856` |
| `CFG_FAST_REARM_SPAN` | `sched_cfg:25` | 1 | Fast release re-arms on the span rule (BUG-009). Also the reset of `SCHED_POLICY.fast_rearm_span` and the default of the core port `fast_rearm_span_i` (`pkg:71-75`) | `core:53`, `core:218`, `core:857` |
| `CFG_CLOSE_ON_DRAIN` | `sched_cfg:27` | 1 | Last same-row column carries auto-precharge. | `core:796` |
| `CFG_BANK_AP_DRAIN_ARMED` | `sched_cfg:28` | 0 | `mc_cmd_arb_bank` `AP_DRAIN_ARMED` (MC-034). | `core:797` |
| `CFG_BANK_DRAIN_CLOSE_ARMED` | `sched_cfg:29` | 0 | `mc_cmd_arb_bank` `DRAIN_CLOSE_ARMED` (pumice ISSUE-029). | `core:798` |
| `CFG_BANK_AP_SIBLING_HOLD` | `sched_cfg:30` | 1 | `mc_cmd_arb_bank` `AP_SIBLING_HOLD`: hold the close-page AP for a same-row sibling. (`pkg:126-134`) | `core:799` |
| `CFG_BANK_ROW_FIRE_STALE` | `sched_cfg:31` | 0 | `mc_cmd_arb_bank` `ROW_FIRE_STALE` (MC-034). | `core:800` |
| `CFG_LANE_AGED` | `sched_cfg:32` | 0 | `mc_cmd_arb_bank` `LANE_AGED`: the row lane reads the aged set (MC-058). | `core:801` |
| `CFG_PRE_COURTESY_AGED` | `sched_cfg:33` | 0 | `mc_cmd_arb_bank` `PRE_COURTESY_AGED` (MC-058). | `core:802` |
| `CFG_RESTART_QUIESCE` | `sched_cfg:34` | 0 | Close every bank and hold demand across a restart. | `core:803` |
| `CFG_HAS_RD_PRIO` | `sched_cfg:36` | 1 | Build the read-priority direction register (MC-024). (`pkg:120-125`) | `core:805` |
| `CFG_RD_PRIO_EN` | `sched_cfg:37` | 0 | Read priority enabled out of reset. The reset of `SCHED_POLICY.dir_mode`; the plane parameter it binds only seeds the knob latch, which granite does not build | `core:806` |
| `CFG_WR_STARVE` | `sched_cfg:38` | 512 | Read priority: write starvation bound, cycles. The reset of `SCHED_DIR_RP.wr_starve`; the plane parameter is unread without the knob latch | `core:807` |
| `CFG_WR_BURST` | `sched_cfg:39` | 128 | Read priority: write hold cap, columns. The reset of `SCHED_DIR_RP.wr_burst`; the plane parameter is unread without the knob latch | `core:808` |
| `CFG_DIR_OWNS_ROWS` | `sched_cfg:40` | 1 | The bus direction may close the other direction's row. (`pkg:110-119`) | `core:809` |
| `CFG_DIR_HOLD_IDLE` | `sched_cfg:41` | 8 | Hold the direction on a queued head, idle cycles. (`pkg:110-119`) | `core:810` |
| `CFG_DIR_ADAPT` | `sched_cfg:42` | 0 | Build the adaptive read / write switch. | `core:811`, `core:851` |
| `CFG_DIR_WR_HI` | `sched_cfg:43` | 0 | Adaptive switch: write-queue high threshold. A run-time tie; unread at `CFG_DIR_ADAPT` 0 | `core:852` |
| `CFG_DIR_WR_LO` | `sched_cfg:44` | 0 | Adaptive switch: write-queue release threshold. A run-time tie; unread | `core:853` |
| `CFG_DIR_IDLE` | `sched_cfg:45` | 0 | Adaptive switch: idle cycles before the other side takes the bus. A run-time tie; unread | `core:854` |
| `CFG_DIR_STARVE` | `sched_cfg:46` | 0 | Adaptive switch: starvation bound, cycles. A run-time tie; unread | `core:855` |
| `CFG_HAS_STREAK_CAP` | `sched_cfg:48` | 0 | Build the row-hit streak cap with batch fairness by AXI id (MC-037). | `core:813` |
| `CFG_STREAK_COL_N` | `sched_cfg:49` | 2048 | Streak cap column backstop, columns (MC-043). | `core:814` |
| `CFG_REC_FAIR_AGE` | `sched_cfg:50` | 0 | Record lock: age at which the streak cap acts, cycles. A run-time tie, not a plane parameter | nothing in granite |
| `CFG_FAIR_CAP` | `sched_cfg:51` | 0 | Streak cap out of reset, columns. A run-time tie, not a plane parameter | nothing in granite |
| `CFG_HAS_PAGE_POLICY` | `sched_cfg:53` | 1 | Build the run-time page-policy engine (`mc_page_policy`). | `core:91`, `geared:56` |
| `CFG_PP_TIMEOUT_CLOSE` | `sched_cfg:54` | 1 | Page policy: build the idle-timeout close. | `core:103`, `geared:59` |
| `CFG_PP_TELEMETRY` | `sched_cfg:55` | 0 | Page policy: build the telemetry counters. | `core:818` |
| `CFG_PP_OPEN_DRAIN_ARM` | `sched_cfg:56` | 0 | Page policy: drain-close predictor arms in page mode 0. | `core:819` |
| `CFG_DEMAND_PIPE` | `sched_cfg:57` | 0 | `mc_scheduler_plane` `DEMAND_PIPE`: the open-row demand vector one register later. | `core:820` |
| `CFG_BANK_TW` | `sched_cfg:59` | 5 | Per-bank timer width, bits. | `core:104`, `geared:60` |
| `CFG_BANK_EVT_REG` | `sched_cfg:60` | 1 | Bank timers load one register after the fire strobe. | `core:105`, `geared:61` |
| `CFG_HAS_STALL_STATS` | `sched_cfg:61` | 0 | Build the stall counters (`mc_cmd_arb_bank` `HAS_STALL_STATS`). | `core:824` |
| `CFG_RUNTIME_POLICY_KNOBS` | `sched_cfg:63` | 0 | Build the knob latch: the pick knobs and the read priority come from registers, taken at a quiescent point. 0: not built in granite | `core:826` |
| `CFG_RUNTIME_PICK_MODES` | `sched_cfg:65` | 1 | `SCHED_POLICY` order / row / column / access knobs are live. | `core:828` |
| `CFG_PREPICK_AP_LAST` | `sched_cfg:66` | 1 | The pre-pick close-on-drain hint (MC-031). | `core:829` |
| `CFG_AP_NEXT_ROW_EARLY` | `sched_cfg:67` | 0 | The row turn behind an auto-precharge one cycle shorter (MC-032). | `core:830` |
| `CFG_AP_GUARD_SAME_ROW` | `sched_cfg:68` | 0 | The AP column guard only for a candidate on a different row (BUG-007). | `core:831` |
| `CFG_PRE_EARLY` | `sched_cfg:69` | 0 | The demand PRE classifies with its bank's last column in the pipe (BUG-007). | `core:832` |
| `CFG_AP_ON_CONFLICT` | `sched_cfg:70` | 0 | Auto-precharge when another row's demand is queued on the bank (BUG-007). | `core:833` |
| `CFG_FR_AP_DRAIN_OPEN` | `sched_cfg:71` | 0 | Close on drain under legacy open page (BUG-007; measured, not taken). | `core:834` |
| `CFG_FR_ANRE_LANE` | `sched_cfg:72` | 0 | The early ACT also beside pending columns when the row lane runs (BUG-007). | `core:835` |
| `CFG_FR_REF_EARLY` | `sched_cfg:73` | 0 | The refresh drain PRE and the ACT behind a REF classify early (BUG-007). | `core:836` |
| `CFG_FR_PRE_HOLD_HIT` | `sched_cfg:74` | 0 | No demand PRE while the open row has live demand (ISSUE-012). | `core:837` |
| `CFG_FR_FAST_CLASSIFY` | `sched_cfg:75` | 0 | The classify cone restructured for 100 MHz, cycle-identical (scoria TASK-010). | `core:838` |
| `CFG_FR_RD_PRIO` | `sched_cfg:76` | 0 | Read-priority direction register in place of the write-drain watermarks (BUG-007). | `core:839` |
| `CFG_FR_WR_STARVE` | `sched_cfg:77` | 512 | Read priority: cycles a write may wait. | `core:840` |
| `CFG_FR_WR_BURST` | `sched_cfg:78` | 128 | Read priority: write columns per hold. | `core:841` |
| `CFG_FR_DIR_IDLE` | `sched_cfg:79` | 32 | Read priority: idle cycles before the other side takes the bus. | `core:842` |
| `CFG_ROW_HIT_HELD` | `sched_cfg:80` | 0 | The row hit held per store slot (`mc_row_hit_track`, MC-033 cut 1). | `core:843` |

: Table 16.10: `granite_sched_cfg.svh` settings

The package comment at `pkg:115-117` records that the direction-ownership
pair moved to the settings file on 2026-12-28. `granite_core` passes
`CFG_DIR_OWNS_ROWS` and `CFG_DIR_HOLD_IDLE` to the scheduler plane, which
passes them to `mc_cmd_arb_bank`
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:809-810`;
`common-ip/rtl/macro/mc_scheduler_plane.sv:1585-1586`): both are live.

## What `product_config.md` chose

`product_config.md` records the reasoning behind the package values; the
plane selection itself is the filelist `granite.f`
(`perf-efficient-ip/granite-ddr2-lpddr2/config/product_config.md:3-8`). Its
choices, as of its 2026-12-20 status line (`cfg:10-18`):

- **Store.** The per-bank FIFO store (`STORE_BACKEND` 1), 16 slots per
  direction (the file's value; the build runs 8 since 2026-12-29 (memory-controllers MC-065), and the file has not been updated), pool-deep bank queues, `BANK_CAP_MIXED` 6, `HAS_AGE` 0, head2 on,
  head bypass and AR direct on, registered pop off, no combining on the FPGA
  SKU. Only each bank's head and head2 records issue; the Micro Architect's
  "option A" rules out a record store or CAM for granite (`cfg:25`). The
  entry store (`STORE_BACKEND` 0) was archived on 2026-12-27 (`cfg:26` and `cfg:30` still call it kept for A/B). The
  record store ran on granite from 2026-12-15 to 2026-12-18 and was
  reverted (`cfg:14-17`, `cfg:30`); of the three controllers in these books
  only pumice builds it. The file is behind the RTL on one point: the RTL
  default is `HAS_AGE` 1 since memory-controllers MC-058
  (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:58`),
  with the age read from the queue (`gaxi_age_fifo_sync`).
- **Scheduler.** BANK_PICK with direction ownership, read-priority register,
  close-page sibling hold, close-on-drain, fast read release with span
  re-arm, and the row lane; no record lock, streak cap or adaptive
  read / write switch; external-init mode; no command history (`cfg:28`).
- **Refresh.** Reduced option set: postpone, pull-in, per-bank refresh and
  drain burst all 0 (`cfg:44-55`).
- **Absent planes.** `mc_storage_plane` and `mc_ras_plane` (`cfg:30-31`).
- **axi4-plane.** AR-order return ring, no snarf, no narrow pack on the FPGA
  SKU, the four read-latency knobs on (`cfg:24`). The file is behind the
  RTL here as well: it predates the single axi4-plane of 2026-12-27. Two of
  the four read-latency knobs (`GRANITE_RD_RET_BYPASS`,
  `GRANITE_RD_RET_FALLTHRU`) still reach the plane; the other two
  (`GRANITE_RD_AR_STAGE_REG`, `GRANITE_RD_MERGE_MARK_REG`) are no longer
  read (Table 16.2).
- **CSR.** `granite_csr.rdl` keeps pumice's addresses; absent features are
  reserved, not deleted; `wr_batch_max` and `gear_ratio` are read-only at
  build values (`cfg:97-109`).
- **Board results.** 75 MHz build: 7,982 LUT / 5,715 FF for the routed
  controller; 100 MHz: 8,275 LUT / 5,716 FF at WNS +0.023 ns, which the file
  calls marginal, not closure (`cfg:111-118`). These are the file's
  2026-12-20 numbers, taken with `HAS_AGE` 0; the current area and timing are
  in the chapter on area and timing. Depth 8 against 16 is measured at
  `cfg:59-67`.
- **Left open by the file.** ODT behavior (`cfg:95`). Its status line, dated
  2026-12-20, records the formal pass as still to run (`cfg:17`).

## The FPGA SKU and the research configuration

### Rule

The RTL defaults are the FPGA SKU (the Micro Architect, 2026-11-08: "the
FPGA SKU is the configuration"). The two parameters that differed between
the SKU and the research configuration are `STORE_MERGE_EN` and `NARROW_EN`,
both 0 by default
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:106-107`;
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:62-63`).

**The research configuration no longer builds.** Since the single
axi4-plane of 2026-12-27, `granite_core` stops elaboration when
`STORE_MERGE_EN`, `HAS_SNARF` or `SHARED_ADDR_MAP` is 1
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:487-489`):
the single `mc_axi4_plane` builds no read / write combining, no snarf and
no shared address mapper. `GRANITE_RESEARCH_CFG` still makes `char_top`
pass `STORE_MERGE_EN` = 1, so a board build with that define stops at
elaboration. The same holds for the per-knob defines
`GRANITE_STORE_MERGE_EN`, `GRANITE_HAS_SNARF` and `GRANITE_SHARED_ADDR_MAP`
when they are set to 1 (Table 16.5). `NARROW_EN` = 1 on its own still
builds: the narrow pack is inside the axi4-plane and needs the read return
ring, which granite has (`granite_core.sv:504`, `:508`;
`common-ip/rtl/macro/mc_axi4_plane.sv:197-199`). No granite build has read /
write combining; `STORE_STATS_MERGE` and `STORE_STATS_RD_MERGE` read 0 in
every build (`granite_core.sv:697-698`).

| Define | Set by | Effect |
|---|---|---|
| `GRANITE_RESEARCH_CFG` | env `GRANITE_RESEARCH_CFG` not empty and not 0 (`tcl:169-172`) | `char_top` passes `STORE_MERGE_EN` = 1 and `NARROW_EN` = 1 to the harness, overriding `GRANITE_STORE_MERGE_EN` (`char_top:594-599`). `granite_core` then stops elaboration on `STORE_MERGE_EN` = 1, so this define no longer produces a build |
| `GRANITE_FPGA_SKU` | env `GRANITE_FPGA_SKU` | Nothing: the tcl prints a note and adds no define (`tcl:173-175`); no RTL file tests it |

: Table 16.3: SKU-selection defines

### Build hierarchy on the board

The board top is `granite_char_top` (`TOP` in
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/Makefile:13`).
It instantiates `granite_char_harness` as `u_harness`
(`char_top:528-639`), which instantiates `granite_char_macro` as `u_dut`
(`harness:689-733`), which instantiates `granite_top_geared` as `u_ctrl`
(`macro:709-750`). The macro feeds `dfi_clk` and `dfi_rstn` from the
controller clock and reset, so the board has no DFI crossing
(`macro:753-754`), and converts APB to the PeakRDL cpuif with
`apb4_to_peakrdl` (`macro:642-666`).

`create_project.tcl` sets the Vivado top property to `ddr2_char_top`
(`tcl:285-287`), a module name that is not in the granite filelist; the
Makefile's `TOP` is `granite_char_top`. The shared flow records that the
implementation run names the bitstream after `granite_char_top`
(`make/fpga_flow.mk:126-127`), so the build resolves to that module. The
name in the tcl is stale; see "Open questions and stale comments". The
constraints file is `fpga/constraints/ddr2_char_top.xdc` (`tcl:293-295`).

### Values the board build elaborates

Table 16.4 traces every controller parameter the board stack sets. A
parameter not listed takes the `granite_top_geared` default (Table 4.1).

| Parameter at `granite_top_geared` | Board value | Set at |
|---|---|---|
| `HOST_AXI_DATA_WIDTH` | 64 (128 at DFI 1:4) | `char_top:209-218`, through `harness` and `macro:710` |
| `DRAM_BEAT_WIDTH`, `DRAM_DEVICE_WIDTH` | 32, 16 | `char_top:219-220` |
| `DFI_RATE` | 2 (4 at DFI 1:4) | `char_top:221-228` |
| `DRAM_BL` | 4 (8 at DFI 1:4) | `char_top:231-235` |
| `ROW_WIDTH` | 13 | `char_top:29` |
| `COL_WIDTH`, `NUM_BANKS`, `NUM_RANKS` | 10, 8, 1 | `macro:44-47` |
| `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH` | 8, 32 | `harness:26-28`, `macro:711-712` |
| `NUM_ENTRIES` | 8 (16 until 2026-12-29 (memory-controllers MC-065)) | `harness:84`, as `WR_CAM_DEPTH` (`harness:700`, `macro:721`) |
| `RD_RET_DEPTH` | 64 | `char_top:615-619` |
| `CSR_ADDR_W` | 12 | `macro:38`, `macro:723` |
| `HAS_LPDDR2` | 0 | `char_top:536` |
| `DFI_CDC_EN` | 0 | `harness:61`, `macro:52` |
| `MON_ACLK_MHZ` | `FPGA_CLK_HZ / 1e6`: 75, 100 at `GRANITE_SYS_100`, or 66 at `GRANITE_SYS_66` | `harness:721`, `char_top:632-638` |
| `STORE_BACKEND`, `DUAL_ISSUE`, `DIR_BATCH_MAX`, `BANK_FIFO_DEPTH`, `HEAD2_EN`, `FIXED_TIMINGS` | 1, 1, 255, 0 (0 = as deep as the pool, 8), 1, 0 (the board build passes 1) | `harness:85-91` |
| `HAS_SNARF`, `INTAKE_FIFO_DEPTH`, `AXI_SKID_DEPTH`, `SHARED_ADDR_MAP` | 0, 0, 2, 0 | `harness:63-66` |
| `HAS_PAGE_POLICY`, `BANK_CAP_MIXED`, `HAS_AGE`, `GRANITE_PERF_CNT`, `STORE_MERGE_EN`, `NARROW_EN`, `PP_TIMEOUT_CLOSE`, `HAS_MON`, `BANK_TW` | 1, 6, 1, 0, 0, 0, 1, 0, 5 | `harness:68-76`. `GRANITE_PERF_CNT` has no define in `char_top` and no knob in the tcl, so the board build has no performance counters (`harness:71`, `macro:62`, `macro:734`) |
| `DFI_CMD_FIFO_DEPTH`, `DFI_WD_FIFO_DEPTH`, `DFI_RD_FIFO_DEPTH` | 4, 16, 4 | `harness:77-79` |
| `BANK_EVT_REG`, `CMD_DELAY`, `AGE_WIDTH`, `MON_UNIT_ID`, `MON_AGENT_*`, `T_*` | top defaults (1, 0, 16, `8'h20`, `16'h0010..12`, Table 4.1) | not passed by `macro:709-750` |

: Table 16.4: Board build parameter trace

The DFI 1:4 builds keep the host port at the core width so that the
converters stay bypassed (`char_top:209-215`).

## Board build knobs

### Controller knobs from the environment

`create_project.tcl` turns each of these environment variables, when set and
not empty, into a Verilog define `NAME=value` (`tcl:176-181`).
`granite_char_top` passes the define to the harness parameter of the same
role (`char_top:537-630`). Unset means the RTL default, which is the SKU.

| Environment variable / define | Harness parameter | `char_top` lines |
|---|---|---|
| `GRANITE_FIXED_TIMINGS` (unset = 1, with `GRANITE_FIXED_T` derived for the build clock; 0 = runtime registers) | `FIXED_TIMINGS`, `FIXED_T` | `create_project.tcl` |
| `GRANITE_NUM_ENTRIES` | `NUM_ENTRIES` | `:540-542` |
| `GRANITE_DIR_BATCH_MAX` | `DIR_BATCH_MAX` | `:543-545` |
| `GRANITE_STORE_BACKEND` | `STORE_BACKEND` | `:546-548` |
| `GRANITE_STORE_QUEUES` | `STORE_QUEUES` | `:549-551` |
| `GRANITE_BANK_FIFO_DEPTH` | `BANK_FIFO_DEPTH` | `:552-554` |
| `GRANITE_HEAD2_EN` | `HEAD2_EN` | `:555-557` |
| `GRANITE_DFI_CDC_EN` | `DFI_CDC_EN` | `:558-560` |
| `GRANITE_HAS_SNARF` (1 stops elaboration) | `HAS_SNARF` | `:561-563` |
| `GRANITE_INTAKE_FIFO_DEPTH` (no effect: the core does not connect it) | `INTAKE_FIFO_DEPTH` | `:564-566` |
| `GRANITE_AXI_SKID_DEPTH` | `AXI_SKID_DEPTH` | `:567-569` |
| `GRANITE_SHARED_ADDR_MAP` (1 stops elaboration) | `SHARED_ADDR_MAP` | `:570-572` |
| `GRANITE_HAS_PAGE_POLICY` | `HAS_PAGE_POLICY` | `:573-575` |
| `GRANITE_BANK_TW` | `BANK_TW` | `:576-578` |
| `GRANITE_BANK_CAP_MIXED` | `BANK_CAP_MIXED` | `:579-581` |
| `GRANITE_HAS_AGE` | `HAS_AGE` | `:582-584` |
| `GRANITE_STORE_MERGE_EN` (ignored under `GRANITE_RESEARCH_CFG`; 1 stops elaboration) | `STORE_MERGE_EN` | `:594-599` |
| `GRANITE_HAS_MON` | `HAS_MON` | `:600-602` |
| `GRANITE_PP_TIMEOUT_CLOSE` | `PP_TIMEOUT_CLOSE` | `:603-605` |
| `GRANITE_DFI_CMD_FIFO_DEPTH` | `DFI_CMD_FIFO_DEPTH` | `:606-608` |
| `GRANITE_DFI_WD_FIFO_DEPTH` | `DFI_WD_FIFO_DEPTH` | `:609-611` |
| `GRANITE_DFI_RD_FIFO_DEPTH` | `DFI_RD_FIFO_DEPTH` | `:612-614` |
| `GRANITE_DUAL_ISSUE` (own block, `tcl:227-233`) | `DUAL_ISSUE` | `:628-630` |

: Table 16.5: Controller build knobs

Two defines that `char_top` reads have no environment path in the tcl:
`GRANITE_RD_RET_DEPTH` (default 64, `char_top:615-619`) and
`GRANITE_RD_DBG_FIFO` (default 0, `char_top:620-624`). The tcl exports
`PUMICE_RD_RET_DEPTH` and `PUMICE_RD_DBG_FIFO` instead (`tcl:257-260`,
`tcl:279-282`), which no granite board file reads. Neither can be set from
the granite `make` flow without editing a file.

`GRANITE_PERF_CNT` is a parameter of the char harness and macro (default 0,
`harness:71`, `macro:62`), so the perf proxy in simulation can set it to 1.
The board top and the tcl have no knob for it, so the granite board always
builds 0: no granite bitstream carries the performance counters. gabbro's
board build is the opposite: its board Makefile defaults its counter
parameter to 1 (the performance-counter chapter, section "Per controller").

### Other build defines

| Define | Set by | Effect |
|---|---|---|
| `USE_ASYNC_RESET` | always (`tcl:154`) | Async-reset variant of the reset macros |
| `DDR2_CHAR_SYNTH` | always (`tcl:157`) | Real MMCM, BUFG and IDELAYCTRL in `char_top`; without it every clock aliases `CLK100MHZ` (`char_top:96-193`) |
| `PUMICE_SYS_75` | default on; env `PUMICE_SYS_75=0` turns it off (`tcl:200-209`) | No granite effect: `char_top` does not test it. With it off the tcl still prints "66.67 MHz", but `char_top` builds its default 75 MHz plan |
| `GRANITE_SYS_100` | env `GRANITE_SYS_100` (`tcl:214-218`) | 100 MHz clock plan and `FPGA_CLK_HZ` 100 MHz |
| `GRANITE_DFI4`, `GRANITE_DFI4_100` | env of the same name (`tcl:107-118`, `tcl:234-242`) | DFI 1:4 clock plan, four-phase `a7ddrphy` netlist, `DFI_RATE` 4, `DRAM_BL` 8, 128-bit host |
| `GRANITE_SYS_66` | no tcl path; a define only | 66.67 MHz plan and `FPGA_CLK_HZ` (`char_top:99-106`, `char_top:632-633`) |
| `GRANITE_EXT_CLIENT` | no tcl path; the client rig's filelist | Inserts `granite_ext_client` between the engines and the controller (`char_top:263-272`, `char_top:368-475`) |
| `PUMICE_ENHANCED`, `PUMICE_BANK_SCHED` | env of the same name (`tcl:261-274`) | No granite effect: `PUMICE_ENHANCED` is tested only inside `mc_cmd_arb_frfcfs` (`common-ip/rtl/fub/mc_cmd_arb_frfcfs.sv:1501`), which the BANK_PICK build does not elaborate |

: Table 16.6: Other build defines

### Clock points

The MMCM runs from the 100 MHz board clock; the `a7ddrphy` serializers take
`sys` as CLKDIV and `sys2x` (1:2) or `sys4x` (1:4) as CLK, so the fast clock
must be an exact multiple of `sys` (`char_top:125-130`).

| Profile | Selecting define | `aclk` (sys) | Fast clock | DDR2 rate | `DFI_RATE` / `DRAM_BL` | `FPGA_CLK_HZ` | `char_top` lines |
|---|---|---|---|---|---|---|---|
| Default, the characterization design point | none | 75 MHz | sys2x 150 MHz | DDR2-300 | 2 / 4 | 75 MHz | `:137-145`, `:633-634` |
| 100 MHz | `GRANITE_SYS_100` | 100 MHz | sys2x 200 MHz | DDR2-400 | 2 / 4 | 100 MHz | `:125-136`, `:631-632` |
| 1:4 at 75 MHz | `GRANITE_DFI4` | 75 MHz | sys4x 300 MHz | DDR2-600 | 4 / 8 | 75 MHz | `:116-124` |
| 1:4 at 100 MHz | `GRANITE_DFI4_100` | 100 MHz | sys4x 400 MHz | DDR2-800 | 4 / 8 | 75 MHz unless `GRANITE_SYS_100` is also set | `:107-115`, `:629-635` |
| 66.67 MHz fallback | `GRANITE_SYS_66` | 66.67 MHz | sys2x 133.3 MHz | DDR2-266 | 2 / 4 | 66.67 MHz | `:99-106`, `:629-630` |

: Table 16.7: Board clock points

The MMCM selection order is `GRANITE_SYS_66`, then `GRANITE_DFI4_100`, then
`GRANITE_DFI4`, then `GRANITE_SYS_100`, then the default (`char_top:99-145`).
`IDELAYCTRL` always gets 200 MHz (`char_top:105,114,123,135,143`). The
`aclk` reset is released only when the reset synchronizer, the MMCM lock and
the `IDELAYCTRL` ready are all high (`char_top:196`).

`FPGA_CLK_HZ` sets the UART bit period and the Ocelus plane's
`MON_ACLK_MHZ` (`harness:239`, `harness:721`). The `GRANITE_DFI4_100` build
runs `aclk` at 100 MHz, but `FPGA_CLK_HZ` follows only `GRANITE_SYS_66` and
`GRANITE_SYS_100` (`char_top:632-638`), and the tcl does not add
`GRANITE_SYS_100` for that build (`tcl:112-114`, `tcl:234-242`). A
`GRANITE_DFI4_100` build therefore needs `GRANITE_SYS_100=1` as well; see
"Open questions and stale comments".

Every timer CSR is a count of `aclk` cycles, so a clock change invalidates
the whole timing CSR set; the host programs it from the build clock
(`perf-efficient-ip/granite-ddr2-lpddr2/config/product_config.md:90-93`).
The `T_*` defaults are the 75 MHz values
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:137-141`).

## Runtime CSRs against build parameters

A knob is either a build parameter (fixed in the bitstream) or a CSR field
(changed by software). Some features need both: the parameter builds the
logic and the CSR selects it. Field-level detail is in
[Chapter 15](../ch08_registers/01_csr_map.md).

| Feature | Build parameter | Runtime CSR |
|---|---|---|
| Store depth, backend, queues, head2, caps, age | `NUM_ENTRIES`, `STORE_BACKEND`, `STORE_QUEUES`, `HEAD2_EN`, `BANK_FIFO_DEPTH`, `BANK_CAP_MIXED`, `HAS_AGE` (`STORE_MERGE_EN` must be 0) | `SCHED_POLICY.age_thresh` (reset 4; acts with `HAS_AGE` 1, the default) |
| Pick core | `CFG_SCHED_CORE` in the settings file (not a parameter of the core or the top) | `SCHED_POLICY.{order_mode, row_sel, col_sel, access_pref, prio_sub, qos_en}`: inert at granite's pick core, the bank pick |
| Direction register | `CFG_HAS_RD_PRIO` in the settings file (builds read priority), `DIR_BATCH_MAX` (batch cap) | `SCHED_POLICY.dir_mode`, `SCHED_DIR_RP.{wr_starve, wr_burst}`, `SCHED_WR_WM.{wr_high_wm, wr_low_wm}`; `SCHED_WR_WM.wr_batch_max` is read-only at 255 |
| Row lane | `DUAL_ISSUE` | `SCHED_POLICY.dual_issue`, `DFI_PHASE.row_phase` (core gate, `core:425-428`) |
| Page policy | `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE` (defaults `CFG_HAS_PAGE_POLICY`, `CFG_PP_TIMEOUT_CLOSE`) | `PAGE_POLICY_CFG.policy_mode`, `PAGE_TIMEOUT_CFG.tr_init`, `REFRESH_TUNING.page_policy_or` (read while `policy_mode` is not 1, 2 or 3) |
| Address map | none (`SHARED_ADDR_MAP` must be 0) | `ADDR_MAP.{bank_lsb, hash_en, hash_seed}` |
| JEDEC timings | `FIXED_TIMINGS`, `T_*` (constants at 1) | `TIMINGS_*` (read-only constants at `FIXED_TIMINGS` 1, except tREFI) |
| Refresh | `REF_HAS_*` all 0 (`core:778-781`) | `TIMINGS_RFC_REFI`, `PHY_TIMING.refresh_burst` |
| Init | none | `INIT_TIMING0/1`, `MR0`..`MR3`, `LP_MR1_OP`..`LP_MR3_OP`, `CTRL.init_force_restart` |
| DFI gear and burst | `DFI_RATE`, `DRAM_BL` | `DFI_PHASE.{rd_phase, wr_phase, row_phase, bl}`, `PHY_TIMING.{t_phy_wrlat, t_rddata_en, memtype}`; `DFI_PHASE.gear_ratio` is read-only at `$clog2(DFI_RATE)` |
| DFI crossing, FIFO depths | `DFI_CDC_EN`, `DFI_*_FIFO_DEPTH` | none |
| LPDDR2 training | `HAS_LPDDR2` (0 on the board; 1 in simulation only) | `CAL_CTRL`, `CAL_ZQ_INTERVAL`, `CAL_ZQ_TIMING`, `CAL_TRAIN_TIMING` |
| axi4-plane | `NARROW_EN`, `AXI_SKID_DEPTH`, `RD_RET_DEPTH` (`HAS_SNARF` must be 0; `INTAKE_FIFO_DEPTH` is not connected) | none |
| Fast release | `CFG_FAST_RD_RELEASE` in the settings file (builds it), `FAST_REARM_SPAN` (builds the span re-arm; default `CFG_FAST_REARM_SPAN`) | `SCHED_POLICY.fast_rd_release` and `SCHED_POLICY.fast_rearm_span`, both reset 1 (`geared:631-632`, `core:856-857`). Fields since MC-063; before it both were tied in the core |
| Return-ring latency knobs | `GRANITE_RD_*`, `GRANITE_STORE_*`, `GRANITE_DFI_CMD_FALLTHRU` | none |
| Knob latch | `CFG_RUNTIME_POLICY_KNOBS` 0: not built | none: `SCHED_KNOBS` and `SCHED_FR_DIR` are holes in granite's map |
| Performance counters | `GRANITE_PERF_CNT` | `PERF_CTRL.snap`; `PERF_INFO.built` reads the parameter |
| Ocelus | `HAS_MON`, `MON_*` | `MON_*` registers |

: Table 16.8: Build parameters and runtime CSRs

On the board the characterization host programs each cell's best runtime
setting from `cell_tuning.py`; `TEST_CELL_TUNE=0` runs every cell at the
power-on value (`cfg:83-89`). The reset values are the most generic setting
(`cfg:83-85`).

## Filelists

### `granite.f`

`granite.f` is the plane selection: per the common HAS a product is a
configuration of the common stack, and this filelist is that configuration
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/filelists/top/granite.f:1-15`).
In order it includes:

| Entry | Pulls in | Line |
|---|---|---|
| `+incdir+` of `rtl/includes` | the controller's own include directory, so `granite_sched_cfg.svh` resolves | `:16-17` |
| `includes/granite_pkg.f` | `reset_defs.svh`, `mc_common_pkg` (by its own filelist) and `granite_pkg.sv`, with the common-ip and AMBA include directories (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/filelists/includes/granite_pkg.f:1-6`) | `:18` |
| `common-ip/.../macro/mc_axi4_plane.f` | the axi4-plane closure (`mc_axi4_plane` and what it instantiates) | `:19` |
| `common-ip/.../macro/mc_store_bank_fifo.f` | the storage-plane: `mc_rec_pkg`, the store core by its own filelist `fub/mc_bank_fifo_store.f`, and `mc_store_bank_fifo.sv` | `:20` |
| `common-ip/.../fub/mc_bank_head_records.f` | head-record builder (no longer instantiated by `granite_core`) | `:21` |
| `common-ip/.../macro/mc_init_plane.f` | init plane | `:22` |
| `common-ip/.../macro/mc_scheduler_plane.f` | scheduler plane | `:23` |
| `common-ip/.../macro/mc_training_plane.f` | training plane | `:24` |
| `common-ip/.../macro/mc_dfi_2p1_plane.f` | DFI 2.1 plane | `:25` |
| `common-ip/.../macro/mc_ocelus_plane.f` | Ocelus plane | `:26` |
| `common-ip/.../fub/mc_perf_counters.f` | performance counters, listed unconditionally although generate-gated | `:27-28` |
| `common-ip/.../fub/mc_age_perf_counters.f` | pool-age and queue-depth counters (MC-058), listed unconditionally although generate-gated | `:29` |
| `granite_core.sv` | the core | `:30-31` |

: Table 16.9: `granite.f` contents

One storage-plane, `mc_store_bank_fifo` with the store core
`mc_bank_fifo_store` inside it, is compiled into every build
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:614-618`).
`granite.f` does not include the CSR block or the top. The
header comment of `granite.f` lists `mc_store_bank_fifo`
(`granite.f:6-14`).

### `granite_top_geared.f`

Includes `granite.f`, then `granite_csr.f` (the generated
`granite_csr_pkg.sv` and `granite_csr.sv`), then the converter primitives
`axi_data_upsize.f` and `axi_data_dnsize.f` and the two
`axi4_dwidth_converter_{wr,rd}.f`, then `granite_top_geared.sv`
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/filelists/top/granite_top_geared.f:7-20`;
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/filelists/top/granite_csr.f:2-3`).
The converters are compiled even when the build bypasses them.

### `granite_all.f`

The lint closure for the area: the AMBA include directory, `granite_pkg.f`,
`granite_csr.f`, the six common-ip plane filelists, the storage-plane
filelist `mc_store_bank_fifo.f` and the head-record builder, then
`granite.f` and `granite_top_geared.f`
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/filelists/granite_all.f:10-32`).
Every block reaches it more than once (once directly, once through
`granite.f`, and again through `granite_top_geared.f`, which includes
`granite.f`); the duplicates are the same files. `mc_perf_counters` and
`mc_age_perf_counters` reach it only through `granite.f`.

### Board filelist

The board build expands
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/filelists/granite_char_harness.f`
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/Makefile:14`),
which includes the macro's filelist and, through it, the controller
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/filelists/granite_char_harness.f:15-16`).
The tcl drops the Verilator stubs and the `a7ddrphy` simulation stub, and
adds the generated `a7ddrphy` netlist for the selected phase count
(`tcl:92-125`).

## Verification suites

granite has two simulation suites under
`perf-efficient-ip/granite-ddr2-lpddr2/dv/tests/`: the macro suite, new with
memory-controllers MC-063, and the top suite. Both are run through the area
Makefile, from a clean build. The results below are the func level, from
clean, on 2026-12-28. The board result for MC-063 is in Chapter 17, section
"The scheduler convergence build, 2026-12-28 (MC-063)": 285 cells and 0
mismatches at 75 and at 100 MHz, bandwidth unchanged, on the uncommitted
tree (see also the convergence chapter of the common-ip MAS, "What was built
and measured").

### Macro suite

| Test file | What it checks |
|---|---|
| `macro/test_granite_store_sched_planes.py` | The controller's store (`mc_store_cam` or `mc_store_bank_fifo`) feeding `mc_scheduler_plane`, bound as the core binds it, on the shared bench `common-ip/dv/rtl/mc_store_sched_planes_tb_top.sv` with `common-ip/dv/tbclasses/mc_store_sched_planes_tb.py`. Checkers: once (every burst pushed is issued exactly once), order (the order the store promises), timing (the command stream against the JEDEC timing checker), starve (no burst waits past the starvation bound). granite's store is `mc_store_bank_fifo`, at granite's DDR2 point |
| `macro/test_granite_sched_binding.py` | Pure Python. The instance binds every policy parameter of the plane from the settings file, the file includes the settings file, and the shared bench builds this controller's store and plane with the core's values. |
| `macro/test_granite_csr_map.py` | Pure Python. The scheduler register block in the generated map: offsets, fields, bits and resets against the block's table and the settings file; unbuilt registers absent and their offsets empty. |

: Table 16.11: granite macro suite

Result: 4 passed.

Two common-ip tests cover granite together with the other controllers.
`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` holds the settings
files comparable, the binding form of every instance, the register resets
against the settings and the holes rule across the maps.
`common-ip/dv/tests/macro/test_mc_store_sched_planes_faults.py` is the
mutation check of the shared bench: 9 injected bench faults per controller,
each of which must be reported by the checker named for it. The two
bank-group faults apply only where `NUM_BG` is above 1 and are not made for
granite, which injects the other 7
(`common-ip/dv/tbclasses/mc_store_sched_planes_tb.py:966-969`). The common-ip
macro suite result is 252 passed, 1 skipped and 6 expected failures.

### Top suite

| Test file | What it checks |
|---|---|
| `top/test_granite_core.py` | End-to-end smoke of `granite_core` against a DFI memory model: write and read bursts with the data checked; further cells for narrow transfers, the page modes (same-row and conflict traffic), B order for back-to-back and constrained AW, and a B-channel stall. The combining cells run with `STORE_MERGE_EN` 0 only |
| `top/test_granite_core_fast_rearm.py` | The fast read release re-arm (memory-controllers BUG-009): single reads, open loop, at a fixed AR period, behind a write phase and after an idle, under the default (span) rule and the idle-run rule |
| `top/test_granite_bankfifo_gap.py` | Column-major BL8 traffic to one bank with an idle gap between transactions and refresh firing in the gaps (memory-controllers MC-003): a hang or a data mismatch fails |
| `top/test_granite_bankfifo_debug.py` | A cycle trace of the bank-FIFO head path around the read-slot lifetime (MC-003); a debug aid, not a regression gate by its own description |
| `top/test_granite_top_geared.py` | `granite_top_geared`: the register block to core configuration wiring, the converter bypass, and the init handshake driven as the board host drives it, at the Nexys A7 geometry |
| `top/test_granite_top_unaligned.py` | Beat-aligned transfers that are not aligned to a DRAM burst, through the single axi4-plane and the per-bank FIFO storage-plane (memory-controllers BUG-010, MC-062) |
| `top/test_granite_top_perf.py` | `GRANITE_PERF_CNT` 1: the `PERF_*` counters against what the bench measures from the DFI pins and the AXI port |
| `top/test_granite_ocelus.py` | The Ocelus plane with `HAS_MON` 1: the `MON_*` registers, the packets written to the trace window and the error window, decoded with the shared harness |
| `top/test_granite_lpddr2_dq_cal.py` | LPDDR2 DQ calibration on the bank pick (memory-controllers BUG-015, BUG-017), with granite's own generated register map |

: Table 16.12: granite top suite

Result: 47 passed, 5 skipped and 1 expected failure.

## Open questions and stale comments

1. `create_project.tcl:285` sets the Vivado top to `ddr2_char_top`, which is
   not a module of the granite build. The build still produces
   `granite_char_top`, but the script names a module it does not compile.
2. `GRANITE_DFI4_100` without `GRANITE_SYS_100` builds a 100 MHz `aclk` with
   `FPGA_CLK_HZ` at 75 MHz (`char_top:107-115`, `char_top:632-638`).
   Consequence: the UART bit period is computed for the wrong clock
   (`harness:239`), so the host link runs at 4/3 of the intended baud rate,
   and `MON_ACLK_MHZ` is 75 on a 100 MHz clock.
3. `PUMICE_SYS_75=0` makes the tcl print "66.67 MHz" (`tcl:206-208`), but
   `granite_char_top` does not test `PUMICE_SYS_75` and builds its default 75
   MHz plan. The banner is wrong for granite in that case.
4. `GRANITE_RD_RET_DEPTH` and `GRANITE_RD_DBG_FIFO` have no environment path:
   the tcl exports the `PUMICE_`-named defines, which granite's board top
   does not read (`tcl:257-260`, `tcl:279-282`, `char_top:615-624`).
5. `product_config.md` records `HAS_AGE` 1 (`cfg:25`), as the RTL default
   (`granite_top_geared.sv:58`); its board area and timing were taken
   before the pool age (`cfg:111-118`).
6. `GRANITE_SEAM_N` (since 2026-12-28), `GRANITE_ENTRY_STORE_DEPTH`,
   `GRANITE_ACLK_MHZ` and `GRANITE_DFI_MHZ` are read by nothing (Table 16.2). `GRANITE_ACLK_MHZ` is 75 while the top's
   `MON_ACLK_MHZ` default is 100 (`granite_top_geared.sv:68`); the board rig
   passes the real clock, a build that takes the default does not.
