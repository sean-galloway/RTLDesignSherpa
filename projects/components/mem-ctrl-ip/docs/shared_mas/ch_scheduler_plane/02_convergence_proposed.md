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


# The Scheduler Convergence: One Plane Binding, One Scheduler Register Block, One DV Shape

**Status: BUILT on 2026-12-28 (MC-063), not committed. Simulation and lint are
complete; the board pass is complete on pumice, granite, scoria and gabbro
(see "What was built and measured").** Asked by the Micro Architect on 2026-12-28:
"can you converge the scheduler plane, please? also, each mem-ctrl-ip must have
macro and top DV suites. I understand some cfgs must be different from tech to
tech or from research to perf-efficient. However try to converge the register
map and reset values as much as possible."

This chapter is the record of the change: what the five controllers looked
like before, what was specified, and what was built and measured. The plane
chapter, the scheduler register chapter and each controller's register and
verification chapters describe the RTL as it is now.

**Read as the record of 2026-12-28.** Three things this chapter says were
true that day and changed on 2026-12-29: andesite has a register map
(`andesite_csr`) and two tops, so its scheduler inputs come from the register
block and its `test_andesite_csr_map` runs; diorite has RTL (`diorite_core`,
`diorite_top_geared`, `diorite_csr`), binds `mc_scheduler_plane` from its
settings file with the same form, and carries the macro and top suites of
Part 3; and andesite builds 16 flat banks {BG, BA} instead of 8
(memory-controllers BUG-026). The tables below are left as measured on
2026-12-28; the present state is in the plane chapter and the scheduler
register chapter.

## Where the five controllers stood before

Every controller already built the same module, `mc_scheduler_plane`, on the
same pick core (`mc_cmd_arb_bank`). What differs is how each one binds it, how
its settings reach it at run time, and what its register map calls them.

| Item | pumice | scoria | andesite | granite | gabbro |
|---|---|---|---|---|---|
| Policy parameters bound `.X(CFG_X)` | 5 | 14 | 8 | 13 | 13 |
| Policy parameters bound to a literal, an alias or an expression | 34 | 27 | 17 | 12 | 11 |
| Policy knob latch (`RUNTIME_POLICY_KNOBS`) | no | yes | no | no | no |
| Read priority enable | build parameter | `SCHED_KNOBS.bank_rd_prio` | build parameter | `SCHED_POLICY.dir_mode` | `SCHED_POLICY.dir_mode` |
| Read priority bounds | build parameters | `SCHED_BANK_DIR` at 0x1A8 | build parameters | `SCHED_DIR_RP` at 0x194 | `SCHED_DIR_RP` at 0x194 |
| Adaptive switch thresholds | `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE` | build parameters | build parameters | not built | not built |
| Streak cap enable | `SCHED_FAIR_CFG` bit 0 | `SCHED_FAIR_CFG` bit 1 | build parameter | not built | not built |
| Fast release fields in `SCHED_POLICY` | bits 13, 14 | bit 13 | none (no map) | none | none |
| `TIMINGS_RP_AP` offset | 0x078 | 0x078 | no map | 0x050 | 0x050 |
| Macro suite | 1 file, pure Python | 1 file, pure Python | 4 files | none | none |
| Top suite | 23 files | 2 files | 1 file | 9 files | 5 files |

: Table CV.1: The scheduler plane binding, register block and DV suites before the change

Diorite had a settings file and no RTL on 2026-12-28; it had nothing to bind
and nothing to test. Its core was written on 2026-12-29 (memory-controllers
MC-066) to the converged form of this chapter.

## Block diagram

### Figure CV.1: One path from the settings file and the register block to the plane

![Scheduler settings path](../assets/graphviz/sched_settings_path.png)

**Source:** [sched_settings_path.dot](../assets/graphviz/sched_settings_path.dot)

## The specification

Parts 1 to 3 are the specification as it was written before the build. In
them "today" means before the change. "What was built and measured" follows.

## Part 1: one binding of `mc_scheduler_plane`

1. **Every policy parameter comes from the settings file.** In all five
   instances a policy parameter `X` of `mc_scheduler_plane` is bound
   `.X(CFG_X)`. No literal, no alias (`BP_*`, `BANK_*`, `HR_*`), no
   expression. The settings files grow from 29 to one line per policy
   parameter of the plane; the names stay `CFG_<plane parameter name>`, in the
   same order in all six files. Geometry and wiring parameters (`NUM_RANKS`,
   `NUM_BANKS`, `NUM_BG`, `ROW_WIDTH`, `COL_WIDTH`, `AXI_ID_WIDTH`,
   `CMD_DELAY`, `CMD_FIFO_DEPTH`, `MAINT_EXTRA_WIDTH`, `HIST_*`,
   `CMD_HISTORY_EN`, `HAS_ZQ`, `HAS_REFRESH_CTRL`, `HAS_INIT_SEQUENCER`,
   `HAS_MODE_REGISTER`, `REF_HAS_*`) are not policy and stay bound by the core.
2. **One exception form, for tests.** Where a test or a top overrides a setting
   today, the core keeps a parameter with the plane's own name whose default
   is the setting: `parameter bit X = CFG_X`, bound `.X(X)`. Every other alias
   is removed.
3. **One run-time path.** The knob latch resets every value it holds from a
   parameter, read priority included: the latch's `r_rp_en`, `r_rp_starve` and
   `r_rp_burst` reset to `CFG_RD_PRIO_EN`, `CFG_WR_STARVE` and `CFG_WR_BURST`
   (today 0, 512 and 128 as literals). The research class builds the latch
   (`CFG_RUNTIME_POLICY_KNOBS` 1): pumice gains it, scoria has it, andesite
   builds it with its inputs tied to the settings until it has a register map.
   The perf-efficient class does not build it (0): its knobs stay build
   constants.
4. **Andesite loses its per-entry branch.** `REC_STORE` is always 1 since
   MC-060; the parameter and every `REC_STORE ? :` and `REC_STORE &&` term go.
   The bank-group stand-in (bank group from the bank's upper bits, the larger
   of the plain and the same-group spacing) moves from the wrapper into
   `mc_scheduler_plane` under `NUM_BG > 1`, so the wrapper no longer holds
   scheduling logic. ISSUE-030 (a real bank-group view) was ruled out on 2026-12-31.
   The wrapper stays: it packages andesite's init, refresh, ZQ and page
   policy children, which is the init and refresh packaging step, not this one.

No setting changes value in Part 1 except the latch reset of read priority,
which today is 0 for one quiet window after reset and then the register value.

## Part 2: one scheduler register block

One SystemRDL file, `common-ip/regs/mc_sched_csr.rdl`, defines the scheduler
register types. Each controller's map includes it and places the registers at
the same offsets. Reset values are parameters of the types, set from the
controller's settings. A register is in a controller's map only when the
controller builds what it controls; when it is there, its name, offset and
fields are the same everywhere. A register a controller does not build leaves
a hole: its offset stays reserved in that map and nothing else may be placed
there, so every offset means the same register in every controller (Micro
Architect, 2026-12-28).

| Register | Offset | Fields | pumice | scoria | granite | gabbro |
|---|---|---|---|---|---|---|
| `SCHED_POLICY` | 0x068 | `order_mode` [1:0], `prio_sub` [3:2], `row_sel` [5:4], `col_sel` [7:6], `access_pref` [9:8], `qos_en` [11], `dual_issue` [12], `fast_rd_release` [13], `fast_rearm_span` [14], `age_thresh` [23:16], `dir_mode` [24] | yes | yes | yes | yes |
| `SCHED_WR_WM` | 0x06C | `wr_high_wm` [7:0], `wr_low_wm` [15:8], `wr_batch_max` [23:16] | yes | yes | yes | yes |
| `PAGE_POLICY_CFG` | 0x070 | `policy_mode` [2:0] | yes | yes | yes | yes |
| `PAGE_TIMEOUT_CFG` | 0x074 | `tr_init` [7:0] | yes | yes | yes | yes |
| `TIMINGS_RP_AP` | 0x078 | `tRP_AP_RD` [7:0], `tRP_AP_WR` [15:8] | yes | yes | moves from 0x050 | moves from 0x050 |
| `SCHED_DIR_RP` | 0x194 | `wr_starve` [11:0], `wr_burst` [23:16] | new | renamed from `SCHED_BANK_DIR` at 0x1A8 | yes | yes |
| `SCHED_KNOBS` | 0x1A0 | the knob latch's bits, as scoria has them, without `bank_rd_prio` | new | yes | no | no |
| `SCHED_FR_DIR` | 0x1A4 | `wr_starve` [11:0], `wr_burst` [23:16], `dir_idle` [31:24] | new | yes | no | no |
| `SCHED_FAIR_CFG` | 0x1AC | `streak_en` [0], `bc4_otf` [1] (scoria only), `streak_cap` [15:8] | yes | `streak_en` moves from bit 1, `bc4_otf` from bit 0 | no | no |
| `SCHED_DIR_ADAPT` | 0x1D0 | `en` [0], `close_excl` [1], `close` [7:4], `wr_hi` [13:8], `wr_lo` [21:16], `idle` [31:24] | yes | new | no | no |
| `SCHED_DIR_STARVE` | 0x1D4 | `starve` [11:0] | yes | new | no | no |

: Table CV.2: The scheduler register block

Read priority is enabled by `SCHED_POLICY.dir_mode` in every map (granite's
name and bit); scoria's `SCHED_KNOBS.bank_rd_prio` is removed. `fast_rd_release`
and `fast_rearm_span` become live register bits on granite and gabbro, where
they are tied to the settings today.

**Reset values.** A field's reset is the controller's setting. Inside a class
the settings are already equal except the declared drift, so the resets are
equal too. Three resets differ inside a class today and are not yet covered
by a setting; each converges on the class reference unless the build finds a
technical reason, which is then declared as drift in the settings file
(Table CV.6 has what the build did with each):

| Field | pumice | scoria | granite | gabbro |
|---|---|---|---|---|
| `SCHED_POLICY.dual_issue` | 1 | 0 | 1 | 0 |
| `SCHED_POLICY.fast_rearm_span` | 1 | no field | no field | no field |
| `PAGE_TIMEOUT_CFG.tr_init` | 0 | 2 | 2 | 2 |

: Table CV.3: Scheduler resets that differed inside a class before the change

Between the classes these resets differ by design and stay different:
`SCHED_POLICY.age_thresh` (0 research, 4 perf-efficient),
`SCHED_POLICY.dir_mode` (1, 0), `SCHED_WR_WM.wr_batch_max` (16, 255),
`PAGE_POLICY_CFG.policy_mode` (3, 4).

The rest of the map is left where it is in this step. Registers both
controllers of a class have already sit at the same offsets; the DDR2 and DDR3
calibration, ZQ and write-levelling registers differ by technology; the
telemetry registers of the research class are not built by the perf-efficient
class. Scoria has no `PERF_*` block: adding it is a separate task.

`test_mc_sched_cfg_alignment` grows three checks: every instance binds
`.X(CFG_X)` or the test form; every field of the scheduler block resets to its
setting; every register that two maps share has the same offset and the
same fields in both; and no map places a different register at an offset
another map uses (the holes stay holes).

## Part 3: one DV shape

Every controller with RTL has `dv/tests/macro` and `dv/tests/top`, each with
the four-line area Makefile. The macro suite holds the same three tests for
every controller, built from one shared bench in `common-ip/dv`:

| Test | What it builds | What it checks |
|---|---|---|
| `test_<controller>_store_sched_planes` | the controller's store (`mc_store_cam` or `mc_store_bank_fifo`) feeding `mc_scheduler_plane`, bound exactly as the core binds it, settings file included | every burst pushed is issued once; same-ID order; the command stream against the JEDEC timing checker; no burst waits past the starvation bound |
| `test_<controller>_sched_binding` | nothing (reads the RTL) | the instance in the core binds every policy parameter from the settings file |
| `test_<controller>_csr_map` | nothing (reads the generated map) | scheduler block offsets, fields and resets against Table CV.2 and the settings file; skipped for andesite on 2026-12-28, when it had no map; it runs since 2026-12-29 |

: Table CV.4: The macro suite every controller carries

Existing macro tests stay beside these. Andesite's
`test_andesite_scheduler_plane` runs the per-entry branch that Part 1 removes;
it is replaced by the shared bench.

## Order of work and checks

1. Part 1 RTL, then lint and the top suites of all five from clean.
2. Part 2 RDL, regenerated maps, tops, host programs and testbenches that name
   the moved registers; suites again.
3. Part 3 macro suites.
4. Board builds and the characterization pass on every rig whose bitstream
   changes: pumice, granite, scoria, gabbro. Old against new in megabytes per
   second and cycles, cell by cell.
5. Books and PDFs.

## What was built and measured

All of this is in the working tree on 2026-12-28 and is not committed.

### Binding and settings

| Item | Before | After |
|---|---|---|
| Lines in each settings file | 29 | 57 (51 plane policy parameters and 6 run-time ties) |
| Policy parameters bound `.X(CFG_X)` or the test form, pumice | 5 | 51 |
| The same, scoria | 14 | 51 |
| The same, andesite | 8 | 51 |
| The same, granite | 13 | 51 |
| The same, gabbro | 13 | 51 |
| Controllers building the knob latch | 1 (scoria) | 3 (pumice, scoria, andesite) |
| Settings that differ from the class reference, scoria | 1 | 3 (`CFG_RESTART_QUIESCE`; `CFG_RUNTIME_PICK_MODES` and `CFG_FR_FAST_CLASSIFY`, which the pick core built today does not read) |
| The same, andesite | 1 | 1 (`CFG_DUAL_ISSUE` 0) |
| The same, gabbro | 1 | 1 |

: Table CV.5: Binding and settings, before and after

The two extra scoria lines are not new differences: before the change those
two plane parameters were bound outside the settings file, so the difference
was not visible there.

### Registers

The holes rule holds across the four maps: no register name sits at two
offsets, and no offset carries two names. Registers moved to make that true:

| Register | Controllers | Old offset | New offset |
|---|---|---|---|
| `TIMINGS_RP_AP` | granite, gabbro | 0x050 | 0x078 |
| `SCHED_BANK_DIR`, renamed `SCHED_DIR_RP` | scoria | 0x1A8 | 0x194 |
| `STALL_ZQ` | scoria | 0x180 | 0x1E0 |
| `REF_STATS_POSTPONE` | scoria, gabbro | 0x184 | 0x1D8 |
| `REF_STATS_PULLIN` | scoria, gabbro | 0x188 | 0x1DC |
| `WRLVL_STATUS0` | scoria, gabbro | 0x0E0 | 0x0F4 |
| `WRLVL_STATUS1` | scoria, gabbro | 0x0E4 | 0x0F8 |
| `ZQ_OBS_INTERVAL` | scoria, gabbro | 0x0E8 | 0x0FC |

: Table CV.6a: Registers moved for the holes rule

The last three were not in the specification: they sat on the offsets pumice
uses for its calibration read-back registers, and were found during the build.

| Field | pumice | scoria | granite | gabbro | What the build did |
|---|---|---|---|---|---|
| `SCHED_POLICY.dual_issue` | 1 | 0 to 1 | 1 | 0 to 1 | Converged. The row lane issues only when the row phase differs from the read and write phases, and the phase register resets all three equal, so the lane is still off at reset. |
| `SCHED_POLICY.fast_rearm_span` | 1 | new field, 1 | new field, 1 | new field, 1 | Converged. Equal to what each core tied before. |
| `SCHED_POLICY.fast_rd_release` | 1 | 1 | new field, 1 | new field, 1 | Converged. Equal to what each core tied before. |
| `PAGE_TIMEOUT_CFG.tr_init` | 0 | 2 to 0 | 2 | 2 | Converged inside the research class; no technical reason was found for scoria's 2. The perf-efficient class keeps 2. Open question below. |

: Table CV.6: Resets that differed inside a class, after the build

Resets that still differ, each declared with its reason in
`test_mc_sched_cfg_alignment`: `age_thresh` 0 and 4, `dir_mode` 1 and 0,
`wr_batch_max` 16 writable and 255 read-only, `policy_mode` 3 and 4, `tr_init`
0 and 2 (all research against perf-efficient), and `TIMINGS_RP_AP` 15 on DDR2
and 3 on DDR3 (technology). `SCHED_FAIR_CFG.bc4_otf` exists on scoria only
(DDR3).

Pumice gained `SCHED_DIR_RP`, `SCHED_KNOBS` and `SCHED_FR_DIR`, reset to its
former build parameters. Its knob and read-priority writes now take effect
only after 512 cycles with no demand and no command, as on scoria.

### Simulation and lint

Every suite was run from clean (`make clean-all`, then
`make run-all-func-parallel`) on the combined tree on 2026-12-28.

| Suite | Passed | Skipped | Expected failures | Failed |
|---|---|---|---|---|
| common-ip macro | 252 | 1 | 6 | 0 |
| pumice macro | 82 | 0 | 0 | 0 |
| pumice top | 311 | 4 | 0 | 0 |
| scoria macro | 16 | 0 | 0 | 0 |
| scoria top | 14 | 11 | 0 | 0 |
| andesite macro | 11 | 1 | 0 | 0 |
| andesite top | 6 | 0 | 0 | 0 |
| granite macro | 4 | 0 | 0 | 0 |
| granite top | 47 | 5 | 1 | 0 |
| gabbro macro | 4 | 0 | 0 | 0 |
| gabbro top | 39 | 0 | 0 | 0 |

: Table CV.7: Suites on the combined tree

Lint (`verilator --lint-only -Wall`) reports 0 errors on the cores and tops of
all five controllers and on the four board macros (15 modules).

The shared bench runs nine injected bench faults against each controller (a
dropped command, a repeated command, swapped write data, a read record and a
write record registered out of order, every spacing programmed to one cycle,
a stalled return ring, and for andesite the same-group spacing removed and a
flipped bank group). Every fault is reported by the checker meant to catch it
on every controller it applies to.

### Boards

Old is the last build before this change, new is this tree. Both ran the same
eight profiles at the same run size (`--txn-scale 4000`). Bandwidth is the
mean, over the cells, of write plus read megabytes per second.

| Controller, clock | Cells | Mismatches | Mean total MB/s old | Mean total MB/s new | Cells that moved 2% or more |
|---|---|---|---|---|---|
| scoria, 100 MHz | 189 | 0 | 3,569.9 | 3,569.4 | 0 |
| gabbro, 100 MHz | 189 | 0 | 3,501.4 | 3,500.2 | 2 (see below) |
| pumice, 75 MHz | 285 | 0 | 623.1 | 623.1 | 0 |
| granite, 75 MHz | 285 | 0 | 619.2 | 619.2 | 0 |
| granite, 100 MHz | 285 | 0 | 830.1 | 830.1 | 0 |

: Table CV.8: Board characterization, old against new

On granite no cell moved 2% or more at either clock. One 75 MHz cell kept its
bandwidth and lost read latency: `half_gap/defaults/half_pair_gap3`, 134.3 to
133.9 MB/s, mean read latency 83.1 to 106.9 cycles, worst 84 to 113. The
same scenario under `open_page` moved the other way in the same pair of runs
(mean 102.6 to 83.1, worst 104 to 84), and the other ten `half_pair_gap3`
cells at the two clocks read 83.1 in both runs. The scenario has two latency
states, about 83 and about 105 cycles, and each build landed in the slow one
once; which state a run takes is not explained. Mean read latency over all granite cells: 67.3 to 67.2
cycles at 75 MHz and 67.3 to 67.2 at 100 MHz.

The two gabbro cells are `half_burst8` sweep cells (2,522.1 to 2,417.1 and
2,518.5 to 2,434.2 MB/s, worst read latency 80 to 183 and 86 to 183 cycles).
The old bitstream was programmed again and the profile run five times on each
bitstream: 12 of 30 sweep cells on the old build and 5 of 30 on the new had a
worst read latency of 128 cycles or more, and the mean over the sweep cells
was 2,493.2 MB/s old and 2,510.2 MB/s new. The dips are in both builds; what
causes them is not established.

| Build | LUTs old | LUTs new | Flops old | Flops new | Slack old (ns) | Slack new (ns) |
|---|---|---|---|---|---|---|
| pumice, 75 MHz | 53,325 | 53,568 | 37,894 | 38,017 | +0.090 | +0.070 |
| granite, 75 MHz | 43,443 | 43,478 | 38,132 | 38,169 | +0.818 | +0.538 |
| granite, 100 MHz | 44,071 | 44,144 | 38,146 | 38,178 | +0.003 | +0.014 |
| scoria, 100 MHz | 67,161 | 67,669 | 51,008 | 51,112 | +0.595 | +0.731 |
| gabbro, 100 MHz | 54,052 | 54,075 | 50,609 | 50,643 | +0.615 | +0.847 |

: Table CV.9: Whole-design area and worst setup slack, old against new

The granite 100 MHz build met timing on the third placement setting tried
(`Explore`); `ExtraTimingOpt`, which the old build used, gave -0.208 ns and
`AltSpreadLogic_high` gave -0.169 ns. All failing paths were inside the pick
core, which this change did not edit. This point had 0.003 ns before and has
0.014 ns now: both are inside placement noise and under the 0.2 ns budget, as
is pumice at 75 MHz.

### The second build, 2026-12-28

After the first build was reviewed, four things changed the tree and it was
built and checked again. Nothing here is committed.

- **The knob latch (memory-controllers BUG-023).** A REF, a REFPB or a ZQCS no
  longer restarts the 512-cycle quiet count; the take is blocked while one is
  offered and for its own window. Before, a refresh interval of 512 controller
  cycles or less meant a write to `SCHED_KNOBS`, `SCHED_FR_DIR`, `SCHED_DIR_RP`
  or `SCHED_POLICY.dir_mode` was never taken. A new test,
  `test_mc_sched_knob_latch.py`, runs on pumice, scoria and andesite.
- **Six unread `pumice_core` parameters removed**, with their bindings in the
  tops, the testbenches and the board harness. The elaborated design is
  identical apart from the parameter nodes.
- **Register differences converged** by ruling ("to the one with the most
  bits needed"): see "Open questions".
- **Prose corrections** from an independent read-through of the books.

| Suite | Passed | Skipped | Expected failures | Failed |
|---|---|---|---|---|
| common-ip macro | 258 | 1 | 6 | 0 |
| pumice macro | 82 | 0 | 0 | 0 |
| pumice top | 311 | 4 | 0 | 0 |
| scoria macro | 16 | 0 | 0 | 0 |
| scoria top | 16 | 11 | 0 | 0 |
| andesite macro | 11 | 1 | 0 | 0 |
| andesite top | 6 | 0 | 0 | 0 |
| granite macro | 4 | 0 | 0 | 0 |
| granite top | 47 | 5 | 1 | 0 |
| gabbro macro | 4 | 0 | 0 | 0 |
| gabbro top | 39 | 0 | 0 | 0 |

: Table CV.10: Suites on the second build, from clean, func level

The common-ip macro suite gained the six cells of the knob latch test and
scoria top the two cells of a DFI gear test. The board harness simulations
were also run: Nexys A7 DDR2 at gate level 264 passed, 3 skipped, 2 expected
failures (the same before and after the parameter removal); Genesys2 gabbro
8 passed; Genesys2 scoria 10 passed.

| Controller, clock | LUT first | LUT second | FF first | FF second | Slack first, ns | Slack second, ns |
|---|---|---|---|---|---|---|
| pumice, 75 MHz | 53,568 | 53,501 | 38,017 | 38,029 | +0.070 | +0.091 |
| scoria, 100 MHz | 67,669 | 67,699 | 51,112 | 51,109 | +0.731 | +0.599 |
| gabbro, 100 MHz | 54,075 | 54,098 | 50,643 | 50,645 | +0.847 | +0.587 |

: Table CV.11: Whole-design area and worst setup slack, first build of the day against the second

granite was not rebuilt: it does not build the knob latch and none of its
registers changed.

| Controller, clock | Cells | Mismatches | Mean total MB/s first | Mean total MB/s second | Cells that moved 2% or more |
|---|---|---|---|---|---|
| scoria, 100 MHz | 189 (all eight profiles) | 0 | 3,569.4 | 3,570.3 | 0 |
| gabbro, 100 MHz | 189 (all eight profiles) | 0 | 3,500.2 | 3,501.0 | 2, both up |
| pumice, 75 MHz | 85 (`every`, `windows`, `concurrent`) | 0 | 1,039.5 | 1,039.5 | 0 |

: Table CV.12: Board check of the second build against the first (`sku100mc063b`, `sku75mc063b` against `sku100mc063`, `sku75mc063`)

pumice ran three of the eight profiles by ruling (a subset is enough to show
the bandwidth did not move); its mean is over those 85 cells and is not
comparable with the 285-cell mean of Table CV.8. The two gabbro cells that
moved are the two `half_burst8` sweep cells that fell in the first build:
2,434.2 to 2,501.7 and 2,417.1 to 2,522.1 MB/s, worst read latency 183 to 157
and 183 to 77 cycles. They are back at the values of the build before MC-063,
which fits the A/B above: the dips come and go in every build. Mean read
latency over all cells: scoria 140.4 to 140.3 cycles, gabbro 71.7 to 71.9.

The knob latch fix has no board evidence of its own: the latched value cannot
be read back on the board, and the two board points (585 and 780 cycles
between refreshes) took writes before the fix too. Its evidence is the
simulation test.

### The third build, 2026-12-28: timed register paths (ISSUE-033)

The board constraint files treat a configuration register as a false path.
Two groups of scheduler register fields were found unsafe as false paths
(memory-controllers ISSUE-033) and are timed paths from this build on. No RTL
changed; the change is in the four board constraint files.

- `SCHED_POLICY.fast_rd_release` and `.fast_rearm_span`, on all four
  controllers. They feed the arm term of `mc_cmd_release` combinationally, and
  that term drives the token shift register, the token count and the fast flag
  in one cycle. Untimed, a write under traffic could let the three disagree.
- On pumice and scoria, the inputs of the knob latch: `SCHED_KNOBS`,
  `SCHED_FR_DIR`, `SCHED_DIR_RP` and `SCHED_POLICY.dir_mode`. The latch copies
  them in any idle cycle once quiet, so an untimed write could be frozen
  half-changed.

The other fields of `SCHED_POLICY` stay false paths. Checked in the routed
gabbro design: the two fast-release flops have timed paths (3.8 ns of slack)
and `dual_issue` has none.

| Controller, clock | LUT second | LUT third | FF second | FF third | Slack second, ns | Slack third, ns |
|---|---|---|---|---|---|---|
| pumice, 75 MHz | 53,501 | 53,545 | 38,029 | 38,029 | +0.091 | +0.031 |
| granite, 75 MHz | 43,478 | 43,480 | 38,169 | 38,169 | +0.538 | +0.292 |
| granite, 100 MHz | 44,144 | 44,155 | 38,178 | 38,184 | +0.014 | +0.008 |
| scoria, 100 MHz | 67,699 | 67,734 | 51,109 | 51,109 | +0.599 | +0.480 |
| gabbro, 100 MHz | 54,098 | 54,098 | 50,645 | 50,645 | +0.587 | +0.533 |

: Table CV.13: Whole-design area and worst setup slack, the build before against the build with the timed register paths

For granite the "second" column is the first build of the day (granite was
not in the second). pumice at 75 MHz and granite at 100 MHz are under the
0.2 ns budget, as they were before this change and before MC-063; the
Micro Architect accepted pumice's slack on 2026-12-28.

| Controller, clock | Cells | Mismatches | Mean total MB/s before | Mean total MB/s now | Cells that moved 2% or more |
|---|---|---|---|---|---|
| scoria, 100 MHz | 189 (all eight profiles) | 0 | 3,570.3 | 3,569.0 | 2, both down (see below) |
| gabbro, 100 MHz | 189 (all eight profiles) | 0 | 3,501.0 | 3,501.1 | 0 |
| pumice, 75 MHz | 85 (`every`, `windows`, `concurrent`) | 0 | 1,039.5 | 1,039.5 | 0 |
| granite, 75 MHz | 85 (the same three profiles) | 0 | 1,030.9 | 1,031.2 | 0 |
| granite, 100 MHz | 85 (the same three profiles) | 0 | 1,383.2 | 1,383.2 | 0 |

: Table CV.14: Board check of the third build (`sku75mc063c`, `sku100mc063c`) against the build before it

The two scoria cells are `half_gap/defaults/half_pair_gap0` (2,993.9 to
2,911.4 MB/s) and `half_gap/close_page/half_pair_gap0` (2,996.6 to 2,888.3).
The `half_gap` profile was run twice more on the same bitstream: the three
`half_pair_gap0` cells read 2,948.5, 2,996.6 and 2,993.9 in one run and
2,993.9, 2,903.7 and 2,899.9 in the next. The cell has two levels, about
2,900 and about 2,995 MB/s, and takes either from run to run on one
bitstream; the builds before show the same levels (2,940.4 to 2,996.6). It is
not an effect of the constraint change.

### Open questions

- **Andesite wrapper-level cases.** `test_andesite_scheduler_plane` drove the
  per-entry arbiter that is no longer built, and was moved to an archive
  directory. It was also the only wrapper-level test of init order through the
  arbiter, the wrong-memtype error, refresh closing banks, ZQ in traffic,
  elastic refresh and temperature-compensated refresh. Those cases are not
  ported to the shared bench; the block-level suites still cover the children
  on their own.
- **`tr_init` between the classes.** Research resets 0, perf-efficient resets
  2. The board hosts program the field per cell, so the reset value itself was
  not exercised on the boards.
- **Register differences that are neither technology nor class: converged
  on 2026-12-28.** The Micro Architect ruled that each field takes the form
  with the most bits needed. No core port and no host flow changed.
  - *`DFI_PHASE` phase fields.* gabbro's `rd_phase`, `wr_phase` and
    `row_phase` are now 3 bits at `[2:0]`, `[6:4]` and `[15:13]`, the layout
    of the other three maps (they were 2 bits at `[1:0]`, `[5:4]` and
    `[14:13]`). The LSBs did not move. gabbro's core ports stay
    log2(`DFI_RATE`) bits; a value above `DFI_RATE` - 1 is not legal and the
    top clamps it to the last phase.
  - *`REF_STATS_POSTPONE`, `REF_STATS_PULLIN`.* gabbro's `VAL` is now
    `[31:0]`, as scoria's. Both controllers read the same 16-bit saturating
    counters of `mc_xddr3_refresh_ctrl`, zero-extended; the counter was not
    widened, because scoria's 32 bits were never more than that.
  - *`DFI_PHASE.gear_ratio`.* Read-only and driven from the build's
    `DFI_RATE` in all four maps. gabbro's was a map constant 2; scoria's was
    read / write with reset 2 and drove the core's gear, but nothing wrote it
    and the PHY's gear is fixed by the build, so `scoria_top` now drives both
    the core and the field from the build constant, as pumice and granite do.
    This also closes scoria's `DFI_RATE` 2 case, where the reset value masked
    the DFI enables off.
    Ruled by the Micro Architect on 2026-12-28: the field must be consistent
    with every other controller, so scoria keeps no run-time gear switch.
  - *`PHY_TIMING.memtype`.* Not changed, and it remains the one difference:
    read / write in pumice, scoria and granite, a read-only 0 in gabbro.
    `gabbro_core` has no memory-type input and builds no LPDDR3 path, so a
    writable bit would select nothing. The alignment test lists it with that
    reason.
  - *Also converged, on the same ruling:* `REF_STATS_REF.VAL` was 16 bits on
    gabbro and 32 on pumice, scoria and granite. gabbro's field is 32 bits
    now; its counter is still 16 bits and wraps, zero-extended into the field.
- **ISSUE-030** (a real bank-group view for andesite, and since 2026-12-29
  for diorite, which builds the same stand-in): closed 2026-12-31, not
  taken. DDR3 and DDR4 follow the DDR2 usage.

## Abbreviations

| Term | Meaning |
|---|---|
| AP | Auto-precharge |
| CSR | Control and status register |
| DV | Design verification |
| JEDEC | The DRAM standards body; here, its timing rules |
| LUT | Look-up table, the FPGA logic cell |
| RDL | SystemRDL, the register description language |
| ZQ | DRAM output-impedance calibration |
