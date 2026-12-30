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

# Method and Verification Status

The research class is a method as much as a design. A change to storage,
arbitration or scheduling is expensive to build and easy to get wrong, so
the class fixes the order in which a change is proven. This chapter gives
that order, with the rulings behind it, and then the verification status
of what is built.

## The order of proof

### Figure 12.1: How a research-class change is proven

![How a research-class change is proven](../assets/graphviz/12_method.png)

**Source:** [12_method.dot](../assets/graphviz/12_method.dot)

Read the figure top to bottom. Each box is a gate, and the label on the
arrow below it is what must be true to pass. The two notes are the two
ways a change stops early: the model says it does not pay, or the board
disagrees with the simulation.

**1. Model first.** A scheduling, storage or page-policy change is priced
in the Ramulator2 model before any RTL is written: add the change as a
knob, run the board presets with and without it, and take to RTL only
what pays (`vault/handbook/dv/dram-cycle-model.md`, section "Model first,
then RTL", the Micro Architect, 2026-12-19). The model must be calibrated
before a what-if is trusted. Only the storage, arbitration and scheduling
planes are open to change in the model; the shared parts must leave a
calibrated flavor identical (same note, "One core, swappable planes",
2026-12-21).

**2. RTL in common-ip.** The record store was written into common-ip,
not into pumice, because the class rule is that a new research controller
takes it from there (Chapter 3). A new option is added behind a parameter
or a register field that defaults to the proven setting.

**3. Simulate.** Two suites. The component regression, run through the
area Makefile from a clean build. And the performance suite: `make perf`
in the pumice test directory runs the board's characterization harness
and the unmodified host program in simulation, deterministically, and
writes one row per cell
(`research-ip/pumice-ddr2-lpddr2/dv/tests/Makefile:180-215`;
`vault/handbook/dv/char-perf-at-component-speed.md`). An A/B on this suite
confirms the model's number before a board is touched.

**4. Board and timing.** On every rig the change affects. A comparison
is made at one clock and one run size on both sides; the recorded
practice is `--txn-scale 4000` for every controller in a comparison
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/compare_three_way_2026-12-22.md:723`).
A result near zero slack is treated as placement noise, not closure.

**5. Formal last.** Formal runs once the pending changes are all in, and
each run is time-boxed ("Sim, then board, then formal (time-boxed, mutant
per property)", memory-controllers MC-045, 2026-12-16).

The first full use of the order was the product's sibling hold: the model
predicted the gain, the RTL A/B confirmed it, and the board moved by the
predicted amount (`vault/handbook/dv/dram-cycle-model.md`, same section).

## The model

The models are overlays on Ramulator2 under
`references/ramulator2/`. They cover DDR2 only. There is a pumice
controller model and a record store model; there is no DDR3 or DDR4
model. A DDR3 model is a later step, "not planned in detail"
(memory-controllers MC-053, step 5).

| Model | Calibrated against | Result | Source |
|---|---|---|---|
| pumice | Board pass `sku75b21` (2026-12-21), 57 cells | 53 of 57 cells within the 3 % tolerance; the 4 misses are banks-in-turn reads at BL8 and BL16, model 552 and 548 MB/s against board 574 MB/s | MC-053, step 4, 2026-12-22 |
| granite (the product) | The same pass, 57 cells | 57 of 57 cells | MC-053 |

: Table 12.1: Model calibration (`vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/task/active/MC-053.md`)

The model also says something the board suite does not yet test: on
mixed, read-write-mix and eviction-shaped cells it puts the research
controller ahead of the product by more than the board suite shows,
because the board suite has few such cells. Whether the board suite
should gain them is an open question (Chapter 13).

## Verification status of what is built

### Simulation

| Suite | Last recorded result | Date | Source |
|---|---|---|---|
| DDR4 working tree, func level from clean: common-ip fub; common-ip macro; andesite macro; andesite top; andesite fub | 350 passed; 336 passed, 1 skipped, 6 expected failures; 8 passed; 13 passed; 15 failed, 142 passed (memory-controllers ISSUE-037, standing). Lint 0 errors on `mc_xddr4_dfi_cmd_formatter`, `andesite_core`, `andesite_top`, `andesite_top_geared`. Not run: FULL level, formal, synthesis, timing, any board | 2026-12-29 | working tree, not committed; diorite's suites are in the perf-efficient HAS, Chapter 11 |
| With the scheduler convergence (memory-controllers MC-063), func level: common-ip macro; pumice macro; scoria macro; scoria top; andesite macro; pumice top and andesite top | 252 passed, 1 skipped, 6 expected failures; 82 passed; 16 passed; 14 passed, 11 skipped; 11 passed, 1 skipped; 311 passed, 4 skipped and 6 passed | 2026-12-28 | from clean, with MC-063 applied; the per-test lists are in each MAS chapter "Configuration and Verification" |
| With one scheduler settings file per member: pumice top; scoria top; andesite top and macro; common-ip macro | 310 passed, 4 skipped; 13 passed, 11 skipped; 6 passed and 18 passed; 111 passed, 1 skipped, 6 expected failures. Lint 0 errors on every core and top | 2026-12-28 | from clean, on the tree with the settings files (Chapter 3, "One settings file per member") |
| pumice top, single axi4-plane | 310 passed, 4 skipped | 2026-12-27 | `make clean-all && make run-all-func-parallel` on the documented tree |
| common-ip fub, single axi4-plane | 280 passed | 2026-12-27 | same |
| common-ip macro, single axi4-plane | 81 passed, 1 skipped, 6 expected failures | 2026-12-27 | same |
| scoria on the record store: top | 13 passed, 11 skipped (the FR-FCFS cells, which cannot be built on the record store); the 13 include two cells for the board's `multigen` traffic, `multigen_row_major` and `multigen_incremental` | 2026-12-27 | memory-controllers MC-060; scoria MAS |
| scoria on the record store: macro; rig simulation gate | 12 passed; 7 passed | 2026-12-27 | same |
| scoria on the record store: fub | 75 passed, 3 failed (random-soak cells of `mc_axi_burst_chopper` and `mc_wr_splitter`, blocks scoria no longer builds; not root-caused, not run on the tree before the move) | 2026-12-27 | same |
| andesite on the record store: top; macro | 6 passed; 18 passed (the macro scheduler test of that day ran the per-entry contract, `REC_STORE` 0; MC-063 removed the parameter and archived the test, so the macro suite is 11 passed, 1 skipped on 2026-12-28 and the archived test's cases are tracked as memory-controllers MC-064); fub not run | 2026-12-27 | memory-controllers MC-060; the current counts are andesite MAS Table 13.2 and the paragraph after it gives these earlier ones |
| pumice, default geometry, fixes only | 310 passed | 2026-12-27 | run with the fixes, before the single axi4-plane |
| pumice top, board geometry, fixes only | 309 passed, 4 skipped, 1 expected failure | 2026-12-27 | same |
| common-ip fub, fixes only | 280 passed | 2026-12-27 | same |
| common-ip macro, fixes only | 70 passed, 6 expected failures | 2026-12-27 | same |
| pumice (fub, macro, top) | 308 passed, 0 reruns | 2026-12-21 | memory-controllers ISSUE-023 |
| common-ip fub | 276 passed | 2026-12-21 | same |
| common-ip macro | 55 passed | 2026-12-21 | same |
| scoria, before the move | fub 78 passed and 1 skipped; macro 12; top 16 | 2026-12-06/07 | scoria TASK-013 |
| scoria gate, before the move | 7 passed | 2026-12-21 | memory-controllers ISSUE-023 |
| andesite, before the move | top 4 failed; macro 10 failed, 8 passed; fub 12 failed, 213 passed | 2026-11-22 | `board_mc020_t_rp_ap_sku100_2026-11-22.md:382` |

: Table 12.2: Last recorded regression results

The first row is the tree of 2026-12-28, on which each member reads its
scheduler settings from one file and scoria's and andesite's values are
aligned to pumice's; the common-ip macro suite of that row includes
`test_mc_sched_cfg_alignment.py`, which holds the rule. The next seven
rows are runs on the documented tree (commit ae51a748f
with the fixes, the single axi4-plane and the scoria and andesite move
of 2026-12-27 applied). The four
rows marked "fixes only" were run the same day with the fixes and before
the single axi4-plane. The tests that came with the fixes are in the
common-ip fub and pumice top suites: the aging flag across the age counter's
wrap (`test_mc_rec_rd_cam_age_wrap`, common-ip fub), the tRTW floor
(`test_pumice_top_rtw_floor`, pumice top) and the read of
`CAL_STATUS.cal_busy` during a DQ calibration (`test_pumice_lpddr2_dq_cal`,
pumice top).

The scoria and andesite move was not modelled first. Both cores were
moved onto pumice's structure with no Ramulator2 run for either; MC-060
records that as a departure from step 1 above, on the ground that the
move is onto a proven structure and not a new storage or pick choice.
andesite's bank-group handling, which is new, has no model run either
(memory-controllers ISSUE-030).

### Board

| Member | Board | Clock | Cells | Mismatched beats | Date |
|---|---|---|---|---|---|
| pumice | Nexys A7, DDR2 | 75 MHz | 285 | 0 | 2026-12-18 (and a clean repeat of 289 cells on 2026-12-21) |
| scoria on the record store, settings aligned to pumice | Genesys 2, DDR3 | 100 MHz | 189 | 0 | 2026-12-28 (worst setup slack +0.595 ns; 105 cells up by 2 percent or more in total bandwidth against the old build, 0 down; mean total 2,557.0 to 3,569.9 MB/s; Chapter 9) |
| scoria on the record store, first build | Genesys 2, DDR3 | 100 MHz | 189 | 0 | 2026-12-27 (worst setup slack +0.685 ns; 62 cells rose by 2 percent or more in total bandwidth against the old build, 33 fell; the settings alignment of 2026-12-28 recovered them; Chapter 9). A first pass that day programmed the old bitstream by mistake and was discarded |
| scoria, before the move | Genesys 2, DDR3 | 100 MHz | 193 records | 0 | 2026-12-06 |
| andesite | none (no DDR4 board target exists) | | | | |

: Table 12.3: Board status (Chapters 8 and 9)

scoria is the one member with a build and a board run of the single
axi4-plane tree (2026-12-27, and 2026-12-28 with the scheduler settings
aligned). No pumice build or board run has been made
with the fixes of 2026-12-27 or with the single axi4-plane; the pumice
result above is from a tree before them. andesite has no board: there is
no DDR4 board in the project, and nothing of andesite or diorite is synthesized or timed.

### Formal

The record store's units have formal directories under
`formal/mc_common/` (`mc_rec_wr_cam`, `mc_rec_rd_cam`, `mc_rec_rd_return`,
`mc_rec_rd_intake`, `mc_rec_wr_intake`, `mc_rec_page_split`,
`mc_head_rec_store`, `mc_axi4_rec_plane`, `mc_rec_pick`, `mc_streak_rec`,
`mc_cmd_arb_bank`, `mc_dir_adapt`, `mc_row_lane`). There is no
pumice-level formal. The `mc_axi4_rec_plane` directory proves the module
pumice built until 2026-12-27, now archived
(`common-ip/rtl/macro/archive/mc_axi4_rec_plane.sv`); no formal directory
for `mc_axi4_plane`, `mc_store_cam` or `mc_rec_wr_pad` was found under
`formal/mc_common/`. Four directories there (`mc_rd_cmd_cam`,
`mc_wr_data_cam`, `mc_head_rec_store`, `mc_row_hit_track`) and one
common-ip test still compile the archived pooled per-burst CAM store,
which no controller builds; retiring or re-targeting them is what is left
of memory-controllers MC-060.

The last recorded formal pass is of 2026-12-22 on commit f55330a16, in a
three-hour box: the pick core's equivalence proof (row lane not built
equals the single-issue core) passed at depth 20; the record pick's exact
and lock proofs passed; the release line and direction proofs passed; "No
assertion failed anywhere" (memory-controllers ISSUE-023). Most of these
are bounded proofs: they show no failure to the stated depth, not for all
time. No formal run has been made with the fixes of 2026-12-27, which
change both record CAMs and the scheduler plane.

Three formal gaps are open, and Chapter 13 lists them: one record-pick
task does not reach its depth in the time box (ISSUE-016); one restart
property fails at its base case, for the restart-quiesce option, which
pumice does not build and scoria builds behind a runtime enable
(ISSUE-015; scoria's quiesce also had a simulation failure on the
BANK_PICK core, fixed in scoria and open for gabbro as BUG-022); the head records exceed a tool limit (ISSUE-021).
