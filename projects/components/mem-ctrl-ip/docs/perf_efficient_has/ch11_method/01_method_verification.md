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

## The order of work

A change to the class goes through four steps in a fixed order.

### Figure 13.1: The order a change to the class goes through: model, RTL and simulation, board on every affected rig, formal last

![The order of work](../assets/graphviz/10_method_flow.png)

**Source:** [10_method_flow.dot](../assets/graphviz/10_method_flow.dot)

Read left to right. An idea that shows no gain in the model stops there and
is recorded with its numbers (the dashed arrow). An idea that shows a gain is
built and simulated, then taken to the board, and formal runs once at the
end. This is a process flow, not a hardware diagram, so it carries no
element key.

| Step | Rule | Recorded in |
|---|---|---|
| 1. Model | Every storage, arbitration or scheduling change is priced in the Ramulator2 model first, per member, with the AXI4 and DFI planes held fixed | the Micro Architect, 2026-12-19; `vault/handbook/dv/dram-cycle-model.md:1079` |
| 2. RTL and simulation | Build it; run the suites from a clean build through the area Makefiles; an RTL A/B confirms the model's number | same note |
| 3. Board | Rebuild and run every affected rig in one pass. Compare at the same clock and the same run size. Timing must close with margin, not at zero | the per-item plans, for example `TRK/memory-controllers/task/dropped/MC-059.md:37-38`; timing margin: `vault/handbook/fpga/cmn-infra/timing-closure.md` |
| 4. Formal | Last, once, after every pending update is in; time-boxed | `TRK/memory-controllers/task/dropped/MC-059.md:38`, `TRK/memory-controllers/task/closed/MC-045.md:17`, `:109` |

: Table 13.1: The four steps and where each rule is recorded

The order of steps 3 and 4 is a ruling of the Micro Architect whose date is
not recorded; it is applied in the tracker items cited (Table 14.4).

The model is the family's Ramulator2 overlay
(`projects/components/mem-ctrl-ip/references/ramulator2/`). The read return
ring decision in Chapter 7 is the method working as intended: the change
was stopped at step 1, and no RTL was written.

## Adding a technology

A newer technology is added without editing the working older controller.
The older member's host program and RTL are imported unmodified and adapted
in the new member's directory (ruling of the Micro Architect, date not
recorded; applied on 2026-12-03 in
`TRK/perf-efficient-ip/gabbro-ddr3-lpddr3/task/closed/TASK-001.md:222-224`,
"imported unmodified; no DDR2 file touched"). In RTL terms: a new technology
gets new files (`mc_xddr3_*`, `mc_dfi_3p1_plane`; for DDR4 `mc_xddr4_*`,
`mc_dfi_4p0_plane`) or reaches a shared block
through a parameter whose default leaves the older member bit-identical.

## Timing closure

A setup slack near zero is placement noise, not closure. The class budgets
the spread seen between placements, about 0.2 ns, as clock uncertainty and
fixes a failing path structurally (rule of the Micro Architect,
`vault/handbook/fpga/cmn-infra/timing-closure.md`; memory-controllers
MC-011). Both rigs' constraints carry the 0.200 ns: gabbro at
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/fpga/constraints/timing.xdc:53`,
granite at
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/fpga/constraints/ddr2_char_top.xdc:379`.
By that rule granite's 100 MHz build (+0.006 ns) is a measurement point and
75 MHz (+0.420 ns) is the supported clock.

## Verification status

| Area | granite | gabbro | diorite |
|---|---|---|---|
| Model | Ramulator2 model of granite used for MC-059 (2026-12-27) | no gabbro configuration: the overlay models DDR2 devices only | none |
| Simulation, 2026-12-26 | top suite 49 passed, 5 skipped, 1 expected failure | top suite 39 passed; Genesys2 harness 8 passed; gate 24 passed | none |
| Shared macro suite, 2026-12-26 | 70 passed, 6 expected failures | same suite | - |
| Simulation, 2026-12-28, with the scheduler settings files | top suite 47 passed, 5 skipped, 1 expected failure; lint 0 errors | top suite 39 passed; lint 0 errors | none; its settings file is checked by the alignment test |
| Shared macro suite, 2026-12-28 | 111 passed, 1 skipped, 6 expected failures, `test_mc_sched_cfg_alignment.py` among them | same suite | same suite |
| Simulation, 2026-12-28, with the scheduler convergence (memory-controllers MC-063), func level from clean | macro suite 4 passed; top suite 47 passed, 5 skipped, 1 expected failure | macro suite 4 passed; top suite 39 passed | none; its settings file is checked by the alignment test |
| Shared macro suite, 2026-12-28, with MC-063 | 252 passed, 1 skipped, 6 expected failures | same suite | same suite |
| Board, 2026-12-28 | none with the single axi4-plane | Genesys2, 100 MHz, 189 cells, 0 mismatched, `sku100align` (Chapter 10) | none |
| Board | Nexys A7, 75 and 100 MHz, 285 cells each, 0 mismatched, 2026-12-26 | Genesys2, 100 MHz, 189 cells, 0 mismatched, 2026-12-26 | none |
| Simulation, 2026-12-29, func level from clean (diorite's RTL of that date) | not rerun for this row | not rerun for this row | macro suite 5 passed; top suite 11 passed; lint 0 errors on `diorite_core` and `diorite_top_geared` |
| Shared suites, 2026-12-29, func level from clean, with the DDR4 blocks moved into `common-ip` | block-level suite 350 passed; macro suite 336 passed, 1 skipped, 6 expected failures | same suites | same suites |
| Formal | end-of-updates pass not run since the pool age; no property covers the pool age | same; the restart property fails at its base case (ISSUE-015, open) | none |

: Table 13.2: Verification status of the class at commit ae51a748f with the fixes of 2026-12-27 applied; the rows of 2026-12-29 from the working tree of that date

All simulation and board figures in the table are from memory-controllers
MC-058 (`TRK/memory-controllers/task/active/MC-058.md`) and were recorded on
the tree before the fixes of 2026-12-27. With the fixes applied, on 2026-12-27 after
`make clean-all`: granite's suite ran 49 passed, 5 skipped, 1 expected
failure; the shared block-level suite (`common-ip` fub) 280 passed; the
shared macro suite (`common-ip` macro) 70 passed, 6 expected failures.

With the single axi4-plane as well (Chapter 8), on 2026-12-27 from
`make clean-all && make run-all-func-parallel`: granite's top suite 47
passed, 5 skipped, 1 expected failure; gabbro's top suite 39 passed; the
shared block-level suite 280 passed; the shared macro suite 81 passed, 1
skipped, 6 expected failures.

With one scheduler settings file per member (Chapter 3), on 2026-12-28
from clean: the rows of that date in Table 13.2. gabbro was then built
and run on the board with the single axi4-plane and its settings aligned
to granite's (Chapter 10, Tables 10.4 and 10.5). No granite build or
board run with the fixes or with the single axi4-plane is on record in
this book; no granite value changed on 2026-12-28. No formal run has been
made on this tree for either member.

## What is not proven

- The pool age has no formal property on either member.
- LPDDR2 has never run on a board; it waits for an LPDDR board (Chapter 9).
- gabbro's write leveling and periodic ZQCS have never run on a board.
- Nothing has been built or measured with more than 16 slots per direction
  or more than 8 banks.
- diorite has run in simulation only, at the func level: no FULL-level
  run, formal run, synthesis, timing run or board run exists, and there is
  no DDR4 board target (Chapter 11). It was not priced in the model first:
  the overlay models DDR2 devices only (Table 13.2).
- LPDDR4 does not initialise: only the DDR4 branch of the init sequencer
  is built (Chapter 11).
