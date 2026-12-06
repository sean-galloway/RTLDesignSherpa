# TASK-003: the core_drills app -- design doc, then the merlin modes and peregrine's predictor drill

**Priority:** P4
**Status:** closed 2026-11-28 (design doc accepted 2026-11-28, all decisions as recommended)
**Owner:** riscv-ip session (split out of riscv-ip/peregrine-rv32im TASK-003)

## Why

The falcon suite spec (`docs/superpowers/specs/2026-10-06-riscv-falcon-suite-design.md`,
"Suite-wide packaging" and build-order milestone 3) plans one drill app for
the whole core ladder, `bin/apps/core_drills`. It does not exist yet.
peregrine TASK-003 asked for its predictor drill (mode 3), which cannot be
built before the app; the Micro Architect split the app out and deferred it.

## What

In the spec's order:
1. A design doc for the app, before any code (spec: "The app gets its own
   design doc before implementation"). It follows the `bin/apps/ddr_drills`
   architecture: packs, a pure model layer, a node test suite, a
   cache-busted deploy, and a `bin/apps/launcher` entry.
2. Mode 1: the merlin pipeline stage viewer with forwarding arrows.
3. Mode 2: the merlin hazard quiz.
4. Mode 3: peregrine's branch-predictor drill. Its model must agree with
   the predictor model the peregrine TB uses
   (`peregrine-rv32im/dv/tbclasses/peregrine/bpred_model.py`): BTB 32,
   BHT 256, install at 01.

Modes 4 and 5 (the gyrfalcon ROB viewer, the garuda FP scheduler) arrive
with those rungs and are not part of this task.

## Done when

- The design doc is reviewed and accepted by the Micro Architect.
- Modes 1-3 pass the app's node test suite, and mode 3's outcomes match
  `bpred_model.py` on the peregrine predictor stress streams.

## Progress

- 2026-11-28: design doc `docs/superpowers/specs/2026-11-27-core-drills-app-design.md` accepted; D1-D8 all as recommended. Build started.
- 2026-11-28: built and closed.

## As built

- `bin/apps/core_drills/`: modes `stage` and `hazard` (merlin) and `bpred` (peregrine); in-app RV32I assembler, RV32I interpreter, structural merlin cycle model (`pipe_merlin.js`), five misconception mutants for quiz distractors, peregrine predictor model (`bpred.js`). Packs: merlin 12 programs; peregrine 12 fixture stress streams + 5 editable RV32I programs. Launcher tile, Pages workflow test + copy step, handbook note `vault/handbook/tools/apps/core-drills.md` (both regen commands).
- Fixtures (generated, committed): `test/fixtures/merlin_pipe.js` from `merlin-rv32i/dv/tests/test_merlin_drill_fixture.py` (RTL retire beats + ex_fwd_a/ex_fwd_b/stall_lu/stall_ldbr/ex_flush per cycle; pack words checked against riscv-none-elf-as); `test/fixtures/bpred_streams.js` from `peregrine-rv32im/dv/tbclasses/peregrine/bpred_fixture.py` (spike + BpredModel, gate), held by `test_peregrine_bpred_fixture.py`.
- Spec bends: `test/load_order.js` is the one ordered file list both html files are checked against; the merlin fixture covers all 17 pack programs (peregrine's 5 RV32I programs too); programs write a register before reading it (merlin regfile has no reset), so raw_field_stall uses `addi x6, x2, 5`.

## Results

- `node bin/apps/core_drills/test/run_tests.js`: 10 suites, 1646/1646. Launcher 2/2.
- pipe_merlin == RTL on all 17 programs, every cycle and probe; bpred.js == BpredModel on all 12 streams, event for event, final tables and counts.
- Mutants: load-use matching one source only fails the RTL fixture compare (load_branch); install counter 10 fails the bpred replay (loop_trip1).
- merlin FUNC 42/42 and peregrine GATE 35/35 from clean, both including the new fixture tests.
- Headless Chrome: selftest.html PASS; stage step/back/edit/assembler error, 25 quiz questions, predictor guess/reveal/run-to-end/program switch, no console errors; bht_alias tallies 58 events / 16 mispredicts = fixture.
