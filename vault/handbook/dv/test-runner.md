---
title: Test runner
summary: The Makefile -> pytest -> cocotb_test.run -> Verilator stack; REG_LEVEL vs TEST_LEVEL, unique build dirs, artifact layout.
---

# Test runner structure

Four layers, each with one job. Knowing which layer owns a behaviour is what
makes a failure quick to place.

| Layer | Owns | Where |
|---|---|---|
| Makefile | level, `-n` workers, reruns, clean | `val/*/Makefile`, `projects/**/dv/tests/*/Makefile` |
| pytest wrapper | the parameter matrix, the build dir, env | `test_<module>.py` |
| `cocotb_test.run()` | elaborate + launch the simulator | framework |
| cocotb test fn | the actual stimulus and checks | same file or `cocotb_*.py` |

[[running-regressions]] covers which target to invoke. [[tb-structure]] covers
how to write the layers below `run()`. This note is the machinery between them.

The stack is deliberately the **same shape in every area** - `val/common`,
`val/amba`, and `projects/components/**` (STREAM is the reference project
implementation). A new test area should be recognisable as a copy of an
existing one; if it is not, that is the defect. The knobs are identical:

    PYTEST_XDIST  = -n 48
    PYTEST_RERUNS = --reruns 3 --reruns-delay 1
    clean-all     -> logs, local_sim_build, sim_build, __pycache__, VCD/FST, results XML

Only three sanctioned variations exist, each for a stated reason:

| Area | Variation | Why |
|---|---|---|
| `val/amba` | `--dist=loadgroup` on xdist | keeps tests sharing `@pytest.mark.xdist_group(name=)` on one worker, so producer/consumer pairs cannot race. Unmarked tests distribute as usual. |
| `projects/**` (STREAM) | `testcase="cocotb_test_*"` in `run()` | Pattern B: one pytest wrapper selects one cocotb function ([[tb-structure]]) |
| `projects/**` (STREAM) | worker id appended to the build-dir name | see below |

`clean-all` is composed differently in the project areas (`clean-all: clean`
plus an explicit `rm -rf logs local_sim_build sim_build`) but removes the same
set. Do not read the shorter target as a weaker clean.

## Both levels are a HARD REQUIREMENT (Sean, 2026-08-01)

**Every test offers gate, func and full, through BOTH mechanisms.** Not a
convention, not a target - a requirement, on the same footing as the filelist
rule. A test missing either mechanism is incomplete and is a finding at review:

1. **`REG_LEVEL` must SELECT THE GRID.** The parameter generator branches on it
   and returns different numbers of combinations. Reading `REG_LEVEL` only to
   decorate the test name does not count - that is the shape half these tests
   were in, and it reads as compliant to anything that greps for the string.
2. **`TEST_LEVEL` must GATE THE DEPTH.** The TB reads it and does measurably
   more work at func than gate, and more again at full. A `full` tier that is
   `func` re-labelled is the same defect wearing a different hat.

The two are independent, and passing one is not passing the other. Measured on
`val/common` at 2026-08-01, when this was written down: **24 of 48 tests were
missing at least one** - 8 had depth gating with a grid that ignored
`REG_LEVEL`, 7 had a grid with no depth gating, and 9 had neither.

Why it is worth being strict about: the levels are the only thing that lets a
regression be run at three useful costs. A missing grid means the "quick" gate
run is the full sweep, so nobody runs it; a missing depth gate means the full
run buys nothing over gate, so the expensive tier is theatre. Both failures are
invisible until someone measures, because the test still passes either way.

The only exemption is a wavedrom generator whose artifact is committed wave
JSON rather than a pass/fail check - and even those take the grid, because a
diagram set still has a cheap and a comprehensive form.

Check an area with the mechanical scan in [[test-review]]; it greps for a
generator that branches on `REG_LEVEL` and for `TEST_LEVEL` anywhere in the TB
chain, which is what catches the name-decoration case.

## REG_LEVEL and TEST_LEVEL are different knobs

They are constantly confused because both take a level name.

- **`REG_LEVEL`** (`GATE|FUNC|FULL`, default FUNC) is read by the wrapper's
  parameter generator and decides **how many parameter combinations exist**.
  For `counter_bin`: GATE 2, FUNC 9, FULL 27.
- **`test_level`** is one axis *inside* those combinations, and is handed to the
  cocotb test as **`TEST_LEVEL`** in `extra_env`. It decides **how deep a single
  test runs** - operation counts, timing profile.

So `REG_LEVEL` selects the matrix; `TEST_LEVEL` sets the depth of each cell.
GATE typically emits only `test_levels = ['gate']` to keep the smoke pass fast,
while FULL sweeps `['gate', 'func', 'full']` across every parameter.

Setting `TEST_LEVEL` by hand on a Makefile target does **not** shrink the
matrix - you get the full parameter sweep at whatever depth you named, which is
usually not what was intended.

Timeouts scale off the same axis: `base_timeout * multiplier[test_level] *
max_factor`. A test that times out only at FULL is usually a missing multiplier,
not a hang.

**A conftest that stamps TEST_LEVEL into os.environ wins, and you cannot
out-stamp it from the wrapper (2026-09-09, refined 2026-09-10).**
`cocotb_test.simulator.set_env` applies `extra_env` first and then copies
EVERY `os.environ` entry over it, so the process environment beats the
per-cell export. Thirteen component conftests carried a "REG_LEVEL ->
TEST_LEVEL bridge" that did exactly that at import, written for wrappers
that exported nothing. The first leveled bridge FULL run showed the
consequence: 216 cells, a gate/func/full triple per test, every one logging
`level=full` with identical wall-clock -- the grid existed only in pytest's
collection. The AST level check cannot see this (the wrapper IS exporting),
so `check_test_levels.py` now reports the stamp beside its per-file lines,
and the bridge conftest no longer has it. The evidence that catches it is
the TB's own banner: a leveled TB logs `TEST_LEVEL=<x>: {profile}` on
construction, and three cells that print the same line are one cell.

The obvious repair -- have the wrapper re-stamp its own value into
`os.environ` just before `run()`, so cocotb_test's copy becomes a no-op --
was tried and does NOT work. Measured on the bridge with the stamp re-added:
the wrapper printed `extra_env=gate os.environ=gate` immediately before
`run()` and the simulation still ran all three cells at full depth, 16
offsets per pair in each; the same cells with the stamp removed ran 1/4/16.
The mechanism behind that is not understood, and an unexplained guarantee is
not a guarantee -- so the shared helper does not claim one.

An area therefore converts in ONE commit, both halves together: every
wrapper exports per cell (`reg_level_grid()` + `level_env()` from
`TBClasses.shared.test_levels`) AND the stamp goes. Removing the stamp on its
own drops that area to the default depth, which is what the stamp was there
to prevent -- eleven of the twelve areas still depend on it that way.

**When you add `level_env(params[...])`, check the generator feeding THAT
call site, not the file's main one (2026-09-17).** Converting `stream`
added four `level_env(params['test_level'])` sites to `test_stream_core.py`.
Three read `generate_test_params()`, which stamps the key. The fourth was
`test_stream_core_mon_backpressure`, parametrized from
`expand_seeds(generate_mon_backpressure_params(), default_count=100)` -- a
separate generator returning one pinned geometry that never carried
`test_level`. All 100 seed cells raised `KeyError: 'test_level'`.

That failure mode is nastier than it sounds, because it happens in the
pytest wrapper BEFORE `run()` builds anything:

- it costs no wall-clock, so the chunk finishes suspiciously fast rather
  than slowly -- 100 cells died in under a second;
- it writes NO cocotb session log and NO `results.xml`, so every per-cell
  artifact you would normally grep is simply absent;
- the only place it appears is pytest's own summary line.

It survived a full area run because the run was piped through
`grep -E 'passed|failed|error'`, which kept the summary and discarded the
traceback. **Preserve the whole run output to a file; grep the file.** A
summary-only pipeline cannot tell you why anything failed.

It also read as 100% green to `check_test_levels.py` -- the file parses
fine, the helper names are present, the call site is syntactically correct.
See [[silent-fallbacks]]: the absence of a build is not evidence of a pass.
The cheap check before trusting a conversion is to call each generator
directly at GATE/FUNC/FULL and assert every dict carries the key.

## One build directory per parameter set

The wrapper composes a human-readable identifier and derives everything from it:

    test_name_plus_params = f"test_counter_bin_w{width}_max{max_val}_{test_level}_{reg_level}"
    sim_build   = tests_dir/local_sim_build/<test_name_plus_params>/
    log_path    = logs/<test_name_plus_params>.log
    results     = logs/results_<test_name_plus_params>.xml

**This uniqueness is what makes `-n 48` safe.** Verilator build directories are
not concurrency-safe; two workers sharing one `sim_build` corrupt each other's
objects. Every parameter combination getting its own directory is the entire
mechanism, which is why the identifier must include every parameter that
changes the elaboration. Drop a parameter from the name and parallel runs start
failing in ways that look like RTL bugs.

Two strategies are in use, and the difference is deliberate:

- **`val/*`** encodes every axis in the name, including `test_level` and
  `REG_LEVEL`. The build dir is therefore stable across runs, so an unchanged
  parameter set reuses its build.
- **`projects/**` (STREAM)** encodes the parameters and then appends
  `PYTEST_XDIST_WORKER` when set. That guarantees isolation even if two
  distinct parameter sets happen to encode to the same string - cheap
  insurance where the identifier is built from formatted numeric fields that
  can collide. The cost is that the build dir changes with the worker, so
  builds are not reused between runs.

Prefer the STREAM form for new project areas. Collisions in a formatted
identifier are silent and present as flaky parallel failures.

**The same rule covers every scratch directory the cocotb side makes for
itself**: an assembled ELF, a golden-model (spike) log, a per-seed trace. Those
paths are built INSIDE the sim from environment variables, not from the
wrapper's identifier, so a new parametrize axis on the wrapper does not reach
them unless the wrapper also passes it through `extra_env` and the sim puts it
in the path. Failure (gyrfalcon stage 4, 2026-11-30): the batteries, arch-test,
directed and mext suites gained a `recovery` axis (ckpt / flush builds); the
build dirs and logs took it, but the sim-side work dirs stayed
`mext_dsp1_func` etc. The two builds of a level ran in parallel on the same
ELF and spike log, and a mutation run showed three flush cells "catching" a
mutant that cannot act under flush. When you add an axis, grep the cocotb
functions for every path they build.

It is also why `clean-all` matters so much - see [[running-regressions]]. A
stale `local_sim_build/<name>/` is reused silently.

## Path and source resolution

- `get_paths({tag: relpath})` returns `(module, repo_root, tests_dir, log_dir,
  paths)`. It infers the caller's directory from the **stack frame**, so it must
  be called from the test file itself, not from a helper - a wrapper function
  around it silently resolves paths relative to the wrapper.
  `repo_root` comes from `git rev-parse`, so tests need a git working tree.
- `module` is the calling file's basename and is what gets passed to `run()` as
  the Python module holding the cocotb tests.
- Sources come from `get_sources_from_filelist(repo_root, filelist_path)` -
  never a hand-listed array. Every component owns its own compile closure and
  consumers `-f` include it; see [[naming-and-style]]. Watch the `//` trap: it
  is a comment, so a doubled slash silently drops a source.
- Pattern B wrappers additionally pass `testcase="cocotb_test_<name>"` to select
  one cocotb function; see [[tb-structure]].

## Artifacts

    <tests_dir>/local_sim_build/<test_name_plus_params>/   Verilator build, dump.fst
    <tests_dir>/logs/<test_name_plus_params>.log           run log
    <tests_dir>/logs/results_<...>.xml                     junit XML

Waves are opt-in: `WAVES=1` sets `TRACE_FILE`/`COCOTB_TRACE_FILE` to
`dump.fst` in the build dir. `create_view_cmd()` writes a ready-made viewer
command next to the log so you do not have to reconstruct the path.

## Aggregating across areas

`test_environments.toml` at the repo root is the single source of truth for
which areas exist. `bin/aggregate_test_results.py --run` walks it, invokes each
area **through its own Makefile** - preserving that area's cwd, conftest and
environment - injects `--junitxml` via `PYTEST_ADDOPTS`, and renders the
collected results.

Running the areas by hand from one directory instead is the recurring mistake:
conftest and relative filelist paths are per-area, so the run either fails to
collect or quietly tests the wrong sources.

Related: [[seeds-and-determinism]], [[coverage]], [[cloud-sandbox]].

## Two `@cocotb.test()` functions in one runner module need `testcase=` on every `run()`

cocotb discovers every `@cocotb.test()` in the module it is pointed at and
runs all of them in every build, unless the `cocotb_test` `run()` call names
one with `testcase=`. So a second cocotb test added to a runner for a
different DUT parameterisation (an RTL parameter override the main suite
must not see) silently runs inside the main suite's build too, and the main
suite runs inside the override build.

*Case (rtc, 2026-09-09):* a `COMMIT_TIMEOUT_CYCLES=200` sweep test added
beside the main `rtc_test` gave a nondeterministic pass/fail (12 of 16 false
passes, reproducible under `JOBS=1`) because both cocotb tests shared each
build's simulation state, and every build ran the other's whole suite. With
`testcase="rtc_test"` and `testcase="rtc_gh56_timeout_sweep_test"` on the
two `run()` calls the failure became deterministic and the area run dropped
from ~5 minutes to ~70 seconds.

*The rule:* one runner module may carry more than one cocotb test only if
every `run()` in it names its `testcase`. A pass that appears or disappears
with the number of tests in the module is this, not a flake.

**`testcase=` takes ONE exact name, never a list or a pattern.** The root
`conftest.py` anchors the value to `\b<name>$` (the cocotb 2.x
`COCOTB_TEST_FILTER` patch), so `testcase="a,b"` or a regex matches **zero**
tests. cocotb prints "No tests left after filtering", the build exits 0, and
pytest reports PASSED for a runner that executed nothing. Run one `run()` per
cocotb test, or `testcase=None` to run every test in the module, then confirm
the real count in the results XML.

*Case (#102, 2026-10-12):* the APB5, AXI5-Stream and AXI5 fixes each found
the trap independently: `test_apb5_master.py`, `test_axi5_atomic_filter.py`
and `test_axi5_atomic_rr_tracker.py` had been green while running nothing,
and `projects/components/fabric-gen-ip/bridge/dv/tests/test_bridge_cam.py` (since moved to the bridge's `deprecated/`)
carried the same comma list. A pass whose results XML has no `<testcase>`
element is this trap.

## A test file must not import another test file; a helper must not name the module

Two more shapes of the same discovery rule, both met on 2026-09-09 while the
wb4 variant tests were written:

- **`from test_wb4_master import PHASES` runs the master's cocotb test inside
  the slave's build.** `@cocotb.test()` registers at import time, so importing
  a test module for its tables (a phase list, a count table, a runner helper)
  hands its cocotb tests to every module that imports it. The slave-variant
  tests failed with the master TB's constructor in the traceback. Shared
  tables and runners go in a helper module with no cocotb tests
  (`val/amba/wb4_test_common.py`).
- **A runner helper that calls `get_paths()` passes ITS OWN basename as the
  cocotb module, and cocotb reports a pass with nothing simulated.** Moving
  the `run()` wrapper into that helper made six tests "pass" in 16 s with no
  per-test log written at all: cocotb loaded `wb4_test_common`, found no
  tests, and exited 0. The helper must derive the module from the test file
  (`request.fspath`), and a run whose per-test log does not exist did not run.
  The tell is the same as [[running-regressions]]'s: a suite that finishes
  faster than it possibly could.

## Never truth-test a simulator handle (cocotb 2.x)

Under cocotb 2.x (the venv runs 2.1.0 since 2026-10-08) `SimHandleBase.__bool__`
raises `TypeError: This object cannot be cast to bool`. So `if handle`, `not
handle`, `handle or dut.x`, `x if handle else y` and `bool(handle)` all fail
the moment the handle exists. Test a handle only with `is None` /
`is not None`; for a first-match lookup use
`next(h for h in candidates if h is not None)`.

*Case (#107, 2026-10-12):* `amba_cg_ctrl.py`'s `if not self.clock_signal:` failed
both `test_apb4_slave_cdc_cg_robust` cells; a sweep found the same shape latent
in ~20 more TBs (`rst_n if rst_n else dut.<rst>`, `axi_aclk or dut.axi_aclk`),
silent only because no caller had yet passed a handle. Same class as #100.
