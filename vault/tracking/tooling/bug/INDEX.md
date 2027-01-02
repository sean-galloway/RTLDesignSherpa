<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# tooling — bugs

**Next ID: BUG-026** — never recycle a number, even when its item closed.

A DEFECT with a reproduction: something behaves wrongly and we can say what correct looks like. If you cannot state the expected behaviour, it is an ISSUE, not a bug.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 4 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 21 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **BUG-024** — testplan summary prints `verified`, `partial`, and `not_tested` scenarios but leaves every summary counter at zero because those statuses are absent from its recognized sets
- **BUG-022** — fabric test dispatch contains stale paths and silent no-ops, including nine stale lattice targets in `test_targets.mk`
- **BUG-023** — bridge lint uses nonexistent checker tops and incomplete regblock waivers; 77 stock failures, all affected variants pass after correction
- **BUG-018** — concurrent agents on the shared trunk truncate each other's
  `__pycache__` bytecode: `EOFError: marshal data too short` at import,
  masquerading as DV/move regressions (traceback paths can predate a move —
  they come from the corrupt .pyc). Verified race between parallel pytest
  runs; workaround: `PYTHONPYCACHEPREFIX` private cache + `-p no:cacheprovider`.
  Candidate structural fixes recorded in the item.

## Closed

- **BUG-025** — the golden DRAM model checked tWTR within one bank only -- CLOSED 2027-01-01: checked across the whole rank, bank groups included; every controller suite passes

- **BUG-020** — the golden DRAM model dated the last write beat BL cycles after a write, not BL/2, so its hard tWR / tWTR checks refused legal BL8 traffic -- CLOSED 2027-01-01: counted from the end of the burst, CWL + BL/2; aplite's BL8 cells now arm the hard checks

- **BUG-021** — baseline testplan run falsely reported all 77 lattice scenarios at 0%; CLOSED 2027-01-01: final-cutoff verifier normalizes each `rtl_file` with `os.path.basename` and reports 54 fully verified, 15 partial, and 7 not-covered scenarios on fresh 22-input FUNC coverage

- **BUG-017** — `test_rs_loop_uart_windows` failed Verilator compile on
  UNOPTFLAT `w_epoch` during BUG-015's re-run; concurrent-edit contamination
  from the amba lane's uncommitted `monbus_group_core.sv` rework -- CLOSED
  2026-10-09: targeted re-run 1 passed in 2:37 against the then-current tree;
  the amba lane fixed the circular path in place; no code change from this lane



## Closed

- **BUG-015** — the cocotb 2.x flip matrix did not cover the UART-equivalence suites -- CLOSED 2026-10-09: 5-suite re-run under 2.1.0 green except uart_windows (concurrent-edit artifact, tooling BUG-017); re-run found + fixed two real defects (scenario_order bridge-name shadowing from the 61ea5dc13 rename; a missing `candidates` arg dead since 471692b07) and the unanchored-COCOTB_TEST_FILTER 2.x selection break (root-conftest anchor patch in both repos, upstream cocotb-test#285 filed); flip matrix extended to the documented two-matrix rule in vault/handbook/dv/running-regressions.md

- **BUG-016** — the one val/amba runner that didn't pin a simulator fell into cocotb-test's icarus default, and the oss-cad-suite vvp wrapper's glibc-2.35 libm cannot host system libpython3.12 -- CLOSED 2026-10-08: simulator="verilator" pinned in test_axis4_pattern_pair.py (uniform with its batch siblings); 3/3 params re-passed in 31 s; val/conftest.py now defaults SIM=verilator with a loud warning when env_python wasn't sourced, so no unpinned runner can silently fall to icarus; residual trap + the libm-swap remedy documented in-file
- **BUG-014** — `check_task_ids` globbed the worktree, so as a pre-commit hook it validated a different tree than the one it approved -- CLOSED 2026-09-30: `tracker_tree()` materialises the index being committed; `--tasks-root` added; 6 new teeth tests (11 total), 2 end-to-end reproducers that failed before the fix, mutation-tested 3 ways
- **BUG-013** — `check_port_consumers.py` cannot see unpacked-array ports, so it -- CLOSED 2026-09-29: regex takes unpacked dims; unexplained-pin guard reports shapes the parser misses; end-to-end test in bin/tests
- **BUG-004** — conftests stamp TEST_LEVEL, killing per-cell depth -- CLOSED 2026-09-27: mechanism + checker done, 7 of 8 areas converted; pumice's conversion is pumice BUG-019
- **BUG-005** — concurrent deletion of local_sim_build -- CLOSED 2026-09-27: marker-aware cleaner on every clean target on main; the ddr2_char Makefile is pumice TASK-031
- **BUG-006** — env_python hardcodes /mnt/data/tools
- **BUG-007** — Python version mismatch breaks EVERY Verilator build on this box
- **BUG-008** — `--reruns 3` re-rolls the seed, so a seed-exposed RTL bug retries until it passes
- **BUG-009** — `lint-<component>` is advertised but cannot run for two areas
- **BUG-010** — the filelist gate was blind outside registered areas, to +incdir+, and to its own build output
- **BUG-011** — delta's lint runs, passes, and gates nothing
- **BUG-012** — Scripts book link rot + DOCUMENTATION_INDEX refresh
- **BUG-003** — `RegisterMap.walk()` crashes on an ERROR response, so the MON-window guard silently disabled the board register walk on every `USE_AXI_MONITORS=0` build since 2026-09-24 (walker fixed; host-side skip still open)
- **BUG-001** — checker attribution: multi-module declarations + 46 pages silently unchecked (fixed; threshold was NOT the defect)
- **BUG-002** — `--blindspots` read the index and disk in one subtraction, so a tracked+registered filelist absent from the worktree was reported unregistered (fixed; the rename-commit block it was filed for was CORRECT)

## Deferred
- **BUG-019** ([page](closed/BUG-019.md)) — `formal_status.py` keeps the colon from inline `.sby` task declarations and invokes verbatim task names against incompatible Make targets; basalt reproduces 38 zero-second NORESULTs, with additional cache-ip hyphenated-target cases. Filed 2026-12-30. Closed 2027-01-02.
