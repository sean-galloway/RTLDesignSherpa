# TASK-012: Close amber DV structure, level, and checker-count audit gaps

**Priority:** P1
**Status:** closed
**Owner:** TBD
**Found:** 2026-12-30, focused cache-ip test-review audit

## Findings

1. `dv/tests/test_amber_top_reset_sync.py` has no REG_LEVEL grid, no TEST_LEVEL export, and no level-dependent work. The AST checker reports `grid, depth:not-exported, depth:never-read`.
2. `dv/tbclasses/amber_buserr_tb.py:83` defines `AmberBusErrTB` without `TBBase`; its `setup()` at `:139` does not provide the mandatory `setup_clocks_and_reset`, `assert_reset`, and `deassert_reset` methods. This violates `GLOBAL_REQUIREMENTS.md` 2.2 and 2.3.
3. `amber_pair_rig_tb.py:1748-1750` and `amber_ace_top_tb.py:602-604` accept ACE `total_violations == 0` without requiring `statistics.checks_performed > 0`.

## Definition of done

- Give the reset-sync wrapper a real gate/func/full grid and exported, consumed depth while retaining its exact directed reset checks.
- Derive the bus-error TB from `TBBase`, implement the three reset methods without changing its scenarios, and keep clock/reset setup reusable for mid-test reset.
- Require positive ACE compliance counts in both ACE consumers and add a disabled/unbound-checker negative control.
- Run the AST level checker and clean amber gate/func/full regressions; report collected and passed counts.

## Resolution (2026-12-30)

Reset-sync has a gate/func/full grid, bus-error TB derives from TBBase, ACE consumers require a positive count (CountedACEChecker). AST checker 9/9; amber gate 39, func 84, FULL 129 passed.
