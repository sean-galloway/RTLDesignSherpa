# TASK-009: Give basalt latency tests real gate/func/full selection and depth

**Priority:** P1
**Status:** closed
**Owner:** TBD
**Found:** 2026-12-30, focused cache-ip test-review audit

## Evidence

Every pytest wrapper in `projects/components/cache-ip/basalt-wb-l2/dv/tests/test_basalt_latency.py:161-190` hard-codes `test_level='gate'`. The file header `:11-13` explicitly says GATE, FUNC and FULL run the same cell. The AST checker therefore reports both `grid` and `depth:never-read` for this file.

Exact latency numbers explain why repeating identical cells adds no value, but `GLOBAL_REQUIREMENTS.md` and `vault/handbook/dv/test-review.md` require both a REG_LEVEL-selected grid and TEST_LEVEL-dependent work for every test.

## Definition of done

- Add a real REG_LEVEL grid and export varying TEST_LEVEL values to the TB.
- Make gate fast and func/full add meaningful configurations, delay profiles, or repeated jitter/backpressure coverage while preserving the exact cycle expectations for deterministic cells.
- Confirm all wrappers collect at every level and perform the intended different work.
- Run the AST checker and clean basalt gate/func/full regressions, reporting collected and passed counts.

## Resolution (2026-12-30)

REG_LEVEL grid (gate subset, func/full all cells) and TEST_LEVEL depth of 4/8/16 probe lines, exact cycle expectations unchanged. basalt FULL: 486 cells pass (onyx-rig cells rerun clean after a TB import fix).
