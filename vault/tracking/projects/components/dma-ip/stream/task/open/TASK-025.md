# TASK-025: restore complete STREAM regression and lint dispatch

**Status:** OPEN
**Priority:** P1
**Found by:** 2026-12-31 DMA-IP correctness audit

## Defect/work item

- `dv/tests/Makefile:37` defaults to `fub fub_g macro top`, omitting the existing `macro_g` and `top_g` suites.
- Root `test_environments.toml:97` lists only `fub macro top`, omitting `fub_g`, `macro_g`, and `top_g`. Its STREAM `reg_level_var = TEST_LEVEL` also differs from the parameter grids' `REG_LEVEL`, so aggregator gate/full grid selection must be checked and corrected. Its configured `fresh-coverage` target is nonexistent in every dispatched area (`make -n` exits 2).
- `rtl/filelists/stream_all.f` reaches 19 of 25 STREAM-owned module files. It omits `fub_g/scheduler_g.sv`, `stream_top_ch16.sv`, both generated stream-g tops, and both generated stream-g macro files. Standard lint passes without elaborating these owned variants.

## Completion evidence

Default local and aggregated GATE/FUNC/FULL runs enumerate every current STREAM area with explicit counts. The lint master resolves every owned module file (including both register-map variants through valid targeted closures), and lint reports the expanded set.
