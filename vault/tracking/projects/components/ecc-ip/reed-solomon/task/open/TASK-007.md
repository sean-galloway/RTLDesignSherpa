# TASK-007: Close RS DV reset-contract and recovery gaps

**Priority:** P1
**Status:** open
**Owner:** TBD
**Found:** 2026-12-31, focused ecc-ip audit

## Evidence

`rs_erasure_unit_tb.py:60-75` defines `setup_clocks_and_reset` but directly drives `rst_n`; it lacks the mandatory `assert_reset` and `deassert_reset` methods required by `GLOBAL_REQUIREMENTS.md` 2.2. Other RS TBs implement or inherit all three.

Across stateful RS cores/wrappers, reset is used only during setup. No test abandons receive/solve/correction/output or an AXI job mid-block and then proves clean recovery.

## Definition of done

Implement the two missing methods and route setup through them. Add directed mid-block reset/recovery scenarios for decoder stages, AXIS queued output, and AXI jobs; require no stale data/verdict/job completion and a clean following block. Run the AST/structure review and clean RS gate/func/FULL regressions, followed by the shared-engine BCH tests where applicable.
