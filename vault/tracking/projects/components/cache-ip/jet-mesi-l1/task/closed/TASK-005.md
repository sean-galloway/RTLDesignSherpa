# TASK-005: Require a positive ACE compliance-check count

**Priority:** P1
**Status:** closed
**Owner:** TBD
**Found:** 2026-12-30, focused cache-ip audit

## Evidence

`projects/components/cache-ip/jet-mesi-l1/dv/tbclasses/jet_pair_rig_tb.py:2471-2473` checks only ACE `total_violations == 0`. It does not require the golden report's `statistics.checks_performed` to be positive. A disabled, unbound, or unprovoked checker can therefore report a clean verdict.

## Definition of done

- Require positive ACE compliance checks for each enabled cache-side checker before accepting zero violations.
- Add a negative control that disables or misbinds one checker and confirm the test fails for the missing-count reason.
- Run clean jet regressions and include the positive check counts in the test report.

## Resolution (2026-12-30)

Pair rig requires a positive ACE check count (CountedACEChecker). Clean jet gate 21, func 64, FULL 155 passed.
