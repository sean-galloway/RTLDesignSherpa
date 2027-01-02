# TASK-002: Require a positive ACE compliance-check count in the pair rig

**Priority:** P1
**Status:** closed
**Owner:** TBD
**Found:** 2026-12-30, focused cache-ip audit

## Evidence

`projects/components/cache-ip/onyx-ace-ccu/dv/tbclasses/onyx_pair_rig_tb.py:908-909` checks only ACE `total_violations == 0`. It does not require `statistics.checks_performed > 0`, so a disabled or unbound checker can contribute a clean-looking verdict.

`onyx_snoop_gather_tb.py:421-424` already demonstrates the required pattern: its `run()` requires both `checks > 0` and, when compliance is enabled, `compliance_checks > 0`.

## Definition of done

- Apply the positive-count requirement to both cache-side checkers in the pair rig.
- Add a disabled/unbound-checker negative control and verify the intended failure.
- Run clean onyx regressions and include the positive counts in the report.

## Resolution (2026-12-30)

Pair rig scores through `score_ace_compliance` (arming count > 0 per cache, logged). onyx clean FULL 75 passed.
