# TASK-006: Require a positive ACE compliance-check count

**Priority:** P1
**Status:** closed
**Owner:** TBD
**Found:** 2026-12-30, focused cache-ip audit

## Evidence

`projects/components/cache-ip/jet-prime-mesi-l1/dv/tbclasses/jet_prime_pair_rig_tb.py:2309-2311` scores only `total_violations == 0` from each ACE checker. The golden report's `statistics.checks_performed` is available but is not required to be positive, leaving a disabled or unprovoked checker indistinguishable from a clean active one.

## Definition of done

- Require positive compliance checks for every enabled cache-side checker.
- Add a disabled/unbound-checker negative control and confirm the named assertion fires.
- Run clean jet-prime regressions and report the positive counts.

## Resolution (2026-12-30)

Pair rig requires a positive ACE check count (CountedACEChecker). Clean jet-prime gate 23, func 68, FULL 161 passed.
