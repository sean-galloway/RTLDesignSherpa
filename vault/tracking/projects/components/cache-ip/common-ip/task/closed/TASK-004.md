# TASK-004: Require a positive ACE compliance-check count

**Priority:** P1
**Status:** closed
**Owner:** TBD
**Found:** 2026-12-30, focused cache-ip audit

## Evidence

`projects/components/cache-ip/common-ip/dv/tbclasses/l1_snoop_resp_tb.py:1203-1205` gets the ACE compliance report and scores only `total_violations == 0`. The golden checker exposes `statistics.checks_performed`; this TB does not require it to be positive. A checker that is disabled, unbound, or never provoked can therefore contribute a clean-looking verdict.

The unrelated scoreboard checks in this TB are real and extensive. This finding is specifically about treating the ACE compliance checker as evidence without a count behind it, the false-green class in `vault/handbook/dv/test-review.md`.

## Definition of done

- Require the ACE checker to be enabled and `statistics.checks_performed > 0` before accepting zero violations.
- Add a negative control that disables or misbinds the checker and confirm the test fails for the missing-count reason.
- Run `make clean-all && make run-all-gate-parallel`, then the component's normal full regression.

## Resolution (2026-12-30)

Both ACE consumers' arming count is kept by common-ip `ace_compliance.CountedACEChecker` (the framework's `checks_performed` is 0 on a clean snoop-slave run, so it could not be used). Negative control: an unfed checker is rejected every run; deleting the CRRESP call failed both gate cells. common-ip clean FULL 295 passed.
