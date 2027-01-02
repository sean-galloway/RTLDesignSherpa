# ISSUE-002: xcell prove_live / prove_isolate did not finish in 30 minutes

**Priority:** P3
**Status:** open (2027-01-01)
**Owner:** TBD

**From:** reports/riscv-ip-full-audit/final-audit-report.md (2026-12-30), confirmed 2027-01-01.

`formal/gatling/xcell_live` `prove_live` and `prove_isolate` reached step 79 of
100 when the audit's 30-minute limit stopped them; no counterexample. TASK-005
records both PASS at depth 100 and no runtime. Re-run with a longer budget
(`make -C formal formal-riscv-deep`) and record the runtime.
