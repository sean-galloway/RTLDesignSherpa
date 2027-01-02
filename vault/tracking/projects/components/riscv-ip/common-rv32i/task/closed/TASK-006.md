# TASK-006: testplans for merlin, peregrine, gyrfalcon and gatling

**Priority:** P3
**Status:** closed (2027-01-01)
**Owner:** TBD

**From:** reports/riscv-ip-full-audit/final-audit-report.md (2026-12-30), confirmed 2027-01-01.

Only `common-rv32i` and `kestrel-rv32i` have `dv/testplans/`. The existing
scenarios mostly share broad module line ranges, so `verify_testplan_coverage.py`
(common: 24 partial; kestrel: 9 full, 23 partial) says little about any one
scenario. Write plans for the other four rungs with scenario-specific anchors.

## Resolution (2027-01-01)

Testplans written for the four rungs (`*/dv/testplans/`, 23 modules).
Verified entries were matched to tests by reading them; `covers_lines` are
hand-picked and not checked against a coverage.dat.
