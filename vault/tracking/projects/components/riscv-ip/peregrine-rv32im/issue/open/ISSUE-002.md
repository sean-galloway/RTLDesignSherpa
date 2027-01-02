# ISSUE-002: mdu_ref mulh, mulhsu, mulhu do not finish in 30 minutes

**Priority:** P3
**Status:** open (2027-01-01)
**Owner:** TBD

**From:** reports/riscv-ip-full-audit/final-audit-report.md (2026-12-30), confirmed 2027-01-01.

The audit stopped all three at 30 minutes, with no counterexample. The closed
task that built the proof records `mulhu` PASS in 2952 s, and `mulh` / `mulhsu`
not finished in a 50-minute cap (steps 38 and 37). So only `mulh` and `mulhsu`
are unproven. Run them through `make -C formal formal-riscv-deep` with hours of
budget, or find a decomposition, or record no-action against the simulation
evidence.
