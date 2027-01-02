# ISSUE-002: deep formal tasks exceed a 30-minute budget

**Priority:** P3
**Status:** open (2027-01-01)
**Owner:** TBD

**From:** reports/riscv-ip-full-audit/final-audit-report.md (2026-12-30), confirmed 2027-01-01.

The audit stopped `core_props prove_flush`, `core_deep prove_flush` /
`prove_ckpt` and `rename_props prove_flush` / `prove_ckpt` at 30 minutes, with
no counterexample. The closed tasks record longer runtimes (`core_deep` 2 h 17
min and 1 h 53 min). Re-run with `make -C formal formal-riscv-deep` and an
hours-long budget before treating any of them as unproven.
