# TASK-006: widen the formal memory envelope

**Priority:** P3
**Status:** closed (2027-01-01)
**Owner:** TBD

**From:** reports/riscv-ip-full-audit/final-audit-report.md (2026-12-30), confirmed 2027-01-01.

`formal/merlin/riscv-formal/formal_merlin.sv` limits `mem_wait` to two
consecutive cycles, and `checks.cfg` enables no data-memory consistency check.
Both are coverage limits, not observed failures.

## Resolution (2027-01-01)

riscv-formal `mem_wait` bound raised from 2 to 8 cycles, liveness window to
step 60: 42/42 PASS.  New `formal/merlin/dmem_props` (data-memory
consistency, unbounded mem_wait, bmc depth 22 PASS, both covers reached); it
fails when `~halt` is dropped from `mem_ls_ok`.
