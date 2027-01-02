# TASK-007: widen the core formal envelope

**Priority:** P3
**Status:** open (2027-01-01)
**Owner:** TBD

**From:** reports/riscv-ip-full-audit/final-audit-report.md (2026-12-30), confirmed 2027-01-01.

Core formal disables the M unit and predictor, uses reduced cacheless
structures, restricts architectural registers to x0-x3 and covers only the
same-cycle restore variant. There is no formal environment for `gyrfalcon_top`.
The ROB proofs are unbounded; the core, rename and deep proofs are bounded.
