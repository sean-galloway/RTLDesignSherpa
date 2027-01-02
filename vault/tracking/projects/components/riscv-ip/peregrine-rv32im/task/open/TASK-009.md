# TASK-009: close the formal and predictor-model envelope gaps

**Priority:** P3
**Status:** open (2027-01-01)
**Owner:** TBD

**From:** reports/riscv-ip-full-audit/final-audit-report.md (2026-12-30), confirmed 2027-01-01.

- riscv-formal uses the ALTOPS stand-in for M results, and its divide/remainder
  instruction depth (15) reaches only the early-outs.
- `mdu_ref` constrains the upper 24 bits of each operand (`FSMALL`).
- `core_props` ties off the instruction and data bus faults.
- `dv/tbclasses/peregrine/bpred_model.py` `check_trace` asserts no interrupted
  instruction, so predictor updates from interrupted branches are unchecked.

The dynamic M-op-plus-WB-bus-fault cross was added 2027-01-01
(`buserr_sync.s` test 12) and passes.
