# TASK-009: close the formal and predictor-model envelope gaps

**Priority:** P3
**Status:** open (2027-01-01)
**Owner:** TBD

**From:** reports/riscv-ip-full-audit/final-audit-report.md (2026-12-30), confirmed 2027-01-01.

- riscv-formal uses the ALTOPS stand-in for M results, and its divide/remainder
  instruction depth (15) reaches only the early-outs.
- `mdu_ref` constrains the upper 24 bits of each operand (`FSMALL`).

The dynamic M-op-plus-WB-bus-fault cross was added 2027-01-01
(`buserr_sync.s` test 12) and passes.

Done 2027-01-02: `bpred_model.check_trace` replays interrupted instructions and
`test_peregrine_irq` runs it (8 to 17 interrupted branches and jumps per run;
a model that skips their update fails all three seeds tried).

Done 2027-01-02: `core_props` has `prove_bus` and `cover_bus` (`CACHE_EN=1`,
the four bus-error inputs free; a cacheless build ignores them).  BMC depth 20
passes in 19 min, all covers reached.  Four mutants fail it: no queue flush on
the fault, `mem_valid` without the `wb_fault` kill, and `wb_fault` removed from
`wb_rd_wen_eff` and from `rd_wb`.

The two items above remain.
