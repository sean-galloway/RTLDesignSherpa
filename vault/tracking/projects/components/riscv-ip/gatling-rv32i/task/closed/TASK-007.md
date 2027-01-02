# TASK-007: Xcell coverage beyond the reduced ALU profile

**Priority:** P3
**Status:** closed (2027-01-01)
**Owner:** TBD

**From:** reports/riscv-ip-full-audit/final-audit-report.md (2026-12-30), confirmed 2027-01-01.

The gatling and tetrad Xcell tests use `ALU_FULL=0`, so the other alu-infer
element formats are never exercised in this context. riscv-formal is context-0
RV32I and proves nothing about the custom extension.

## Resolution (2027-01-01)

`test_gatling_xcell_formats` builds the tetrad with `ALU_FULL=1` and runs add,
mul, relu and compare in int8, fp32 and fp8 against alu-infer's golden
(gatling FULL 78/78).  The reduce, PWL, activation and convert rows, and MAC in
the non-bf16 formats, are still not run here (testplan GX-08); riscv-formal
still says nothing about custom-0.
