# gatling-rv32i — Task Index

Tetrad compute engine (barrel RV32I + Xcell), one engine per tetrad,
4 contexts = 4 cells. PRD: [projects/components/riscv-ip/gatling-rv32i/PRD.md](../../../../../../projects/components/riscv-ip/gatling-rv32i/PRD.md)

## Open

| Item | Summary |
|---|---|
| [ISSUE-002](issue/open/ISSUE-002.md) | stopped at step 79 of 100 in the audit; TASK-005 records a PASS at depth 100 |

## Deferred

| Task | Summary |
|---|---|
| [TASK-003](task/deferred/TASK-003.md) | Split the X stage to clock above 100 MHz; Micro Architect 2026-10-21: 100 MHz is good enough. Un-defers when a consumer needs more |

## Closed

| Item | Summary |
|---|---|
| [TASK-007](task/closed/TASK-007.md) | Xcell int8, fp32 and fp8 rows run on the ALU_FULL=1 build |
| [TASK-006](task/closed/TASK-006.md) | HAS deepened and both books synced with the RTL (Xcell is built), shared blocks linked to common-rv32i, signal-contracts workbook |
| [ISSUE-001](issue/closed/ISSUE-001.md) | No action: the host ran while `setsid make program` was still programming, so the previous (DDR2) bitstream answered `ERR`; smoke now checks the harness ID first |
| [TASK-005](task/closed/TASK-005.md) | Interlock bounded liveness (prove_live / prove_isolate PASS at depth 100) and the tetrad on the Nexys A7 (bf16, 4.6875 MHz, N = 96 and 384 golden-identical) |
| [TASK-002](task/closed/TASK-002.md) | Gatling RTL bring-up: barrel, Xcell (custom-0) and the tetrad; the hand-assembled tetrad program runs in DV on the real cell blocks against alu-infer's golden |
| [TASK-004](task/closed/TASK-004.md) | FPGA rework: the per-context PC file in distributed RAM (common-rv32i ISSUE-001 row 4); 1,308 -> 1,200 LUT, 894 -> 772 FF, WNS +0.190..+0.470 -> +0.424..+0.660 over 3 placer directives |
| [TASK-001](task/closed/TASK-001.md) | Tetrad compute FSM: kestrel-evaluation answered by gatling; PRD §7 decisions all settled (2026-10-21: implicit context, separate program regions, context-lock) |
