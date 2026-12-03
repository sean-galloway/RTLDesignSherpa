# merlin-rv32i test programs

The hex images in this directory exercise the merlin 5-stage RV32I core.

Copied from the kestrel-rv32i test suite:

- `focus.hex` — back-to-back dependent ALU operations and x0 discard.
- `rv32ui_ops.hex` — one vector per OP/OP-IMM operation plus LUI/AUIPC.
- `ls_basic.hex` — naturally aligned byte/half/word loads and stores.

Task-3 regression programs:

- `load_after_alu.hex` — a `lw` whose MEM predecessor is a non-memory ALU op.
- `load_use_distances.hex` — load-use consumers at distances 0/1/2, counted as instructions between load and use (distance 0 costs one bubble).
- `mem_wait_in_wb.hex` — `mem_wait` parks a load in WB while a follower sits in MEM.

Task-4 directed hazard suite (`hazard_*.hex`):

- `hazard_forward_matrix.hex` — forwarding from EX/MEM and MEM/WB into both ALU operands.
- `hazard_branch_after_alu.hex` — taken/not-taken branches using immediately-preceding ALU results.
- `hazard_store_data_forward.hex` — ALU result forwarded into a `sw` rs2, verified by a later `lw`.
- `hazard_flush_during_loaduse.hex` — taken branch after a load-use stall flushes the consumer's successor.
- `hazard_jalr_forward.hex` — `jalr` target forwarded from a preceding ALU op and from a load result.
- `hazard_branch_flush_backtoback.hex` — two taken branches back-to-back.
- `hazard_load_branch.hex` — a load feeding a branch (rs1 / rs2, distance 0 / 1) and a `jalr`: the load-to-branch interlock (merlin-rv32i TASK-004).
- `hazard_raw_field.hex` — a load followed by `addi`/`lui`/`jal`/`auipc` whose raw rs1/rs2 field bits equal the load rd but are immediate bits: no stall (merlin-rv32i ISSUE-001); one real consumer keeps its bubble. Assembled with the core_drills assembler.

Source (kestrel programs): `projects/components/riscv-ip/kestrel-rv32i/dv/tests/programs/`

Halt-hold programs (merlin-rv32i BUG-001):

- `halt_drain_ecall_zero.hex` — `ecall` followed by a zero word (illegal): `halt_cause` must hold 0x1 while halted.
- `halt_drain_ecall_ebreak.hex` — `ecall` followed by `ebreak`: `halt_cause` must hold 0x1, and `rvfi_trap` must not pulse again.
