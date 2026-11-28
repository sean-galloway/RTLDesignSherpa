# ISSUE-001: the load-use stall compares the raw rs1/rs2 fields, so instructions that read no register there still stall behind a load

**Priority:** P4
**Status:** open (filed 2026-11-28)
**Owner:** TBD

## What

`merlin_hazard`'s load-use check (`stall_ifid`, `rtl/fub/merlin_hazard.sv:99-102`)
matches the load's rd against `id_insn[19:15]` and `id_insn[24:20]`
(`rtl/top/merlin_core.sv:251-253`) whether or not the instruction in ID reads
those fields as registers. So a load followed by an instruction whose
immediate or opcode bits happen to equal the load's rd stalls one cycle for
nothing:

- `lw x5, 0(x1)` then `addi x6, x2, 5`: the I-type rs2 field is imm[4:0] = 5.
- LUI, AUIPC and JAL: both fields are immediate bits.
- I-type ALU ops, loads and JALR: the rs2 field is immediate bits.
- Stores and branches read both fields, so they are not affected.

Correctness is not affected: the stall only delays. The forwarding selects are
computed the same way, but an unused operand's select changes nothing.

Found while building the core_drills app (common-rv32i TASK-003). Its merlin
model reproduces the stall because it mirrors the RTL. The `raw_field_stall`
pack program shows it and the drill teaches it as built. No merlin document
mentions it.

## Measured so far

On the 17 core_drills pack programs (633 cycles in all), removing the stall
(the `decoded_sources` model variant) saves 3 cycles. All 3 are in
`raw_field_stall`, the program written to show it. Those are hand-written
hazard cases, so this says nothing about compiled code.

## Open questions

1. How often does it fire on real code? Count it on the rv32ui battery, the
   fuzz streams and a compiled C program: `stall_lu` cycles where the ID
   instruction does not read the matching field.
2. What would qualifying the compare with decoded "reads rs1 / reads rs2"
   bits cost in LUTs and on the `stall_ifid` timing path? The decoder already
   knows the format.
3. Should merlin keep it? It is the simplest correct interlock, and the rung
   may want to keep the lesson.

## Resolves into

Either a merlin task that qualifies the compare (the change also needs the
core_drills merlin fixture regenerated, see
`vault/handbook/tools/apps/core-drills.md`, and the `raw_field_stall` program
and quiz explanation updated), or a recorded no-action that documents the
stall in the merlin MAS ch04 load-use chapter.
