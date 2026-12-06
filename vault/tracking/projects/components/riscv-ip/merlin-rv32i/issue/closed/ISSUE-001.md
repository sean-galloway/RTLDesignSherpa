# ISSUE-001: the load-use stall compares the raw rs1/rs2 fields, so instructions that read no register there still stall behind a load

**Priority:** P4
**Status:** closed 2026-11-28 (fixed)
**Owner:** Claude (owner, 2026-11-28: "fix merlin ISSUE-001")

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

## Resolution (2026-11-28)

Fixed, at the Micro Architect's direction, without a separate task.

- **RTL.** `merlin_core` decodes which fields the format reads,
  `f_reads_rs1` / `f_reads_rs2` (rs1: OP, OP-IMM, LOAD, STORE, BRANCH,
  JALR; rs2: OP, STORE, BRANCH), and drives them into `merlin_hazard` as
  the new ports `id_rs1_used` / `id_rs2_used`, which qualify the
  load-use compare. The forwarding selects stay unqualified.
- **RVFI.** With no stall, the operand carried for an unread field can be
  a stale forward (the first run of the new test caught `rs2_rdata =
  0x100`, the load address, on `addi x6, x2, 5`). An unread field now
  reports `rvfi_rs*_addr = 0` and `rvfi_rs*_rdata = 0`, which riscv-formal
  allows; `MerlinTB.check_trace` masks the kestrel golden the same way
  (`rvfi_sources`).
- **DV.** The `merlin_hazard` unit test gained four cases (unread field
  with a matching rd: no stall; read field: stall, per port). New
  directed core case `cocotb_test_merlin_hazard_raw_field`
  (`programs/hazard_raw_field.hex`): addi / lui / jal / auipc after a
  load with aliasing immediate bits retire one cycle after it, and a real
  consumer two. Mutation: forcing `id_rs2_used = 1` fails it
  ("pc=0x10 retired 2 cycles after its load at 0xc, expected 1").
- **core_drills.** The model's default is the decoded compare; the old
  behaviour is the `raw_field_stall` misconception mutant (it replaced
  `decoded_sources`). The pack program is now `unread_fields` (no stall at
  cycles 5/7/9, stall_lu at 14), the bank question's answer is "no
  stall", and the merlin fixture was regenerated from the fixed RTL
  (only that program's entry changed).
- **Docs.** PRD 4.2 / 4.4, MAS ch04 load-use chapter (Detection written),
  the core_drills design doc.

## Measured

- **Frequency (open question 1).** rv32ui battery, spike streams, 42
  tests, 225,324 instructions: 196 real load-use stalls, 10 false ones
  (lb, lbu, lh, lhu, lw 1 each, ld_st 5), now gone. On the 17 pack
  programs, 3 cycles in 633, all in the program written to show it.
- **Cost (open question 2).** Routed OOC, xc7a100t-1, 10 ns with 0.2 ns
  setup uncertainty, one synthesis and three placer directives. A = HEAD
  e33053b52's merlin, B = the fix, C = the fix without the RVFI masking.

  | merlin_core | LUT | WNS Default / ExtraNetDelay_high / SpreadLogic_high |
  |---|---|---|
  | A before | 1,519 | +0.338 / +0.139 / +0.390 |
  | C interlock only | 1,521 | +0.061 / +0.198 / +0.237 |
  | B as committed | 1,598 | +0.060 / +0.223 / +0.196 |

  The interlock costs 2 LUT; the other 77 are the RVFI masking, which a
  board build without RVFI trims. Every run meets with the budget
  carried. The worst path in every run is the existing forward -> branch
  / target -> PC path (9-15 levels), not `stall_lu`; the A-to-C movement
  on it is placement, A's own spread is 0.25 ns.
- **Open question 3** (keep it as a lesson): the Micro Architect chose the fix; the
  drill keeps the lesson as a mutant, so a student still sees what an
  unqualified compare would do.

## Gates

- merlin suite: `make clean-all && make run-all-func-parallel`, 44/44,
  exit 0, no reruns.
- riscv-formal merlin: 42/42 PASS.
- core_drills node suite 1650/1650.
