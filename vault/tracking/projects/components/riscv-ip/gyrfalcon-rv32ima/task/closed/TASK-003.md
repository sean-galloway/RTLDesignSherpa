# TASK-003: gyrfalcon targeted formal (PRD §5): in-order commit, precision, recovery, free-list conservation, bounded liveness, gyrfalcon-A

**Priority:** P2
**Status:** closed 2026-12-01 (filed, started and closed the same day)
**Owner:** Claude (owner, 2026-12-01: "continue" after TASK-001 closed; PRD §7 item 2)

## What

PRD §5's targeted formal, SymbiYosys over sv2v flats, each property
mutation-checked (a mutant of the RTL it is about must FAIL it):

1. In-order commit: ROB indices retire in allocation order; nothing
   retires twice or is skipped.
2. Precision: no committed state written by an instruction younger than a
   trapping or mispredicted one.
3. Recovery correctness: after a restore the map table equals the map a
   sequential rename of the surviving instructions builds (both
   `RECOVERY_MODE`s).
4. Free-list conservation: every physical register is in exactly one of
   {free list, map table, in-flight old mapping}.
5. Bounded liveness: the ROB head retires or traps within N cycles given
   memory responds.
6. gyrfalcon-A: SC-failure correctness and reservation granularity.

## Plan

- Unit proofs where the property is the unit's: `formal/gyrfalcon/rename_props`
  (3, 4, busy-bit soundness; FLUSH_RESTART and CKPT_RESTORE builds) and
  `formal/gyrfalcon/rob_props` (1). The harness is the rest of the core:
  a shadow ROB that dispatches, completes, commits, restores and flushes
  within the core's rules.
- Core proofs spliced before `gyrfalcon_core`'s endmodule (the RTL carries
  no assertions): `formal/gyrfalcon/core_props` for 2 and the "every
  completion and CDB write is for a live entry" rule the unit proofs
  assume; `formal/gyrfalcon/core_deep` for 5 and 6. Instruction and data
  memory free.
- BMC (not induction) unless an induction closes; depths are budgets,
  stated as such.

## Progress

### Built and measured -- 2026-12-01

Four units under `formal/gyrfalcon/`, the properties spliced before the
module's `endmodule` (no assertions in the RTL):

- `rob_props` (1): k-induction, **unbounded** at ROB 4 (13 s) and 8
  (117 s); every live entry's fields held to the shadow's. 32 did not
  close in 25 min.
- `rename_props` (3, 4, lookups, busy-bit soundness): BMC from reset;
  `FLUSH_RESTART` steps 0-13 (36 min), `CKPT_RESTORE` steps 0-11 (57 min).
  Induction stalls on the partition property (a pigeonhole): the induction
  step sat 25+ min at k = 1 and 2, and `abc pdr` timed out at frame 6.
- `core_props` (the core's side of the unit contracts, 2): BMC from reset,
  both modes, steps 0-13 (21 / 30 min); step 14 did not finish in 2 h.
- `core_deep` (5, 6): BMC from reset, steps 0-20 `FLUSH_RESTART` (2 h 17
  min) and 0-19 `CKPT_RESTORE` (1 h 53 min); liveness bound 10 advancing
  cycles, measured by cover (stalls of 4..9 reached, 9 at step 20; 10 and
  11 not within 24 steps).

Harness choices (each stated in its file): ROB 4 / 36 registers, 2
checkpoints, two entries per station, 2-entry store buffer; the core
harness has no M unit, no predictor, no caches. REG4 restricts register
fields to x0..x3 in the formats where they are registers. The first
version also zeroed the CSR address bits, which made interrupts
unreachable; `cp_irq` going unreached caught it, and the core runs were
redone.

Mutation, in a scratch copy of the RTL closure (`REPO_ROOT` pointed
there, no shared file touched): 25 mutants, all killed, each by the
property aimed at it (ROB 6, rename 9, core 6, deep 4); one equivalent
control (C12) survives as it should. The table is in the MAS, Chapter 5.

Findings: no RTL bug. One property was wrong (a load's CDB write in a
flush cycle is not a completion; relaxed, with the reason in the props
file). Handbook: `dv/formal.md`, "Shadow-model proofs of an out-of-order
core".

### Closed -- 2026-12-01

All six PRD §5 properties are proven: in-order commit unbounded on the ROB
(4 and 8 entries), and the rest by BMC from reset to the depths above.
Each depth is a time budget and says so in its `.sby`. The rest of PRD §7
(the FPGA measurement, the book, core_drills mode 4) is separate work.
