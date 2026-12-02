# Targeted Formal

Full riscv-formal was ruled out (Section 9.1). Instead the PRD named
six rules that matter most to an out-of-order machine, and TASK-003
proved those:

1. **In-order commit.** ROB entries retire in allocation order; nothing
   retires twice or is skipped.
2. **Precision.** No committed state is written by an instruction younger
   than a trapping or mispredicted one.
3. **Recovery correctness.** After a restore the map table equals the map
   a sequential rename of the survivors builds, in both recovery modes.
4. **Free-list conservation.** Every physical register is in exactly one
   of {free list, map table, in-flight old mapping}.
5. **Bounded liveness.** The ROB head retires or traps within N cycles,
   given memory responds.
6. **gyrfalcon-A.** An SC succeeds exactly when the reservation holds its
   word.

## Shadow models with free inputs

Each harness drives every input of the unit free and keeps a shadow
model of what the rest of the core would do: a shadow ROB that
dispatches, completes, commits, restores and flushes within the core's
rules. The properties compare the RTL's state to the shadow's. They are
spliced into the flattened RTL just before `endmodule`, so they read
internal nets while the RTL itself carries no assertions.

| Unit | Proves | Method | Result |
|------|--------|--------|--------|
| `rob_props` | 1: every live entry's fields equal the shadow's | k-induction | Unbounded at 4 entries (13 s) and 8 (117 s); 32 did not close in 25 min |
| `rename_props` | 3, 4, lookups, busy bits, checkpoint contents | BMC from reset | Steps 0-13 `FLUSH_RESTART` (36 min), 0-11 `CKPT_RESTORE` (57 min) |
| `core_props` | 2, and every completion and CDB write is for a live entry | BMC from reset | Steps 0-13 in both modes (21 / 30 min) |
| `core_deep` | 5 and 6 | BMC from reset | Steps 0-20 `FLUSH_RESTART` (2 h 17 min), 0-19 `CKPT_RESTORE` (1 h 53 min) |

: The four formal units (TASK-003)

Each depth is a time budget, and its `.sby` file says so. The harnesses
are small: a 4-entry ROB with 36 physical registers, two
checkpoints, two entries per station and a 2-entry store buffer. The core
harness has no M unit, no predictor and no caches; predict-not-taken
still mispredicts every taken branch, so recovery is exercised.

## The 10-cycle bound was measured

Liveness needs a number. It was not chosen. Cover statements asked the
solver for head stalls of each length: stalls of 4 to 9 advancing cycles
were reached (9 first at step 20), and none of 10 or 11 within 24 steps.
So the property says 10. A guessed bound would be too loose to catch
anything, or false.

## Every property was made to fail

25 mutants were built in a scratch copy of the RTL: 6 against the ROB,
9 against rename, 6 against the core and 4 against the deep set. Every one
was killed by the property aimed at it. Two examples:

- R1, two commits to one `rd` where slot 0 wins the committed map, is
  killed by the committed-map property.
- C7, a `fence` that waits for an empty store buffer, is killed by
  liveness: a younger store can hold an entry behind the fence, so the
  buffer never empties.

One control mutant, C12, lets a load's writeback in a flush cycle mark
its entry done. It survives, as it should: the entry is flushed in the
same cycle and the next allocation rewrites done. The proofs found no RTL
bug. They found one wrong property, which counted that same flush-cycle
write as a completion; it was relaxed, with the reason in the file.

## Lesson: the solver's cost is in the shape of the claim

**State a rule pointwise, not as a partition.** The ROB rule is pointwise:
entry `i`'s fields equal shadow entry `i`'s. That is inductive, and it
closed with no depth limit. Conservation is a partition: every register
in exactly one place. Proving that a permutation is preserved is a
pigeonhole problem, which SAT solvers handle badly. With every helper
invariant induction asked for, the induction step sat over 25 minutes,
and `abc pdr` timed out at frame 6. Rename stayed bounded.

**The environment's freedom sets the cost, so restrict it carefully.**
With every register field free, the rename BMC took 3 minutes for step 6.
Rename treats every architectural register alike, so `REG4` limits `rd`,
`rs1` and `rs2` to x0..x3: x0, WAW, WAR and same-rd pairs all survive.
The core then reached step 11 in 15 s instead of about 3 minutes. The
first version also zeroed bits 24:22 of every word. In a CSR instruction
those are the CSR address, so `mie` became unwritable and interrupts
unreachable. The proofs still passed; the unreached interrupt cover
showed it, and the core runs were redone. Keep a cover for every event a
property is about, and rerun the covers when an assumption changes.

## What the proofs do not cover

- The M unit, the predictor and the caches are not in the core harness.
  The suites cover them, and peregrine's formal covers the shared blocks.
- The ROB proof stops at 8 entries; the shipped ROB has 32.
- Rename and the core are bounded from reset, not inductive: a bug that
  needs more than 11 to 20 cycles of history is outside them.
