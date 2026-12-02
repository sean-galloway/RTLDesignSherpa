# Renaming a Pair

## The problem a second slot adds

gyrfalcon dispatches up to two instructions a cycle (PRD G10), slot 0
the older. Both are renamed in the same cycle, from the same speculative
map, before either map write lands. If slot 1 reads a register slot 0
writes, the map still holds the old mapping, and slot 1 would wait on
the wrong producer. PRD §4.3 states the fix: the second instruction of a
pair sees the first's new mapping, the intra-pair bypass, so a
dependence inside the pair is renamed correctly in the same cycle.

## The four rules

`gyrfalcon_rename` applies four rules, all combinational from the
registered map and free list.

1. **Two pops.** Slot 0 takes the free-list entry at `r_head`. Slot 1
   takes the next one if slot 0 writes a register (`r_head + has_rd[0]`),
   else the one at `r_head`.
2. **Sources.** A slot-1 source equal to slot 0's `rd` takes slot 0's new
   register (`w_byp1`, `w_byp2`) and is marked not ready, since its
   producer has not issued. Every other source reads the map, and is
   ready if its register is not busy or is on a CDB this cycle.
3. **Old mapping.** Each slot reads `rd`'s current mapping as `pd_old`
   and carries it into its ROB entry, so commit knows what to free. If
   slot 1 writes the same `rd` as slot 0, its old mapping is slot 0's new
   register (`w_bypd`), not what the map holds.
4. **Map writes.** Both writes land at the edge, slot 1 last, so on the
   same `rd` slot 1 wins.

The compares use decode's `has_rd` (`rd` is not `x0` and decode found no
exception), not the dispatch decision, so the bypass does not wait for
the stall logic. Nothing is lost by this: slot 1 never dispatches
without slot 0, so if slot 1 renames at all, slot 0's allocation is
real.

## x0 is never renamed

Decode sets `has_rd` to 0 for `rd = x0`. Such an instruction pops
nothing, writes no map entry, and its result goes nowhere; an M op
writing `x0` still completes but drives no CDB write (MAS Chapter 4). A
read of `x0` maps to `p0`, which is never busy and reads zero. The core
goes one step further: a source an instruction does not use at all is
renamed to `p0`, so `lui`'s first operand is zero with no special case.
Because `has_rd[0]` gates rule 1, a slot 0 writing `x0` leaves slot 1
the entry at `r_head`, and no free register is spent.

## A worked example

From reset (identity map, free list `p32`, `p33`, `p34`... from
`r_head`), three pairs dispatch in three cycles.

| Cycle | Slot | Instruction | Sources | `pd_new` | `pd_old` | Map after |
|----|----|----------|----------------|------|---------|------------|
| 1 | 0 | `add x5, x1, x2` | `p1`, `p2` | `p32` | `p5` | |
| 1 | 1 | `sub x6, x5, x3` | `p32` (bypass, not ready), `p3` | `p33` | `p6` | `x5`=`p32`, `x6`=`p33` |
| 2 | 0 | `addi x5, x5, 1` | `p32` | `p34` | `p32` | |
| 2 | 1 | `or x5, x6, x7` | `p33`, `p7` | `p35` | `p34` (bypass) | `x5`=`p35` |
| 3 | 0 | `add x0, x5, x6` | `p35`, `p33` | none | none | |
| 3 | 1 | `xor x9, x5, x0` | `p35`, `p0` | `p36` | `p9` | `x9`=`p36` |

: Three pairs renamed from reset, by the rules in `gyrfalcon_rename.sv`

Cycle 1 is the true dependence inside a pair. `sub` reads `x5` while the
map still says `p5`; the bypass hands it `p32` instead, and it will wake
when `add` broadcasts `p32` on a CDB (Chapter 3).

Cycle 2 is the output dependence inside a pair. Both instructions write
`x5`. `or` records `p34` as its old mapping, not `p32`: when `addi`
commits it frees `p32`, and when `or` commits it frees `p34`. Had `or`
recorded `p32`, `p32` would be freed twice and `p34` never, and the free
list would lose a register for good. The stage-3 random streams must
reach a same-`rd` pair, and the planted bug that drops this bypass (the
wrong register freed) failed 30 of the 34 regression cells: every
two-wide cell except arch-test Zifencei's two (MAS Chapter 5). Dropping
the source bypass of cycle 1 failed 32, every two-wide cell.

Cycle 3 shows `x0`. Slot 0 allocates nothing, so slot 1 pops `p36`, the
entry at `r_head`, not the one after it.

After cycle 3, `p32` and `p34` belong to no map entry but are still in
flight. Section 2.3 is where they go.

## What the ROB entry keeps

Each ROB entry keeps `rd`, `pd` (the new register) and `pd_old`. At
commit `pd` enters the committed map and `pd_old` returns to the free
list (Chapter 4). Freeing `pd_old` at commit, not at the next write of
the register, is what makes a flush safe: until the instruction commits,
an older reader may still need `pd_old`, and a flush back to the
committed state will need it as the value of `rd`.

Rename also feeds the checkpoints under `CKPT_RESTORE`. A branch or JALR
snapshots the speculative map and `r_head` with its own pair's renames
applied up to its slot (`w_snap`), so a restore puts back exactly the
map the branch saw (Chapter 5).
