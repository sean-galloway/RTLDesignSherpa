# The Free List

## Conservation

There are 64 physical registers, and none may be lost or owned twice. A
lost register shrinks the machine for good; a register owned twice lets
one instruction overwrite another's value. Seen from the speculative
state, every physical register is in exactly one of three places:

- the **speculative map**, as the newest value of some `x` register (32
  registers, including `p0` for `x0`);
- the **free list**, owned by nobody;
- an **in-flight old mapping**, the `pd_old` of an instruction in the
  ROB: overwritten in the map, but not yet safe to free.

The worked example of Section 2.2 ended with `p32` and `p34` in the
third place: `addi` and `or` had overwritten them, and they wait for
those two instructions to commit.

## One ring, three pointers

The free list is a ring of `ROB_ENTRIES` (32) slots with three pointers
(`gyrfalcon_rename.sv`):

| Pointer | Moves when | Meaning |
|---------|-----------|---------|
| `r_head` | an instruction allocates at dispatch | the next free register |
| `r_chead` | an allocating instruction commits | the oldest in-flight allocation |
| `r_tail` | the same commit | where the freed old mapping is written |

: The free-list pointers

At reset `r_head` and `r_chead` are 0 and `r_tail` is 32: the ring holds
`p32` to `p63`, all free. Allocation and commit both happen in program
order, so the slots `[r_chead, r_head)` hold exactly the registers
in-flight instructions took, oldest first, and `[r_head, r_tail)` holds
the free ones.

`r_tail - r_chead` is always 32. A commit advances both by the same
count, and its push of `pd_old` at `r_tail` lands in the slot `r_chead`
just left. That slot held the committing instruction's own new register,
which has now moved into the committed map, so nothing is overwritten
that anyone needs. With two commits a cycle, the second push goes to
`r_tail + commit_alloc[0]`, in order.

This also proves the sizing rule of Section 2.1 from the other side. The
number free is `r_tail - r_head`, which is 32 less the in-flight
allocations, so the free list can only run dry when the ROB is full.

## The committed map and the moment of freeing

The committed map `r_com_map` is the speculative map's twin for
committed instructions. At commit, an instruction's `pd` is written into
`r_com_map[rd]` and its `pd_old` goes to the free list in the same
cycle. That is the earliest safe moment. Before it, an older instruction
may not yet have read `pd_old`, and a flush back to the committed state
needs `pd_old` as `rd`'s value, because the committed map still names
it.

Freeing at commit means a register stays out of use for an instruction's
whole life in the window: from the dispatch of the instruction that
overwrote it to that instruction's commit. That is why the file needs one
spare register per ROB entry and not fewer.

## What a flush does

A flush (a trap, `mret`, `fence.i`, or a mispredict at the head under
`FLUSH_RESTART`) discards every in-flight instruction. The rename state
repairs itself with two copies, both including any commit in the same
cycle:

- `r_spec_map` takes `r_com_map`;
- `r_head` takes `r_chead`.

Moving `r_head` back returns every in-flight allocation to the free list
at once, because `[r_chead, r_head)` was exactly that set. No register
is walked or counted. The values the discarded instructions wrote are
still in the register file but belong to nobody, and the busy bits do
not need clearing: a register is marked busy again when it is next
allocated.

Under `CKPT_RESTORE` a mispredict restores one of four checkpoints
instead: the speculative map and `r_head` as they were just after the
branch renamed. Only the registers popped by instructions younger than
the branch return. This works because commits push only at `r_tail`,
which only reaches slots freed by instructions older than the branch, so
the slots between the checkpoint's head and the current `r_head` are
untouched in the meantime (MAS Chapter 4). Chapter 5 has the recovery
itself and what each mode costs.

## The proof, briefly

TASK-003 states conservation as two properties in `rename_props`:
`fp_spec_part` for the three places above, and `fp_com_part` for the
committed state (the committed map plus every ring slot). Each side
names exactly `NUM_PREGS` registers, 32 map entries plus `ROB_ENTRIES`,
so "every register appears at least once" is the same as "every
register appears exactly once": a pigeonhole, written as one union
bitmap that must be all ones. Induction stalled on exactly that
partition property, so the proofs are bounded model checks from reset:
steps 0 to 13 under `FLUSH_RESTART` and 0 to 11 under `CKPT_RESTORE`,
each depth a time budget, on a harness shrunk to a 4-entry ROB and 36
registers. Nine planted rename mutants were each killed by the property
aimed at them. Chapter 9 covers the formal work.
