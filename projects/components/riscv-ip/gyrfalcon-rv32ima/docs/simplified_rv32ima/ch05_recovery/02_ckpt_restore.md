# CKPT_RESTORE: Checkpoints at Dispatch

## Repair at resolution, not at commit

`FLUSH_RESTART` waits for the head because only there is the right
machine state on hand: the committed map. To repair a branch the cycle
it resolves, the machine needs the state as it stood just after that
branch, while older instructions are still in flight. `CKPT_RESTORE`
saves it. A conditional branch or JALR takes a checkpoint at dispatch;
when it resolves mispredicted, the machine returns to it. This is the
default recovery (PRD G8), after Hwu and Patt and the MIPS R10000 (PRD
§4.6).

Neither textbook checkpoints a rename map; Section 5.3 has where
gyrfalcon departs from them. This section is the mechanism.

## What a checkpoint holds

Four checkpoints (`NUM_CKPT = 4`, PRD G13), in a ring in program order.
Each holds:

- the speculative map, as it stands after the branch's own rename (a
  JALR allocates its rd, and that allocation belongs to the right path);
- the free list's head, `r_head`, after the same rename;
- the store buffer's tail, after the branch.

The ROB tail needs no copy: it returns to the branch's own index plus
one. Busy bits need none either. A register the restored map names is
either written or still owed by an older instruction in flight, and that
instruction is not killed.

A JAL takes no checkpoint: its target is known at decode, so it cannot
mispredict in execute (a JAL fetch did not follow is redirected at
decode). A checkpoint is freed when its branch commits. A flush empties
the ring.

## The restore

Each ALU checks a branch or JALR against the next PC fetch followed. A
mispredict with an aligned target is `o_resolve`; a misaligned target
traps at the head instead. If both ALUs resolve a mispredict in one
cycle, the older wins, by ROB age from the head. In one cycle:

- the speculative map and the free list's head take the checkpoint, so
  every register a younger instruction took returns to the free list;
- the ROB tail becomes the branch's index plus one, and the store-buffer
  tail takes its checkpoint;
- the stations, both ALU execute registers, the multiplier, the divider
  and the LSU's two stages drop everything younger than the branch, by an
  age compare; older work carries on;
- the checkpoint ring is cut back to the branch's own checkpoint, which
  stays until the branch commits;
- the fetch buffer empties, fetch restarts at the resolved target, and
  dispatch holds for the cycle.

The branch then commits as a normal instruction. Nothing flushes at the
head; the repair is already done.

## Same cycle or registered

The restore can start in the resolution cycle (`RESTORE_REG = 0`) or one
cycle later, from a registered copy of the mispredict (`RESTORE_REG =
1`). The HAS gives the default's mispredict penalty as 2 cycles from
the branch's execute cycle (redirect, then dispatch), and the registered
variant one more.

The registered variant has a case the default does not. A younger
mispredict resolving in the restore cycle is already on the wrong path
and is dropped; an older one is captured and restores after it (a nested
restore). Section 5.3 has why the registered restore was planned and
the measurement that made the same-cycle restore the default.

## The slot-1 wait

Behind a mispredicted branch in commit slot 0, slot 1 originally waited a
cycle. Under `FLUSH_RESTART` and the registered restore it must: slot 1
can be a wrong-path instruction that has not yet been removed. Under the
same-cycle restore it cannot, because the restore happened at least a
cycle before the branch reached the head. Mutant M24, which removed the
wait everywhere, failed only the flush and registered cells. The default
dropped the wait; the other two keep it.

The measured gain was 29 stream cycles and 1 predictor-stream cycle
(HAS Chapter 5). After a same-cycle restore, everything behind the
branch was fetched after the redirect and is almost never done by the
time the branch commits. It was kept because it is correct and removes
logic, not for speed.

## Checkpoints full

A checkpoint lives from dispatch to commit, not to resolution, so a fifth
branch or JALR in flight cannot dispatch. Slot 0 stalls while all four
checkpoints are live, and when both slots of a pair need one, slot 1
waits for the next cycle. That stall is the price of the mode. On the
stage-4 random streams the ring was full on 43,607 cycles.
`FLUSH_RESTART` never stalls for this, since it keeps nothing per
branch. The next section sets the stall against what early repair
saves.
