# FLUSH_RESTART: The Book Method

## Two ways to undo a wrong guess

A mispredicted branch leaves wrong-path instructions all over the
machine: in the ROB, the stations, the execute registers, the M unit, the
LSU and the store buffer, each holding a physical register it took from
the free list and a name it wrote into the speculative map. Recovery has
to remove all of them and put the map and the free list back as they
were just after the branch.

gyrfalcon builds this twice, behind `RECOVERY_MODE` (PRD G8): the book
method, `FLUSH_RESTART`, in this section, and the default,
`CKPT_RESTORE`, in the next. Both ship and both pass identical
batteries. The decision to build both is alignment memo R2: neither
textbook checkpoints a rename map (Section 5.3), so the checkpoint
method needed the book method beside it as a measured baseline.

## The method

H&P §3.7 gives it in the commit step: "When a branch with incorrect
prediction reaches the head of the ROB, it indicates that the speculation
was wrong. The ROB is flushed and execution is restarted at the correct
successor of the branch." gyrfalcon does exactly that.

- When an ALU resolves a branch or JALR to a next PC other than the one
  fetch followed, it sets the entry's `mispredict` bit and writes the
  resolved target. Nothing else happens.
- The branch waits to reach the head. Younger work keeps running on the
  wrong path meanwhile.
- When it commits, its own effects commit (a JALR's rd enters the
  committed map). Then the ROB, the three stations, both ALU execute
  registers, the M unit, the LSU's two stages and the uncommitted
  store-buffer entries are emptied.
- The speculative map takes the committed map, with this commit applied,
  and the free list's head returns to its committed head.
- The fetch buffer empties and fetch restarts at the resolved target.

S&L §5.1.4 describes the same removal by speculation tags: every
instruction carries the tag of the branch it is behind, and on a
mispredict every tagged instruction in the buffers and stations is
invalidated and its ROB entry deallocated. gyrfalcon does not need tags
under this mode: at the head, every other instruction in the machine is
younger than the branch, so "invalidate the wrong path" is "empty
everything". S&L's tags are what an early recovery needs, and they come
back, as an age compare, in `CKPT_RESTORE`.

## Why the committed state is cheap to restore

The map restore is one copy, from the committed map to the speculative
one. The committed map is kept anyway: commit writes it, entry by entry,
as instructions leave the head (Chapter 2).

The free-list restore is a single pointer move, `r_head` back to the
committed head `r_chead` (Section 2.3).

No busy bit needs restoring either: after a flush every register the
committed map names has been written.

Traps, `mret` and `fence.i` recover through the same path in both modes,
since all of them act at the head, where the committed map is the right
state. Stage 1's mutation run checked the restore directly: a mutant
that skipped the map restore on a flush was caught by an rv32mi test that
traps (`lw-misaligned`).

## What it costs

The HAS gives the mispredict latency under `FLUSH_RESTART` as the
branch's wait to reach the head, plus 2: the flush at commit, then a
refetch and a dispatch. The wait is not fixed. A branch behind a divide
or a cache miss waits for it to finish and commit, and every cycle of
that wait the machine runs instructions it will throw away.

The 2 is the floor. If the mispredicted branch is already the oldest
instruction when it resolves, it has nothing to wait for, and the flush
ties the registered restore of the next section. It is still one cycle
per mispredict behind the same-cycle default: on `loop_trip4`, with 205
mispredicts, the flush and the registered restore both took 3,034
cycles and the default 2,829 (HAS Chapter 5). Beyond that floor the
penalty is the wait, which is why it shows most on code where branches
depend on slow work, and why the measurement in Section 5.3 uses streams
built to put branches behind a divide.

## Why build it at all

It is the simplest correct recovery an out-of-order core can have. It
uses only state the machine keeps anyway, the committed map and the
committed free-list head, and needs no snapshot, no age compare and no
limit on branches in flight. Every branch can be speculated past; none
ever stalls dispatch for lack of a checkpoint. It is also what H&P
teaches, and in effect what the P6 does (Chapter 8). It was gyrfalcon's
only recovery for stages 1 to 3, and it stayed as a build to measure the
alternative against.
