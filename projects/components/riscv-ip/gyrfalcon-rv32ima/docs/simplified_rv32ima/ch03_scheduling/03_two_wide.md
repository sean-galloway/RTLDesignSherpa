# Two Wide

## What is two wide

PRD G10 makes every in-order stage two wide: fetch, decode, rename,
dispatch and commit. The scheduling in between is already wide without
it, since three stations each select one entry a cycle. Width is two
parameters, `DISPATCH_W` and `COMMIT_W`, both 2 by default; the build
with both at 1 was the scalar bring-up core of stage 1 and is kept as
the A/B (H&P §3.6 on multiple issue).

What two wide adds:

- a 64-bit instruction port and a two-slot fetch buffer, refilled from
  the 8-byte-aligned pair holding the PC (G12);
- two decoders, two renames with the intra-pair bypass (Section 2.2);
- two ROB allocations a cycle, and a second insert port on each ALU
  station, so a pair of ALU ops dispatches even when one station is full;
- two commits a cycle, with two committed-map writes, two free-list
  pushes and two store commits;
- `NRET = 2` on RVFI, and a ninth register-file read port for slot 1's
  `rd` value.

## What restricts the second slot

Slot 0 dispatches under the scalar rules. Slot 1 dispatches only in the
same cycle as slot 0, and not when:

| Condition (from `w_stall1`) | Why |
|-------------------------------|-----------------------------|
| Both slots are memory operations | The LS station takes one insert a cycle; slot 0 goes alone |
| Either slot is serializing | A serializing instruction enters an empty ROB alone (G17) |
| Slot 0 redirects at decode, or is a JAL that cannot be followed | What sits behind it is off the path |
| Both slots are branches or JALRs | Checkpoints are taken one per pair (`CKPT_RESTORE`) |
| Fewer than two free ROB entries, or too few free registers | Resources for the pair |
| No ALU station has room after slot 0's choice | Steering sees slot 0's choice |
| Slot 1 is a store and the store buffer is full; two A ops | As for slot 0 |

: Slot-1 dispatch restrictions (`gyrfalcon_core.sv`)

A JAL the predictor followed costs nothing: its target word was fetched
beside it and dispatches with it (HAS Chapter 5).

Commit is narrower on purpose: slot 1 commits only a plain done
instruction behind a normal slot-0 commit, so traps and recovery stay
single-slot (Section 4.1; Section 5.2 has the slot-1 wait behind a
mispredict).

## The width A/B

Stage 3 ran the G18 random streams, the same 40 seeds on both widths,
before the predictor existed: every taken branch and JALR mispredicted
and paid `FLUSH_RESTART` at commit.

| Build | Cycles | IPC |
|-------|-------:|----:|
| `DISPATCH_W = COMMIT_W = 1` | 256,437 | 0.428 |
| `DISPATCH_W = COMMIT_W = 2` | 217,618 | 0.504 |

: Width A/B, 109,658 instructions retired on both (HAS Chapter 5, TASK-001 stage 3)

Two wide takes 15.1% of the cycles off. On the two-wide build, 77,197
cycles dispatched a pair, 39,956 committed a pair, and 8,202 pairs split
because both slots were memory operations, the one split reason the run
counted.

Stage 4's streams, extended with two shapes and run with the predictor,
have a second width comparison (HAS Chapter 5): the scalar build with
the predictor and `CKPT_RESTORE` took 305,216 cycles (IPC 0.463), the
default two-wide build 268,843 (IPC 0.525), 11.9% fewer.

## Why the gain is a floor

The streams are written to stress the machine, not to model a workload.
Traps, fences, `fence.i` and divides are frequent; a serializing
instruction drains the ROB and dispatches alone, and a divide at the
head stops commit for both slots. In the stage-3 run every taken
branch also emptied the window at commit. Each of those leaves both
slots idle for the same cycles, so the absolute IPC is low, and the gain
from a second slot is the least that width buys, not a prediction for
real code (HAS Chapter 5).

What width costs in clock was not measured: every G22 build is two
wide, and no scalar build was routed. The slot-1 rules and the
intra-pair bypass sit in the one dispatch stage, which decodes, renames,
allocates and steers in a cycle from the fetch buffer; no rename
register was added, because G22 measures before adding one (MAS
Chapter 4).
