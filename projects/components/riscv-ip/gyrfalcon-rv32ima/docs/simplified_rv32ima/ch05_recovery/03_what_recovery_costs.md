# What Recovery Costs

## The experiment

`RECOVERY_MODE` exists so the book method could be measured rather than
argued about (alignment memo R2). The builds differ only in recovery:
the same RTL otherwise, the same 40 random-stream seeds (`SEED = 2026`,
seeds 2026000 to 2026039) at the full level, and 141,175 instructions
retired in every cell with identical architectural traces. The streams
were extended at stage 4 with two shapes aimed at recovery: a loop with
a JAL and a parity branch in its body, and a burst of four to six
branches waiting on one divide.

| Build | Cycles | IPC | Step |
|-------------------------------|------:|-----:|------------------|
| Stage-3 machine: two-wide, no predictor, `FLUSH_RESTART` | 315,621 | 0.447 | |
| Two-wide, predictor, `FLUSH_RESTART` | 309,335 | 0.456 | 2.0% fewer: the predictor |
| Two-wide, predictor, `CKPT_RESTORE`, registered restore | 280,167 | 0.504 | 9.4% fewer: repair at resolution |
| Two-wide, predictor, `CKPT_RESTORE`, same-cycle restore (default) | 268,843 | 0.525 | 4.0% fewer: one cycle earlier |

: Recovery A/B on the random streams (HAS Chapter 5; each step against the row above)

The default takes 14.8% of the stage-3 machine's cycles off, and almost
none of it is the predictor. The streams' branches are random, so
prediction removed few mispredicts (14,054 against 14,301). What the
streams reward is repairing a mispredict early: 9.4% for moving the
repair from commit to resolution, and 4.0% more for moving it one cycle
earlier still. Both steps are paid for in dispatch stalls the flush
machine never has: the four checkpoints were full on 43,607 cycles.

## On peregrine's predictor streams

peregrine's predictor streams are loops and aliasing tests, where the
predictor matters:

| Program | `CKPT_RESTORE` | Registered restore | `FLUSH_RESTART` | No predictor |
|---------|---------:|---------:|---------:|---------:|
| loop_trip4 | 2,829 | 3,034 | 3,034 | 5,209 |
| btb_alias | 3,830 | 4,633 | 5,230 | 6,411 |
| bht_alias | 2,036 | 2,241 | 2,439 | 5,411 |
| interlock | 9,230 | 9,833 | 10,233 | 12,211 |
| All 17 programs | 113,040 | 117,724 | 120,056 | 142,687 |

: Predictor streams, cycles (selected; HAS Chapter 5)

Here the predictor is the larger win, and the recovery mode still
orders the builds. On `loop_trip4` the registered restore ties the
flush, because the mispredicted branch is already the oldest
instruction and both repair one cycle after the branch could have.
Where the registered restore beats the flush, the branch still had
older work ahead of it: on `btb_alias`, waiting for the head costs 1,400
cycles over the default.

## The restore point

The plan review picked the registered restore, to keep the restore off
the ALU's resolve path, and allowed the same-cycle one to ship only if
it won on IPC times clock. Both were routed out of context on the Nexys
A7 part (G22):

| Restore | Stream cycles | Predictor-stream cycles | Routed period (ns) | M instr / s |
|---------|---------:|---------:|---------:|---------:|
| Registered (`RESTORE_REG = 1`) | 280,167 | 117,724 | 25.42 | 19.8 |
| Same cycle (`RESTORE_REG = 0`) | 268,843 | 113,040 | 25.05, 26.07 | 21.0 (computed), 20.1 |

: The restore-point A/B (MAS Chapter 4; HAS Chapter 5; the 21.0 is the default's IPC at the 25.05 ns run, computed here)

The clock did not decide it. The default routed twice, 1 ns apart, and
the registered build sits between the two runs: the worst path in both
is commit decode into wakeup and select, and the restore is on neither.
The cycles decided it: 4.0% fewer on both workloads, 4.2% more IPC, and
between 1.6% and 5.8% more IPC times clock at the measured periods. The
same-cycle restore is the default; the registered one stays a build
option with its own regression cells.

The checkpoints cost area. At stage 4 the default used 55,274 LUTs
against 53,808 for the predictor with `FLUSH_RESTART`; in the finished
design, under the same directives, 56,088 against 54,526 (HAS Chapter
5). The checkpoints, the ring and the age compares are about 1,500
LUTs.

## Where gyrfalcon departs from H&P §3.7

H&P's canonical recovery is flush-and-restart at commit: the
mispredicted branch reaches the head of the ROB, the ROB is flushed,
and fetch restarts at the correct successor. gyrfalcon's default
instead checkpoints the rename map and the free-list head at each
branch and JALR, and restores them in the cycle the branch resolves,
while older work carries on. Neither H&P nor S&L presents a rename-map
checkpoint (alignment memo R2); the method is Hwu and Patt's, as the
MIPS R10000 built it (PRD §4.6), and the memo records it as a deliberate
simplification (memo §4 item 6).

H&P itself says real machines "try to recover as early as possible" by
clearing only the entries after the branch. With an explicit map and
free list, that leaves the map to be rebuilt as it was at the branch. A
copy taken at dispatch does it in one cycle, with no walk back through
the ROB and no per-tag bookkeeping. The book method was kept so the
departure could be measured against it: `FLUSH_RESTART` ships beside
the default, passes the same batteries, retires the same traces, and is
the row the default is measured against.

Chapter 8's two machines split the same way: the P6 drains to the
branch's retirement and resets its RAT, the `FLUSH_RESTART` shape (S&L
§7.5), and the 620 cancels the wrong path when the branch resolves, the
point at which `CKPT_RESTORE` repairs (S&L §6.3.2).
