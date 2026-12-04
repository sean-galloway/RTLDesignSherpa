# ISSUE-002: with memory close, basalt costs the dual write-heavy rows up to 1.67x though it serves them without memory traffic

**Priority:** P2
**Status:** closed 2026-12-03 (the early write lookup; rig (a) l2d)
**Owner:** TBD

Filed 2026-12-03 from basalt TASK-001 step 6, the second board run (build
`l2b`, onyx BUG-009 fixed). Results:
`projects/fpga-systems/Genesys2/cache-ip/ref/results/perf_sweep_{onyx,onyxl2}_l2b_*`,
tables from `ref/bin/l2_compare.py --bin l2b`.

## What was measured

Cycles per transaction, SEL 6 (onyx + basalt) over SEL 4 (onyx), dual
sweep and hot set:

| Row | Depth | lat 0 | lat 16 | lat 32 | lat 64 | lat 128 |
|---|---|---|---|---|---|---|
| hot16_we179 | 1 | 1.167 | 0.976 | 0.802 | 0.575 | 0.360 |
| hot16_we179 | 16 | 1.576 | 1.571 | 1.526 | 1.290 | 0.829 |
| r64k_we255 | 1 | 1.370 | 1.164 | 0.978 | 0.743 | 0.497 |
| r64k_we255 | 16 | 1.669 | 1.675 | 1.680 | 1.670 | 1.613 |
| r16k_we64 | 16 | 1.190 | 1.188 | 1.197 | 1.157 | 1.065 |

On the hot set basalt serves everything: 100% read hits, every absorption
and write-back a write hit, and 0 memory reads and 0 memory writes. Without
basalt memory sees about 25,000 reads and 20,000 writes. The cycles go up
anyway, by 1.17x at depth 1 and 1.58x at depth 16, with memory 0 cycles
away.

## What is known

- A read hit costs 2.0 cycles per onyx transaction over the block RAM at
  latency 0 (single-core sweep, depth 1; 2.0 in sim as well).
- onyx's write port carries one write burst at a time, system-wide, from
  selection to `BRESP` (onyx MAS 2.6), so every cycle basalt adds to a
  write hit's `BRESP` is serial across both cores.
- A single core shows it once it keeps many writes in flight: r64k_we255
  in the single-core sweep is 1.095 at depth 1 but 1.514 at depth 16 at
  latency 0 (0.895 at 128). The read-heavy rows stay within 1.06-1.12 at
  latency 0.

## Not known

Where the write-side cycles go: basalt's W line buffer, the classify, the
array merge, or the `BRESP` timing (MAS 2.x, the write slot). The next step
is to measure a write hit's AW-to-B latency in basalt against the block
RAM's, in sim on the rig (SEL 6 against SEL 4). Then decide whether it is a
basalt change, an onyx change, or the recorded cost of an L2 below a
one-write port.

## Result (2026-12-03)

**Where the cycles went.** `test_basalt_latency` (new) times one transaction
at a time with every BFM delay at 0. A whole-line write hit took 21 cycles
from AW to B, against memory's own 10 for the same burst. 13 of those came
after `WLAST`. The write slot looked the line up only once every W beat was
in (pick, compare, verdict), and then copied the 8 beats from the W line
buffer into the way. onyx's write port carries one write from selection to
`BRESP`, so every one of those cycles was serial across both cores.

**The fix (basalt, `basalt_ctrl`).** The lookup is early. A write is looked
up from the cycle after its AW. A hit takes the way at that verdict, and the
array takes each beat the cycle after it enters the W line buffer. A hit
does not depend on the strobes: a whole-line hit and a merge both write
under them. A miss does depend on them, since alloc needs a whole line and
every strobe, so a miss before `WLAST` is deferred and looked up again once
the beats are in. The hit's event, and with it the hit / merge count, waits
for `WLAST`; `BRESP` waits for the event. MAS 2.6, 2.8, 3.1 and 4.1 are
updated.

| Transaction | Handshakes | Before | After |
|---|---|---|---|
| whole-line write hit | AW to B / last W to B | 21 / 13 | 13 / 5 |
| one-beat partial write hit | AW to B / last W to B | 7 / 6 | 6 / 5 |
| allocating write, Device write, reads | | unchanged | unchanged |

: test_basalt_latency, before and after

**On the board** (rig (a), build `l2d`, SEL 6 over SEL 4 from l2b, the same
sweeps; `ref/results/l2_compare_l2d_vs_l2c.md`):

| Row | Depth | l2b, lat 0 | l2d, lat 0 | l2d, lat 128 |
|---|---|---|---|---|
| hot16_we179 | 1 | 1.167 | 1.052 | 0.323 |
| hot16_we179 | 16 | 1.576 | 1.128 | 0.593 |
| r64k_we255 | 1 | 1.370 | 1.042 | 0.378 |
| r64k_we255 | 16 | 1.669 | 1.159 | 1.120 |
| r16k_we64 | 16 | 1.190 | 1.028 | 0.920 |

: The rows this issue named, basalt / no L2

The dual sweep's worst cell at latency 0 falls from 1.748 (l2c) to 1.190, and
its median from 1.056 to 1.011 at depth 16. The single-core sweep's worst cell
at depth 16 falls from 1.571 to 1.116.

**One row moved the other way, and it is not a cost.** On dual `r4k_we255`
both cores write the same 4 KB. At depths 4-16 it went from 0.69-0.72 of no-L2
(l2c) to 0.79-1.02 (l2d). The row repeated within 0.03 over six runs and two
programmings, so it is not bimodal. The cycles follow onyx's line transfers
between the cores (`onyx.txn`; at depth 4, 12.3 / 8.9 / 12.5 cycles per
transaction):

| Build | onyx.txn | Cycles per transfer |
|---|---|---|
| no L2 (SEL 4, l2b) | 18,952 | 13.0 |
| basalt l2c | 7,743 | 22.9 |
| basalt l2d | 16,515 | 15.1 |

: dual r4k_we255, depth 4, latency 0

l2c's slow absorption write held each line in one core long enough to batch
2.4x fewer transfers, at 1.76x the cost of each. l2d is back near no-L2's
count, at 1.16x the cost of each transfer.

**What is left.** A write hit still costs 3 cycles over memory's own AW to B
(13 against 10 at zero delay), and the hot set and r64k_we255 stay at
1.13-1.16 of no-L2 with memory 0 cycles away. That is the recorded cost of an
L2 below a one-write port. Allocating writes still look up after `WLAST`;
they are ISSUE-005.

Closed 2026-12-03.
