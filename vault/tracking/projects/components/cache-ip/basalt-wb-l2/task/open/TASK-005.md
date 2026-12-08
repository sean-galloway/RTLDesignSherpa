# TASK-005: over-capacity read misses: close the gap to the bypass

**Priority:** P3
**Status:** open
**Owner:** TBD

Filed 2026-12-07 by the Micro Architect's request, from TASK-004's board
run (`build-gabbro/results/dirty_2026-12-07/`, t4v8: 3 slots, victim 8).
TASK-004 brought over-capacity writes to the W bound. The read pass that
follows (rd2: the same region read again) is still slower than the bypass
whenever the region does not fit.

**What the board shows (t4v8; rd2 cycles, basalt / bypass).**

| Row | basalt | bypass | ratio | rd2 latency mean, AR to first R |
|---|---|---|---|---|
| 256k d4 counter | 49,199 | 36,542 | 1.35x | 38.0 / 25.6 |
| 1m d1 counter | 785,450 | 568,000 | 1.38x | 37.9 / 24.7 |
| 1m d4 counter | 196,631 | 146,005 | 1.35x | 38.0 / 25.6 |
| 1m d16 counter | 140,094 | 131,109 | 1.07x | 119.5 / 118.0 |
| 1m d4 / d16 fixed | 679,042 / 679,014 | 464,738 / 464,721 | 1.46x | 155.8 / 103.5 (d4) |

What the counters say (over rd1 and rd2 together, 1m rows):
- Every rd2 read misses (rd_hit 0, rd_miss 32,768). The region is 8x the
  cache, so LRU keeps nothing.
- rd2 writes nothing to memory: rd1 already replaced the dirty lines, so
  the victims are clean.
- The gap is therefore the miss path alone, not victims.

The gap has three shapes:
1. **Miss latency, depth 1-4.** A miss is about 12.4 cycles slower than
   the bypass from AR to first R (38.0 against 25.6; minimum 35 against
   23). At depth 1-4 the engine is latency-bound, so the ratio follows the
   latency. Where the 12-13 cycles go is the first question: the lookup,
   MSHR allocate, the fill AR issue, the fill landing in the array before
   R, and the R skid.
2. **MSHR bound, depth 16.** The ratio is 1.07x; mshr_full reaches 29,055
   with occupancy max 8 (MSHR_COUNT 8). This is close; is it worth more
   MSHRs, or is the latency fix enough?
3. **One read per ID, fixed rows.** The read table holds one read per ID
   (MAS 2.1), so a fixed-ID stream misses one line at a time (1.46x at
   every depth). This is a design rule, not a defect; lifting it means
   same-ID reads in flight in AXI order.

Fit rows are not part of this: rd2 hits, and basalt beats the bypass
(16k d4 fixed 3,854 against 7,280).

**Questions to answer with measurements, then a recommendation:**
- A per-stage budget of the miss latency, from a sim trace on the latency
  testbench (a read-miss stream at depth 1/4, with the clean control).
- For each stage: can it overlap, or be bypassed? For example, forward
  the fill's beats to R as they arrive instead of reading them back from
  the array, or start the fill AR on the lookup cycle.
- The effect of each change on the read-miss stream and on the board
  rows above; area; formal impact (T3, ap_mem_r_*, ap_fill_*).
- Whether the same-ID rule (shape 3) is worth an item of its own.

Output: the write-up in this file and a recommendation for the Micro
Architect, as TASK-004 did.
