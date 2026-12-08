# TASK-005: over-capacity read misses: close the gap to the bypass

**Priority:** P3
**Status:** active (2026-12-07)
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

## Assessment (2026-12-07)

**Where the miss latency goes (measured, sim).** `test_basalt_latency` now
records the read path's stages for one read at a time: the verdict, the
fill AR at the controller and at the pin, the first memory R beat, and the
first slave R beat. Exact at the 'fast' profile (memory response delay 1),
cycles:

| Stage | Hit | Miss |
|---|---|---|
| AR to verdict (AR skid, read table, pick, compare) | 4 | 4 |
| verdict to fill AR at the controller (`r_m_busy`, then `r_m_vd`, then `r_ar_vld`) | -- | 3 |
| controller AR to pin (house `axi4_master_rd` AR skid) | -- | 1 |
| memory, AR to first R | -- | 2 |
| first memory R to first slave R (R skid in, memory buffer and `r_brdy`, R pick, read stage into the R skid) | -- | 4 |
| verdict to first R (hit engine, R pick, read stage) | 5 | -- |
| **AR to first R** | **9** | **14** |

basalt adds 12 of the miss's 14 cycles. The board's +12.4 cycles (38.0
against 25.6) is the same budget.

**Options.**

| Option | Cycles saved per miss | Cost | Formal |
|---|---|---|---|
| (a) `r_m_vd` set at allocation when the victim is clean and the way is not fenced | 1 (measured) | one term; `f_fence` is already evaluated in the verdict cycle for writes | `ap_fill_after_vic` / `ap_fill_ar_after_vic` re-proven |
| (b) the fill allocated in the verdict cycle is an AR candidate in that cycle | 1 more (measured, with (a)) | a verdict term into the AR round robin; a new path from the tag compare to the AR registers (timing to check) | as (a); T3 order unchanged (one AR register) |
| (c) return fast lane: a fill beat goes from the memory R skid straight to the slave R skid when the read stage and the R skid are empty | up to 2 | a bypass beside ISSUE-003/004's two stages, which exist to close 75 MHz on the Artix-7 -1; the beat counts and the ring space check must see the lane | the response-table invariants and T3 order re-argued |
| (d) drop the master AR or R skid | 1 each | memory-side pins no longer registered (`m_arready` into the AR register) | small |
| (e) more than one read per ID in the read table, in AXI order | fixed-ID rows only: 1m d4 fixed is 41.4 a line against 12.0 on the counter row, which is the bound it would approach | a same-ID order chain in the read table and the R pick | T3 and the read-table invariants re-argued; large |
| (f) `MSHR_COUNT` above 8 on the rig | depth 16 only (1.07x now; mshr_full 29,055) | an MSHR is a line address, a set, a way and flags | none structural (formal runs M 2) |

(a)+(b) prototyped together: miss AR to first R 14 -> 12, AR to last R
21 -> 19. Every other latency, the write stream (140), and the hit are
unchanged.

**What (a)+(b) would do on the board (projection, not a measurement).**
At depth 1-4 a counter row is latency-bound: cycles a line is about
(latency + 10) / depth for both sides, which fits both 1m d4 numbers
(basalt 12.0, bypass 8.9). At 36 instead of 38, 1m d4 would be about 11.5
a line, 1.29x the bypass instead of 1.35x; 1m d1 about 1.32x instead of
1.38x. (c) would take it to about 1.24x. Even with (a)-(d) all taken, the
lookup's 4 cycles and the memory-side skids remain, so the counter rows
cannot reach the bypass at depth 1-4: basalt adds a lookup in front of a
miss by construction.

**Fixed-ID rows (e).** These are 1.46x at every depth because the read
table holds one read per ID (MAS 2.1). onyx presents its slots on separate
IDs (the counter rows' shape), so fixed-ID traffic is the rig's engine
shape, not the system's.

The prototype of (a)+(b) passed the basalt func regression, 58/58
(rc=0). It is not committed: the RTL stays at the baseline, and the
probe's expected values are the baseline's (miss AR to first R 14).

**Recommendation.**
1. Take (a)+(b): -2 cycles a miss, measured. It is two terms in
   `basalt_ctrl`. To take it: re-prove the fill properties
   (`ap_fill_after_vic`, `ap_fill_ar_after_vic`) and the full suite, run a
   mutant on the new verdict-cycle AR term, then the Genesys2 A/B with
   three placements. The Nexys A7 rig (b) at 75 MHz also builds basalt, so
   the new verdict-to-AR path needs its timing checked there too (a build
   only; no Nexys board run).
2. Hold (c) and (d): each saves 1-2 cycles but undoes a timing or a
   registered-pin decision. Take (c) only if the Micro Architect wants the
   last ~1.24x at depth 1-4.
3. (e) only if fixed-ID traffic matters to a real client; the onyx system
   does not send it. (f) is not needed: depth 16 is 1.07x.
4. Accept that counter rows at depth 1-4 stay above the bypass (about
   1.29x after (a)+(b)). The lookup in front of every miss is the cost of
   the cache, and those rows are 8x the cache with no reuse.
