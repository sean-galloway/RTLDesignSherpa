# TASK-005: over-capacity read misses: close the gap to the bypass

**Priority:** P3
**Status:** closed (2026-12-09)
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

## Implementation of (a)+(b) (2026-12-08)

The Micro Architect chose (a)+(b). `basalt_ctrl.sv`: a new wire
`w_m_vd0 = !w_vdirty && !f_fence(S, w_vw)` sets `r_m_vd` at allocation,
and the AR candidate set takes the allocating MSHR in its verdict cycle
when `w_m_vd0` holds. MAS 2.4 (MSHR) and 3.1 (slave timing, Table 3.2)
updated; `basalt_latency_tb.py` expects miss AR to first R 12, AR to last
R 19, verdict to fill AR 1.

**Sim.** basalt func regression 58/58 (rc=0). The Genesys2 rig cosim
(`test_basalt_gabbro[func]`) passes (rc=0) on both builds.

**Formal** (flat md5 41e26be7, harness unchanged): every prove group, both
cold groups and init pass (times in `basalt_top.sby` and MAS 5.2). Mutants
of `w_m_vd0`: dropping the dirty-victim half fails `p_fence`'s induction on
the helper `ap_inv_fen`, dropping the fence half fails every warm group's
induction on it; `p_fence_bmc` is clean through step 25 on both within
1-1.5 h. Neither is yet killed by a non-helper property. At the sim
memory latencies the fill data returns after the victim copy, so the func
regression passes every data check on both mutants. The Micro Architect
granted the final run a day: covers on the new flat and each mutant's
`p_fence_bmc` (started 2026-12-08).

**Timing.** Genesys2 (sys 100 MHz, 0.200 ns budget): AltSpreadLogic_high
+0.521 / +0.009, Explore +0.975 / +0.032, ExtraNetDelay_high +0.568 /
+0.050. Nexys A7 rig (b) at 75 MHz, build only: +0.117 / +0.142 / +0.123
(WNS), the worst paths existing ones; the new path (into `r_ar_ptr`) is
+0.175 at its worst.

**Board** (Genesys2, t5v8, 30/30 rows, all sequences pass;
`build-gabbro/results/readmiss_2026-12-08/`). rd2 ratio to the bypass,
before -> after: 1m d1 1.383 -> 1.286, 1m d4 counter 1.347 -> 1.277, 1m
d16 counter 1.069 -> 1.067, 1m d4 fixed 1.461 -> 1.375. The projection
was 1.29x at 1m d4 counter; the board gives 1.28x. rd2 latency 38.0 ->
35.5 (1m d4). Fit rows and writes unchanged. rd1 counter rows improve
(1m d1 815,096 -> 766,819).

**Regression: rd1 fixed rows at depth >= 4.** 1m d4 fixed 710,381 ->
755,179 (+6.3%), 256k d4 fixed 201,089 -> 207,465 (+3.2%); d16 the same.
Eight earlier runs held 1m d4 fixed at 710.3k +-100. The rig cosim shows
it (192k d8 fixed rd1 158,722 -> 161,813). In that row gabbro holds one
read at a time (fixed ID, so basalt serializes the misses). For the
first 2/3 of rd1 every miss also writes back a dirty line, and those
reads are unchanged. In the clean third, basalt's own part shrinks as
designed (previous R to the next fill AR 7 -> 5 cycles), but gabbro's AR
to first DRAM RD grows from 8 to 14 cycles for most reads; RD to last R
stays 20. No DRAM writes occur in the clean third in either build. rd2
(all clean, same addresses) is AR to RD 8 in both builds. The cost is in
gabbro's scheduler, reached by an AR arriving 2 cycles earlier; see
"gabbro interaction" below.

## gabbro interaction (root cause, 2026-12-08)

Traced in the rig cosim (192k d8 fixed, both builds, probing gabbro's
`mc_scheduler_plane` and `mc_cmd_arb_bank`). Nothing in gabbro is
functionally wrong. The slowdown comes from a hard threshold in its
fast-read release, which basalt's earlier AR now falls just short of.

- Every gabbro command normally waits `CMD_DELAY` cycles between the pick
  and the DFI, so a write's data gets there before the command.
  `FAST_RD_RELEASE` lets reads skip that wait while `r_fast` is set.
- `r_fast` is cleared by any write push. It is set again only on a cycle
  when the command line is empty and has been empty for `r_smax` cycles
  (the largest timing CSR plus `CMD_DELAY`). Measured `r_smax` here is
  34.
- In both builds the arbiter fires the read 7 cycles after the AR. Fast,
  the RD is on the DFI the next cycle (AR to RD 8). Slow, it waits out
  `CMD_DELAY` (AR to RD 14).
- rd1's dirty part writes back on every miss, so `r_fast` is cleared
  over and over. In the clean third it has to re-arm while the reads are
  already streaming, one at a time:
  - Baseline: the idle run between reads peaks at 36 (891 reads), which
    is at least 34. `r_fast` sets and then stays set, since no writes
    follow (rd1 is fast 36% of the time).
  - TASK-005: the AR is 2 cycles sooner, so the idle run peaks at 34
    (878 reads). The next push lands on the very cycle `r_idle` reaches
    34. The line is not empty in that cycle, so `r_fast` never sets (rd1
    is fast 9% of the time).
- It is bistable. Each slow read holds the line `CMD_DELAY` cycles
  longer, which shortens the next idle run, so slow stays slow. rd2 starts
  after a long idle period with `r_fast` already set. It has no writes to
  clear it and runs fast the whole way in both builds (AR to RD 8).

So the rd1 fixed-ID loss is basalt landing one cycle on the wrong side
of gabbro's re-arm threshold, in one traffic shape: one read in flight
at a time, right after a write-back phase. Faster is still worse here,
because gabbro's re-arm rule needs the line to sit idle. Possible gabbro-side
remedies (not basalt's to make; mem-ctrl owns gabbro):
- re-arm the fast release from what reads actually need, not the largest
  timing CSR (tRFC-class);
- or count the idle run from the last write, not from the last command.

Both are mem-ctrl's design decisions. A gabbro issue is filed only with
the Micro Architect's OK.

## Board re-run on gabbro's fix (2026-12-09)

memory-controllers BUG-009 (93c66f435) moved gabbro's fast-read release to
a span re-arm (`mc_cmd_release`, `FAST_REARM_SPAN`, gabbro default 1).
Rebuilt t5v8 from clean worktrees of 93c66f435 with basalt unchanged
(`build-gabbro/results/gabbrofix_2026-12-09/`, t5v8g). 30/30 rows, all
sequences pass. Timing: AltSpreadLogic_high +0.585 / +0.011 (board),
Explore +0.885 / +0.032, ExtraNetDelay_high +0.966 / +0.034.

The rd1 fixed-ID regression is gone, and those rows are now faster than
before TASK-005: 1m d4 fixed 710,381 (t4v8) -> 755,179 (t5v8) -> 675,191
(t5v8g); 256k d4 fixed 201,089 -> 207,465 -> 190,737. rd1 1m d4 counter
229,852 -> 206,297. rd2 ratios to the bypass are unchanged from t5v8
(1m d4 counter 1.277, 1m d4 fixed 1.375); rd2 already ran fast-armed.
Writes and every bypass row are unchanged (within 0.1%).

## Final formal run (2026-12-08, one-day box)

On flat 41e26be7: `cover` PASS 28/28 (deepest step 44, 14032 s),
`cover_cold` PASS 28/28 (deepest step 59, 1592 s). Mutants of
`w_m_vd0`, `p_fence_bmc`: dirty-victim term dropped FAILS
`ap_fill_ar_after_vic` at step 25 (3990 s); fence term dropped FAILS
`ap_fence` at step 27 (11615 s). Both killed by non-helper properties;
the sim regression catches neither, so formal is this term's only gate.
The run finished in under 4 h of the day.

## Closed (2026-12-09)

The Micro Architect followed the recommendation:
- (a)+(b) are kept: miss AR to first R 14 -> 12 in sim. On the board,
  with gabbro's fast-read release fix (memory-controllers BUG-009), rd2
  is 1.277x the bypass at 1m d4 counter and 1.375x on fixed-ID rows, and
  rd1 fixed rows are faster than before this task (1m d4 fixed 710,381 ->
  675,191).
- (c) and (d) are not taken: each saves 1-2 cycles a miss but reopens
  the Nexys A7 75 MHz paths that ISSUE-003/004 closed, or unregisters
  the memory-side pins.
- (e) is not taken: fixed-ID traffic is the rig engine's shape, and onyx
  presents its slots on separate IDs.
- (f) is not needed: depth 16 is 1.07x.
- The counter rows at depth 1-4 stay above the bypass. The lookup in
  front of every miss is the cost of the cache, and those rows are 8x
  the cache with no reuse.

Hiding the lookup itself is filed as TASK-006: the memory AR issued in
parallel with the lookup.

Committed 0c5797708 (RTL), 64b103f66 (formal), 32bc14272 (the board
re-run on gabbro's fix).
