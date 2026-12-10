# TASK-006: investigate a memory AR issued in parallel with the lookup

**Priority:** P3
**Status:** closed (2026-12-10; filed and started 2026-12-09)
**Owner:** TBD

Filed 2026-12-09 at the Micro Architect's request, when TASK-005 closed.
This is an investigation, not an implementation, in the same form as
TASK-004.

## Why

After TASK-005, a read miss takes 12 cycles from AR to the first R in sim.
Memory accounts for 2 of them and basalt for the other 10. Of basalt's 10,
4 are the lookup (AR skid, read table, pick, the three-cycle compare and
verdict of ISSUE-003/004). They sit in front of every miss, so the
over-capacity rows cannot reach the bypass: on the board, rd2 is 1.277x
the bypass at 1m d4 counter (`build-gabbro/results/gabbrofix_2026-12-09/`).
TASK-005's (c) and (d) trim the return path and the pins, but never the
lookup.

The idea: when a read is picked, send its line's AR to memory at once,
before the verdict, on a memory ID of its own. A miss then finds its data
already on the way, and the verdict adopts the in-flight read as its fill.
On a hit, the read is useless: it is drained and its beats dropped.

## Projection (not a measurement)

At depth 1-4, a counter row is about (latency + 10) / depth cycles a line
(TASK-005's fit). If up to 4 lookup cycles are hidden, 1m d4 counter moves
from about 11.4 cycles a line (35.5 latency) to about 10.4, roughly 1.17x
the bypass instead of 1.28x. Fixed-ID rows gain the same latency, but stay
bound by one read per ID. The measurement on the latency testbench decides
the real number.

## What a speculative AR has to respect

These are the questions to answer before any RTL:

1. **Stale data.** Memory is not yet current for a line whose dirty victim
   sits in a victim entry (memory BRESP not yet returned), or for a line a
   write slot is writing through. An AR issued before the lookup does not
   know this, so it can return stale data. Either the issue checks the
   victim entries and write slots by address first (a compare over V + WS
   lines), or the verdict refuses to adopt the read when the line had an
   owner (T5 wait) and drains it instead. Which is cheaper, and what does
   formal need to see (`ap_fill_ar_after_vic`, the fence, T5)?
2. **Device and non-modifiable accesses.** A read with side effects must
   never be issued speculatively. The issue must be gated on the outer
   attributes (D7): normal, modifiable memory only.
3. **The memory ID.** `m_arid` is the MSHR index, or M for the pass slot.
   A speculative read has no MSHR yet. Options: allocate the MSHR at the
   pick and free it on a hit, or add speculative IDs and rename on
   adoption. This interacts with MSHR full (a hit must not wait for an
   MSHR it will not use).
4. **Data before the verdict.** At low memory latency (sim profile 'fast':
   AR to first R in 2), beats can arrive before the verdict picks the way.
   Where do they wait? The memory buffer and `r_brdy`, the fill-beat
   priority on the write port, and the `ap_mem_r_free` bound (RREADY low at
   most FILL_BEATS cycles) all have to hold.
5. **The cost on hits.** Every hit wastes one line of memory read
   bandwidth and holds an ID until it drains. On a hit-heavy stream that
   can slow writes and victims, and it can starve the controller (gabbro
   schedules every read it is given). A mode setting is expected, as a
   runtime CSR field (off / always / on recent misses), defaulting to
   whatever the measurements recommend.
6. **Merges.** A read whose line already has an MSHR in flight (T5 today)
   must not issue a second memory read, or the drain path has to absorb
   it.
7. **Order (T3).** Memory R order per ID, and the slave-side R order of the
   read table, are unchanged by an adopted read, and a dropped one leaves
   no trace on the slave port.

## Measurements to make, then a recommendation

- The latency testbench (`test_basalt_latency`, the TASK-005 stage probe)
  with an ideal-speculation model: how many of the 4 lookup cycles a miss
  actually saves, at the 'fast' profile and at board-like memory latency.
- The cost side on the board A/B sequences: memory reads per hit, write
  pass and fit rows (no regression), and gabbro queue behaviour with
  wasted reads mixed in.
- Area and timing on both rigs (Genesys2 at 100 MHz, Nexys A7 rig (b) at
  75 MHz), since the pick-to-AR path is new.
- Formal impact: which properties change (fill ordering, fence, T3, T5,
  `ap_mem_r_*`) and whether the harness can still reach them.

Output: the write-up in this file and a recommendation for the Micro
Architect: take it (with which mode default), take it gated, or drop it.
The alternative also raised on 2026-12-09, a streaming / no-allocate read
policy for reads that miss with no reuse, is not part of this task.

## Step 1: the head start, measured (2026-12-09)

`test_basalt_latency` now records the lookup's pick (`ar_pk`, AR to the
`w_pick` cycle; 2 for a hit and a miss) and has a read sweep,
`test_basalt_latency_read_sweep`: a miss to a cold line, then a hit to it,
at memory delays 1, 4, 8, 16 and 24. Each cell checks that basalt's own
part of a miss (AR to first R, less memory's AR to first R) is
`MISS_OWN` = 10. Latency file at gate level: 26/26, clean build, no
reruns.

| mem delay | memory AR to first R | miss AR to first R | basalt's part | with a pick AR |
|---|---|---|---|---|
| 1 | 2 | 12 | 10 | 9 |
| 4 | 5 | 15 | 10 | 12 |
| 8 | 9 | 19 | 10 | 16 |
| 16 | 17 | 27 | 10 | 24 |
| 24 | 25 | 35 | 10 | 32 |

- basalt's part does not depend on the memory delay, so a memory read that
  starts earlier saves its head start in full.
- An AR registered in the pick cycle reaches the pin at AR + 3, where the
  fill AR reaches it at AR + 6 (verdict 4, fill AR at the controller 5,
  pin 6). Head start: **3 cycles a miss**, at every delay. The lookup's
  4 cycles are not all hidden, because the pick itself is cycle 2.
- **No early beats.** At the shortest memory delay (1), the first beat of
  a pick AR lands at AR + 5, after the verdict at AR + 4. Question 4
  (data before the verdict) does not arise for an AR at the pick. It
  would for an AR taken straight from the AR skid (head start 4 to 5),
  which also skips the read table's slot pick.

**Board projection from the measured head start.** The 2026-12-09 rows,
`build-gabbro/results/gabbrofix_2026-12-09/` (bypass rd2 cycles per line
in brackets):

| rd2 row | now | with a 3-cycle head start |
|---|---|---|
| 1m d1 counter (34.7) | 1.286x | about 1.20x |
| 1m d4 counter (8.9) | 1.277x | about 1.19x (3 / 4 a line at depth 4) |
| 1m d4 fixed (28.4) | 1.375x | about 1.27x |

Still above the bypass: the 2 cycles before the pick, and the 4-cycle
return path, remain.

**Stale data (question 1) must be settled at issue, not at the verdict.**
The compare cycle already registers the line against the MSHRs
(`r_c_meq`), victim entries (`r_c_veq`) and write slots (`r_c_inws`), but
that is too late. AXI orders a read behind a write to the same address
only once the write's BRESP is back. A victim whose write-back is
outstanding when the speculative AR leaves can make memory return the old
line, even if the victim has drained by the verdict. The cheapest correct
gate needs no address compare: issue only while no victim write-back and
no write-through is outstanding to memory at all. In the over-capacity
re-read (rd2), the victims are clean and nothing is written to memory, so
the gate is open there. In rd1, where every miss evicts a dirty line, it
is mostly closed. A per-line compare at the pick would recover rd1. That
compare is the timing path ISSUE-003/004 split off for 75 MHz, so it
needs a timing check first.

**Next:** the cost side. Every hit wastes a speculative line read. Using
the board rows' `rd_hit` / `rd_miss` counters, and the onyx pair-rig
traffic, measure how often each mode setting (always, on recent misses)
speculates on a read that hits.

## Step 2: the cost side, measured (2026-12-09)

**Board rows: all or nothing.** The 2026-12-09 A/B counters
(`gabbrofix_2026-12-09/`) show every fit row (16k to 128k) reading with
100% hits and no memory reads. Every over-capacity row (256k, 1m) reads
with 100% misses. "Always speculate" would add one memory line read per
read on the fit rows, where today there are none. On the over-capacity
rows every speculative read is useful. A miss-history policy gets both
shapes almost exactly right; the board cannot tell the policies apart.

**onyx pair rig: the mixed case.** `basalt_spec_trace.py` (new, passive,
logs only) records every LINE class read lookup in the rig: its verdict
(hit, miss, wait on MSHR full, other wait) and, at its pick, the
stale-data gate (no victim entry busy, no memory write outstanding) and
whether an MSHR was free. `BasaltOnyxRigTB` starts it and logs `SPEC`
lines and `report['basalt_spec']`. Full level, clean build: 34/34 pass;
26 full cells, 198,599 lookups: 38,266 hits, 122,905 misses, 13,345 MSHR
full waits, 24,083 other waits (an owner of the line, T5).

A policy decides at the pick whether to send the line AR early. A covered
miss is a useful read. A hit or a wait is a wasted line read.

| Policy (all cells) | misses covered | wasted reads per lookup |
|---|---|---|
| always | 1.00 | 0.38 |
| always + gate | 0.69 | 0.15 |
| always + gate + MSHR free | 0.67 | 0.12 |
| any miss in the last 4 + gate + MSHR free | 0.66 | 0.07 |
| 2-bit saturating counter + gate + MSHR free | 0.60 | 0.05 |
| last read missed + gate + MSHR free | 0.55 | 0.04 |

The hit-heavy cells set the policy (onyx geometry 16 sets x 2 ways with
basalt `mid` or `dflt`: about 88% hits):

| Policy | coverage / waste, s016 dflt | s128 dflt |
|---|---|---|
| always + gate + MSHR free | 0.86 / 0.82 | 0.90 / 0.46 |
| any of last 4 + gate + MSHR free | 0.62 / 0.16 | 0.86 / 0.21 |
| 2-bit counter + gate + MSHR free | 0.33 / 0.02 | 0.71 / 0.12 |

What this says:
- **The stale-data gate is the coverage ceiling: 69% of misses.** The rig
  is write-back heavy, so a dirty victim or a memory write is often in
  flight at a pick. A per-line compare (the victim lines and memory writes
  against the picked line) would recover most of the other 31%. That
  compare is the ISSUE-003/004 timing path. The global gate costs nothing
  in area.
- **MSHR free is nearly free.** It removes the MSHR-full waits (the
  blocking `blk` cells: waste 0.15 -> 0.03 to 0.04) for 2 points of
  coverage.
- **Without a predictor, hit-heavy traffic wastes most reads** (0.82 a
  lookup). "Any miss in the last 4" keeps almost the gate's full coverage
  (0.66 of 0.67) at about half the waste of no predictor. The 2-bit
  counter wastes least, but loses coverage on hit-heavy traffic.
- **Other waits (T5, the line already has an owner) are 12% of lookups**,
  and every one is a wasted read. A line already being filled can never
  use a second read. Only a compare against the MSHR lines (`r_c_meq`, at
  the pick instead of the compare cycle) removes them, and that is the
  same timing path as the per-line gate.

**Draft recommendation** (pending area, timing and formal; step 3):
speculate at the pick when (a) a LINE class read, (b) the global gate is
open, (c) an MSHR is free, and (d) a miss in the last 4 read verdicts.
Make the mode a CSR field (off / predicted / always), default predicted.
Expected: about 2/3 of misses start 3 cycles early, for about 0.07 wasted
line reads per lookup on the onyx rig's mix. On the board, every rd2
over-capacity miss is covered (clean victims, nothing written to memory),
and rd1's dirty pass is not.

**Next (step 3):** the AR side's cost: the speculative ID (an MSHR held
at the pick, or a spare ID); dropping the beats of a wasted read on
memory R against `ap_mem_r_free`; area and timing on both rigs; and which
formal properties change.

## gabbro's counters on the Genesys2 rig (2026-12-09)

memory-controllers MC-042 (4f151edb5) gave gabbro PERF_* counters at the
Micro Architect's request for this task: commands (RD / WR / ACT / PRE),
row hit / empty / conflict per read, AR stall, read queue occupancy and read
latency. They are what the speculation on/off board A/B is differenced on:
a wasted speculative read shows up as extra RD and ACT, and one that breaks
a row as extra conflicts, without gabbro knowing which reads were
speculative.

The rig builds them now (build-gabbro `GABBRO_PERF_CNT ?= 1`; the rig's
create_project.tcl replaced gabbro's generic list and had dropped it), and
every basalt_ab pass records its window as `mc_perf` (rig (b)'s
host/basalt_ab.py: gabbro's driver opens the window at timer_clear and
closes it at timer, which bracket the pass; granite's driver has none and
records nothing). The rig sim builds them as the board does and checks, on
every pass: a window is there, hit + empty + conflict = RD, and RD (and the
bypass write pass's WR) = the lines across the controller port x 2 DRAM
bursts. FUNC 12/12 rows clean.

What the sim already shows (192 KB, over capacity, d1 counter):

| pass | side | RD | ACT | row hit | empty | conflict |
|---|---|---|---|---|---|---|
| rd1 | basalt | 6,144 | 4,268 | 3,924 | 2,017 | 203 |
| rd1 | bypass | 6,144 | 428 | 5,716 | 428 | 0 |
| rd2 | basalt | 6,144 | 515 | 5,629 | 515 | 0 |
| rd2 | bypass | 6,144 | 426 | 5,718 | 426 | 0 |

rd1 through basalt opens about 10x the bypass's rows: its fills
interleave with the dirty victims' write-backs (4,096 WR in the window),
which close the open rows. rd2 (clean victims) is within 21% of the
bypass. d8 shows the same shape (907 vs 168 ACT, 6,926 AR stall cycles on
basalt's rd1). This is the row cost the speculative read would add to, and
the rd1 dirty pass is the one speculation cannot cover (the gate is shut
while a write is outstanding).

### On the board (2026-12-09)

One bitstream from a clean worktree of d840adf97 (t5v8, Explore, +1.020 /
+0.034 ns), 30/30 rows, every counter window consistent (hit + empty +
conflict = RD; RD = 2 x port line reads). Cycles repeat the gabbro-fix run
within 3%. Results: Genesys2 basalt build-gabbro
`results/perfcnt_2026-12-09/` (q = mean read-queue depth at gabbro over
the pass; lat = gabbro's AR-to-first-R mean, cycles):

| row, pass | ratio | q basalt | q bypass | lat basalt | lat bypass | ACT basalt / bypass |
|---|---|---|---|---|---|---|
| 1m d1, rd2 | 1.286 | 0.44 | 0.57 | 18.6 | 18.7 | 1.22 |
| 1m d4 counter, rd2 | 1.277 | 1.77 | 2.28 | 18.9 | 19.0 | 1.07 |
| 1m d16 counter, rd2 | 1.066 | 5.33 | 13.74 | 41.5 | 106.0 | 1.04 |
| 1m d4 fixed, rd2 | 1.375 | 0.51 | 0.68 | 19.0 | 18.4 | 1.31 |
| 256k d4 counter, rd1 | 1.833 | 2.07 | 2.27 | 31.8 | 19.0 | 9.05 |
| 1m d4 counter, rd1 | 1.414 | 1.86 | 2.28 | 22.1 | 19.0 | 3.10 |

What it settles for this task:

- **rd2, the pass speculation targets, loses nothing at the DRAM.**
  gabbro serves basalt's fills as fast as the bypass's reads (latency
  within 0.6 cycles, row hits within 2 points). The whole rd2 gap is time
  inside basalt before the AR and after the R, which gabbro sees as fewer
  reads in flight (1.77 vs 2.28 at d4). That is the time an AR at the pick
  takes back, so the step 1 projection stands. At d1, where every read is
  on the critical path, 3 of basalt's 5 extra cycles a line (22.3 vs 17.3)
  is about 1.29x -> 1.11x.
- **rd1's dirty pass has a DRAM cost the lookup has nothing to do with.**
  3-9x the bypass's ACTs, gabbro's read latency up to 1.7x, and at d16
  gabbro back-pressures basalt's AR (6,581-6,974 stall cycles). The
  write-backs interleaved with the fills close rows. Speculation cannot
  fire there (gate shut) and would not fix it. If that pass matters, it is
  a write-back scheduling question (hold victims and drain them in
  batches), not TASK-006's. Not filed; the Micro Architect's call.
- **The counters give step 3 its cost measure.** A wasted speculative read
  is one more RD pair and, off an open row, an ACT. Those are now counted
  per pass, so the on/off A/B can price them directly.

**Next (step 3):** unchanged: the speculative ID, dropping a wasted read's
beats, area and timing on both rigs, formal.

## Step 3: the AR side, design (2026-12-09)

Read from basalt_ctrl as it stands (d840adf97). The lookup pipeline holds
one lookup at a time (a pick needs `!r_lk_b && !r_lk_c`), so a speculative
read at the pick always belongs to the one lookup in flight and is
resolved by that lookup's own verdict two cycles later.

**The ID: an MSHR reserved at the pick, not a spare ID.** At a speculating
pick, a free MSHR `s` is reserved (busy, `r_m_sp`), its line written, and
its AR loaded straight into the AR register (`r_ar_vld`, ID = `s`), so
`m_arvalid` rises the cycle after the pick: the 3-cycle head start of step 1.
A spare-ID scheme would need its own R routing and an adoption map from the
spare ID to the MSHR the verdict allocates; the reserved MSHR needs neither.
Memory's R routing is unchanged (ID = MSHR). The cost is that a wasted read
holds an MSHR until its last beat drains (about 20 cycles on the rig); at
0.07 wasted reads a lookup that is small, and the counters price it.

**At the verdict** (the lookup's own, `r_lk_sp` set; as built):
- `A_ALLOC` whose fill needs no victim job (`w_m_vd0`: the victim way is
  clean and no hit job is reading it): the verdict allocates into `s`
  (adopted); set, way, entry and victim are written as for any fill, and
  its AR is already out.
- `A_ALLOC` with a dirty or fenced victim: the speculative read is dropped
  and the fill takes another free MSHR, its AR after the victim job as
  today; with no other MSHR free the lookup waits. (First design: adopt
  and hold memory R until the victim is copied. Rejected while writing the
  formal properties: a fenced way clears only as upstream drains a hit, so
  memory R would wait on upstream's RREADY, breaking `ap_mem_r_free`.)
- anything else (hit, wait, pass): `s` becomes a drop (`r_m_drop`): its
  beats are taken and written nowhere, counted in `r_m_beat`, and it frees
  at RLAST. The AR always left (it is loaded at the pick), so there is no
  never-issued case.

**Forward progress.** A read-table entry whose speculating lookup got a
WAIT does not speculate again until its lookup completes; its retry takes
today's path. Without this, one MSHR livelocks: reserve, dirty victim,
drop, wait for the drop to free the MSHR, reserve again (found by the DV
regression: 2 KB / MSHR 1 / mode 2, 4,962 speculative reads, 4,948 dropped,
four reads timed out; the onyx rig's tiny cache hung the same way).

**Memory R.** A reserved MSHR's beat waits for the verdict (rready low, at
most one cycle); an adopted read has no victim job, so its beats land as
they arrive. A drop's beats take rready 1. They still occupy memory R for 8
beats: the `ap_mem_r_free` cost, counted by gabbro as one more RD pair.

**MonBus.** FILL stays "a line read sent to memory": a dropped speculative
read is a FILL with no RD_MISS. The DV check is FILL = RD_MISS + drops.

**What speculation must not disturb.** A reserved or dropping MSHR is no
owner: it is left out of the line and set compares (`b_own`, `b_resown`),
since it writes no way. Its busy bit stays in the wait vectors and in the
MSHR-full test, which is right (it does hold an ID).

**Stale data.** The verdict's owner checks are live, but the AR left a cycle
earlier. Gate at the pick: no victim entry busy (`vic_busy` clears at the
victim's memory B) and no write slot in W_ISSUE or W_MEMB. Then every write
that reaches memory after the AR was decided after this lookup's verdict:
it is younger, and an older read may miss it. A line still in basalt hits,
and the read is dropped.

**Policy and mode.** Speculate when the pick is a read-table lookup of a
LINE class request, the gate is open, an MSHR is free, the AR register is
free (or leaving), and the mode says so: `cfg_spec_mode` 0 off, 1 predicted
(a miss among the last 4 read verdicts), 2 always. Build parameter
`SPEC_EN` (default 0: no logic) until the Micro Architect decides; the mode
is a basalt_top port the rigs drive from a client CSR.

**Timing risk.** The class read (`e_cls_i[w_rt_e]`) and the gate join the
pick path. If that path breaks 75 MHz on the Nexys A7, the fallback is to
reserve one cycle later (the compare cycle, registered class): a 2-cycle
head start instead of 3.

**Formal (basalt_top).** Properties that change or are added: an MSHR ID is
outstanding at most once (unchanged, now covering drops); a drop never
writes the data array or the read table; an adopted MSHR's line equals its
lookup's; a speculative AR is issued only with the gate open; every
reserved MSHR is resolved by the verdict two cycles after its pick.

## Step 3: built, measured, corrected (2026-12-09 .. 12-10)

Three designs went to the board, one programming each. They all use the
same reserved-MSHR ID and the same stale-data gate (above). They differ in
what the verdict does with a speculative read when the fill needs a
victim job, and in what mode 1 predicts.

| design | commit | dirty-victim verdict | mode 1 predicts |
|---|---|---|---|
| first | a8e436c84 / 724c41fa9 | drop it; the fill takes another MSHR | a miss in the last 4 |
| restructure | 5144a61de | adopt; skip the early burst, reissue the AR after the victim job | a miss in the last 4 |
| victim filter | ca6ca172e | as 5144a61de | a miss in the last 4, and none of them a miss whose victim needed a job |

**Why the restructure.** The first design missed 75 MHz on the Nexys A7
(worst -0.221 ns), on paths from `r_m_drop` / `r_ws_st` into `r_m_ar`: the
adoption test sat in the MSHR-free path. 5144a61de always adopts: with a
victim job, the early burst is skipped (`r_m_skip`: its beats are taken and
discarded). The AR reissues on the same MSHR once the victim is out and
the skipped burst's RLAST has passed. The owner compares read a registered
owner vector (`r_m_own`) instead of decoding busy, speculative and drop
state. That closes 75 MHz. But on the board, rd1 rows where every miss
evicts a dirty line got slower than mode 0: 256k d1 1.543 -> 1.895,
256k d4 fixed 1.687 -> 2.114. The fill's own AR now waits for the skipped
burst to come back from memory, where the first design's fill took another
MSHR at once.

**The victim filter (ca6ca172e).** `r_sp_vhist[3:0]` records, for each of
the last four read verdicts, a miss whose victim needed a job (`A_ALLOC &&
!w_m_vd0`). Mode 1 now requires a miss in the last four AND no such miss
among them. Dirty-victim streams stop speculating; clean-victim streams
are unaffected. Modes: 0 off; 1 predicted (filtered); 2 always; 3
predicted on misses alone (the filter off, the old mode 1, kept for A/B).
DV FUNC 79/79 (a mode 3 cell added; every mode exercised: e.g. mode 3
cell 336 speculative ARs, 66 dropped, 6 skipped).

### Board (Genesys2, gabbro, 100 MHz; basalt / bypass time per pass)

`build-gabbro/results/spec_2026-12-09/` (first), `spec_2026-12-10/`
(restructure), `spec_2026-12-10b/` (victim filter, modes 0..3, 120 rows,
all pass). memrd = basalt's line reads at the controller port.

| row, pass | mode 0 | first, m1 | restructure, m1 | filter, m1 | filter, m3 (= m2) | memrd filter m1 / m3 |
|---|---|---|---|---|---|---|
| 256k d1 counter, rd2 | 1.286 | 1.218 | 1.219 | 1.219 | 1.219 | 4096 / 4096 |
| 1m d4 counter, rd2 | 1.277 | 1.228 | 1.228 | 1.228 | 1.228 | 16384 / 16384 |
| 1m d4 fixed, rd2 | 1.375 | 1.294 | 1.294 | 1.294 | 1.294 | 16384 / 16384 |
| 256k d1 counter, rd1 | 1.543 | 1.487 | 1.895 | 1.510 | 1.895 | 4096 / 6143 |
| 256k d4 fixed, rd1 | 1.647 | 1.603 | 2.114 | 1.647 | 2.113 | 4097 / 6144 |
| 1m d1 counter, rd1 | 1.350 | - | - | 1.291 | 1.388 | 16385 / 18432 |
| 1m d4 fixed, rd1 | 1.442 | 1.372 | 1.499 | 1.372 | 1.499 | 16385 / 18432 |
| 256k d16 counter, rd1 | 1.465 | 1.346 | 1.360 | 1.468 | 1.356 | 4097 / 4196 |
| 1m d16 counter, rd1 | 1.169 | - | - | 1.171 | 1.143 | 16386 / 16489 |

(mode 0 is the victim-filter run's own; the earlier runs' mode 0 agree
within 3%.)

- **rd2, the target**: every design takes 4-6% of the pass back (1m d4
  counter 1.277 -> 1.228, 1m d4 fixed 1.375 -> 1.294), with no wasted read.
  This is the step 1 projection's direction, at about half its size: the
  head start is 2 cycles at the pick (step 1 measured 3 for an AR in the
  pick cycle; the reserved MSHR's AR register adds one), and the 4-cycle
  return path is untouched.
- **rd1 with the filter**: never measurably slower than mode 0 on an
  over-capacity row (worst +0.005), and at most 2 line reads more in a
  pass. Where the victims turn clean partway through a pass (1m rows: only
  the last 128 KB written is still in the cache), mode 1 speculates on the
  clean stretch: 1m d4 fixed 1.442 -> 1.372, which is the first design's
  number without its +12.5% line reads.
- **What the filter gives up**: the partly-dirty d16 counter rows, where
  mode 3 gains (256k 1.465 -> 1.356) and mode 1 holds off (1.468).
- **Fit rows (all hits)**: mode 1 reads 0..4 lines a pass; mode 2 reads
  every hit's line, at no time cost on this rig.
- gabbro ACT tracks memrd: mode 1 within 1-3% of mode 0 on every
  over-capacity row, and lower where it gains.

### Area and timing

| rig, build | SPEC_EN 0 | first | restructure | victim filter |
|---|---|---|---|---|
| Nexys A7 75 MHz, AltSpreadLogic_high | - | -0.221 | +0.296 | +0.290 |
| Nexys A7 75 MHz, Explore | +0.019 | -0.162 | +0.053 | +0.172 |
| Nexys A7 75 MHz, ExtraTimingOpt | - | -0.025 | +0.230 | +0.027 |
| Genesys2 100 MHz, AltSpreadLogic_high | - | +0.840 | +0.090 | +0.736 |
| Genesys2 100 MHz, Explore | +1.103 | +0.846 | +0.682 | +0.655 |
| Genesys2 100 MHz, ExtraNetDelay_high | - | +0.765 | +0.755 | +0.917 |

Setup WNS, ns; 0 failing endpoints in every positive build; the 0.2 ns
uncertainty budget is in. Nexys A7 reports:
`NexysA7/cache-ip/basalt/build-granite/results/spec_timing_2026-12-10/`
(build only, no board run).
SPEC_EN 1 costs, at Explore: Genesys2 +280 LUT / +120 FF (63,623 vs
63,343); Nexys A7 +261 LUT / +144 FF (52,413 vs 52,152). The Nexys A7's
worst SPEC_EN 1 paths are `r_m_way` -> `r_m_ar` and `r_m_busy` ->
`r_m_line` CE. ExtraTimingOpt's +0.027 is inside the placement spread,
but Explore (the rig's directive) has +0.172.

### Formal (basalt_top)

Harness changes with the restructure (md5 9a528d46): `x_m_skip` /
`x_m_ownr` bound; the owner terms include the skip; `ap_sp_own`
(registered owner vector = its decode), `ap_sp_skip`, and `cp_sp_skip`.

- **FSPEC 0 (SPEC_EN 0, the committed flat)**: all 12 tasks PROVED on
  5144a61de. p_proto_exokay timed out at 3601 s under host load and
  PROVED alone in 112 s. The victim filter's flat (3451b945) changes only
  `$display` line numbers and the un-elaborated g_spec text, so those
  results stand.
- **FSPEC 1 (SPEC_EN 1, scratch; `f_spec_mode` anyconst over all four
  modes)**: BMC depth 20 PASS on 5144a61de (3234 s). On ca6ca172e, steps
  0-18 pass; step 19 was still in the solver when sby's 5400 s timeout
  hit (other formal runs shared the host), so depth 19, no counterexample. Covers: reserve at step 7, adopt 9, drop 10, drop beat 11,
  skip 23 (cp_sp_skip alone, depth 34).
- **The gap**: the first skip is reachable only at step 23 (the warm start
  has every tag invalid, so a dirty victim needs a fill and a write first).
  BMC at depth 20 therefore never checks a skip, and the deep BMC (depth
  36, 3 h box) checked only steps 0-19 (about 1 h a step past 18) before it
  was stopped. The skip path's safety rests on DV (79/79, skips counted
  and scoreboarded) and the board (120 rows, every read checked), not
  formal. Closing it would need a warm start with valid dirty lines, or
  k-induction with the skip invariants strengthened. That is a follow-up
  if the Micro Architect wants the skip path proved.
  (Closed below: proved by k-induction with three harness fixes.)

## Recommendation to the Micro Architect (2026-12-10)

**Take it, with SPEC_EN 1 and cfg_spec_mode 1 (filtered predicted) as the
reset default.**

- It recovers 4-6% of every over-capacity re-read (rd2) on the board, the
  time inside basalt that the step 2 counters located, with no wasted read.
- With the victim filter, it costs nothing measurable on any other row:
  rd1 dirty passes run at mode 0 speed or better, fit rows read at most 4
  extra lines a pass, and gabbro's ACT and RD are unchanged within 3%.
- It closes 100 MHz on the Genesys2 and 75 MHz on the Nexys A7, for about
  +270 LUT / +130 FF.
- Mode 3 (no filter) is better only on partly-dirty d16 rows, and much
  worse on all-dirty ones. Mode 2 (always) wastes a line a hit. Keep both
  as CSR values for A/B, not as defaults.
- Open: the skip path is not reached by formal at the depths that finish
  (above). Also open: the step 2 projection's per-line stale-data compare,
  which would lift the onyx rig's 69% coverage ceiling. It is the
  ISSUE-003/004 timing path and is not proposed here.

If the Micro Architect agrees: flip `SPEC_EN` to 1 in basalt_top and both
rigs (the rigs' CTRL.spec_mode already resets to 1), rerun FUNC and the FSPEC 0 suite on
the SPEC_EN 1 default (the committed flat becomes FSPEC 1), and close this
task.

## Closed (2026-12-10): taken, SPEC_EN 1 and mode 1 are the defaults

The Micro Architect agreed with the recommendation on 2026-12-10.

### The default flip

- `basalt_top` and `basalt_ctrl`: `SPEC_EN` defaults to 1. `cfg_spec_mode`
  resets to 1 (filtered predicted) as before; 0 turns it off at run time.
- Rigs: gabbro_ext_client `BASALT_SPEC_EN` 1, granite_ext_client
  `BASALT_SPEC_EN` 1; the Nexys A7 host regmap's GEOM2 reset reads
  spec_en 1. CTRL.spec_mode already reset to 1 on both.
- Kept at 0 on purpose: the Genesys2 ref rig's `ref_harness` passes
  `SPEC_EN (0)`, since its stored results predate this task; the onyx pair
  rig TB keeps `cfg_spec_mode` 0 (the step 2 trace rig).
- No rebuild: the step 3 board bitstream (6696f3354) and the Nexys A7
  timing builds were already SPEC_EN 1 from this RTL.
- DV: the basalt GATE cell is now the shipped default (SPEC_EN 1, mode 1).
  FUNC keeps one SPEC_EN 0 cell so a build without the logic stays covered.

### Regressions on the new default (make clean-all first)

- basalt-wb-l2 FUNC: 79/79 PASS (191 s).
- Genesys2 basalt rig (test_basalt_gabbro gate + func): 2/2 PASS (2283 s).
- Nexys A7 basalt rig (test_basalt_granite gate + func): 2/2 PASS (4413 s; the make wrapper was cut off by the shell after the gate cell, and the pytest run finished and wrote both results).
- None of the three needed a rerun (the suites run pytest with --reruns 3).

### Formal: the skip path is now proved

The committed flat is FSPEC 1 (Makefile `FSPEC ?= 1`; `make prove FSPEC=0`
rebuilds the SPEC_EN 0 flat). The gap above was a depth problem, so the
fix went to the harness: it is proved by k-induction now, not reached by
BMC. Three harness changes, each found as an induction counterexample:

- `ap_inv_rb`: the RTL does not count a skipped burst's beats in
  `r_m_beat` (the read table's mcnt invariant depends on that). The harness
  counts them in its own `r_skb`, and `ap_sp_skb` ties it down: zero unless
  skipping, and while skipping `r_m_beat` is 0 and `r_skb` < 8.
- `ap_fill_ar_after_vic`: the ghost that records "the victim copy is out"
  started at busy rise (the pick, before the verdict sets vh). It starts at
  the owner rise now, the first cycle the MSHR owns the line. The check
  excludes the early skipped burst's AR, which can legitimately still be
  pending at the verdict.
- `ap_sp_novh`: a reserved or dropping MSHR carries no victim state (vh,
  vd, inv). Without it the induction could start from a drop holding vh.

Mutation check, two flat edits on the skip path:
- A: the reissue no longer waits for the victim copy while skipping
  (`|| r_m_skip` in the fill AR's victim test). Induction FAILS on
  `ap_inv_far`.
- B: the skip ends on the first skipped beat instead of `m_rlast`.
  Induction FAILS on `ap_sp_skb` and `ap_inv_mrd`.

The new checks are not vacuous.

The FSPEC 0 model is unchanged by these edits: skip, sp and drop are 0
there, so the owner rise is the busy rise. The select-count guards in the
sby are now computed from `basalt_fws.vh` (+8 assertions at FSPEC 1).

Results (`make all`, fresh task dirs; flat md5 0b148657, harness
76903b97):

| task | result | time |
|---|---|---|
| init | PASS, depth 22 | 12 s |
| p_proto, p_t3, p_t5, p_t2, p_dev, p_fence, p_memr, p_park, p_verr | PROVED, k-induction | 372..443 s |
| p_proto_exokay | PROVED, abc pdr | 71 s |
| prove_cold, prove_cold_exokay | PROVED, k-induction | 732 / 702 s |
| cover (warm) | TIMEOUT 26/33 at step 24 | 5400 s box |
| cover_cold | TIMEOUT 29/33 at step 43 | 5400 s box |

All five speculation covers are reached, at warm steps 7 / 9 / 10 / 11 / 23
(reserve, adopt, drop, drop beat, skip). The four covers that neither task
reaches are cp_fill_stall, cp_long_pass_hold, cp_ovt_max and
cp_vict_err. These are the deepest covers, none involves speculation, and
the FSPEC 0 runs reach all of them (28/28 on 2026-12-08; cold up to step
60). The larger FSPEC 1 model puts them past the 5400 s box, and the box
was not extended.

### Left open (not proposed)

- The per-line stale-data compare from the step 2 projection, which would
  lift the onyx rig's 69% coverage ceiling (the ISSUE-003/004 timing path).
- The streaming / no-allocate read policy, deliberately left out of this
  task.
