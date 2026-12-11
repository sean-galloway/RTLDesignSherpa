# TASK-007: investigate the DRAM row cost of dirty write-backs interleaved with read fills

**Priority:** P3
**Status:** closed (filed 2026-12-09, started 2026-12-10, closed 2026-12-11)
**Owner:** TBD

Filed 2026-12-09 at the Micro Architect's request, from TASK-006's board
baseline with gabbro's counters. This is an investigation, not an
implementation, in the same form as TASK-004 and TASK-006.

## Why

On the Genesys2 rig, the first over-capacity read pass (rd1: every miss
evicts a dirty line) is the slowest basalt pass against the bypass, and
gabbro's PERF_* counters (memory-controllers MC-042) show why: basalt's
victim write-backs, interleaved with its fills, close DRAM rows the reads
had open. The second pass (rd2, clean victims) shows none of it: gabbro
serves basalt's reads as fast as the bypass's there.

Board, t5v8, 2026-12-09 (Genesys2 basalt build-gabbro
`results/perfcnt_2026-12-09/`; lat = gabbro's AR-to-first-R mean, cycles):

| row, rd1 | basalt / bypass time | ACT basalt / bypass | row empty + conflict, basalt vs bypass | lat basalt vs bypass | AR stall, basalt |
|---|---|---|---|---|---|
| 256k d1 counter | 1.543 | 7.82 | 29.3% vs 6.9% | 22.0 vs 18.7 | 0 |
| 256k d4 counter | 1.833 | 9.05 | 15.9% vs 2.9% | 31.8 vs 19.0 | 0 |
| 256k d16 counter | 1.476 | 4.67 | 8.0% vs 2.7% | 57.5 vs 105.8 | 6,581 |
| 1m d4 counter | 1.414 | 3.10 | 6.4% vs 2.9% | 22.1 vs 19.0 | 0 |
| 1m d16 counter | 1.170 | 1.89 | 4.1% vs 2.7% | 45.6 vs 106.0 | 6,974 |
| 256k d4 fixed | 1.687 | 9.24 | 28.9% vs 6.0% | 22.4 vs 18.4 | 0 |

The rig sim shows the same shape at 192 KB (rd1 d1: 4,268 ACT vs 428).

TASK-006's parallel memory AR cannot help this pass: its stale-data gate is
shut while a memory write is outstanding, and the cost is at the DRAM, not
in the lookup.

## Questions

1. How much of rd1's gap is the row cost, and how much is the victim path
   itself (copy-out, write slots, B before the next fill)? The counters
   give the row cost per pass; an A/B that holds the write-backs out of
   the pass (a large victim buffer drained after it, sim only) bounds it.
2. Would draining victims in batches help: hold write-backs while fills are
   streaming and drain at a watermark or an idle gap, so gabbro sees runs of
   writes instead of one write per fill? What does it cost in victim depth,
   and what happens to the read that hits a held victim (it is served from
   the victim entry today)?
3. Is part of this gabbro's to fix (its read/write turnaround and row
   policy with mixed traffic) rather than basalt's? If so it goes to
   memory-controllers as a proposal, not an edit here.
4. Does the shape survive at the Nexys A7 rig (granite, 75 MHz)? granite has
   counters too (MC-042), but rig (b)'s driver does not record them yet.

## Done when

The Micro Architect has a measured answer to 1-3 and a recommendation
(change basalt, propose to gabbro, or leave it), with the board A/B for
anything recommended.

## Step 1: where rd1's extra time goes (2026-12-10)

Started 2026-12-10, after TASK-006 closed with SPEC_EN 1 and mode 1 as the
defaults (mode 1 holds speculation off while victims are dirty, so rd1 runs
as it did without it).

### The board rows, as a whole sequence

The gap belongs to the whole sequence, not to rd1 alone. basalt's write pass
defers its DRAM writes into rd1. Board, t5v8, mode 1
(`results/spec_2026-12-10b/`), basalt / bypass time:

| row | wr | rd1 | rd2 | wr + rd1 | wr + rd1 + rd2 |
|---|---|---|---|---|---|
| 256k d1 counter | 0.899 | 1.510 | 1.219 | 1.235 | 1.229 |
| 256k d4 counter | 0.957 | 1.801 | 1.227 | 1.390 | 1.335 |
| 256k d16 counter | 1.008 | 1.468 | 1.061 | 1.238 | 1.179 |
| 1m d4 counter | 0.963 | 1.372 | 1.228 | 1.173 | 1.191 |
| 256k d4 fixed | 0.956 | 1.647 | 1.294 | 1.488 | 1.404 |

rd1 costs more than rd2 by the 2,048 dirty victims (the 128 KB basalt holds
after the write pass):

| row | rd1 - rd2, cycles per dirty miss | gabbro read latency rd1 / rd2 |
|---|---|---|
| 256k d1 counter | 20.2 | 21.6 / 17.7 |
| 256k d4 fixed (one ID, serial) | 20.0 | 22.2 / 18.7 |
| 1m d1 counter | 20.1 | 18.6 / 17.7 |
| 256k d4 counter | 10.2 | 31.7 / 19.1 |
| 1m d4 counter | 10.3 | 22.3 / 19.1 |
| 256k d16 counter | 6.5 | 57.5 / 42.6 |

### basalt's own part (no DRAM): 11 cycles a dirty miss

`test_basalt_latency_rd_victims` (new): read misses whose victim is clean
against misses whose victim is dirty, at the rig's geometry (3 write slots,
victim depth 8). The memory BFM has no rows, so this is basalt alone. It is
held exactly (RV_PROBE / RV_STREAM).

- One at a time, at any memory delay, a dirty victim holds the fill AR for
  its copy-out: verdict to the fill AR at the controller is 12 cycles,
  against 1 for a clean victim. That is **+11 cycles on every dirty miss**
  (AR to first R 23 vs 12 at delay 1, 38 vs 27 at delay 16).
- A stream from one reader pays it in full: 32 vs 21 cycles a line (delay 1),
  47 vs 36 (delay 16).
- Four readers, one ID each, hide it at delay 1: 8 cycles a line either
  way, which is the R channel's 8 beats. At delay 16 they do not: 11.5 vs
  8.9, so +2.6 a dirty line.

The fill AR waits because the fill's R beats write the victim's way, and R
may not stall (ap_mem_r_free), so the AR leaves only after the 8 beats are
copied out (the TASK-005 term `w_m_vd0`).

### The DRAM's part: the victim is always in the fill's bank

gabbro's reset address map is row-major (ADDR_MAP.bank_lsb 10): column in
byte address bits [11:2], bank in [14:12], row from bit 15. basalt's set
index is bits [13:6]. A victim shares its fill's set and differs only in the
tag, so it sits in the **same bank, in another row**. In rd1 the fill at A
evicts the dirty line at A + 128 KB, so every write-back closes the row the
reads have open, and the next read reopens it. That is the 3-9x ACT.

gabbro has a runtime bank hash for exactly this (ADDR_MAP.hash_en:
bank ^= fold(row), off at reset). The rig sim's new
`test_basalt_gabbro_victim` cells (FULL; the 192 KB region at depths 1 and
4, one cell per setting in `bin/gabbro_cfgs.py`) measure it:

| 192k rd1, sim | base | hash | rd2 (clean victims) |
|---|---|---|---|
| d1 counter: cycles (basalt / bypass) | 170,864 (1.605) | 159,427 (1.497) | 129,767 |
| d1 counter: ACT, gabbro read latency | 4,261, 22.8 | 1,013, 19.1 | 512, 17.7 |
| d4 counter: cycles (basalt / bypass) | 54,729 (1.997) | 44,522 (1.626) | 33,637 |
| d4 counter: ACT, gabbro read latency | 2,088, 36.0 | 399, 24.5 | 195, 19.1 |
| d4 fixed: cycles | 148,415 | 144,130 | 112,770 |

- The bypass rows do not move with the hash (sequential reads cross rows
  in order; d1 counter rd1 106,486 vs 106,525).
- With the hash, d1 rd1 - rd2 is 14.5 cycles a dirty miss: the 11 of
  basalt's copy wait and about 3.5 of DRAM write traffic. Before it was
  20.0 (the board's 20.2).
- Read priority (SCHED_POLICY.dir_mode 1, alone or with the hash) changes
  no cycle and no count. Its register departs from the symmetric one only
  at the read batch cap (255 columns) and on write starvation (512 cycles),
  and basalt's write-backs, one per fill, reach neither.

So for question 3: most of the DRAM part is gabbro's address map, and the
fix is already a gabbro CSR. Nothing in gabbro needs editing.

### The board: the hash, base against hash

Genesys2, the shipped bitstream (`../spec_2026-12-10b/`, SPEC_EN 1, mode 1),
one programming. The new `--mc-cfgs` sweep (`bin/gabbro_cfgs.py`) runs each
row once per gabbro setting, written between rows. Two runs, the second in
reverse order; `build-gabbro/results/mcfg_2026-12-10/`. All rows pass.

| row | rd1 base | rd1 hash | whole sequence base | whole sequence hash | rd1 ACT (basalt) base / hash |
|---|---|---|---|---|---|
| 256k d1 counter | 1.508 | 1.427 | 1.229 | 1.200 | 4,435 / 1,182 |
| 256k d4 counter | 1.801 | 1.523 | 1.335 | 1.241 | 2,147 / 456 |
| 256k d16 counter | 1.476 | 1.143 | 1.181 | 1.068 | 1,036 / 413 |
| 1m d4 counter | 1.372 | 1.302 | 1.191 | 1.168 | 2,929 / 1,240 |
| 1m d16 counter | 1.172 | 1.087 | 1.084 | 1.056 | 1,710 / 1,127 |
| 256k d16 fixed | 1.604..1.647 | 1.564 | 1.395..1.413 | 1.377 | 4,485 / 1,064 |

- Every hash row is at or below every base run of it. On the fixed-ID d4
  and d16 rows, base is bimodal across runs (1.604 to 1.647) and hash
  repeats (1.563 / 1.564).
- rd2, the fit rows and every bypass pass are unchanged (bypass rd1 cycles
  within 0.1%).
- gabbro's rd1 read latency comes most of the way back to rd2's: 256k d4
  counter 31.7 -> 23.1 (rd2 19.1), 256k d1 21.5 -> 18.7 (rd2 17.7).

### What is left with the hash on

256k d1 counter rd1 - rd2 is 14.4 cycles a dirty miss (the sim's 14.5):
**11 are basalt's copy wait, about 3.4 the DRAM's** (the write-backs' own bus
time and turnarounds). At depth 4, 5.3 a dirty miss: about 2.6 basalt's (the
stream probe) and about 2.7 the DRAM's (read latency 23.1 vs 19.1).

## Answers so far (2026-12-10)

1. **Row cost vs the victim path.** Without the hash, on the serial rows
   (d1, and d4 with one ID): about 20 cycles a dirty miss, of which 11 is
   basalt's copy wait and about 8 is the DRAM. At depth 4 with counter IDs:
   about 10, of which about 2.6 is basalt's and the rest the DRAM's (gabbro
   latency 19 -> 32). With the hash, the DRAM part falls to about 3.4
   (serial) / 2.7 (depth 4), and basalt's copy wait is the larger part.
2. **Batched drains.** Not worth building now. With the hash, a batched
   drain could recover at most the remaining DRAM part (about 3.4 cycles a
   dirty miss serial, about 2.7 at depth 4). Building it costs victim depth
   past 8, and a read that hits a held victim must be served from the victim
   buffer for longer. gabbro's own read-priority register (SCHED_POLICY.dir_mode
   1), the controller-side form of a batch, made no difference in the
   rig sim.
3. **gabbro's share.** Most of the DRAM part is gabbro's address map: under
   row-major, an L2 victim and its fill are always the same bank and
   different rows. gabbro already has the fix as a CSR (ADDR_MAP.hash_en). No
   gabbro RTL change is needed. Whether hash_en should be gabbro's reset
   value is a memory-controllers decision (it changes every client's map),
   so it is a proposal there, not an edit here.
4. **The Nexys A7 (granite).** Not measured. granite has the same ADDR_MAP
   (row-major, bank_lsb 10, the same hash_en), so the mechanism is the same;
   the Nexys A7 is not used for cache-ip board runs.

## Options for the Micro Architect (2026-12-10)

- (a) **Turn the hash on for the basalt rig.** Write ADDR_MAP.hash_en 1 in
  the rig's init (both A/B sides see it). This changes no RTL, and the
  numbers above show no row worse. Propose hash_en 1 as gabbro's reset value
  to memory-controllers, with these rows as the evidence.
- (b) **basalt's copy wait (11 cycles a dirty miss, serial).** Let a dirty
  victim's fill AR leave at the verdict when the copy engine has nothing
  queued ahead of it, and write each fill beat into the way only after the
  copy has read that beat (the per-beat test a write into a victim's way
  already uses: `vic_rd_n`, `w_ws_vsafe`). R would wait only if memory answered within the copy's ~10
  cycles. That relaxes ap_mem_r_free from "RREADY low at most FILL_BEATS
  cycles" to a larger bound, which needs your call. Projected: 256k d1 rd1
  with the hash 1.427 -> about 1.27; about 2.6 cycles a line at depth 4.
  This would be step 2 (design, DV, formal, area/timing, board).
- (c) **Batched drains.** Not recommended (answer 2).

## The Micro Architect's decision (2026-12-10)

"a: turn it on. b: yes. c: ok, don't batch."

- (a) Done in the host, no RTL: `Genesys2/cache-ip/basalt/bin/gabbro_cfgs.py`
  RIG_DEFAULT = hash. `init` writes it after the soft reset and records it.
  `run_basalt_ab.py --mc-cfg base` keeps gabbro's reset map. An `--mc-cfgs`
  sweep restores the init setting at its end. The proposal to make it
  gabbro's reset value went to memory-controllers as
  `memory-controllers ISSUE-014` (open, the owner's call).
- (b) Step 2, below.
- (c) Dropped: no batched drain.

## Step 2: the early victim job (2026-12-10)

### Design

The fill-beat gate in option (b) turned out to be unnecessary. The copy
engine never stalls: it presents beat k of the head uncopied entry on
consecutive cycles, and port B is its own. So the fill's AR only has to wait
for the copy-out of its victim to **start**, not to finish:

- **At the verdict, copy engine idle** (`vic_cp_idle`: nothing reserved
  ahead). The victim is reserved in the verdict cycle t, and its beat k is
  presented at t+1+k. The fill AR leaves at t+1 at the earliest, so its beat k
  reaches the write port at t+2+k or later. The fill takes `vic_done` at the
  verdict (`w_m_vde`).
- **Copy engine busy with an earlier victim.** `vic_done` rises once the copy
  engine has presented the victim's beat 0 (`vic_rd_e == r_m_vi`,
  `vic_rd_n != 0`), so it lands a cycle later still.

The copy-out therefore reads every beat at least one cycle before the fill
can write it, by construction. Memory R waits on nothing new: `ap_mem_r_free`
is unchanged (at most FILL_BEATS cycles), and no gate sits on `m_rready`.
One exception keeps the old rule: an adopted speculative read (SPEC_EN). Its
AR left at the pick, ahead of the copy, so it still skips and reissues
(`w_m_vd0`). The change is 3 files and about 25 lines (`basalt_victim`
`vic_cp_idle_o`; `basalt_ctrl` `w_m_vde` and the vic_done loop;
`basalt_top` wiring).

### DV: the read-victim probe (exact, no DRAM)

| | before | after | clean victim |
|---|---|---|---|
| single dirty miss, md 1: ar_r0 / v_far | 23 / 12 | 12 / 1 | 12 / 1 |
| single dirty miss, md 16: ar_r0 | 38 | 27 | 27 |
| stream q1 md1, per line x100 | 3200 | 2100 | 2100 |
| stream q1 md16 | 4700 | 3600 | 3600 |
| stream q4 md1 | 800 | 800 | 800 |
| stream q4 md16 | 1151 | 934 | 894 |

A dirty victim now costs what a clean one does, except for 4 readers at
memory delay 16. There the copy engine is often still busy with an earlier
victim, so the fill waits for its own copy to start (0.4 cycles a line, down
from 2.6). Starting from the verdict alone (the idle case only) left that
cell at 1087.

### Formal (basalt_top, FSPEC 1, FWS 3)

The harness changes, committed in 4f70828ce:
- `ap_fill_after_vic` is now beat-granular, like the write slot's `ap_wr_after_vic`: a fill may write an uncopied victim's way only at a beat the copy-out has read.
- `ap_fill_ar_after_vic` now only requires the copy-out to have started.
- New invariant `ap_inv_evd`: while an early victim job's victim is uncopied, fewer of its fill's beats have left memory than the copy-out has presented. Before beat 0 the AR is not at memory, and a skipping MSHR took its job only after the copy-out started.
- Helper fixes: `ap_inv_far` (g_mvc lags copied by a cycle), `ap_inv_fen` (an uncopied victim on an owner's {set, way} is that owner's, not yet seen copied).
- Assertion counts +1 in every task.

Results:
- All 10 warm proofs PASS, both cold proofs PASS.
- Timing: prove_cold 605 s, prove_cold_exokay 722 s, warm tasks about 6 to 7 min each.

Mutation checks (p_fence):
- **C**, an adopted speculative read keeps its early burst with a dirty victim: KILLED by `ap_inv_evd`.
- **D**, the copy engine starts 1 cycle late: survives. Not a hazard: the AR and R skids leave at least two cycles between the fill AR and its first beat at the write port.
- **D4**, the copy engine starts 4 cycles late: KILLED by `ap_inv_evd`.

### Board A/B (Genesys2, 2026-12-10)

`Genesys2/cache-ip/basalt/build-gabbro/results/task007b_2026-12-10/`. The new bitstream is from a clean worktree of 4f70828ce: WNS +0.175 ns, and basalt_top's area is unchanged (9,971 vs 9,978 LUTs). The host turns the bank hash on for both bitstreams. One session, A-B-A: new, then TASK-006's shipped bitstream, then new again. Same rows, all passing.

| row | rd1 old | new / new2 | whole sequence old | new |
|---|---|---|---|---|
| 256k d1 counter | 1.427 | 1.255 / 1.256 | 1.200 | 1.139 |
| 256k d4 counter | 1.526 | 1.434 / 1.434 | 1.242 | 1.211 |
| 256k d4 fixed | 1.563 | 1.335 / 1.335 | 1.368 | 1.268 |
| 256k d16 fixed | 1.564 | 1.336 / 1.335 | 1.377 | 1.277 |
| 1m d1 counter | 1.271 | 1.228 / 1.228 | 1.148 | 1.133 |
| 1m d4 fixed | 1.361 | 1.304 / 1.304 | 1.281 | 1.256 |

- No pass of any row is more than 0.5% worse in both new runs. rd2 and the rows that fit are unchanged.
- 256k d1 matches the projection (about 1.27).
- The d4 counter row gains less, because the copy engine is often busy there (as in simulation).

Nexys A7 (build only): 75 MHz met at WNS +0.085 ns, 52,658 LUTs (`NexysA7/cache-ip/basalt/build-granite/results/task007b_timing_2026-12-10/`).

Rig sims on the final RTL: Genesys2 2/2 PASS, Nexys A7 2/2 PASS.

## Status (2026-12-10)

Every "Done when" item has an answer:
- (1) The row cost is measured, along with basalt's part of it.
- (2) Batched drains are not recommended, and the Micro Architect dropped them.
- (3) gabbro's hash is the fix: on for the rig, with the reset-value proposal filed as memory-controllers ISSUE-014.
- (4) The Nexys A7 is not board-measured (build only by rule); granite has the same map and CSR.
- The recommended change (b) is board-A/B'd.

Ready to close on the Micro Architect's word.

## Closed (2026-12-11)

Closed by the Micro Architect, 2026-12-11. Taken: the early victim job (4f70828ce, board A/B aa2cbebfd) and gabbro's bank hash on the rig. Carried elsewhere: memory-controllers ISSUE-014 (hash_en as gabbro's reset value, a proposal to that area) and basalt BUG-002 (the depth-2 flush guard test, pre-existing).
