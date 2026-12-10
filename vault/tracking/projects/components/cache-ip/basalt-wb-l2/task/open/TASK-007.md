# TASK-007: investigate the DRAM row cost of dirty write-backs interleaved with read fills

**Priority:** P3
**Status:** open (filed 2026-12-09)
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
