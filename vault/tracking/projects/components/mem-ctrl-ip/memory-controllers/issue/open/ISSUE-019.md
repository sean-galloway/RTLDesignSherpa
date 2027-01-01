# ISSUE-019: board cells swing up to +-16% between runs of the same bitstream (granite, gabbro)

> Filed 2026-12-15 (Micro Architect), from the converters BUG-017 / rtl/common
> BUG-014 board pass.

**Priority:** P2 -- a board compare cannot see a change smaller than the swing.
**Status:** open
**Owner:** TBD

## What was seen

Two runs of the same bitstream, same board, same day, txn-scale 4000:
- granite (FIFO store build) bank_interleave `every` cells, read side only:
  -13.6% to +15.5%.
- gabbro (Genesys2) every / windows / half_burst8 cells: -5.3% to +7.4%.
Pre-fix and post-fix builds move the same cells by the same amounts, so it is
not the BUG-017 change. Not a flake: find the mechanism. Candidates to test:
the two-level cells of pumice ISSUE-009 (per-programming bimodality), refresh
phase, host timing. CSVs: the `*bug017*` and `*base*` board CSVs of
2026-12-15 (6380b9bc2, 66d7a47f4).

## Data point: granite on the record store, one bitstream, three programmings (2026-12-15, MC-049)

This is the MC-049 ExtraTimingOpt bitstream, unchanged across the three
programmings (Nexys A7, 75 MHz, txn-scale 4000, `windows`). Cell
mixed_bl8, wr / rd MB/s:

| programming | defaults | close_page | open_page |
|---|---|---|---|
| `sku75mc049` (eight-profile pass) | 251.1 / 251.1 | 251.1 / 251.1 | 251.1 / 251.1 |
| `sku75mc049r2` | 270.8 / 578.0 | 251.1 / 251.1 | 251.1 / 251.1 |
| `sku75mc049r3` | 270.9 / 578.9 | 251.1 / 251.1 | 251.1 / 251.1 |

MC-045's board run (`sku75mc045`) read defaults 251.1 / 578.6 and
close_page 288.4 / 579.2. The sim reads 251 / 250 in every config. Every
other `windows` cell repeats within 0.1%, with 0 mismatches throughout. So
the cell has at least three levels, and which level it reads is set at
programming, not by the design.

## Data point: the granite mixed_bl8 cell after the ISSUE-018 fix (2026-12-16)

ISSUE-018 (a9345fa62) fixed DIR_ADAPT's stale switch flags: every starvation
turn to the reads was undone the next cycle. On that bitstream (ExtraTimingOpt,
same board point) the cell reads, wr / rd MB/s:

| programming | defaults | close_page | open_page |
|---|---|---|---|
| `sku75iss018` (eight-profile pass) | 270.9 / 579.4 | 288.4 / 579.2 | 288.4 / 579.1 |
| `sku75iss018r2` (windows) | 270.8 / 578.3 | 288.4 / 579.2 | 288.4 / 579.1 |

The sim moved the same way (rd 250 -> 543, deterministic). So for this cell
the 251 level was the flip-back livelock: both sides crawling at one column
per starvation window. Whether a programming fell into it depended on the
start-up phase, which is why the level was set at programming. The fix
removes that level; whether the cell still has two high levels (270.9 vs
288.4 writes in defaults across the earlier runs) needs more programmings.
The gabbro swings (every / half_burst8, +-7.5% between two programmings of
the ISSUE-018 bitstream) are untouched by it: gabbro builds DIR_ADAPT 0.

## Status 2026-12-20

Still open; the mechanism is not found. The two data-point sections above
are granite on the record store (12-15 to 12-18), which granite no longer
runs: since 959490acf (2026-12-18) granite is on the per-bank FIFO store and,
like gabbro, builds no DIR_ADAPT (the CSRs are gone from granite). So the
ISSUE-018 livelock level cannot recur on today's granite, and the original
observation (FIFO-store granite, bank_interleave `every` reads) is again the
live granite case.

- gabbro: the BUG-020 board check (`sku100b20`, 2026-12-18) moved cells
  -6.4% / +5.6%, inside the +-13.7% the 12-17 bitstream showed between two
  programmings. Same symptom, no new mechanism.
- granite `sku75celltune` (2026-12-20): `half_gap` / `half_pair_gap0`
  fell 1.7% against `sku75gfifo`, with no change in simulation (comparison
  doc 2026-12-20). Unexplained; a second programming would say whether it is
  this swing.
- Next as before: repeat programmings of one bitstream, granite and gabbro,
  and test the refresh-phase and host-timing candidates.

## Data point 2026-12-31: two bitstreams, repeated programmings (MC-051)

- gabbro, runtime timings, two programmings of one bitstream plus the
  2026-12-29 build of the same design: up to 10.4 % on a read cell, 15 read
  cells over 1 %. Fixed timings, two programmings: 8.6 %, 11 cells. All in
  `half_burst8` and `half_gap`; the realistic cells move too little to matter
  except `half_pair_gap0_fid` (3.5 %).
- granite, `half_gap` at gap 0: two levels, writes 283.1 or 288.2 MB/s, reads
  281.8 or 286.3, on both builds. Which one a cell reads changes per run.
- So compile-time timings do not remove it: the timing registers are not the mechanism.
