# ISSUE-024: record store -- loaded read latency about 3x the FIFO store's at the same bandwidth

> Filed 2026-12-17, found writing the 2026-12-17 three-way comparison.

**Priority:** P3 -- bandwidth unchanged; latency is the only measure that moved.
**Status:** closed (documented, 2026-12-21)
**Owner:** Micro Architect (decision)

## Observation

Board, Nexys A7 75 MHz, `--txn-scale 4000`, shipped defaults. Exact mean
AR-to-first-R latency from the harness histogram (`rd_lat_mean`, controller
cycles), granite on the FIFO store (`sku75bug017`, 2026-12-15) against the
record store (`sku75fin`, 2026-12-17):

| cell | rd MB/s | mean | min | max |
|---|---|---|---|---|
| `every` / `incremental_bl8` | 580 -> 578 | 57.5 -> 182 | 23 -> 27 | 83 -> 198 |
| `every` / `col_major_bl8` | 390 -> 386 | 69.6 -> 269 | 23 -> 27 | 85 -> 281 |
| `every` / `col_major_bl8_gap` | 300 -> 300 | 172 -> 456 | 23 -> 27 | 172 -> 458 |
| `half_gap` / `half_pair_gap0` (1 thread) | 281 -> 280 | 27.3 -> 29.5 | 23 -> 27 | 42 -> 49 |

- The step is the record store, and only it: every pumice build to `i29`
  (2026-12-09) reads 50-52 on the coarse estimate (`rd_avg_latency_cyc`);
  every build from `sku75rec` (2026-12-10, the first record store) reads
  192. Granite steps the same way at MC-045 (`sku75mc045`).
- The unloaded floor moved little: +4 cycles minimum on granite (23 -> 27,
  now equal to pumice's 27-28); pumice's minimum is unchanged.
- The `windows` / `mixed_bl8` latency column is 0 on every build (no
  histogram on that path).

## Hypothesis (not measured)

The histogram times from the AR handshake. A FIFO-store entry is one DRAM
burst, a record one AXI transaction, so 16 records accept several times as
many transactions as 16 entries did. Under a saturating load the wait then
sits after the handshake (inside the controller) instead of before it (on
the host's AR valid). If so, the latency the host sees from issue to data is
about the same, and only the measurement boundary moved. To check:
time from the generator's first AR valid (not the handshake), or cap
accepted records per direction and see whether the mean falls with no loss
of bandwidth.

## Question

Whether the record store should bound accepted transactions (an admission
cap) for latency-sensitive users, and whether the harness should measure from
AR valid so the two stores compare on one boundary.

## Status 2026-12-20

Now a pumice-only question. Granite left the record store on 2026-12-18
(959490acf) and is on the per-bank FIFO store again; its loaded read latency
came back with it: sequential reads average 58 cycles AR to first data on
`sku75celltune` (record-store granite: 182), per the 2026-12-20 comparison
doc. Pumice keeps the record store and its ~192-cycle loaded latency. The
hypothesis (the wait moved inside the handshake boundary) and both checks
(measure from AR valid; an admission cap) are untested. The decision stays
with the Micro Architect, for pumice.

## Ruling 2026-12-21 (Micro Architect): document it in the performance guide

Written up as "Read latency under load" in chapter 8 of the DDR2
Characterization Guide v1.01, from the current board CSVs (pumice `sku75b20`,
granite `sku75celltune`). Pumice's mean grows almost in step with burst length
at flat bandwidth (100 / 183 / 349 cycles at four / eight / sixteen beats),
which supports queueing as the cause. The share explained by the AR-handshake
boundary is still unmeasured, and the guide says so. No RTL change.
