# ISSUE-005: granite's bank-interleaved row_major reads are bimodal on one bitstream -- 436 or about 570 MB/s from pass to pass

> Source: the granite depth 8 / 16 characterization (`char_results/granite_depth8_vs16_2026-12-01.md`), 2026-12-01.

**Priority:** P2 -- a cell that reads 436 or 570 on the same bitstream
cannot measure any change to granite; every A/B that includes
`bank_interleave` `row_major` is unreadable until this is explained, and a
30 % mode switch is behaviour to understand, not noise to average.
**Status:** CLOSED 2026-12-05, no action (Micro Architect)
**Owner:** TBD

## The observation

`every` profile, config `bank_interleave` (close page, bank-interleaved
map), `row_major_*` read MB/s, 75 MHz, `--txn-scale 4000`, writes steady at
436 throughout:

| bitstream | pass | bl4 | bl8 | bl8_multiid | bl16 |
|---|---|---|---|---|---|
| depth 16, `sku75_head_2026-11-29` | 11-29 | 436 | 436 | 436 | 573 |
| depth 16, same file | 12-01 control | 570 | 564 | 569 | 436 |
| depth 8, `sku75_n8_2026-11-30` | 12-01 | 436 | 436 | 436 | 436 |

Two levels, no values between, and which cell lands high changes from pass
to pass. Every pass was ok with 0 mismatched. The other `bank_interleave`
cells move by up to 15 MB/s between the two depth-16 passes
(`col_major_interleaved_bl8` read 436 -> 451); the rest of the profile
repeats within 1 MB/s. Pumice, on the same board, harness and host, reads
AND writes 572 on all four of these cells in three passes (MC-031 at both
run sizes, MC-032): so 570 is what the traffic allows, and granite's steady
436 writes are a second gap on the same cells.

## Questions

- What state carries over from the previous cell into this one (the host
  runs the scenarios back to back without a reset): page-policy predictor,
  direction register, refresh phase relative to the run?
- 436 is also granite's write level on every one of these cells: is one
  limit (a direction or turnaround cap) capping the writes always and the
  reads sometimes?
- Does the proxy show both levels when the cells run in the board order
  (ISSUE-004 says the granite proxy is already off on another family)?

## Done when

The mechanism is named and either fixed in the RTL or pinned by the harness
(e.g. a documented state reset between cells), and three passes of `every`
on one bitstream repeat these cells within a few MB/s.

## Closed 2026-12-05, no action

Owner: close it out. No mechanism named; the cell stays bimodal. Standing rule:
an A/B that includes granite `bank_interleave` `row_major` reads compares mode
for mode (436 vs ~570), or leaves the cell out.
