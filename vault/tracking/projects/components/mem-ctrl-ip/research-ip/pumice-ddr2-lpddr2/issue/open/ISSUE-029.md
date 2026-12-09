# ISSUE-029: BANK_PICK on the head-record CAM store misses three core perf floors the per-entry arbiter meets

> Source: pumice TASK-063, the default switch (Micro Architect 2026-12-08:
> BANK_PICK on the head-record CAM store is pumice's default). The first
> regression of the new default, 2026-12-08.

**Status:** OPEN 2026-12-08.
**Where:** `dv/tests/top/test_pumice_core_dfi.py` -- the core perf
micro-benchmarks, whose floors were measured on the per-entry arbiter.

## Observed

Default configuration (BANK_PICK, the pooled CAM store with lagged head
records, the row-hit lookup lane), pumice core bench:

| cell | measured | floor (per-entry arbiter) |
|---|---|---|
| `perf_write_ceiling` | W stalled 328 cycles after the opening bursts, max run 3 | budget 16 |
| `perf_read_inflight` | 0.83 beats/cycle (default geometry), 0.23 (board geometry) | 0.85, 0.24 |
| `perf_paging_sweep` | W data not back to back: max run 36 of 192 beats in `build_default` | >= 70 % of beats |

These three cells are pinned to the per-entry arbiter (`_FRFCFS`), where
their floors were calibrated, so they keep measuring what they were written
for. The BANK_PICK-store numbers above are the open question: whether the
write stall is the store's admission or the pick's direction switch, and
whether the read in-flight gap is the lagged records' pop shadow.

## Not yet known

- Whether the board shows it. The board A/B of the new default against
  fr38r7c is in TASK-063; the proxy and board profiles are what the default
  was judged on.
- The mechanism (no trace taken yet).

## Next

Trace the write-ceiling cell on the default (the W channel's ready against
the store's admission and the pick's direction), then decide whether a fix
or new per-core floors are right. The Micro Architect's call.
