# ISSUE-013: multi-generator char cells check only reader 0's data -- readers 1..N-1 were never integrity-checked

> Source: the ISSUE-011 audit, 2026-12-05.

**Priority:** P1 -- 4,186 committed board rows report `ok` without having
checked most of their read data.
**Status:** closed 2026-12-05 (host fixed; pumice board re-run clean)
**Owner:** TBD

## What was seen

`ddr2_char.beats_mismatched()` defaults to `gen=0`, and every char path
ignores `rd_error`. Cells that launch more than one read generator therefore
report `ok` / `mismatched` from reader 0 alone: the multigen, concurrent,
mixed, windows (row_thrash / random), half_threads and half_burst families.

| Controller | Rows affected |
|---|---|
| granite | 2,739 |
| pumice / litedram | 1,297 |
| gabbro (12-03 / 12-04 `half_threads`, `half_burst8`, `multigen`, `windows`) | 142 |
| pumice docs | 8 |

In the sim proxies, `perf_mixed_family.measure_conc` runs the reader as
generator 1 but reads generator 0's counter, so the `conc_*` families check no
reader at all. `gabbro_bw.py` is correct: it sums every generator.

Neither the CRC (blind until ISSUE-011) nor the beat count covered readers
1..N-1, so the integrity of those reads is unknown, not known bad.

## Fix

Host side: one helper that sums `BEATS_MISM` (and folds in each reader's
`rd_error`) over every launched read generator, used by every char and proxy
path; a test where only a non-zero reader is corrupted must fail.

## Done when

Every multi-generator path checks every reader, the failing-on-old test is in
the suite, and the affected board profiles are re-run on each controller
(pumice, granite, gabbro) with 0 mismatched across all readers.

## Progress (2026-12-05)

**Host fix done.**

- `ddr2_char.go()` records the readers each GO launched.
- `read_integrity()` returns per-reader mismatches and rdata / rresp / stray
  flags.
- `beats_mismatched()` now defaults to the sum over readers.
- Every `pumice_char` measurement path and every proxy uses it, which covers
  pumice, granite, litedram and the gabbro char profiles.
- RTL: the stray-beat flags clear on re-arm (ISSUE-011).

**Second host bug found: placement.**

- `measure_concurrent` sized regions under `2 x device / n_reg`. For 1w+2r
  that gave `device / 2`, which puts reader 1 at the device end, aliased
  onto the writer.
- Now `region x n_reg <= device`. Power-of-two counts are unchanged.
- 220 committed 1w+2r col_major / col_major_interleaved multigen rows were
  measured overlapped, so their bandwidth is invalid as well as unchecked:

| Controller | Overlapped rows |
|---|---|
| granite | 128 |
| pumice | 74 |
| litedram | 10 |
| gabbro | 8 |

**Tests that fail on the old host.**

- Sim: `test_ddr2_char_char_multi_reader_integrity`, where reader 1 is given a
  wrong seed.
- Unit: `test_read_integrity_covers_every_launched_reader`.
- Suites: `ddr2_char_framework` 228 passed + 2 xfail; host unit 11/11.

**Pumice board re-run done.** fr38, 2026-12-05, all 5 profiles, 141 cells:
0 not-ok and 0 mismatched across every reader.

- The pumice multigen col_major cells measured at the corrected region
  (0x2000000) give the same bandwidth as fr37's overlapped region (358.6
  MB/s), so pumice's committed conclusions stand.

## Resolution (2026-12-05)

Closed by the Micro Architect without the granite and gabbro board re-runs. The
Micro Architect's direction: "finish 13 without running char on gabbro; if granite
reruns aren't needed that is fine; we will focus exclusively on ddr3 soon."

- **Granite: re-runs judged not needed.** Granite runs the same harness and
  host as pumice.
  - On pumice, the corrected placement left the overlapped col_major cells
    exactly where they were (358.6 MB/s).
  - fr38's 141 cells were clean across every reader.
- **What stays unproven.** Granite's committed rows from readers 1..N-1 are
  unchecked for data integrity, and so are gabbro's. That includes granite's
  128 and gabbro's 8 overlapped rows.
- **If either is revisited,** re-run its multi-reader profiles (multigen,
  half_threads, windows, half_burst8) on the current host before quoting
  those rows. The re-run list is in the session scratchpad
  (`rerun_list.txt`).
