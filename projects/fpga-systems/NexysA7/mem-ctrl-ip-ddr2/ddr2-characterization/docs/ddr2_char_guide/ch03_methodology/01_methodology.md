# Test Methodology

This chapter describes what is exercised on the FPGA block (Figure 2.1) and how
throughput, latency, and data integrity are measured.

## What is under test

One memory controller (black box) driving the real onboard DDR2, stimulated by
the harness's master-side AXI4 generators (4 writers + 4 readers on the board
builds). The controller is pumice (`build-perf/`), granite
(`targets/granite/`) or LiteDRAM (`flows-litedram-uart/`); the harness, the
generators and the host program are the same for all three. Every
measurement is taken on the internal AXI wires between the generators and
the controller, so the numbers reflect the controller + PHY + device as a
whole.

## What is measured, and how

| Quantity | How it is obtained |
|----------|--------------------|
| Throughput | bytes moved / (cycles / clock), per direction, from the first to the last beat of that direction (`TIMER_{R,W}_{FIRST,LAST}`). The clock is read from the bitstream (`BUILD_CLK_HZ`): 75 MHz on the board point, 13.33 ns a cycle |
| Latency | `OBS_HIST_SEL` selects bus (rd/wr) + metric (AR->first R / AR->RLAST) + bin; `OBS_HIST_COUNT` / `OBS_HIST_TOTAL` read it back. Bin *b* covers [2^b, 2^(b+1)) cycles. On builds with the exact statistics, `OBS_HIST_SEL.stat` also returns the latency sum, min and max, so the mean is exact |
| Data integrity | per reader, in `chargen_regs`: `BEATS_MISM`, `STRAY_BEATS`, `ERR_BITS` and the read CRC against the paired writer's `EXPECTED_CRC`; `harness_csr.CRC_MATCH` is the AND over every launched pair |
| Utilization | `OBS_{RD,WR}_{PROD,BP,STARV,IDLE}` bus-meter buckets |

: What is measured

**A measurement run (one cell):** stage each generator's config in
`chargen_regs` (address pattern, burst length, transaction count, gap, LFSR
seed), `CTRL.clear_stats`, launch any subset of the generators on one cycle
with `chargen_regs.GO`, poll `DONE` (or `STATUS.wr_done` / `rd_done`, which
cover every launched generator), then read the timer stamps, the per-reader
integrity counts, the histogram and the meters. In most profiles the writers
fill a region and the readers then read it back, so the two directions are
timed one after the other; in `concurrent`, `multigen` and the mixed window
they run at the same time.

## Workloads

| Axis | Values |
|------|--------|
| Access pattern | `incremental`, `row_major`, `col_major`, `col_major_interleaved`; window shapes `mixed`, `row_thrash`, `random`; half-burst shapes `half_pair`, `half_oct` |
| Controller preset | `defaults` (the shipped configuration), `open_page`, `close_page`, `bank_interleave`, plus experiment presets (`inorder`, `age_thr`, refresh and paging variants) over the controller's APB slave |
| Profile | the comparison set `every`, `windows`, `half_threads`, `half_burst`, `half_burst8`, `half_gap`, `concurrent`, `multigen` (285 cells), and the older `smoke` / `matrix` / `full` (`pumice_char.py` `RUN_PROFILES`) |
| Run size | `--txn-scale` on the board (4000 for the comparison: 32,000 transactions per cell); 1 in sim |

: Characterization workloads

## Per-cell settings (granite)

Each controller powers up in its most generic setting, and the reset values
are not changed to suit a benchmark (the Micro Architect's rule). For granite
the host then programs each cell's best direction register: the cells listed
in `build-perf/host/cell_tuning.py` (14 entries after the 2026-12-20 board
pass, each a profile shape plus `<config>/<scenario>`) run with read
priority; every other cell runs the power-on symmetric register. The cell's
CSV `notes` column records which setting it ran. Pumice and LiteDRAM have no
such table.

Two consequences for anyone reading or repeating a result:

- **A granite `defaults` figure on a listed cell is the tuned figure, not
  the power-on one.** To measure the power-on setting, run with
  `TEST_CELL_TUNE=0`; that run is the A/B against the table.
- **`TEST_READ_PRIORITY`, `TEST_WR_BURST` and `TEST_WR_STARVE` are
  whole-run overrides.** Setting any of them (to any non-empty value)
  applies that setting to every cell and turns the table off, so the run is
  no longer comparable with the published one.

A cell comes out of the table when it gains in simulation and loses on the
board: the board is the authority. On 2026-12-20 `multigen` /
`col_major_bl8` was removed that way.

## The oracle

Integrity is judged against a deterministic **LFSR pattern + CRC-32** per
generator pair: each reader's CRC must equal its writer's expected CRC with
0 mismatched and 0 stray beats. A cell is ok only if every reader it
launched is clean. The same golden logic runs in sim (Chapter 6).

## Measurement pitfalls

The full treatment — the four candidate denominators, how to choose the
measurement window, the bounds a number should be checked against, and the
complete pitfall list — is `docs/DDR2_BANDWIDTH_MEASUREMENT.md` in this area.
Read it before publishing a bandwidth figure. What follows is only the
operational short list.

- `STATUS.any_error` is **sticky** — clear it with `clear_stats` between phases or
  every later run looks wedged.
- **The mismatch counter is PER READER.** Until 2026-12-05,
  `beats_mismatched()` with no argument checked reader 0 only. On a 4+4 run
  that left three readers unverified and reported them clean, and the char
  profiles' multi-reader cells relied on it (memory-controllers ISSUE-013).
  - It now sums over every reader the last read GO launched.
  - `read_integrity()` gives each reader's count and its data, rresp and
    stray flags.
  - A cell is ok only if every reader is clean. Pass `gen=` to read a single
    reader.
- **Sweep points are not independent unless you re-fill.** A point that leaves
  wrong data in cells is inherited by every later point that reads the region,
  and the inherited damage is reported as the later point's own result. This
  made the first 192-point gap sweep unreadable (pumice BUG-014 (was PUMICE-037)).
- **A constant repeated across runs is stale state, not a race.** A race varies.
  An identical mismatch count at eight consecutive gaps means one artifact is
  being re-read eight times.
- **Writers and readers on disjoint banks means nobody verifies the writers'
  banks.** A defect can sit there for a whole run and surface only when a later
  configuration happens to put a reader on a bank earlier points wrote — which
  is exactly how pumice BUG-014 (was PUMICE-037) appeared, in the last block of a 192-point sweep.
- **Run size moves results.** Compare two board runs only at the same
  `--txn-scale`. (The July 2026 limit of `txn <= 1024` per run, a read-engine
  CAM ceiling of the first pumice, no longer applies: the comparison runs
  32,000 transactions per cell.)
- `col_major` stride x large txn can alias past the 128 MB device; the host
  keeps every region inside the device, and a hand-written workload must too.
- The sim must be built at the board's exact `DFI_RATE` / GEAR or it passes while
  the board fails (Chapter 6).
