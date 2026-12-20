---
title: Char perf suite at component speed
summary: The board char profiles, every cell, without the UART - the harness injectors and timers behind a direct AXIL host; and the four things that made the same RTL measure differently on every run.
---

# Char perf suite at component speed

The pumice char perf suite (Micro Architect, 2026-12-10) runs the ddr2_char
harness proxy's profiles - every config, every cell, same names - in about ten
minutes instead of hours, and gives the SAME numbers for the same RTL on every
run. Entry: `make perf` in pumice `dv/tests`; test
`dv/tests/perf/test_pumice_char_perf.py`, runner `dv/scripts/pumice_char_perf.py`.

## What it is

The DUT is the board's own harness (`ddr2_char_harness`: char_gen_unit
injectors, harness_csr timers, pumice), and the stimulus is the board host
program unmodified (`pumice_char.run_profile`). Only the host LINK changes:
the test drops `uart_axil_bridge.sv` from the harness TB's filelist and adds
`dv/filelists/char_host_axil_port.f`, a TB-only module of the same name whose
AXIL host bus is driven by the RDS-DV AXIL4 master BFM. One host access is one
AXIL transaction.

Reuse the injectors, do not re-model them: a cell is defined by what the
injectors put on the bus and where the timers stamp the window. A Python
re-implementation would need both to the cycle; reusing them gets it by
construction. The proxy's cost was never the traffic - it was ~900 UART cycles
and a per-cycle Python byte monitor per register access, plus cocotb-test's
blanket `--public-flat-rw` (the model ran ~8x slower; the suite scopes VPI with
`dv/tb/char_perf_public.vlt`).

## Running it

    make perf                                   # 8 profiles, 189 cells, parallel
    make perf PROFILE=every CONFIGS=bank_interleave CELLS='col_major'
    make perf PERF_RTL_ROOT=<other tree> PERF_TAG=base \
              PERF_ARGS="--compare perf/csv/<baseline>.csv"          # A/B
    make perf-clean                             # skips builds a live run marks

Granite runs the same suite on its own char harness (memory-controllers
MC-045): `python3 ../scripts/pumice_char_perf.py --controller granite ...` from
pumice `dv/tests` (the test reads `PERF_CONTROLLER`; the model, run dir and CSV
are named `granite_char_perf*`). The elaboration is granite's board build:
`RD_RET_DEPTH` 64, `HAS_LPDDR2` 0, the combiner off -- the granite TB top took
the harness defaults (32, LPDDR2 built, combiner on) until then, so its UART
proxy measured a design the board never carried. A/B against another tree as
pumice does (`--rtl-root`, `--tag`, `--compare`).

`CELLS` narrows what RUNS, not only the CSV (`CHAR_CELLS`, the host's own
filter; a job with no matching cell is not started): `CELLS='_fid'` runs only
the fixed-id cells.

## The id axis (Micro Architect, 2026-12-11)

"If a single agent sends half bursts, they will almost always be from the same
id." The half-burst profiles (half_burst, half_burst8, half_gap, half_threads)
carry id mode as a cell axis in the host program (`pumice_char.scenario_suite`,
`id_axis=True`), so the board, the UART proxy and `make perf` run the same
cells:
- rotating (COUNTER, a disjoint 32-id base per thread): the original cells,
  names and numbers unchanged;
- fixed (`<cell>_fid`): thread k issues every transaction of both passes on
  id k, so each thread's halves are one same-id chain (B in AW order, per-id
  R order). char_gen_unit puts the injector index in the top id bits, so the
  raw ids 0..7 always fit.
The `_fid` cells run after every rotating cell, so a host that carries
controller state across cells sees the rotating cells in their old order.
The full-burst profiles (every, concurrent, multigen, windows) already run
single-id (FIXED) per generator, with `*_multiid` (LFSR) as their multi-id
cells. `HALF_ID_FIXED*` stay as repro overrides of either axis value.

The CSV (`perf/csv/pumice_char_perf[_<tag>].csv`) carries wr/rd/union MB/s,
cycles and the mismatch count per cell; a cell with mismatches fails the run.
A/B compiles ALL RTL (harness, injectors, pumice) from the other tree, with
every `$*_ROOT` re-pointed, and asserts no source leaks in from this one.

## Determinism: four sources, each pinned

The first version moved 77 of 189 cells by up to 5 % between two runs of the
same frozen RTL - more than the 1-3 % effects it exists to measure.

1. **BFM timing.** The GAXI components' default FlexRandomizer draws valid /
   ready delays of 0..30 cycles from Python's global `random`, which cocotb
   seeds from the wall clock ([[seeds-and-determinism]]). Every host access
   landed a random number of cycles late. A measurement has no use for
   randomized host timing: all five AXIL channels are set to zero delay.
2. **Seeds.** `COCOTB_RANDOM_SEED` and `PYTHONHASHSEED` fixed - belt and
   braces once nothing draws from them.
3. **Refresh phase at each launch.** Short cells (a few hundred cycles
   against tREFI 585) gain or lose a whole refresh depending on where GO lands
   on the refresh grid, and the launch point moves with every cycle the
   previous phase took. Every write of the chargen GO register waits for the
   controller's next REF on the DFI pins and lands 16 cycles after it. The
   controller is idle there, so the grid relative to the launch is fixed and
   does not drift with the RTL under test. Refresh itself is untouched (tREFI
   as the board). The harness's own REF_ALIGN (MC-025) needs a controller
   `refi_reload` input; pumice has none.
4. **History across cells.** The host does not reset between cells, so a cell
   depended on the cells before it in the same sim (every
   bank_interleave/col_major_bl4 read 15 % slower as a job's first cell), and
   the job split changed the numbers. Every cell now starts from a soft reset
   and the same setup.

Neither tree path nor parallel load nor the job split moves a cycle once these
are pinned (three full runs, two trees: 0 cells differ).

Against the UART proxy, whose launches fall at arbitrary refresh phases, the
short half_* cells sit one refresh apart in either direction; the proxy flips
the same way between `defaults` and `open_page`, which are identical configs.

## Each cell at its best setting (the Micro Architect, 2026-12-20)

"Follow the 11-24 rule. For each cell, use the best settings for it." When a
runtime mode wins some cells and loses others, the controller's reset stays
the most generic setting and the host programs the winning setting cell by
cell. Granite's read-priority direction register was the first case. It
raised the mixed and concurrent cells by x1.07 to x1.15, lowered six multigen
cells by 2 to 4 %, and raised the worst write latency three- to six-fold. No
single reset value was right for every cell.

- The table is `build-perf/host/cell_tuning.py`. It is keyed by shape (`seq`,
  or `<n_wr>x<n_rd>` for a concurrent run) and by `"<config>/<scenario>"`.
  `pumice_char.run_matrix` applies it, so the sim perf suite and the board
  run the same program.
- A cell keeps its config name, so it still compares with its earlier runs.
  Its record notes carry `cell tune: ...`.
- `TEST_CELL_TUNE=0` runs every cell at the power-on register, which is the
  A/B against the table. A whole-run override (`TEST_READ_PRIORITY`,
  `TEST_WR_BURST`, `TEST_WR_STARVE`) also disables the table.
- The Ramulator2 model reads the same table (`char_model.cell_tuned`, on the
  `granite_sku75*` configs), so a board compare prices the setting the board
  actually ran.
- To add a mode: price it in the model first ([[dram-cycle-model]]), run the
  RTL perf suite once per setting, and enter each cell whose union MB/s beats
  the power-on register by more than 0.5 %.

Related: [[seeds-and-determinism]], [[measure-over-the-window]],
[[running-regressions]], [[bfm-usage]].
