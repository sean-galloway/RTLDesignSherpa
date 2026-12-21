# Build and Run

All commands assume the Python environment is sourced (sets `REPO_ROOT`,
`SIM=verilator`, `PATH`, `PYTHONPATH`). Paths in this chapter are relative to
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/` unless they say otherwise.

```bash
cd /path/to/RTLDesignSherpa && source env_python
cd projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2
```

## The builds and their make targets

Three builds share the harness, the engines and the host programs. Each
build's Makefile holds variables only; the targets come from the repo's
shared `make/fpga_flow.mk`, so `make help` in any build directory lists the
real set.

| Build directory | Controller | Bitstream |
|---|---|---|
| `build-perf/` | pumice | `build-perf/fpga/bitstream/ddr2_char.bit` |
| `targets/granite/` | granite | `targets/granite/fpga/bitstream/ddr2_char.bit` |
| `ddr2-characterization/flows-litedram-uart/` | LiteDRAM `litedram_core` | `bitstream/litedram_char.bit` in that directory |

: The three board builds

The area `Makefile` one level up dispatches to `build-perf/` by default
(`make bitstream`, `make program`, `make run`); `make -C <build> <target>`
reaches any build directly.

| Target | Action |
|--------|--------|
| `make lint` | Verilator lint of the build's top via its filelist |
| `make project` / `make synth` | create the Vivado project / synthesis only + reports |
| `make bitstream` | full synthesis, implementation and bitgen (10-30 min) |
| `make bitstream-ila` | the same design plus an ILA on the marked debug nets |
| `make program` | flash the bitstream over JTAG (the board registry supplies the JTAG serial) |
| `make ports` / `make board-info` | which `ttyUSB` the board is on; the board's registry entry |
| `make smoke` | program the fresh bitstream, then run the smoke sequences on it |
| `make run SEQUENCES="init write_read"` | run named sequences on a programmed board |
| `make seq-list` / `make seq-<name>` | list the sequences / run one (with its prerequisites) |
| `make host-<name>` | run `host/host_<name>.py` (`ARGS="..."` passes options) |
| `make sim` | run the build's whole-harness cocotb sim (no board) |
| `make utilization` / `make timing` | print the latest reports |
| `make clean` / `make clean-all` | remove Vivado artifacts / also sim builds, logs and bytecode |

: Make targets shared by every build (`make/fpga_flow.mk`)

Build options are environment variables read by the build's Tcl:

- `build-perf/` builds the 75 MHz board point by default (`PUMICE_SYS_75`);
  `PUMICE_SYS_100=1` is a timing build only, not a board point.
- `targets/granite/` builds 75 MHz by default; `GRANITE_SYS_100=1` builds the
  100 MHz profile.
- The comparison builds of Chapter 8 used `PLACE_DIRECTIVE=ExtraTimingOpt`
  (the default is `AltSpreadLogic_high`).
- A board build checks its generated AXIL bridge against the `.toml` and
  fails on drift; `REGEN_BRIDGES=1 make bitstream` takes a new bridge
  deliberately.

The LiteDRAM build adds `make regen` (`./regen.sh --bios`, needs the LiteX
venv and riscv-gcc). The cocotb macro suite is
`ddr2_char_framework/dv/tests/Makefile`: `make run`, `make run-smoke`,
`make run-<shape>`, and `make clean-all && make run-all-{gate,func,full}-parallel`.

## The sequence runner (`bin/run_smoke.py`)

`make smoke`, `make run` and `make seq-<name>` all go through
`bin/run_smoke.py`, which picks the board, finds its port, opens the UART and
runs a list of named sequences (`bin/seq_*.py`). It can be run directly:

```bash
python3 bin/run_smoke.py --list                               # the sequences
python3 bin/run_smoke.py                                      # init + write_read
python3 bin/run_smoke.py --controller granite --sequences init write_read memtest
```

The port defaults to `--port auto`: the board registry narrows the candidates
by USB serial, then the probe keeps the port whose harness answers
`BUILD_ID == 0x44445232` ("DDR2"). `--controller granite` selects granite's
CSR register map; the granite build passes it for you (`RUN_ARGS`).

Pass = `init` completes, and `write_read` (a linear write-then-read pass with
a per-beat integrity check) returns 0 mismatched beats.

## Running the board comparison

The Chapter 8 comparison is the `char` sequence, run once per profile at
`--txn-scale 4000` (32,000 transactions per cell). The clock is read from the
bitstream (`BUILD_CLK_HZ`), so no `--clk-mhz` is needed.

```bash
# granite, one profile; repeat for every, windows, half_threads, half_burst,
# half_burst8, half_gap, concurrent, multigen
python3 bin/run_smoke.py --controller granite --sequences init char \
    --profile every --txn-scale 4000 \
    --char-csv ddr2-characterization/char_results/csv/char_granite_<tag>_every_<date>.csv
```

Pumice is the same command with `--controller pumice` (the default) on the
`build-perf/` bitstream.

**Per-cell tuning (granite only).** Granite's direction register resets to
the symmetric setting. For each cell, the host looks the cell up in
`build-perf/host/cell_tuning.py` and, if it is listed, programs read priority
(`SCHED_POLICY.dir_mode` 1, write bursts capped at 32, a write turn forced
after 512 or 1,024 starved cycles) before running it. The setting is written
into the cell's CSV `notes` column (`cell tune: rd_priority wr_burst 32
wr_starve ...`). Unlisted cells, and every pumice and LiteDRAM cell, run the
power-on registers.

- `TEST_CELL_TUNE=0` runs every cell at the power-on register: the A/B
  against the table.
- Setting any of `TEST_READ_PRIORITY`, `TEST_WR_BURST` or `TEST_WR_STARVE`
  (to any non-empty value, `0` included) is a whole-run override, and it
  also turns the table off.

So a run with none of these set is the shipped comparison; a run with any of
them set is an experiment, and its CSV should be named as one.

## The host programs (`build-perf/host/`)

**`pumice_char.py`** - the characterization engine behind the `char`
sequence: `RUN_PROFILES` crosses controller configs against generator
scenarios and returns one record per cell. The same definitions run in sim and
on the board; only the transaction scale differs.

**`cell_tuning.py`** - granite's per-cell direction-register table (above).

**`pumice_master.py`** - the older orchestration program; one mode is
required:

```bash
python3 build-perf/host/pumice_master.py --level-only   # PHY read/write leveling
python3 build-perf/host/pumice_master.py --simple       # init + one write->read pass
python3 build-perf/host/pumice_master.py --full         # full workload sweep
python3 build-perf/host/pumice_master.py --char --char-profile matrix --char-scale 1000 --csv out.csv
```

It also has `--memtest` and `--soak`. Useful options: `--no-level`,
`--rd-phase`, `--rd-delay`, `--char-configs`, `--level-cache JSON`. The read
data delay defaults to a value derived from the bitstream's clock
(`TEST_RDDATA_DELAY` pins it); `--clk-mhz` defaults to the bitstream's
`BUILD_CLK_HZ` and should be passed only for a board that cannot report it.

**`ddr2_char.py`** - the driver library (`DDR2CharDriver`, the base-address
constants, the enum constants) plus a one-shot status CLI
(`python3 build-perf/host/ddr2_char.py --port auto`).

**`host_*.py`** - standalone bring-up and PHY tools (`host_bringup_75.py`,
`host_sweep_rddata_delay.py`, `host_train_per_lane.py`, ...), each reachable as
`make host-<name>`.

The host unit tests (`test_*.py`, mock UART, no board) run under pytest.

## The performance sweeps (`build-perf/bin/`)

Three scripts, each isolating one axis, used for the September 2026 pumice
record (Chapter 8, sections 8.1-8.4). Run them from `build-perf/` after
`make program`; all three write JSON or a table and none need arguments.

**`axlen_sweep.py`** - bandwidth against AXI burst length at a fixed
outstanding budget. This is the headline read/write figure and the
Little's-law fit.

**`outstanding_sweep.py`** - bandwidth against the number of bursts in flight,
at a fixed AxLEN. This is the DIRECT test of the latency-bound claim: if a
shortfall is Little's law, the knee sits near `latency/AxLEN` and moves as
`1/AxLEN`. A knee well before that names whatever the real limit is instead.
The runtime `max_outstanding` dial and the 32-deep ceiling exist for this sweep.

**`bank_gap_sweep.py`** (plot with `plot_bank_gap.py`) - N writers and N readers
running CONCURRENTLY, one bank apiece, across inter-burst gap 0..15, three
address orders, at 4+4 / 3+3 / 2+2 / 1+1 engines. It answers how much idle the
controller absorbs before bandwidth falls.

```bash
cd build-perf
python3 bin/axlen_sweep.py
python3 bin/outstanding_sweep.py
python3 bin/bank_gap_sweep.py && python3 bin/plot_bank_gap.py reports/bank_gap_sweep.json
```

Useful env: `GENS`, `GAPS` (a named sweep - `full`, `knee`, `ends` - or a
literal list), `TXN`, and `PREFILL`. **Leave `PREFILL` at its default `point`.**
It re-fills the whole device before every measurement so points are
independent; `PREFILL=once` exists only for a deliberate damage-accumulation
experiment, not to go faster. The gap range stops at 15 because the CSR field
is four bits - asking for 16 programs 0 and silently re-measures back-to-back
under a different label.

Reading the output: the knee column is the largest gap still within 3% of the
gap-0 value. A FLAT curve at high generator counts is a result, not a broken
axis - a gap only bends the curve once aggregate demand drops below what the
controller can deliver, and four generators at gap 15 are still over-subscribing
it. Points whose data failed verification are ringed in the plots and listed as
`FAIL:` lines with their stray-beat count; their bandwidth is still a real
measurement, but the configuration is not a clean operating point.

## Typical bring-up sequence

```bash
make -C build-perf bitstream
make -C build-perf smoke            # program, then init + write_read
make -C build-perf seq-memtest      # full-device write-all / read-all
python3 bin/run_smoke.py --sequences init char --profile every --txn-scale 4000 \
    --char-csv out.csv              # one comparison profile
# no board? prove the same programs in sim:
make -C build-perf sim
```

For granite, use `targets/granite` in place of `build-perf`; its smoke set is
`init write_read memtest` and it passes `--controller granite` itself.
