# Overview

## What it characterizes

This project performs end-to-end, board-level **performance, latency, and
data-integrity characterization** of DDR2/LPDDR2 memory controllers on real
silicon: granite (the product controller), pumice (the research controller)
and LiteDRAM (the yardstick). It drives the onboard Micron `MT47H64M16HR-25E` DDR2 (x16, single-rank,
128 MiB, rated to 800 Mbps; run here at DDR2-300 with a 75 MHz controller
clock) through the controller against the real device, and reports throughput
(MB/s), latency, and per-reader CRC integrity across burst-length / stride /
gap / thread-count / page-policy sweeps.

There is no soft CPU in the FPGA — an off-board Python **host** drives the
harness over the FTDI USB-UART (115200 8N1). The same host programs run against
a cocotb simulation (Chapter 6).

## The flows

The project is organized as sibling builds plus a shared framework. Paths
are relative to `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/`:

| Flow | Controller (DUT) | What it is |
|------|------------------|-----------|
| `build-perf/` | pumice DDR2 (black box) + DFI + a7ddrphy | The pumice build: UART-driven host + Vivado build of the harness on the Nexys A7. Also home of the host programs (`build-perf/host/`) every build uses. |
| `targets/granite/` | granite DDR2 (black box) + DFI + a7ddrphy | The same harness, engines and host around granite, the product controller (FPGA SKU at 75 and 100 MHz). |
| `ddr2-characterization/flows-litedram-uart/` | LiteDRAM `litedram_core` | Apples-to-apples baseline: LiteDRAM's own DDR2 controller (self-initializing, own PLL/PHY) driven by the **same** engines/taps/host. |
| `ddr2_char_framework/` | — | Shared instrumentation: the pumice wrapper (`ddr2_char_macro`), the 1→6 AXIL bridge, and the cocotb DV. The engine spine (`char_engine_block`) and `harness_csr` live in `projects/fpga-systems/rtl/mem_char_framework/`. |
| `bin/` | — | The sequence runner (`run_smoke.py`) and the sequences (`seq_*.py`) every build runs. |
| `ddr2-characterization/char_results/` | — | The board results: CSVs in `csv/`, and the comparison pages. |

: The characterization flows

pumice and granite are separate IP under
`projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/` and
`projects/components/mem-ctrl-ip/perf-efficient-ip/granite-ddr2-lpddr2/`.

## Board and tools

| Item | Detail |
|------|--------|
| Board | Digilent Nexys A7-100T, Artix-7 `xc7a100tcsg324-1` |
| DRAM | Onboard Micron `MT47H64M16` DDR2 x16, `ROW_WIDTH = 13` |
| Build | Vivado (batch mode) |
| Host | Python 3 + `pyserial` |
| Sim | Verilator + cocotb / cocotb_test / pytest |
| PHY regen (only) | Python 3.10 + migen / litex 2024.12 / litedram 2024.12 |

: Board and tool requirements

## Workload families

The characterization sweeps four address-pattern families
(`build-perf/host/pumice_char.py`), plus window shapes (`mixed`,
`row_thrash`, `random`) and half-burst shapes (`half_pair`, `half_oct`):

| Family | Access | Purpose |
|--------|--------|---------|
| `incremental` | contiguous linear | best-case sequential |
| `row_major` | bounded to one page | guaranteed page HIT |
| `col_major` | stride = one row, same bank | guaranteed page MISS (worst case) |
| `col_major_interleaved` | stride = one bank | activates the bank pipeline |

: Access-pattern families

Controller-config presets are driven over the controller's APB slave (black
box): `defaults` is the shipped configuration, and `open_page`, `close_page`
and `bank_interleave` each flip one lever; further presets (`inorder`,
`age_thr`, `fast_refresh`, `slow_refresh`, ...) exist for experiments. Run
profiles are shared by sim and board: the comparison set is `every`,
`windows`, `half_threads`, `half_burst`, `half_burst8`, `half_gap`,
`concurrent` and `multigen` (Chapter 8); `smoke` / `matrix` / `full` are the
older sweeps. For granite the host also sets each cell's best direction
register from a per-cell table (Chapter 3).
