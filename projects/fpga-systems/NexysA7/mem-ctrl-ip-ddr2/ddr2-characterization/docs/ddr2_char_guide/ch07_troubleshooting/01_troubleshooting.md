# Troubleshooting

## Current board state

All three controllers run the full comparison on the board at 75 MHz
(DDR2-300) with 0 mismatched beats over 285 cells each (Chapter 8); granite
also runs it at 100 MHz. Read leveling is done by the host at `init`.

**Board read-path tuple** (`pumice_master.py`, validated 2026-07-21 on the
rate-2 / BL4 build at 75 MHz): `t_phy_wrlat = 1`, `t_rddata_en = 6`,
`rd_phase = 0`, `cmd_delay = 1` (the reset value). `rddata_delay` is not a
constant of the PHY: the host derives it from the bitstream's clock as
`t_rddata_en` plus the clock plan's offset, 7 at 75 MHz and 6 at 100 MHz
(`ddr2_char.read_path_offset`). `TEST_T_PHY_WRLAT`, `TEST_T_RDDATA_EN` and
`TEST_RDDATA_DELAY` pin the values. Leveling and the test must use the same
pair; delete a `--level-cache` file after a bitstream change.

Before blaming the design for a board failure, check the last good run's
environment: a run that differs from it in one of these variables, or in the
bitstream's clock, is a different experiment.

## Sticky errors look like a wedge

`STATUS.any_error` is **sticky** and is cleared by `CTRL.clear_stats`, **not**
`soft_reset`. A single failed read latches `rd_error`; every subsequent engine
wait then returns False and looks like a hardware wedge that isn't one. Clear
stats between phases. Note `pumice_master.wait_engine()` waits on **one** engine
(write-then-read is phased); a "wait for both" would hang.

## Known bugs / bounds (July 2026 record)

These were the bounds of the first pumice bring-up in July 2026. They are
kept as a record; none of them limits the current builds, which run 32,000
transactions per cell clean.

| Symptom (July 2026) | Cause / workaround then |
|---------|--------------------|
| Read engine wedged at ~4790 txns | `rd_cmd_cam` ceiling; board runs were kept to `txn ≤ 1024` |
| `row_major` wedged immediately | every burst was a row-miss; fixed before characterization |
| Intermittent 1–11 beat mismatches at scale | clean at `txn ≤ 1024` |
| `col_major` stride overflow | stride 16 KB × txn > 8192 exceeds 128 MB → address alias; the host now keeps every region inside the device |
| `synth_mask_obs` / `lookahead_max_obs` read 0 | init never set `CTRLR_CAP`; advertise capability first |

: Known issues and bounds of the July 2026 bring-up

Current controller defects are tracked in `vault/tracking/` (the
memory-controllers, pumice and granite areas), not here.

## Cannot find the board

The USB-UART re-enumerates across reboots/replugs. `--port auto` (default)
narrows the candidates by the board's USB serial (the board registry; `make
ports` shows the current port), reads `BUILD_ID` on each, and picks the one
answering `0x44445232`. If none responds, confirm the bitstream is flashed
(`make program`) and the FTDI cable is free.

## a7ddrphy is not simulatable

Verilator cannot model OSERDESE2 / ISERDESE2 / IDELAYE2, so sim connects at the
DFI level with `DFISlavePHY` + `MemoryModel`. Read-eye / DQS-gate / pin-LOC
problems are silicon-only. Regenerating the real PHY requires **Python 3.10
only** (migen's CSR-name tracer breaks on 3.11/3.12):

```bash
uv venv --python 3.10 /tmp/litex-venv310 && source /tmp/litex-venv310/bin/activate
uv pip install migen "litex==2024.12" "litedram==2024.12" pyyaml
cd projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf
python3 bin/elaborate_a7ddrphy.py --out rtl-vivado/a7ddrphy/a7ddrphy_generated.v
python3 bin/elaborate_a7ddrphy.py --dump-csr-map      # CSR offsets for firmware
```

## debug_sram trace ring is disabled on this build

`DEBUG_SRAM_WORDS` was shrunk 32768 → **512** — the full ring needed ~44 K
distributed-RAM cells (2.4× over the 100T budget) and blocked `place_design`. The
256-KB address *window* is unchanged (accesses > 2 KB alias into the ring); the
ring is effectively unused here. Raise it on a larger device.

## LiteDRAM baseline flow

`flows-litedram-uart` runs on the board; its 75 MHz and 100 MHz sweeps are the
LiteDRAM columns of Chapter 8. Regenerate the core with `make regen` (which
runs `./regen.sh --bios`, needs riscv-gcc): a plain `./regen.sh` builds an empty
BIOS ROM (`--no-compile-software`), so the core never asserts `init_done`. The
host is `host/host_litedram_char.py`, the pumice host with the controller CSR
surface turned into no-ops (`make host-litedram_char ARGS="..."`).
