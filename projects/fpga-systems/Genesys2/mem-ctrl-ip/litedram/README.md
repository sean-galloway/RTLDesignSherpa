# LiteDRAM DDR3 yardstick on the Genesys 2

LiteDRAM's DDR3 core behind gabbro's characterization engines, so gabbro's
board numbers have a denominator taken on the same board, the same pins, the
same engines, the same host program and the same profiles. The CSVs compare
cell for cell with gabbro's (`../gabbro/results/csv/char_gabbro_*`).

Board point: gabbro's. 100 MHz controller (LiteDRAM sys = user_clk), 1:4,
400 MHz CK, DDR3-800, CL6 / CWL5, 2 x MT41J256M16 on a 32-bit DQ (1 GiB),
LiteDRAM's own k7ddrphy, levelled by its BIOS at boot.

Host port: one 256-bit AXI user port (id 8). 256 bits is LiteDRAM's native
port on this board (32-bit DQ x 2 edges x 4 phases), so the crossbar has no
width converter and one beat = one native word = one BL8 burst, as on
gabbro's 256-bit build. Port peak 32 B x 100 MHz = 3200 MB/s, the same as
gabbro's.

Method lives in the handbook: `vault/handbook/fpga/cmn-infra/` (build flows,
timing closure, UART harness, board handling).

## Layout

| Path | Holds |
|---|---|
| `rtl/litedram_ddr3_char_harness.sv` | gabbro_char_harness minus gabbro: UART path, gabbro's 1x4 bridge (by reference), `harness_csr`, `char_engine_block`, the timer; engines out on `m_axi_*` |
| `build-litedram-char/litedram_genesys2_ddr3_char.yml` | the LiteDRAM core config (scoria/build-litedram's with a 256-bit port) |
| `build-litedram-char/regen.sh` | generates the board core, the sim core (both with the BIOS) and the lint blackbox into `gen/`, `rtl/generated/` (gitignored) |
| `build-litedram-char/rtl/litedram_ddr3_char_top.sv` | board top: core + harness on `user_clk` |
| `build-litedram-char/fpga/` | Vivado tcl, XDCs (DDR3 pins: scoria's generated `ddr3_pins.xdc` by reference), reports, bitstreams |
| `host/litedram_char.py` | `LiteDramCharDriver` (gabbro's driver, controller calls as no-ops), `bring_up`, `smoke` |
| `host/host_litedram_char_profiles.py` | board CLI: `--smoke` or gabbro's profiles through `gabbro_char_profiles.run_profiles` |
| `dv/` | the sim gate: the harness on LiteX's sim core (SDRAMPHYModel), the host program over the cocotb UART |
| `results/` | logs, `csv/`, `compare_gabbro_litedram.py` and its markdown |

## Address map and identity

gabbro's bridge, so gabbro's map: controller window 0x0 (terminated here:
PREADY 1, reads 0), `harness_csr` 0x10000, `obs_apb` 0x90000 (terminated),
chargen 0xA0000. `BUILD_ID` reads `"LDR3"` (0x4C445233); gabbro's is
`"DDR3"`. `STATUS.init_done` / `init_fail` are the core's `init_done` /
`init_error`.

## What LiteDRAM does not have

- No controller CSRs. Every gabbro config (`defaults`, `open_page`,
  `close_page`, `bank_interleave`) runs LiteDRAM as generated, so its rows
  under those names are repeats of one measurement. LiteDRAM's map is
  ROW_BANK_COL (bank at byte address bit 12, gabbro's reset ROW_MAJOR map);
  `bank_interleave` cells are therefore NOT a bank-interleaved LiteDRAM.
- No host leveling: the BIOS levels the PHY at every configuration.
- No user-side reset: `CTRL.soft_reset` resets the engines and the timer only.
- Controller telemetry (ACT / PRE / page counters) reads 0.

## Run

```bash
source $REPO_ROOT/env_python
make regen        # LITEX_VENV / RISCV_BIN override the tool locations
make sim          # the gate: smoke + every + half_burst/windows/concurrent on the sim core
make bitstream
python3 host/host_litedram_char_profiles.py --port /dev/ttyUSBn --smoke --rows 8
python3 host/host_litedram_char_profiles.py --port /dev/ttyUSBn --profile granite --txn-scale 4000
python3 results/compare_gabbro_litedram.py --litedram-date <date> --out results/compare_....md
```

The sim core holds the full 1 GiB model (8 x 4M x 256 bits): a sim process
needs about 1.1 GB of RAM.

## Results (2026-12-06)

Bitstream `build-litedram-char/fpga/bitstream/litedram_ddr3_char_100mhz_2026-12-06.bit`
(core regenerated from the yml that day, LiteX/LiteDRAM 2026.8): WNS +0.757 ns
under the 0.2 ns setup budget (worst path in the shared chargen CSR, not the
core), WHS +0.053 ns. Sim gate (smoke, every, half_burst / windows /
concurrent) passed first. Board: smoke at 0x0 and at 8 addresses across the
1 GiB, 0 mismatches; gabbro's eight profiles at `--txn-scale 4000`, 193
cells, 0 mismatches, 0 not ok (`results/char_litedram_sku100_2026-12-06.log`,
`results/csv/`).

Compare: `results/compare_gabbro_sku100lane_vs_litedram_sku100_2026-12-06.md`
(every config) and `..._defaults_2026-12-06.md`. Read the "By gabbro config"
table: gabbro's `close_page` / `bank_interleave` are other policies against
the same LiteDRAM.

Area (`results/area_breakdown_2026-12-06.txt`, `make tcl-area_breakdown`):
`u_litedram` is 6,671 LUT / 4,978 FF / 27 RAMB36 + 9 RAMB18, of which
VexRiscv 2,342 / 1,278. The flat core is split by migen name: controller
(sdram core + AXI frontend) about 2,400 LUT / 1,613 FF / 8.5 RAMB36-eq; PHY
about 1,150 LUT / 1,263 FF; the rest is BIOS ROM / SRAM, the CPU's L2 cache,
UART, CSR bus.
