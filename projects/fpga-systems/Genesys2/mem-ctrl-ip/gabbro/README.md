# gabbro DDR3 on the Genesys 2

The gabbro DDR3 product controller (`gabbro_top_geared`) on the Digilent
Genesys 2's 2 x MT41J256M16 (32-bit DQ, 1 GiB) through the LiteDRAM `k7ddrphy`,
at the 80 MHz controller / 320 MHz CK point its CSR resets are built for.
Status: first silicon 2026-12-03 -- init, host-side k7ddrphy leveling and
data verified on the board (results/), first sequential bandwidth 1209 MB/s
both directions at burst 64 (94.5% of the 128-bit/80 MHz port).

Method lives in the handbook: `vault/handbook/fpga/cmn-infra/` (build flows,
timing closure, UART harness, host stack).

## Layout

| Path | Holds |
|---|---|
| `rtl/gabbro_char_macro.sv` | shared char engines + APB shim + `gabbro_top_geared` |
| `rtl/gabbro_char_harness.sv` | UART path, config bridge, `harness_csr`, macro, DFI alignment stages |
| `build-gabbro/` | board top `gabbro_char_top`, filelists, Vivado tcl, XDCs, Makefile |
| `host/` | `gabbro_device.py` (controller by name + k7ddrphy alignment derivation), `gabbro_char.py` (driver + `smoke()`), `gabbro_leveling.py` + `host_level.py` (PHY leveling), `host_smoke.py` (board CLI), `gabbro_bw.py` (first bandwidth) |
| `results/` | `k7_leveling.json` (the leveled PHY point), `litedram_bios_*.log` (reference calibration), run logs; `csv/` scans and bandwidth |
| `dv/` | the board gate: `gabbro_char_uart_tb_top` + `test_gabbro_char_uart.py` |

## Shared with scoria (by reference, not copied)

Same board, same PHY, same 80 MHz point, so these are scoria's:
`bin/gen_k7ddrphy.py` and its 80 MHz output (`build-scoria/rtl/generated/`,
fetched by `make phy`), `bin/gen_genesys2_ddr3_xdc.py`'s `ddr3_pins.xdc`,
`rtl/dfi_flat_to_k7ddrphy.sv`, and the generated `bridge_scoria_char_axil`
(controller window 0x0, `harness_csr` 0x10000, chargen 0xA0000; gabbro's CSR is
on the slave named `scoria_apb`).

## Board point (derived in `host/gabbro_device.py`)

| Field | Value | Why |
|---|---:|---|
| `DFI_PHASE.rd_phase` / `wr_phase` | 2 / 3 | k7ddrphy rdphase / wrphase at CL6 / CWL5, nphases 4 |
| `PHY_TIMING.t_rddata_en` | 0 | PHY valid = rddata_en + 8, data = READ + 8 |
| `PHY_TIMING.t_phy_wrlat` | 0 | wrdata_en in the WRITE cycle ... |
| harness `WRDATA_LAG` | 1 | ... and data one cycle later (LiteDRAM write_latency 1) |
| harness `DFI_TUNING` | 0 / 0 | cmd_delay / rddata_delay |
| harness `STATIC_ODT` | 1 | ODT high after init, as LiteDRAM (gabbro drives ODT 0) |

## Run

```bash
source $REPO_ROOT/env_python
make sim                 # the gate -- must pass before anyone programs a board
make phy && make bitstream
python3 host/host_level.py --port /dev/ttyUSBn    # level the PHY -> results/k7_leveling.json
python3 host/host_smoke.py --port /dev/ttyUSBn --level-json results/k7_leveling.json --rows 8
python3 host/gabbro_bw.py  --port /dev/ttyUSBn
```

Leveled point (2026-12-03, 80 MHz): cdly 25, write bitslip b06, read bitslip
b02 on all four lanes, read taps 16/17/19/19 (eyes 17-18 taps), wdly_dq 4.
The PHY's knobs survive the harness soft reset but not a reprogram: re-level
or pass --level-json after every `make program`.

The sim has no PHY: IDELAY taps, read bitslip and write leveling (what
LiteDRAM's BIOS does at boot) are not gated and must be done on the board
through `harness_csr`'s PHY CSR window before reads mean anything.
