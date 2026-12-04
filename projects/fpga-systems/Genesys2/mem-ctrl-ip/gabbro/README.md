# gabbro DDR3 on the Genesys 2

The gabbro DDR3 product controller (`gabbro_top_geared`) on the Digilent
Genesys 2's 2 x MT41J256M16 (32-bit DQ, 1 GiB) through the LiteDRAM `k7ddrphy`.
Board point: 100 MHz controller / 400 MHz CK (DDR3-800, CL6 / CWL5), the
build default since 2026-12-03 (`SYS_CLK_HZ=80000000` still builds the 80 MHz /
320 MHz first-silicon point). gabbro's CSR resets are derived at 100 MHz and
are also safe at 80.

Host port: 256-bit AXI (since 2026-12-03 evening; 128 before), the DFI word
(32-bit DQ x 2 edges x 4 phases): one AXI beat = one DFI word = one DRAM BL8
burst, as on granite's Nexys board (one 8-byte beat = one DFI word).
`gabbro_top_geared` generate-bypasses its width converters at this width, so
same-ID reads are no longer held to one burst in flight by
`axi4_dwidth_converter_rd`. Port peak 3200 MB/s at 100 MHz. The build carries
`mc_axi4_narrow_pack` (`NARROW_EN = 1` in the harness): granite's half-burst
profiles move 16-byte halves of the 32-byte burst as narrow (AxSIZE 4) beats.
The host reads the beat from `BUILD_DATA_CFG.axi_data_width`, so its programs
follow the bitstream (CSVs from a 128-bit bitstream compare with
`compare_gabbro_granite.py --gabbro-beat 16`).

Status: first silicon 2026-12-03 at 80 MHz -- init, host-side k7ddrphy
leveling and data verified on the board (results/), first sequential bandwidth
1209 MB/s both directions at burst 64 (94.5% of the 128-bit/80 MHz port). The
100 MHz 256-bit bitstream (`gabbro_ddr3_100mhz_w256_2026-12-03.bit`, also
`gabbro_ddr3.bit`) closes timing and passes the sim gate; not yet run on the
board. `gabbro_ddr3_100mhz_2026-12-03.bit` is the 128-bit predecessor.

Method lives in the handbook: `vault/handbook/fpga/cmn-infra/` (build flows,
timing closure, UART harness, host stack).

## Layout

| Path | Holds |
|---|---|
| `rtl/gabbro_char_macro.sv` | shared char engines + APB shim + `gabbro_top_geared` |
| `rtl/gabbro_char_harness.sv` | UART path, config bridge, `harness_csr`, macro, DFI alignment stages |
| `build-gabbro/` | board top `gabbro_char_top`, filelists, Vivado tcl, XDCs, Makefile |
| `host/` | `gabbro_device.py` (controller by name + k7ddrphy alignment derivation), `gabbro_char.py` (driver + `smoke()`), `gabbro_leveling.py` + `host_level.py` (PHY leveling), `host_smoke.py` (board CLI), `gabbro_bw.py` (first bandwidth), `gabbro_char_profiles.py` (granite's `pumice_char` profiles on gabbro) |
| `results/` | `k7_leveling.json` (the leveled PHY point), `litedram_bios_*.log` (reference calibration), run logs; `csv/` scans and bandwidth |
| `dv/` | the board gate: `gabbro_char_uart_tb_top` + `test_gabbro_char_uart.py` |

## Shared with scoria (by reference, not copied)

Same board, same PHY generator, so these are scoria's:
`bin/gen_k7ddrphy.py` (gabbro runs it into its OWN
`build-gabbro/rtl/generated/k7ddrphy_<MHz>mhz/`, gitignored, one directory per
`SYS_CLK_HZ`; scoria's 80 MHz output is never read or written), `bin/gen_genesys2_ddr3_xdc.py`'s `ddr3_pins.xdc`,
`rtl/dfi_flat_to_k7ddrphy.sv`, and the generated `bridge_scoria_char_axil`
(controller window 0x0, `harness_csr` 0x10000, chargen 0xA0000; gabbro's CSR is
on the slave named `scoria_apb`).

## Board point (derived in `host/gabbro_device.py`)

| Field | Value | Why |
|---|---:|---|
| `DFI_PHASE.rd_phase` / `wr_phase` | 2 / 3 | k7ddrphy rdphase / wrphase at CL6 / CWL5, nphases 4 |
| `PHY_TIMING.t_rddata_en` | 0 | PHY valid = rddata_en + 8, data = READ + 8 |
| `PHY_TIMING.t_phy_wrlat` | 0 | wrdata_en in the WRITE cycle ... |
| `PHY_TIMING.t_phy_wrdata` | 1 | ... and data one cycle later (DFI 3.1 tphy_wrdata = LiteDRAM write_latency 1); reset 0, the host programs it |
| `PHY_TIMING.odt_static` | 1 (reset) | gabbro drives DFI ODT high on every rank once init is done, low through init / restart (LiteDRAM's static ODT) |
| harness `DFI_TUNING` | 0 / 0 | cmd_delay / rddata_delay |

The same values hold at 80 and 100 MHz (CL6 / CWL5 both). The harness's
`WRDATA_LAG` and `STATIC_ODT` parameters were retired 2026-12-03: both are
controller CSRs now. The JEDEC timing resets are the 100 MHz point (tREFI
reset 624, the 80 MHz count, so it is safe at both; a host that derives
the timings from `BUILD_CLK_HZ` writes 780 at 100 MHz).

## Run

```bash
source $REPO_ROOT/env_python
make sim                 # the gate -- must pass before anyone programs a board
make phy LITEX_PYTHONPATH=<dir with litex_boards> && make bitstream   # 100 MHz
SYS_CLK_HZ=80000000 make phy bitstream                                  # 80 MHz
python3 host/host_level.py --port /dev/ttyUSBn    # level the PHY -> results/k7_leveling.json
python3 host/host_smoke.py --port /dev/ttyUSBn --level-json results/k7_leveling.json --rows 8
python3 host/gabbro_bw.py  --port /dev/ttyUSBn
python3 host/gabbro_char_profiles.py --port /dev/ttyUSBn --profile granite --txn-scale 4000
python3 results/compare_gabbro_granite.py --gabbro-tag sku100 --gabbro-date <date>
```

Leveled point (2026-12-03, 80 MHz): cdly 25, write bitslip b06, read bitslip
b02 on all four lanes, read taps 16/17/19/19 (eyes 17-18 taps), wdly_dq 4.
At 100 MHz the CK period is 2.5 ns (the 100 MHz PHY's half_sys8x_taps reset
is 8, not 10): re-level, do not reuse the 80 MHz json.
The PHY's knobs survive the harness soft reset but not a reprogram: re-level
or pass --level-json after every `make program`.

The sim has no PHY: IDELAY taps, read bitslip and write leveling (what
LiteDRAM's BIOS does at boot) are not gated and must be done on the board
through `harness_csr`'s PHY CSR window before reads mean anything.
