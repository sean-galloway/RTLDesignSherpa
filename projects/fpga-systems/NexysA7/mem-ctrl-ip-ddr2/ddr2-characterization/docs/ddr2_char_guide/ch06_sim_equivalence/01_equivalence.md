# Simulation / Silicon Equivalence

This project follows the shared UART-characterization methodology
(`bin/TBClasses/harness/`): **one authored-once host program runs byte-for-byte
identically on the FPGA and in a cocotb simulation.** The equivalence boundary is
the ASCII `W/R` byte stream on the UART wire; only the bottom `ByteChannel`
differs — `SerialChannel` (pyserial) on the board vs `CocotbUartChannel` on the
DUT pins in sim.

## Testbenches

| tb_top | Wraps | Drives cfg via |
|--------|-------|----------------|
| `ddr2_char_uart_tb_top.sv` | the **full** `ddr2_char_harness` (real UART bridge + harness_csr + 1→N bridge + engines + pumice) | the real UART pins (cocotb `UARTMaster`/`Monitor`) |
| `granite_char_uart_tb_top.sv` | the same harness around granite | the real UART pins |
| `litedram_char_uart_tb_top.sv` | the LiteDRAM flow's harness | the real UART pins |
| `ddr2_char_macro_tb_top.sv` | the inner `ddr2_char_macro` | direct ports + an APB BFM |

: Simulation testbenches

The tb tops are in `ddr2_char_framework/dv/tb/` and their tests in
`ddr2_char_framework/dv/tests/`. The UART tb is the equivalence vehicle: it exposes real UART pins so the sim
consumes the identical byte stream the host sends to silicon. The DFI side is
wired to internal `phy_dfi_*` nets so the framework's `DFISlavePHY` + `MemoryModel`
loopback auto-binds by prefix. **There is no a7ddrphy in sim** — it reproduces
the digital DFI handshake, not the analog eye.

## How the same program runs in sim

`test_ddr2_char_uart.py` (and `test_granite_char_uart.py`) bring the sim up
through the shared `UartSimHarness` (`bin/TBClasses/harness/harness.py`:
clock, reset, the traced UART channel), build the `DFISlavePHY` +
`MemoryModel` backend, then:

```python
r = await bridge(prog)()   # prog is an UNMODIFIED host routine (pumice_master / pumice_char)
```

`bridge` (from `cocotb._bridge`) is the cocotb 2.x replacement for the old
`cocotb.external`: the synchronous host program runs in a worker thread, and
its UART reads and writes step the sim through a `CocotbUartChannel`
(`bin/TBClasses/harness/cocotb_axil_bridge.py`). The baud is raised for sim
(`CLKS_PER_BIT = 4` by default, `TEST_CLKS_PER_BIT` overrides) — bit-timing
only, the byte stream is unchanged. `make sim` in a build directory runs the
whole-harness test file.

## Match the board's exact DFI config

`GEAR_RATIO = log2(DFI_RATE)` and **must** match the compile-time `DFI_RATE` or
reads corrupt. The test threads `TEST_DFI_RATE` / `TEST_GEAR_RATIO` /
`TEST_DRAM_BEAT_BYTES` into both the SV `parameters={...}` and the host via
`drv.set_dfi_phase(...)`. The board is built at `DFI_RATE = 2` (DFI 1:2), AXI
64-bit, a 32-bit DRAM beat on the x16 device, BL4 (`build-perf/rtl/ddr2_char_top.sv`;
the harness reports it in `BUILD_CONFIG` / `BUILD_DATA_CFG`). The test's
default is rate 2 with a 64-bit beat, which is not the board: a sim at the
wrong geometry can **pass while the board fails**, because it skips the very
paths that break. The `..._rate2_x16` and `..._rate2_beat32_x16` variants
(for example `test_ddr2_char_uart_smoke_rate2_x16`,
`test_ddr2_char_uart_pagehit_rate2_x16`) run the board's real geometry. The
older `..._rate4_x16` variants model the 1:4 build that silicon disproved
(the PHY's DFI exposes four phases but only two carry live data).

## What the sim can and cannot reproduce

- **CAN:** everything digital — the controller/engines, the bridge RTL,
  DFI-level handshakes, register logic. This is where it earns its keep.
- **CANNOT:** analog PHY behavior. Xilinx SERDES/IDELAY in a7ddrphy do not
  simulate, so read-eye / DQS-gate / pin-LOC problems are silicon-only.
