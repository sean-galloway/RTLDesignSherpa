# Document Information

This is the operator / developer guide for the Nexys A7 **DDR2/LPDDR2
Characterization** project (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization`). It
explains what the project characterizes, how the harness works, how to build /
simulate / program / run it, how the harness CSR is configured, and what the
board measured (Chapter 8, added at v0.95).

The memory controllers under test — **granite** and **pumice**, with LiteDRAM
as the yardstick — are separate IP
(`projects/components/mem-ctrl-ip/perf-efficient-ip/granite-ddr2-lpddr2`,
`projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2`). This guide
treats each as a **black box** driven by the characterization harness; it does
not document the controllers' internals. Paths in this guide are relative to
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/` unless they start at the
repository root (`projects/`, `bin/TBClasses/`).

---

## References

| Source | Title |
|--------|-------|
| RTL Design Sherpa | `ddr2-characterization/char_results/compare_three_way_2026-12-22.md` (the current three-way comparison behind Chapter 8; PDF `docs/LiteDRAM_granite_pumice_Comparison_2026-12-22.pdf`) |
| RTL Design Sherpa | `ddr2-characterization/char_results/csv/` (the raw per-cell board CSVs) |
| RTL Design Sherpa | `build-perf/host/cell_tuning.py` (granite's per-cell direction-register table) |
| RTL Design Sherpa | `build-perf/host/ADDRESS_MAP.md` (bridge + CSR map) |
| RTL Design Sherpa | `build-perf/bin/README_a7ddrphy.md` (PHY regen) |
| RTL Design Sherpa | `ddr2-characterization/flows-litedram-uart/README.md` (baseline flow) |
| RTL Design Sherpa | `bin/TBClasses/harness/` (repo root; shared UART-char collateral) |
| RTL Design Sherpa | `ddr2-characterization/docs/DDR2_BANDWIDTH_MEASUREMENT.md` (what "bandwidth" means here) |
| RTL Design Sherpa | `build-perf/reports/` (the raw records behind the September 2026 record in Chapter 8) |
| Micron | `MT47H64M16HR-25E` DDR2 SDRAM datasheet |
| ARM | AMBA AXI4 / AXI4-Lite / APB Protocol Specifications |

: Reference documents

---

## Terminology

**DFI**

DDR PHY Interface. The command/data protocol between the memory controller and
the PHY. Here the controller emits a phase-packed flat DFI v2.1 bus at
DFI 1:2.

**a7ddrphy**

LiteDRAM's Artix-7 DDR2 PHY (4:1 serdes, 800 Mbps). Uses Xilinx
OSERDESE2/ISERDESE2/IDELAYE2 and therefore does **not** simulate in Verilator.

**GEAR / DFI_RATE**

The DFI phase count. `GEAR_RATIO = log2(DFI_RATE)`. Must match between the RTL
build and the sim model or reads corrupt.

**Engine**

A master-side AXI4 traffic generator: a write engine emits an LFSR data
pattern; a read engine re-reads and CRC-checks it. The board builds carry 4
of each, configured in `chargen_regs` and launched together by `GO`.

**Per-cell tuning**

For granite only, the host programs a cell's best direction-register setting
from `cell_tuning.py` before running it; the controller's reset value is
unchanged. `TEST_CELL_TUNE=0` turns it off.

**Leveling**

Firmware-driven a7ddrphy read/write training over the PHY-CSR passthrough
window; there is no hardware leveling FSM.

---

## Abbreviations

| Abbreviation | Meaning |
|------------------|------------------------------------------------------------|
| AMBA | ARM Advanced Microcontroller Bus Architecture (the AXI and APB family) |
| APB | AMBA Advanced Peripheral Bus |
| AR / AW / R / W / B | AXI read-address, write-address, read-data, write-data and write-response channels |
| ASAP7 | The 7 nm predictive process design kit, used for the standard-cell area figures |
| AXI4 | AMBA Advanced eXtensible Interface, version 4 |
| AXIL | AXI4-Lite: single-beat register-access AXI |
| AxLEN | AXI burst length field (beats minus one); not the DRAM burst length |
| BANK_PICK | The shared scheduler: picks among the banks' head requests each cycle |
| BFM | Bus functional model: a testbench driver or monitor for one protocol |
| BL4 | DRAM burst length 4 (four data words per column command) |
| BUG / ISSUE / MC | Tracker item prefixes: a defect, an open question, a memory-controllers task |
| CAM | Content-addressable memory: a store searched by key in one clock |
| CLI | Command-line interface |
| CPU | Central processing unit |
| CRC | Cyclic redundancy check (CRC-32 here): the read-back integrity check |
| CSR | Control and status register |
| CSV | Comma-separated values: the raw per-cell board results |
| DDR2 / LPDDR2 | Double data rate SDRAM, second generation / its low-power variant |
| DFI | DDR PHY Interface: the controller-to-PHY protocol |
| DQ / DQS | DRAM data pins / data strobe |
| DRAM / SDRAM | Dynamic RAM / synchronous dynamic RAM |
| DUT | Device under test |
| DV | Design verification |
| FF | Flip-flop (register bit) |
| FPGA | Field-programmable gate array |
| FR-FCFS | First-ready, first-come first-served: row hits first, then oldest first |
| FSM | Finite state machine |
| FTDI | The USB-serial bridge chip on the board |
| ID | AXI transaction identifier |
| ILA | Xilinx Integrated Logic Analyzer (on-chip capture core) |
| IP | A reusable design block (intellectual property) |
| JEDEC | The standards body that publishes the DRAM specifications |
| JSON | JavaScript Object Notation |
| JTAG | The FPGA programming and debug port (IEEE 1149.1) |
| KB / MB / MiB | Kilobytes / megabytes / mebibytes |
| LED | Light-emitting diode |
| LFSR | Linear-feedback shift register: the write pattern generator |
| LOC | Xilinx placement constraint that pins a cell or I/O to a site |
| LUT / LUTRAM | FPGA lookup table / LUTs used as distributed memory |
| MB/s | Megabytes per second (10^6 bytes) |
| MHz | Megahertz: the controller clock |
| MMCM | Xilinx mixed-mode clock manager |
| MonBus | The repo's monitor bus: packets from the on-chip observers |
| MT/s | Megatransfers per second |
| ns | Nanosecond |
| OOO | Out of order |
| OSERDESE2 / ISERDESE2 / IDELAYE2 | Xilinx 7-series output serializer / input deserializer / input delay primitives |
| PDF | Portable Document Format |
| PHY | Physical layer: the I/O block that drives the DRAM pins |
| PLL | Phase-locked loop |
| RAM / ROM / SRAM | Random-access / read-only / static random-access memory |
| RAMB18 / RAMB36 | Xilinx 18 Kb / 36 Kb block RAM |
| RD / WR | DRAM Read / Write commands |
| RDL | SystemRDL, the register description language |
| RLAST | AXI last-beat-of-burst flag on the read-data channel |
| RTL | Register-transfer level: the synthesizable SystemVerilog |
| RW / R | Register access: read-write / read-only |
| SERDES | Serializer / deserializer |
| SKU | A named, shipped build configuration of a controller |
| SoC | System on chip |
| SV | SystemVerilog |
| Tcl | The Vivado scripting language of the build flow |
| tREFI | DRAM average refresh interval |
| tRTW | DRAM read-to-write turnaround time |
| UART | Universal asynchronous receiver-transmitter: the host link |
| USB | Universal Serial Bus |
| venv | Python virtual environment |
| XDC | Xilinx design constraints file (pins, clocks, timing exceptions) |

: Abbreviations

---

## Revision History

| Version | Date | Notes |
|---------|------|-------|
| 0.90 | 2026-07-18 | Initial project guide |
| 0.96 | 2026-10-20 | Block diagrams redrawn to the repo element key (v3): class fills, double-bordered registered blocks, green return paths and a generated key under each figure. No technical content changed. |
| 0.97 | 2026-10-20 | Section (h2) headings now open a new page, the pipeline default. No technical content changed. |
| 0.98 | 2026-11-29 | Chapter 8 opens with the current board comparison of LiteDRAM, granite and pumice: every profile at 75 MHz (granite and LiteDRAM also at 100), with controller-only LUT / LUTRAM / FF / block RAM. Section 8.4 records pumice BUG-014's root cause and fix. Chapter 1 lists the granite flow. The title page carries the revision. |
| 0.99 | 2026-11-30 | Chapter 8's comparison carries pumice re-measured with the 16-entry pool and `TIMINGS_RP_AP` (memory-controllers MC-031): four threads 212 / 237 MB/s (was 147 / 185), the mixed window 530 / 280, controller 13,467 LUT. Updated 2026-12-05 at the same revision: pumice fr38 at `--txn-scale 4000` (four threads 289 / 289; the 11-30 212 / 237 was the smaller run, not the controller), the mixed window 282 / 440, controller 13,300 LUT; every reader of a multi-reader cell checked (memory-controllers ISSUE-013), and section 3's per-reader note updated to match. The front matter gained a list of abbreviations. |
| 1.00 | 2026-12-20 | Brought current for review. Chapter 8 opens with the 2026-12-20 comparison: granite on the per-bank FIFO store with the close-page sibling hold and the per-cell host table (`sku75celltune`, `sku100celltune`), pumice `sku75b20`, LiteDRAM; granite 7,982 LUT / 5,715 FF at 75 MHz and 0.995 of pumice over 285 cells. The record-store granite of 12-15 to 12-18 is now a dated history note. Chapters 3 and 4 describe the per-cell tuning (`cell_tuning.py`, `TEST_CELL_TUNE=0`, and the whole-run overrides that disable it), the `chargen_regs` generators and `GO` launch, and the shared `make/fpga_flow.mk` targets and `bin/run_smoke.py` sequence runner in place of the retired `make level` / `simple` / `characterize`. Chapter 5 marks the retired `harness_csr` fields (start bits, CRC and mismatch words, the 0x100 engine block) and adds `chargen_regs`, `RESP_DELAY`, the histogram statistics and the build-identity words; Waveform 5.1 redrawn for `GO`. Chapter 6 gives the board geometry as DFI 1:2 (was 1:4) and the cocotb 2.x `bridge`. Chapter 7's board state and LiteDRAM status brought current; the July 2026 bounds kept as a record. Paths corrected to the `mem-ctrl-ip-ddr2` layout throughout. `title.md`, which still read 0.90 / July 2026, now matches the styles file. The abbreviations gained ASAP7, BANK_PICK, JTAG, MHz, ns, PDF, Tcl, venv and XDC. |
| 1.01 | 2026-12-21 | Chapter 8 gained "Read latency under load": pumice against granite from the 75 MHz board CSVs, why the record store's loaded latency is higher at equal bandwidth, and what to do about it (memory-controllers ISSUE-024). |

: Revision history
