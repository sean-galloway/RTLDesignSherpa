<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/sean-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/sean-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

# DDR2/LPDDR2 Characterization — Project Guide

**Version:** 1.01
**Date:** 2026-12-20
**Purpose:** Operator / developer guide for the Nexys A7 `ddr2-characterization`
project — how it works, how to build/simulate/program/run it, the harness
CSR configuration, and what the board actually measured. The controllers
under test (granite, pumice, and LiteDRAM as the yardstick) are separate IP
and are treated here as black boxes.

---

## Document Organization

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 1: Overview

- [What It Characterizes and the Flows](ch01_overview/01_overview.md)

### Chapter 2: How It Works

- [Architecture: Spine, Bridge, Engines, DFI](ch02_how_it_works/01_architecture.md)

### Chapter 3: Test Methodology

- [What Is Tested and How](ch03_methodology/01_methodology.md)

### Chapter 4: Build and Run

- [Make Targets and the Host Programs](ch04_build_and_run/01_build_and_run.md)

### Chapter 5: Harness CSR Configuration

- [Address Map, Register Map and Generator Config](ch05_harness_csr/01_register_map.md)
- [UART/AXI4-Lite Address Map (LiteDRAM flow)](ch05_harness_csr/02_address_map.md)

### Chapter 6: Simulation / Silicon Equivalence

- [One Program, Two Targets](ch06_sim_equivalence/01_equivalence.md)

### Chapter 7: Troubleshooting

- [Known State and Common Issues](ch07_troubleshooting/01_troubleshooting.md)

### Chapter 8: Measured Results

- [Board Results: the Three-Way Comparison and the September 2026 Record](ch08_results/01_results.md)

---

## Quick Reference

### Builds

Paths are relative to `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/`.

| Build | Controller (DUT) | Purpose |
|------|------------------|---------|
| `targets/granite/` | granite DDR2 (black box) + a7ddrphy | The product controller, 75 and 100 MHz SKUs |
| `build-perf/` | pumice DDR2 (black box) + a7ddrphy | The research controller; also home of the host programs |
| `ddr2-characterization/flows-litedram-uart/` | LiteDRAM `litedram_core` | Apples-to-apples baseline, same engines/host |
| `ddr2_char_framework/` | — | Shared harness RTL + cocotb DV |

### Bring-up sequence (run in the build directory)

| Step | Command |
|------|---------|
| Build bitstream | `make bitstream` |
| Program + smoke (init, write_read) | `make smoke` |
| Full-device memtest | `make seq-memtest` |
| One comparison profile | from `mem-ctrl-ip-ddr2/`: `python3 bin/run_smoke.py --sequences init char --profile every --txn-scale 4000 --char-csv out.csv` (add `--controller granite` for granite; Chapter 4) |
| Sim (no board) | `make sim` |
| Every target | `make help` |

---

**Last Updated:** 2026-12-20
**Maintained By:** RTL Design Sherpa Project
