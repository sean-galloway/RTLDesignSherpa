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

# scoria DDR3 / LPDDR3 Family Controller - Hardware Architecture Specification

**Version:** 0.13
**Date:** 2026-12-05
**Status:** Draft. Rebuilt on the structure of the pumice HAS 1.2 for scoria
TASK-011: scoria as the DDR3 research controller on pumice's common-ip plane
stack, with the DDR3 blocks gabbro already uses. The scoria RTL this book
describes is the TASK-010 rebuild in the working tree (2026-12-05, awaiting the
Micro Architect's review); what TASK-010 did not deliver is stated where it
applies. The four DDR3 modes are **Planned (MC-037 .. MC-040)**.

> **Warning:** every timing CSR is a count of `aclk` cycles, correct only at
> the controller clock it was derived for. A frequency change invalidates the
> whole timing set at once; software must re-derive and reprogram it before
> traffic resumes. Stale values present as data corruption, not errors.

---

## Document Organization

**Note:** All chapters linked below for automated document generation.

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 1: Introduction

- [Purpose and Scope](ch01_introduction/01_purpose.md)
- [Document Conventions](ch01_introduction/02_conventions.md)
- [Definitions](ch01_introduction/03_definitions.md)

### Chapter 2: System Overview

- [Scope and Goals](ch02_overview/01_scope.md)
- [Block Diagram](ch02_overview/02_block_diagram.md)
- [Module Hierarchy](ch02_overview/03_module_hierarchy.md)
- [The Target Design Point](ch02_overview/04_design_point.md)
- [FUB Breakdown](ch02_overview/05_fub_breakdown.md)
- [DDR3 and LPDDR3 Facts](ch02_overview/06_ddr3_protocol.md)

### Chapter 3: Architecture

- [AXI4 Front End and the CAM Store](ch03_architecture/01_axi_frontend.md)
- [Command Scheduler](ch03_architecture/02_scheduler.md)
- [Bank and Global Timers](ch03_architecture/03_bank_timers.md)
- [Refresh Controller](ch03_architecture/04_refresh.md)
- [Init, Mode Registers, ZQ and Power-Down](ch03_architecture/05_init_zq.md)
- [Write Leveling and Read Leveling](ch03_architecture/06_write_leveling.md)
- [DFI 3.1 Command and Data Paths](ch03_architecture/07_dfi_cmd_data.md)
- [The Four DDR3 Modes (MC-037 .. MC-040)](ch03_architecture/08_ddr3_modes.md)

### Chapter 4: Interfaces

- [AXI4 Slave Interface](ch04_interfaces/01_axi4.md)
- [DFI v3.1 Master Interface](ch04_interfaces/02_dfi_v31.md)
- [APB CSR Slave](ch04_interfaces/03_apb_csr.md)

### Chapter 5: Parameters

- [Build-Time vs Runtime](ch05_parameters/01_build_vs_runtime.md)
- [Top-Level Parameter Table](ch05_parameters/02_parameters.md)
- [Runtime Mode CSRs](ch05_parameters/03_config_modes.md)

### Chapter 6: Integration

- [Clocks and Reset](ch06_integration/01_clocks_reset.md)
- [Init Programming Sequence](ch06_integration/02_init_sequences.md)
- [CSR Register Map](ch06_integration/03_csr_map.md)
- [Verification Strategy](ch06_integration/04_verification.md)
- [Open Issues](ch06_integration/05_open_issues.md)
