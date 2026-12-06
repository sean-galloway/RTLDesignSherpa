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


# GATLING-RV32I Hardware Architecture Specification Index

**Version:** 0.1
**Date:** 2026-11-29
**Purpose:** External architecture of gatling, the NUM_HARTS-context barrel RV32I with the Xcell custom unit: what an integrator and a programmer see

---

## Document Organization

**Note:** All chapters linked below for automated document generation.

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 1: Introduction

- [Purpose and Scope](ch01_introduction/01_purpose_and_scope.md)

### Chapter 2: System Overview

- [System Overview](ch02_system_overview/01_system_overview.md)

### Chapter 3: Architecture

- [ISA Scope](ch03_architecture/01_isa_scope.md)
- [Programmer-Visible Machine State](ch03_architecture/02_machine_state.md)
- [Xcell: Talking to the Cell](ch03_architecture/03_xcell.md)
- [Address Map](ch03_architecture/04_address_map.md)

### Chapter 4: Interfaces

- [gatling_core Port Specification](ch04_interfaces/01_core_port_spec.md)
- [gatling_tetrad Port Specification](ch04_interfaces/02_tetrad_port_spec.md)
- [gatling_mem_bram Port Specification](ch04_interfaces/03_mem_bram_port_spec.md)
- [Memory Contract](ch04_interfaces/04_memory_contract.md)
- [Halt and Run Behavior](ch04_interfaces/05_halt_and_run.md)

### Chapter 5: Performance

- [Performance](ch05_performance/01_performance.md)

### Chapter 6: Integration

- [Integration Guide](ch06_integration/01_integration.md)

### Chapter 7: Verification

- [Verification Summary](ch07_verification/01_verification_summary.md)

---

## Related Documentation

- **GATLING MAS** (`../gatling_mas/gatling_mas_index.md`) - Micro-architecture
- **The Barrel Model** (`../barrel_model/barrel_model.md`) - Why four contexts
- **GATLING PRD** (`../../PRD.md`) - Requirements, the Xcell encoding table, Micro Architect decisions
- **common-rv32i MAS** (`../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/02_rv32i_decode.md`) - The shared decode, immediate generator, ALU and ISA package
- **Reading list** (`../../../references/microarchitecture-papers.md`) - The barrel's primary sources (entries 16-20) and the textbook chapters cited

---

**Last Updated:** 2026-11-29
**Maintained By:** RTL Design Sherpa Project
