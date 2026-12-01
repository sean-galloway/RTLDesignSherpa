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

# GYRFALCON-RV32IMA Hardware Architecture Specification Index

**Version:** 0.1
**Date:** 2026-11-29
**Purpose:** High-level hardware architecture specification for the gyrfalcon-rv32ima out-of-order RV32IM / RV32IMA core: the whole PRD machine, all six TASK-001 stages built (2026-12-01), each part marked with the stage that built it

---

## Document Organization

**Note:** All chapters linked below for automated document generation.

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 1: Introduction

- [Purpose and Scope](ch01_introduction/01_purpose_and_scope.md)
- [Build Plan and Status](ch01_introduction/02_build_plan.md)

### Chapter 2: System Overview

- [System Overview and Context](ch02_system_overview/01_system_overview.md)

### Chapter 3: Architecture

- [ISA Scope and Flavors](ch03_architecture/01_isa_scope.md)
- [Programmer-Visible Machine State and Traps](ch03_architecture/02_machine_state.md)
- [Out-of-Order Execution Model](ch03_architecture/03_execution_model.md)

### Chapter 4: Interfaces

- [gyrfalcon_core Port Specification](ch04_interfaces/01_core_port_spec.md)
- [Memory Contract](ch04_interfaces/02_memory_contract.md)
- [Trap and Interrupt Behavior](ch04_interfaces/03_trap_and_interrupt_behavior.md)
- [RVFI and Out-of-Order Observation](ch04_interfaces/04_rvfi.md)
- [gyrfalcon_top Port Specification](ch04_interfaces/05_top_port_spec.md)

### Chapter 5: Performance

- [Performance Characteristics](ch05_performance/01_performance.md)

### Chapter 6: Integration

- [Integration Guide](ch06_integration/01_integration.md)

### Chapter 7: Verification

- [Verification Plan and Status](ch07_verification/01_verification.md)

---

## Related Documentation

Paths, not links: the book build pulls every page an index links into the PDF.


- **GYRFALCON MAS** (`../gyrfalcon_mas/gyrfalcon_mas_index.md`) - Micro-Architecture Specification (block-level implementation and plan)
- **GYRFALCON PRD** (`../../PRD.md`) - Requirements and the G1-G22 decision rows
- **common-rv32i MAS** (`../../../common-rv32i/docs/common_rv32i_mas/common_rv32i_mas_index.md`) - The shared blocks gyrfalcon instantiates
- **PEREGRINE HAS** (`../../../peregrine-rv32im/docs/peregrine_has/peregrine_has_index.md`) - The in-order core whose ISA, traps and blocks gyrfalcon keeps

---

**Last Updated:** 2026-11-29
**Maintained By:** RTL Design Sherpa Project
