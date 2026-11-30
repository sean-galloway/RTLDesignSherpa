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


# MERLIN-RV32I Micro-Architecture Specification Index

**Version:** 0.1
**Date:** 2026-11-29
**Purpose:** Block-level micro-architecture specification for the merlin-rv32i 5-stage pipelined RV32I core: the stages and pipeline registers, forwarding, the two interlocks, branch and flush, memory and mem_wait, halt and RVFI

---

## Document Organization

**Note:** All chapters linked below for automated document generation.

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 1: Overview

- [Design Philosophy and Machine Organization](ch01_overview/01_overview.md)

### Chapter 2: Functional Blocks

- [merlin_core (top)](ch02_blocks/01_merlin_core.md)
- [rv32i_decode (shared)](ch02_blocks/02_rv32i_decode.md)
- [rv32i_imm_gen (shared)](ch02_blocks/03_rv32i_imm_gen.md)
- [rv32i_alu (shared)](ch02_blocks/04_rv32i_alu.md)
- [kestrel_regfile](ch02_blocks/05_kestrel_regfile.md)
- [Pipeline Registers](ch02_blocks/06_pipeline_registers.md)
- [merlin_hazard](ch02_blocks/07_merlin_hazard.md)

### Chapter 3: Internal Interfaces

- [Package Types and Top-Level Wiring](ch03_interfaces/01_package_and_wiring.md)

### Chapter 4: Micro-Architecture Behavior

- [The Pipelined Cycle](ch04_behavior/01_pipeline_cycle.md)
- [Forwarding](ch04_behavior/02_hazard_forwarding.md)
- [Branch Resolution and Flush](ch04_behavior/03_branch_flush.md)
- [Interlocks](ch04_behavior/04_load_use_interlock.md)
- [Memory Access and mem_wait](ch04_behavior/05_memory_and_mem_wait.md)
- [Halt](ch04_behavior/06_halt.md)
- [RVFI Aggregation](ch04_behavior/07_rvfi_aggregation.md)

### Chapter 5: Verification

- [Verification](ch05_verification/01_verification_hooks.md)

### Chapter 6: Configuration

- [Parameters, Defines and Filelists](ch06_configuration/01_configuration.md)

---

## Related Documentation

Paths, not links: the book build expands every link in this index into the PDF.

- MERLIN HAS - `projects/components/riscv-ip/merlin-rv32i/docs/merlin_has/merlin_has_index.md`
- MERLIN PRD - `projects/components/riscv-ip/merlin-rv32i/PRD.md`
- common-rv32i MAS (the shared blocks) - `projects/components/riscv-ip/common-rv32i/docs/common_rv32i_mas/`
- KESTREL MAS (the single-cycle predecessor) - `projects/components/riscv-ip/kestrel-rv32i/docs/kestrel_mas/kestrel_mas_index.md`
- PEREGRINE MAS (merlin's pipeline extended) - `projects/components/riscv-ip/peregrine-rv32im/docs/peregrine_mas/peregrine_mas_index.md`
- Signal contracts - `projects/components/riscv-ip/merlin-rv32i/docs/merlin_signal_contracts.xlsx`
- riscv-formal RVFI - `vendor/riscv-formal/docs/rvfi.md`

---

**Last Updated:** 2026-11-29
**Maintained By:** RTL Design Sherpa Project
