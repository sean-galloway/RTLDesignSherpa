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

# COMMON-RV32I Shared Blocks Micro-Architecture Specification Index

**Version:** 0.1
**Date:** 2026-11-29
**Purpose:** Block-level micro-architecture specification of the RV32 blocks the riscv-ip cores share: the ISA package, decoder, immediate generator and ALU every core uses, and the machine-mode CSR file, M unit, branch predictor, instruction cache, CLINT, uncached AXI4 port and AXI4 arbiter that peregrine built and gyrfalcon reuses. The core books link here instead of restating these blocks.

---

## Document Organization

**Note:** All chapters linked below for automated document generation.

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 1: Overview

- [The Shared Blocks and Their Consumers](ch01_overview/01_overview.md)

### Chapter 2: Blocks

- [rv32i_pkg](ch02_blocks/01_rv32i_pkg.md)
- [rv32i_decode](ch02_blocks/02_rv32i_decode.md)
- [rv32i_imm_gen](ch02_blocks/03_rv32i_imm_gen.md)
- [rv32i_alu](ch02_blocks/04_rv32i_alu.md)
- [rv32_csr_pkg](ch02_blocks/05_rv32_csr_pkg.md)
- [rv32_csr](ch02_blocks/06_rv32_csr.md)
- [rv32_mdu](ch02_blocks/07_rv32_mdu.md)
- [rv32_bpred](ch02_blocks/08_rv32_bpred.md)
- [rv32_icache](ch02_blocks/09_rv32_icache.md)
- [rv32_clint](ch02_blocks/10_rv32_clint.md)
- [rv32_uc_axi](ch02_blocks/11_rv32_uc_axi.md)
- [rv32_axi4_arb](ch02_blocks/12_rv32_axi4_arb.md)

### Chapter 3: Verification

- [Where Each Block Is Verified](ch03_verification/01_verification.md)

---

## Related Documentation

- **common-rv32i README** (`../../README.md`) - Area overview, filelists, history
- **Signal contracts workbook generator** (`../gen_common_rv32i_contracts_kmaps.py`) - Emits `common_rv32i_signal_contracts.xlsx`: the contract sheets per block interface and the decision tables cited in chapter 2
- **KESTREL MAS** (`../../../kestrel-rv32i/docs/kestrel_mas/kestrel_mas_index.md`) - The single-cycle core, reference consumer of decode, immediate and ALU
- **PEREGRINE MAS** (`../../../peregrine-rv32im/docs/peregrine_mas/peregrine_mas_index.md`) - The pipelined RV32IM core and its D side, where the `rv32_*` blocks were built
- **RISC-V Falcon Suite README** (`../../../README.md`) - Suite overview and rung ladder

---

**Last Updated:** 2026-11-29
**Maintained By:** RTL Design Sherpa Project
