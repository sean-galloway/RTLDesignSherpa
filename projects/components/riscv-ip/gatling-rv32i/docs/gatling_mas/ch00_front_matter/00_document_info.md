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


# Document Information

## GATLING-RV32I Micro-Architecture Specification

**Document Number:** GATLING-MAS-001
**Version:** 0.1
**Status:** Draft
**Classification:** Open Source - MIT License

---

## Document Purpose

This Micro-Architecture Specification (MAS) describes how gatling, the `NUM_HARTS`-context barrel RV32I (four by default), is built: the rotation that interleaves the hardware contexts through one F/D/X/W datapath, the context register files, the block-RAM memory system with one bank per context, per-context halts and run control, the Xcell unit and the tetrad that wires it to its cells, and how the design is verified. It is written for implementers and maintainers of the RTL and for reviewers checking it against the PRD.

The ISA and halt contract are kestrel's, and gatling uses the common-rv32i decode, immediate generator, ALU and ISA package that kestrel also instantiates, unchanged. Chapter 2 states how gatling instantiates and wires them; their internals are in the common-rv32i MAS [REF-2] and are not repeated here. The external contract is the companion GATLING HAS.

**Companion Documents:**
- GATLING-RV32I Hardware Architecture Specification (HAS)
- The Barrel Model (`docs/barrel_model/barrel_model.md`) - why four contexts
- common-rv32i MAS - the shared decode, immediate, ALU and package blocks

---

## References

| ID | Document | Description |
|----|----------|-------------|
| [REF-1] | GATLING PRD v0.3 (`PRD.md`) | Requirements and Micro Architect decisions |
| [REF-2] | common-rv32i MAS (`../common-rv32i/docs/common_rv32i_mas/`) | `rv32i_pkg`, `rv32i_decode`, `rv32i_imm_gen`, `rv32i_alu`: the blocks gatling instantiates |
| [REF-3] | RISC-V Instruction Set Manual, Volume I (`projects/components/riscv-ip/references/riscv-spec.pdf`) | ISA authority |
| [REF-4] | riscv-formal `rvfi.md` (`vendor/riscv-formal/docs/rvfi.md`) | RVFI retire-channel semantics |
| [REF-5] | GATLING HAS (`docs/gatling_has/`) | The external contract this MAS implements (companion) |
| [REF-6] | The Barrel Model (`docs/barrel_model/barrel_model.md`) | Why four contexts, with the kestrel-against-gatling measurement |
| [REF-7] | RISC-V Instruction Set Manual, Volume II: Privileged Architecture (same PDF as [REF-3]) | The CSRs the stub stands in for; cited as "priv §N" |
| [REF-8] | J. L. Hennessy and D. A. Patterson, *Computer Architecture: A Quantitative Approach*, 6th ed., Morgan Kaufmann, 2019 | Fine-grained multithreading, §3.11; pipeline hazards, Appendix C; the lineage from the CDC 6600 I/O processors through HEP, Tera and Niagara, Appendix M.5; cited as "H&P6 §N" |
| [REF-9] | D. A. Patterson and J. L. Hennessy, *Computer Organization and Design, RISC-V Edition*, 2nd ed., Morgan Kaufmann, 2021 | Data and control hazards, §4.8-4.9; hardware multithreading, §6.4; cited as "P&H §N" |
| [REF-10] | S. L. Harris and D. M. Harris, *Digital Design and Computer Architecture, RISC-V Edition*, Morgan Kaufmann, 2022 | Multithreading as replicated architectural state, §7.7.7; cited as "H&H §N" |
| [REF-11] | Microarchitecture reading list (`projects/components/riscv-ip/references/microarchitecture-papers.md`), entries 16-20 | The barrel's primary sources: Thornton (CDC 6600), Smith and Jordan (HEP), Alverson et al. (Tera), Kongetira et al. (Niagara); cited as "(papers, entry N)" |
| [REF-12] | gatling signal-contracts workbook (`docs/gatling_signal_contracts.xlsx`, generator `docs/gen_gatling_contracts_kmaps.py`) | Port contracts and the computed decision tables cited from chapters 2 and 4 |
| [REF-13] | alu-infer and cell documentation (`projects/components/compute-eng-ip/alu-infer/`, `.../cell/`) | The ALU and memories the Xcell unit drives |

: Reference Documents

---

## Terminology

| Term | Definition |
|------|------------|
| Context (hart) | One of `NUM_HARTS` hardware threads (four by default): a PC, a register file, a halt state and a run bit |
| Rotation | The counter (0..NUM_HARTS-1) that names the context in F; D, X and W hold the three before it |
| Window | `NUM_HARTS` cycles: the interval between two instructions of one context |
| Stall | An Xcell instruction answered `xc_ok = 0`: it does not retire and is fetched again in its context's next slot |
| Stager | The Xcell unit's per-context issue stager: the one or two input-memory reads and captures between a `POP x0` and the ALU |
| Context-lock | A halt that stops only its own context |
| Beat | One retired instruction on the RVFI port (tagged with its context) |

: Terminology and Definitions

---

## Revision History

| Version | Date | Author | Description |
|---------|------|--------|-------------|
| 0.1 | 2026-10-22 | seang | Initial MAS: the RV32I barrel as built (gatling_core, gatling_regfile, gatling_mem_bram); `NUM_HARTS` a parameter (default 4, at least the pipeline depth, capped at 16 by the memory system); the decode / immediate-generator / ALU blocks and ISA package shared from `riscv-ip/common-rv32i`; the CSR-stub cell; the figures (datapath, regfile and mem_bram block diagrams, the rotation grid, Waveform 4.1) and the references. Four harts on the Nexys A7. Xcell (2026-11-26): the `xc_*` port and interlock stall in `gatling_core` behind `XCELL_EN`, `gatling_xcell`, `gatling_tetrad`, and their tests. Synced to the RTL (2026-11-29): the PC file in distributed RAM (TASK-004), the interlock liveness proof and the tetrad on the board (TASK-005), the common-rv32i blocks referenced to the common-rv32i MAS, and the signal-contracts workbook. |

: Document Revision History

---

**Last Updated:** 2026-11-29
