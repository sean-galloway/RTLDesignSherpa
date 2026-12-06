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

## GATLING-RV32I Hardware Architecture Specification

**Document Number:** GATLING-HAS-001
**Version:** 0.1
**Status:** Draft
**Classification:** Open Source - MIT License

---

## Document Purpose

This Hardware Architecture Specification (HAS) is gatling's external contract: what a program running on a context can rely on, including the Xcell instructions that drive the context's cell; how the core, the tetrad and the board memory system connect to the rest of a system; and how a host loads, runs and observes the contexts on the board. How it is built is the companion GATLING MAS [REF-1].

---

## References

| ID | Document | Description |
|----|----------|-------------|
| [REF-1] | GATLING MAS (`docs/gatling_mas/`) | Micro-Architecture Specification (companion) |
| [REF-2] | GATLING PRD v0.3 (`PRD.md`) | Requirements, the Xcell encoding table and the Micro Architect decisions |
| [REF-3] | The Barrel Model (`docs/barrel_model/barrel_model.md`) | Study chapter: why four contexts, with the kestrel-against-gatling measurement |
| [REF-4] | RISC-V Instruction Set Manual, Volume I: Unprivileged Architecture (`projects/components/riscv-ip/references/riscv-spec.pdf`) | ISA authority; cited by section as "unpriv §N" |
| [REF-5] | RISC-V Instruction Set Manual, Volume II: Privileged Architecture (same PDF) | The CSRs and instructions gatling deliberately departs from; cited as "priv §N" |
| [REF-6] | riscv-formal `rvfi.md` (`vendor/riscv-formal/docs/rvfi.md`) | RVFI retire-channel field semantics |
| [REF-7] | KESTREL HAS (`../kestrel-rv32i/docs/kestrel_has/`) | The ISA contract gatling inherits: halt causes, the CSR stub, FENCE as a no-op |
| [REF-8] | J. L. Hennessy and D. A. Patterson, *Computer Architecture: A Quantitative Approach*, 6th ed., Morgan Kaufmann, 2019 | Fine-grained multithreading, §3.11; the lineage from the CDC 6600 I/O processors through HEP, Tera and Niagara, Appendix M.5; cited as "H&P6 §N" |
| [REF-9] | D. A. Patterson and J. L. Hennessy, *Computer Organization and Design, RISC-V Edition*, 2nd ed., Morgan Kaufmann, 2021 | Pipeline hazards, §4.8-4.9; hardware multithreading, §6.4; cited as "P&H §N" |
| [REF-10] | S. L. Harris and D. M. Harris, *Digital Design and Computer Architecture, RISC-V Edition*, Morgan Kaufmann, 2022 | Multithreading as replicated architectural state, §7.7.7; cited as "H&H §N" |
| [REF-11] | Microarchitecture reading list (`projects/components/riscv-ip/references/microarchitecture-papers.md`), entries 16-20 | The barrel's primary sources: Thornton (CDC 6600), Smith and Jordan (HEP), Alverson et al. (Tera), Kongetira et al. (Niagara); cited as "(papers, entry N)" |
| [REF-12] | common-rv32i MAS (`../common-rv32i/docs/common_rv32i_mas/`) | `rv32i_pkg`, `rv32i_decode`, `rv32i_imm_gen`, `rv32i_alu`: the shared ISA blocks |
| [REF-13] | compute-eng-ip cell and alu-infer documentation (`projects/components/compute-eng-ip/cell/`, `.../alu-infer/`) | The cell memories and the ALU behind the tetrad seams; `acc_ctrl` and `PIPE_DEPTH` |
| [REF-14] | gatling signal-contracts workbook (`docs/gatling_signal_contracts.xlsx`, generator `docs/gen_gatling_contracts_kmaps.py`) | Port contracts and computed decision tables for every gatling-owned decision |

: Reference Documents

---

## Terminology

| Term | Definition |
|------|------------|
| Context (hart) | One of `NUM_HARTS` hardware threads: a PC, a register file, a halt state and a run bit |
| Window | `NUM_HARTS` clocks: the interval between two instructions of one context |
| Context-lock | A halt that stops only its own context |
| Tetrad | Four cells and the gatling that sequences them; one context per cell |
| Cell | An input memory, an alu-infer ALU and a result memory (plus fabric blocks not built yet) |
| Line | One 32-bit entry of a cell memory: one register's worth |
| Xcell | The seven custom-0 instructions that move lines between a context, its cell's memories and its cell's ALU |
| Held | A context whose run bit is 0 |

: Terminology

---

## Revision History

| Version | Date | Author | Description |
|---------|------|--------|-------------|
| 0.1 | 2026-10-22 | seang | The RV32I barrel with `NUM_HARTS` contexts (four by default, the tetrad), the CSR stub and the deliberate departures from the RISC-V spec (PRD 3.3), the Xcell instructions and the tetrad seams, the per-module port specifications (`gatling_core`, `gatling_tetrad`, `gatling_mem_bram`), the memory contract, halt and run behavior, integration, performance and verification summary; the board memory map; the figures and the references. The ISA blocks are `riscv-ip/common-rv32i`'s, shared with kestrel. |

: Document Revision History

---

**Last Updated:** 2026-11-29
