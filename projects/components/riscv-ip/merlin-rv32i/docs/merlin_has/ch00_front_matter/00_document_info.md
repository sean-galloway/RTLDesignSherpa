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


# Document Information

## MERLIN-RV32I Hardware Architecture Specification

**Document Number:** MERLIN-HAS-001
**Version:** 0.1
**Status:** Draft
**Classification:** Open Source - MIT License

---

## Document Purpose

This Hardware Architecture Specification (HAS) defines merlin-rv32i from the outside: what the core implements, its ports, the timing contract its memories must keep, how it halts, what it costs in cycles and area, and how to integrate and verify it. It is written for integrators, firmware authors and verification engineers. Internal structure (pipeline registers, the hazard unit, forwarding muxes) is in the companion MAS; this book describes it only where it shows at the boundary, as cycle costs.

Every statement is checked against the RTL as it stands (`projects/components/riscv-ip/merlin-rv32i/rtl/`); the timing figures are drawn from simulations of that RTL.

**Target Audience:**
- System architects evaluating merlin for integration
- Hardware engineers connecting it to memories and a harness
- Software engineers writing programs for it
- Verification engineers planning core- and system-level coverage

**Companion Documents:**
- MERLIN-RV32I Micro-Architecture Specification (MAS) - Internal block-level implementation
- `docs/merlin_signal_contracts.xlsx` - Interface contracts and decision tables

---

## References

| ID | Document | Description |
|----|----------|-------------|
| [REF-1] | MERLIN MAS v0.1 | Micro-Architecture Specification (companion) |
| [REF-2] | merlin PRD 0.2 (`projects/components/riscv-ip/merlin-rv32i/PRD.md`) | Requirements; decision rows cited as "M<n>" |
| [REF-3] | RISC-V Instruction Set Manual, Volume I: Unprivileged Architecture (`projects/components/riscv-ip/references/riscv-spec.pdf`) | ISA authority; cited as "unpriv §N" |
| [REF-4] | riscv-formal `rvfi.md` (`vendor/riscv-formal/docs/rvfi.md`) | RVFI retire-channel field semantics |
| [REF-5] | KESTREL HAS v0.1 (`projects/components/riscv-ip/kestrel-rv32i/docs/kestrel_has/`) | The single-cycle predecessor; same ISA and halt contract |
| [REF-6] | common-rv32i MAS (`projects/components/riscv-ip/common-rv32i/docs/common_rv32i_mas/`) | The shared decode, immediate, ALU and package |
| [REF-7] | merlin-rv32i tracker (`vault/tracking/projects/components/riscv-ip/merlin-rv32i/`) | TASK-003 / TASK-004 (FPGA timing and area), ISSUE-001 |
| [REF-8] | Patterson and Hennessy, *Computer Organization and Design, RISC-V Edition*, 2nd ed. (P&H) | §4.6-4.9 pipelining and hazards |
| [REF-9] | Hennessy and Patterson, *Computer Architecture: A Quantitative Approach*, 6th ed. (H&P6) | Appendix C: pipelining |

: Reference Documents

---

## Terminology

| Term | Definition |
|------|------------|
| Bubble | A pipeline slot holding no instruction; one lost cycle |
| CPI | Cycles per instruction |
| GPR | General-purpose register (x0-x31; x0 reads zero) |
| HALT_* | Halt-cause encodings defined in `rv32i_pkg` |
| Harvard | Separate instruction and data ports |
| IALIGN | Instruction alignment: 32 bits for RV32I without the C extension |
| RVFI | RISC-V Formal Interface: one retire record per retired instruction |
| Trap beat | The RVFI beat of the halting instruction (`rvfi_trap = 1`) |

: Terminology and Definitions

---

## Revision History

| Version | Date | Author | Description |
|---------|------|--------|-------------|
| 0.1 | 2026-11-29 | seang | First full HAS (merlin-rv32i TASK-005), written against the RTL after TASK-003, TASK-004 and ISSUE-001/002: scope, system context, ISA and machine state, port specification, memory contract with `mem_wait`, halt (with the halt-cause reload defect; fixed 2026-12-02, merlin-rv32i BUG-001), cycle costs and FPGA results, integration, verification. Replaces the 2026-11-01 skeleton. |

: Document Revision History

---

**Last Updated:** 2026-11-29
