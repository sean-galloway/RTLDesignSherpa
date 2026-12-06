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

## GYRFALCON-RV32IMA Micro-Architecture Specification

**Document Number:** GYRFALCON-MAS-001
**Version:** 0.1
**Status:** Draft (plan reviewed 2026-11-29; stages 1-4 of 6 built)
**Classification:** Open Source - MIT License

---

## Document Purpose

This Micro-Architecture Specification (MAS) describes how gyrfalcon is built: each block, its ports and parameters, the cycle-level behavior of every structure, and the reasoning behind the choices the PRD left to implementation.

Like the HAS, it was written as the plan before stages 2-6 were coded (Micro Architect, 2026-11-29), and each stage rewrites its part as built. Every section is marked **Built (stage N)** (the RTL as committed; port and parameter tables are generated from it) or **Planned (stage N)** (design intent for review). Chapters 4.7 to 4.11 describe stages 2 to 6 as built, each with the review decisions it was built to and what changed while building it (stage 6: the A ops first serialized, then dispatched normally, as the plan had them).

**Companion Documents:**
- GYRFALCON-RV32IMA Hardware Architecture Specification (HAS)
- common-rv32i MAS: the shared blocks, specified once
- `gyrfalcon_signal_contracts.xlsx`: interface contracts and the computed decision tables for the built RTL

---

## References

| ID | Document | Description |
|----|----------|-------------|
| [REF-1] | GYRFALCON HAS v0.1 | Companion |
| [REF-2] | gyrfalcon PRD 0.1 | Decision rows G1-G22 |
| [REF-3] | common-rv32i MAS v0.1 | Shared blocks |
| [REF-4] | PEREGRINE MAS v0.1 | The in-order core; the trap, CSR and memory contracts gyrfalcon keeps |
| [REF-5] | riscv-ip/gyrfalcon-rv32ima TASK-001 | Build record |
| [REF-6] | `vault/handbook/design/signal-contracts-and-kmaps.md` | Workbook method |
| [REF-7] | Shen and Lipasti, *Modern Processor Design*, ch. 4-5; Hennessy and Patterson, *Computer Architecture*, ch. 3 | Renaming, Tomasulo, ROB, store buffer, recovery |
| [REF-8] | Yeager, "The MIPS R10000 Superscalar Microprocessor"; Hwu and Patt, "Checkpoint Repair" | Merged PRF and checkpoint recovery |

: Reference Documents

---

## Revision History

| Version | Date | Author | Description |
|---------|------|--------|-------------|
| 0.1 | 2026-11-29 | seang | Initial MAS, written as the plan for review: the stage-1 blocks as built (rename, ROB, stations, LSU, PRF, core), the stage-2 to stage-6 changes as planned. |

: Document Revision History

---

**Last Updated:** 2026-11-29
