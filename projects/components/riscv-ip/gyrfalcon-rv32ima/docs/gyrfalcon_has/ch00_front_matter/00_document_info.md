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

## GYRFALCON-RV32IMA Hardware Architecture Specification

**Document Number:** GYRFALCON-HAS-001
**Version:** 0.1
**Status:** Draft (plan reviewed 2026-11-29; stages 1-4 of 6 built)
**Classification:** Open Source - MIT License

---

## Document Purpose

This Hardware Architecture Specification (HAS) defines the external, system-level architecture of gyrfalcon-rv32ima, the falcon suite's out-of-order core: what it implements, how it is built into a system, how it behaves at its boundaries, and how it is verified.

It is written before the core is finished, on purpose (Micro Architect, 2026-11-29: "Do all of these for gyrfalcon before proceeding so I can see the plans before coding too much"). It describes the whole machine the PRD rules, and marks every part with its state:

- **Built (stage 1)** - in the RTL and passing its gate (riscv-ip/gyrfalcon-rv32ima TASK-001 stage 1, commit cef3e8593).
- **Planned (stage N)** - ruled by the PRD, scheduled for TASK-001 stage N, not yet in the RTL. What is written for a planned part is the design intent, for review; it is not a description of RTL.

The block internals, the cycle-level behavior and the implementation rationale are in the companion Micro-Architecture Specification (MAS).

**Target Audience:**
- The Micro Architect, reviewing the plan before stages 2-6 are coded
- Hardware engineers who will embed the core or the cached `gyrfalcon_top`
- Firmware engineers writing machine-mode software for it
- Verification engineers planning the batteries, random streams and targeted formal

**Companion Documents:**
- GYRFALCON-RV32IMA Micro-Architecture Specification (MAS)

---

## References

| ID | Document | Description |
|----|----------|-------------|
| [REF-1] | GYRFALCON MAS v0.1 | Micro-Architecture Specification (companion) |
| [REF-2] | gyrfalcon PRD 0.1 (`projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md`) | Requirements; decision rows G1-G22 are cited as "G<n>" |
| [REF-3] | common-rv32i MAS v0.1 (`projects/components/riscv-ip/common-rv32i/docs/common_rv32i_mas/`) | The shared blocks: decode, immediate, ALU, CSR file, M unit, predictor, I\$, CLINT, bus blocks |
| [REF-4] | PEREGRINE HAS / MAS v0.1 | The in-order rung-3 core: ISA, traps and CSRs gyrfalcon keeps exactly |
| [REF-5] | RISC-V Instruction Set Manual, Volume I (`projects/components/riscv-ip/references/riscv-spec.pdf`) | ISA authority |
| [REF-6] | RISC-V Instruction Set Manual, Volume II: Privileged Architecture | Machine-mode CSRs, trap entry, `mret` |
| [REF-7] | riscv-formal `rvfi.md` (`vendor/riscv-formal/docs/rvfi.md`) | RVFI retire-channel field semantics |
| [REF-8] | riscv-ip/gyrfalcon-rv32ima TASK-001 (`vault/tracking/projects/components/riscv-ip/gyrfalcon-rv32ima/task/active/TASK-001.md`) | Build record: stage gates, measurements, mutation results |
| [REF-9] | falcon-suite design spec (`docs/superpowers/specs/2026-10-06-riscv-falcon-suite-design.md`) | Suite scope; gyrfalcon is rung 4 |
| [REF-10] | Shen and Lipasti, *Modern Processor Design* (S&L); Hennessy and Patterson, *Computer Architecture* (H&P) | Tomasulo, register renaming, ROB, store buffer, recovery |

: Reference Documents

---

## Terminology

| Term | Definition |
|------|------------|
| Architectural register | One of x0-x31, the registers a program names |
| Busy bit | Per physical register: its producer has not written it yet |
| CDB | Common data bus: a result broadcast (tag and value) that writes the PRF and wakes waiting instructions |
| Checkpoint | A copy of the map table and free-list head taken at a branch (`CKPT_RESTORE`) |
| Commit / retire | An instruction leaves the ROB head and its effects become architectural |
| Completion | An execute unit reports an instruction done (out of program order) |
| Dispatch | Rename plus entry into the ROB and a reservation station |
| Flush | Discard every instruction younger than the head (or including it, for a trap) |
| Free list | The physical registers not mapped and not held by an in-flight instruction |
| Issue / select | A reservation station sends a ready instruction to its unit |
| Map table | Architectural register to physical register; one speculative, one committed |
| PRF | Physical register file: 64 registers, the only place values live (G9) |
| ROB | Reorder buffer: the in-order record of every in-flight instruction |
| RS / station | Reservation station: instructions waiting for their operands |
| Serializing instruction | Dispatches only into an empty ROB and executes alone at the head (G17) |
| Store buffer | Stores between execute and memory; drained in program order after commit |
| Trap beat | The RVFI beat of an instruction that trapped (`rvfi_trap = 1`) |
| Wakeup | A station entry sees its source tag on a CDB and marks the source ready |

: Terminology and Definitions

---

## Revision History

| Version | Date | Author | Description |
|---------|------|--------|-------------|
| 0.1 | 2026-11-29 | seang | Initial HAS, written as the plan for review: the whole PRD machine (G1-G22), stage 1 (scalar out-of-order, cacheless, FLUSH_RESTART) as built, stages 2-6 as planned. |

: Document Revision History

---

**Last Updated:** 2026-11-29
