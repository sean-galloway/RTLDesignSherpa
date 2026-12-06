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

# Purpose and Scope

## What gyrfalcon is

gyrfalcon is rung 4 of the falcon suite and its largest core: an RV32IM (and, as gyrfalcon-A, RV32IMA) machine-mode processor that **executes instructions out of program order and retires them in order**. peregrine, rung 3, ends on the problem gyrfalcon answers: an M instruction holds peregrine's EX stage for up to 33 cycles and nothing passes it, because results must be reported in program order. gyrfalcon lets independent work pass the busy unit and pays for it with the structures that put the order back (PRD §1):

1. **Register renaming** over a merged physical register file: an explicit map table, a free list and busy bits. Write-after-read and write-after-write hazards disappear; only true data dependences remain.
2. **Reservation stations** with wakeup and select over two common data buses: an instruction issues when its sources are broadcast, not when it reaches the head of a pipe.
3. **A reorder buffer** that retires in program order. It is the undo log: traps are precise at retire, and a misprediction is repaired by discarding everything younger.
4. **Speculative dispatch with rename rollback**, built two ways behind `RECOVERY_MODE` so the cost of each is a measured result.
5. **A store buffer** drained at commit, with loads forwarding from it by associative address search.
6. **gyrfalcon-A** (`A_EXT=1`): LR/SC reservations, store-conditional failure, the AMOs and the `aq`/`rl` bits.

## Scope of this specification

In scope: the ISA and its two flavors, the programmer-visible state, the out-of-order execution model as a software and system engineer sees it, the core's ports and memory contract, trap and interrupt behavior, the RVFI retire channel, performance, integration and the verification plan.

Out of scope (PRD §2, non-goals): a performance target (gyrfalcon is a teaching core; CPI and clock are reported, not chased), the F, C and D extensions (garuda's), supervisor and user modes, an MMU or PMP, memory-dependence prediction, a non-blocking D\$, full riscv-formal (targeted formal replaces it), and multicore.

## How to read the status marks

This HAS was written as the plan the Micro Architect reviewed before stages 2-6 were coded, and each stage revised its part as built; all six are built (2026-12-01). Each section that describes hardware says which stage built it. **Built (stage N)** text describes the RTL as committed and is checked against it. What was planned outside TASK-001 is built too: targeted formal (TASK-003), the FPGA measurement (TASK-004), the book (TASK-005) and core_drills mode 4 (TASK-006) (PRD §7).
