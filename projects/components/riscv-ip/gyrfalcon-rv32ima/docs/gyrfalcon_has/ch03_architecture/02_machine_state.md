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

# Programmer-Visible Machine State and Traps

## Registers and CSRs

The architectural state is peregrine's (PRD §3): 32 integer registers (x0 hard-wired zero), the PC, and peregrine's P6 machine-mode CSR set, implemented by the shared `rv32_csr`: `mstatus` (MIE, MPIE; MPP reads 11), `misa` (read-only: MXL = 1, I, M when `M_EXT`, A when `A_EXT`), `mie`, `mtvec` (direct mode), `mstatush` (0), `mscratch`, `mepc`, `mcause`, `mtval`, `mip` (from the pins), the zero-entry PMP CSRs (read 0, writes ignored), and the read-only ID registers (0). No counters (no Zicntr). `mbuserr` and interrupt 16 exist only on the cached build (stage 5, `BUSERR_EN`).

gyrfalcon-A (`A_EXT = 1`, stage 6) adds one piece of state, the **reservation**: an aligned word address and a valid bit. `lr.w` sets it; `sc.w` succeeds (writes rs2 to its word, rd = 0) only while it is valid for that word, and otherwise writes nothing (rd = 1); any `sc.w`, any trap (interrupts included) and `mret` clear it. Nothing else does on a single hart (PRD G20): a plain store or an AMO to the reserved word leaves it set. A coherent rig will add a snoop that clears it (onyx N2, not built).

Where the architectural registers live is an implementation matter the program cannot see: in gyrfalcon an architectural register is whatever physical register the committed map names (Chapter 3.3).

## Exceptions

| mcause | Cause | Detected | mtval |
|--------|-------|----------|-------|
| 0 | Instruction address misaligned (a taken branch, JAL or JALR to a target with bit 1 set) | ALU execute | the target |
| 1 | Instruction access fault | I\$ refill error (cached build, stage 5) | the PC |
| 2 | Illegal instruction (decode; or a CSR that does not exist, or a write to a read-only CSR) | decode / the head CSR unit | the instruction word |
| 3 | Breakpoint (`ebreak`) | decode | the PC |
| 4 / 6 | Load / store address misaligned (an LR is a load here; an SC or AMO a store, stage 6) | LSU address stage; the head A unit for an A op | the address |
| 5 | Load access fault (a load's, or an LR's read, stage 6) | D\$ / uncached port error (cached build, stage 5) | the address |
| 7 | Store/AMO access fault: an AMO whose read fails (stage 6). A plain store's (or an SC's or AMO's write's) bus error is never raised here: it arrives after the access committed and is platform interrupt 16 (below) | the head A unit | the address |
| 11 | Environment call from M-mode (`ecall`) | decode | 0 |

: Exceptions

Every exception is **precise at retire**: it is recorded in the instruction's ROB entry when it is found and taken only when that instruction reaches the ROB head, so every older instruction has committed and no younger one has written the committed map, the CSR file or memory.

## Interrupts

Machine software, timer and external interrupts (levels on `irq_software`, `irq_timer`, `irq_external`; and, in the cached build, platform interrupt 16: a bus error with no instruction to trap, a store's or amber's write-back, reported in `mbuserr`), with `rv32_csr`'s priority (16 > MEI > MSI > MTI). An interrupt is taken at the ROB head, between two retirements: the head instruction does not execute, `mepc` is its PC, and it reports as a trap beat. The instruction after an `mret` cannot be interrupted until it leaves the head (peregrine TASK-007's progress rule), so every interrupt return retires at least one instruction.
