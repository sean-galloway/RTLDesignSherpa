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


# Programmer-Visible Machine State

## General-Purpose Registers

32 registers x0-x31, 32 bits wide. x0 always reads 0. The register file has no reset value: x1-x31 are undefined until written, and a program must initialize every register it reads. (x0 is kept at 0 by the core: it writes 0 to x0 during every reset cycle and never writes anything else there.)

## Program Counter

| Event | PC |
|-------|----|
| Reset | `RESET_ADDR` (parameter, default 0) |
| Sequential | PC + 4 |
| Taken branch, JAL | PC + immediate |
| JALR | (rs1 + immediate) with bit 0 cleared |
| Halt | Frozen at the address being fetched when the halt was taken |

: PC behavior

The PC visible on `imem_addr` runs up to four instructions ahead of the instruction retiring on RVFI. After a halt it no longer advances, but it is not the halting instruction's PC; that is `rvfi_pc_rdata` of the trap beat.

## Memory Model

Byte addressed, little endian, 32-bit addresses. The core has separate instruction and data ports; whether they see one address space is the system's choice (the DV wrapper uses one array for both). Loads and stores must be naturally aligned: a misaligned halfword or word access halts the core (cause 4 for loads, 5 for stores) and performs no memory operation. Memory operations happen in program order, one per instruction, with no buffering.

## Halt State

| Output | Meaning |
|--------|---------|
| `halt` | 0 while running; 1 from the cycle the halting instruction retires, until reset |
| `halt_cause[3:0]` | 1 ECALL, 2 EBREAK, 3 instruction-address misaligned, 4 load-address misaligned, 5 store-address misaligned, F illegal instruction |

: Halt outputs

Once halted, the core fetches nothing new, writes no register or memory, and retires nothing. Only reset restarts it. See Halt and Trap Behavior for the known defect in `halt_cause` after the halt cycle.

---

**Last Updated:** 2026-11-29
