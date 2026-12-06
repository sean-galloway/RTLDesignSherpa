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

# ISA Scope

## RV32I, as kestrel implements it

gatling executes the RV32I base exactly as kestrel does (PRD 3, [REF-7]). The decode is common-rv32i's `rv32i_decode` with `M_EXT = 0` and `ZICSR = 0`, the same build kestrel uses, so the two cores accept and reject the same encodings ([rv32i_decode, common-rv32i MAS](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/02_rv32i_decode.md)).

| Class | Instructions | Behavior on gatling |
|---|---|---|
| Integer register-register | ADD, SUB, SLL, SLT, SLTU, XOR, SRL, SRA, OR, AND (unpriv §2.1) | As specified |
| Integer register-immediate | ADDI, SLTI, SLTIU, XORI, ORI, ANDI, SLLI, SRLI, SRAI, LUI, AUIPC (unpriv §2.1) | As specified |
| Control transfer | JAL, JALR, BEQ, BNE, BLT, BGE, BLTU, BGEU (unpriv §2.1) | As specified; a taken target that is not 4-byte aligned halts the context (cause 3; unpriv §2.1.5) |
| Loads and stores | LB, LH, LW, LBU, LHU, SB, SH, SW (unpriv §2.1) | Naturally aligned only; a misaligned halfword or word access halts the context (cause 4 or 5; unpriv §2.1.6) and writes no memory |
| Memory ordering | FENCE (unpriv §2.1.7), FENCE.I (unpriv §4.1) | No operation: a store is visible to the context's next fetch and load |
| Environment | ECALL, EBREAK (unpriv §2.1.8) | Halt the context (cause 1, 2) |
| CSR access | CSRRW, CSRRS, CSRRC and the immediate forms (Zicsr, unpriv §4.2) | Read zero, discard the write, never trap (the CSR stub) |
| Privileged | MRET (priv §3.3.2) | Falls through to the next instruction |
| | WFI (priv §3.3.3) | Illegal: halts the context (cause 0xF) |
| Xcell | custom-0 (`0001011`), funct3 000-110 | The seven Xcell instructions, when built (Chapter 3.3) |

: Table 3.1: Instruction classes

Everything else is an illegal instruction and halts its context with cause 0xF: the M-extension encodings (funct7 `0000001`), SYSTEM funct3 100, MISC-MEM funct3 2-7, any SYSTEM privileged encoding other than ECALL, EBREAK, MRET and WFI, Xcell funct3 111, and the whole custom-0 opcode in a build without Xcell (`XCELL_EN = 0`).

## Deliberate departures from the RISC-V specification

These are Micro Architect decisions (PRD 3.3), made after a review against the RISC-V textbooks. Each one trades a specification requirement for the barrel's simplicity or the tetrad's needs.

| Departure | The specification | Why gatling differs |
|---|---|---|
| `mhartid` reads 0 on every context | Hart IDs are unique (priv §3.1.5) | Contexts are implicit (PRD 7 item 2): a program cannot tell which cell it runs |
| Every CSR reads 0 and drops writes, the Zicntr counters included | An unsupported CSR access is an illegal instruction | kestrel's stub, kept so the riscv-tests p-env preamble (`csrw mtvec`, ...) runs |
| No trap vector: an exception halts the context; MRET falls through | M-mode with `mtvec`/`mepc`/`mcause` is mandatory | Context-lock is the halt contract; a tetrad is not a general-purpose CPU |
| `WFI` is illegal | `WFI` may be a no-op | Waiting belongs to the Xcell `WAIT`, which has something to wait on |
| The rotation never skips a halted, held or stalled context | Fine-grained multithreading usually skips stalled threads (H&P6 §3.11; P&H §6.4) | Skipping would let a context's next instruction enter fewer than `NUM_HARTS` cycles behind its last and bring back the hazard logic the barrel exists to remove |

: Table 3.2: Departures from the RISC-V specification (PRD 3.3)
