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


# ISA Scope

merlin implements the RV32I base integer ISA (unpriv chapter 2) exactly as kestrel does: the decode is the same `rv32i_decode` module with the same parameters (`M_EXT = 0`, `ZICSR = 0`).

## Implemented Instructions

| Group | Instructions | Notes |
|-------|--------------|-------|
| Register-register (OP) | ADD, SUB, SLL, SLT, SLTU, XOR, SRL, SRA, OR, AND | |
| Register-immediate (OP-IMM) | ADDI, SLTI, SLTIU, XORI, ORI, ANDI, SLLI, SRLI, SRAI | Shift immediates with a nonzero funct7 other than SRAI's are illegal |
| Upper immediate | LUI, AUIPC | |
| Jumps | JAL, JALR | Resolve in EX; 2 cycles each |
| Branches | BEQ, BNE, BLT, BGE, BLTU, BGEU | Predict not taken; 2 cycles when taken |
| Loads | LB, LH, LW, LBU, LHU | Natural alignment required |
| Stores | SB, SH, SW | Natural alignment required |
| Memory ordering | FENCE, FENCE.I | No operation (no caches, one in-order pipeline) |
| System | ECALL, EBREAK | Halt the core (cause 1 / 2) |

: Implemented instructions

FENCE.I is a no-operation, so self-modifying code is the program's problem: a store to an instruction already fetched (up to three instructions ahead) is not seen by that fetch.

## The CSR Stub

The six Zicsr instructions (CSRRW, CSRRS, CSRRC, CSRRWI, CSRRSI, CSRRCI) execute as a stub: every CSR reads 0 and every write is dropped, and rd receives 0. This is enough for the riscv-tests p-environment preamble. MRET retires as a no-operation that falls through to PC + 4 (the p-environment points `mepc` at the next instruction). There are no counters.

## Illegal Encodings

Anything else halts the core with `HALT_ILL` (0xF): any encoding outside the table above, the M extension (`funct7 = 0000001`), WFI, SYSTEM `funct3 = 100`, MISC-MEM `funct3` 2-7, reserved shift encodings, and the all-zero word.

## Unimplemented Extensions

M, A, F, D, C, and the real Zicsr and Zicntr are out of scope (PRD §2). With no C extension IALIGN is 32: a taken transfer to an address whose low two bits are not 00 halts (cause 3).

---

**Last Updated:** 2026-11-29
