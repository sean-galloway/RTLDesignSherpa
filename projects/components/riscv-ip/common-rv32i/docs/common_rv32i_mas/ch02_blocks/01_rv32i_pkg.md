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

# rv32i_pkg

**File:** `rtl/includes/rv32i_pkg.sv` (filelist `rtl/filelists/rv32i_pkg.f`)

## Purpose

The RV32I vocabulary every core shares: `XLEN`, the ALU operation enum, the immediate-format enum, and the halt-cause encoding. It holds no state and no functions. It is the single source of truth for the halt causes, so the decoder (which raises three of them) and the cores (which raise the other three) agree on one table.

## Parameters and Ports

None: a package. `XLEN` is a `localparam int` of 32.

## Contents

| Name | Type | Values | Used by |
|------|------|--------|---------|
| `XLEN` | `localparam int` | 32 | Cores |
| `alu_op_e` | `enum logic [3:0]` | `ADD`=0, `SUB`=1, `AND`=2, `OR`=3, `XOR`=4, `SLL`=5, `SRL`=6, `SRA`=7, `SLT`=8, `SLTU`=9 | `rv32i_decode` (drives it), `rv32i_alu` (reads it), every core's pipeline records |
| `imm_sel_e` | `enum logic [2:0]` | `I`=0, `S`=1, `B`=2, `U`=3, `J`=4 | `rv32i_decode` (drives it); gyrfalcon reads it |

: rv32i_pkg types

`alu_op_e` encodings 10-15 and `imm_sel_e` encodings 5-7 are unused. `rv32i_decode` never drives them; `rv32i_alu` yields 0 for an undefined operation (the rv32i_alu chapter).

## Halt Causes

| Constant | Value | Raised by | Meaning |
|----------|-------|-----------|---------|
| `HALT_NONE` | 4'h0 | - | No halt |
| `HALT_ECALL` | 4'h1 | `rv32i_decode` | `ecall` |
| `HALT_EBREAK` | 4'h2 | `rv32i_decode` | `ebreak` |
| `HALT_IALIGN` | 4'h3 | Core | Misaligned control-flow target (needs the resolved next PC) |
| `HALT_LALIGN` | 4'h4 | Core | Misaligned load address |
| `HALT_SALIGN` | 4'h5 | Core | Misaligned store address |
| `HALT_ILL` | 4'hF | `rv32i_decode` | Illegal instruction |

: Halt-cause encoding

kestrel, merlin and gatling halt on any nonzero cause. peregrine and gyrfalcon trap instead and map the cause to an mcause code from `rv32_csr_pkg` (the rv32_csr_pkg chapter); in those cores "halt cause" is read as "exception cause".

## Consumers

Imported by `rv32i_decode` and `rv32i_alu`, and by every core (kestrel, merlin, gatling, peregrine, gyrfalcon) and by merlin's, peregrine's and gyrfalcon's packages. `rv32i_imm_gen`'s filelist includes it although the module does not import it.

## Verification

Exercised through its users: the decode truth-table test checks every halt cause decode raises (the verification chapter).

---

**Last Updated:** 2026-11-29
