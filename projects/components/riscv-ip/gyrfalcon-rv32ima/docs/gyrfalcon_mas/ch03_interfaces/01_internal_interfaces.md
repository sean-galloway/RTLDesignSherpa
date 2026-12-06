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

# Dispatch Payloads, CDBs and Completion Ports

**Built (stage 1).** The interfaces between the core's blocks.

## Station payloads

The stations carry an opaque payload; its layout is the core's.

| `alu_pay_t` field | Width | Meaning |
|-------------------|-------|---------|
| `pc` | 32 | Instruction PC |
| `imm` | 32 | Immediate |
| `alu_op` | 4 | `rv32i_pkg::alu_op_e` |
| `src_a_pc`, `src_b_imm` | 1, 1 | Operand a is the PC; operand b is the immediate |
| `branch`, `jump`, `jalr` | 1 each | Control-flow kind |
| `funct3` | 3 | Branch condition |
| `has_rd` | 1 | Writes a register |
| `pd` | `PW` | Physical rd |

: ALU payload

| `ls_pay_t` field | Width | Meaning |
|------------------|-------|---------|
| `imm` | 32 | Offset |
| `funct3` | 3 | Size and sign |
| `store` | 1 | Store (else load) |
| `sq` | `SW + 1` | Store-buffer tail at dispatch: a store's own entry; for a load, the boundary of the stores older than it |
| `has_rd` | 1 | Writes a register |
| `pd` | `PW` | Physical rd |

: LS payload

## CDBs

A CDB is `(cdb_v[c], cdb_tag[c], cdb_data[c])`: valid, physical register, value. In a cycle it writes the PRF (at the edge), clears the busy bit (at the edge), and wakes every station entry and the dispatching instruction (this cycle). `cdb_v` and `cdb_tag` come from registers; `cdb_data` is the ALU output (or the aligned load word), the late signal.

| CDB | Producers (stage 2) | Rule |
|-----|---------------------|------|
| 0 | the head CSR unit; the multiplier; the divider; ALU0 | in that priority: a serializing instruction runs alone; an M result holds ALU0's execute register a cycle |
| 1 | ALU1; LSU stage B | exclusive: ALU1 does not select an ALU op while a load is in stage A |

: CDB producers

Stage 2 amends G11's plan (Micro Architect 2026-11-29, best performance): the M unit is on CDB0, not CDB1, so a load's writeback never waits for an M result (Section 4.7).

## Completion ports

`cmp_valid[p]` with `cmp_idx[p]` and the fields: exception, next PC and mispredict (`cmp_set_npc`), memory address, load word, rs1 / rs2 values. Port 0 is ALU0, port 1 is the LSU's B stage or ALU1, port 2 is the LSU's A stage (stores and misaligned accesses). The three ports always name different entries in a cycle.
