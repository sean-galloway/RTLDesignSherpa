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


# rv32i_imm_gen (shared)

`rv32i_imm_gen` is a common-rv32i block, specified in the common-rv32i MAS: [rv32i_imm_gen](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/03_rv32i_imm_gen.md).

## Instance

| Item | merlin |
|------|--------|
| Instance | `u_imm_gen` (`merlin_core.sv:250-253`), in ID |
| Parameters | none |
| Input | `insn` = `if_id_q.insn` |
| Output | `imm` -> `id_imm` -> `id_ex_d.imm` |

: rv32i_imm_gen in merlin

## Use in merlin

The immediate rides ID/EX as payload. In EX it is the ALU's B operand when `alu_src_b_imm` is set, the JALR target addend (`br_rs1 + imm`), and the low two bits feed the misalign checks (`tgt_lo_pc`, `tgt_lo_jalr`, `ls_offset`; `merlin_core.sv:521-535`). The `imm` fields of `ex_mem_t` and `mem_wb_t` are carried but no longer read: since TASK-003, LUI's immediate reaches WB inside `alu_y` ("Package Types and Top-Level Wiring").

---

**Last Updated:** 2026-11-29
