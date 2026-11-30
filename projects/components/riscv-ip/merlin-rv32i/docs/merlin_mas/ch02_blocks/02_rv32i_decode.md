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


# rv32i_decode (shared)

`rv32i_decode` is a common-rv32i block, specified in the common-rv32i MAS: [rv32i_decode](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/02_rv32i_decode.md). This section says only how merlin uses it.

## Instance

| Item | merlin |
|------|--------|
| Instance | `u_decode` (`merlin_core.sv:230-248`), in ID |
| Parameters | none overridden: `M_EXT = 0`, `ZICSR = 0` (the defaults) |
| Input | `insn` = `if_id_q.insn` |
| Effect of the parameters | The M encodings (`funct7 = 0000001`) decode illegal; the CSR class retires through `csr_stub` (writes 0 to rd); MRET falls through to PC + 4; WFI decodes illegal |

: rv32i_decode in merlin

## Connections

| Output | merlin signal | Used for |
|--------|---------------|----------|
| `alu_op` | `id_alu_op` -> `id_ex.alu_op` | ALU operation in EX |
| `alu_src_a_pc`, `alu_src_b_imm` | `id_ex.alu_src_a_pc`, `.alu_src_b_imm` | ALU operand selects in EX |
| `rd_wen` | `id_ex.rd_wen` | Register write, forwarding producer qualification |
| `dmem_req`, `dmem_we` | `id_ex.dmem_req`, `.dmem_we` | Load / store; `idex_is_load`, `exmem_is_load` |
| `branch`, `jump`, `jalr` | `id_ex.branch`, `.jump`, `.jalr`; also `id_branch`, `id_jalr` | Redirect in EX; `wb_sel`; the load-to-branch stall in ID |
| `halt_cause` | `id_ex.halt_cause` | ECALL / EBREAK / ILL, carried to WB |
| `csr_stub` | `id_ex.csr_stub` | Forces `alu_y` and the writeback value to 0 |
| `imm_sel`, `dmem_size`, `m_op`, `csr_op`, `mret` | unconnected | merlin takes the immediate from `rv32i_imm_gen` (which reads the opcode itself) and the access size from `funct3` |

: rv32i_decode outputs as merlin connects them

merlin also decodes two things from the opcode itself, outside `rv32i_decode`: `wb_sel` (`merlin_core.sv:296-299`) and whether the format reads rs1 / rs2 (`f_reads_rs1`, `f_reads_rs2`, `merlin_core.sv:102-111`). The second feeds the load-use compare and the RVFI source fields ("Interlocks", "RVFI Aggregation").

---

**Last Updated:** 2026-11-29
