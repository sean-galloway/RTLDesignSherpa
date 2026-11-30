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

# The common-rv32i Blocks in gatling

gatling's ISA vocabulary and its decode, immediate generator and ALU are `riscv-ip/common-rv32i`'s, shared with kestrel and the other riscv-ip cores through their own filelists (`$RV32I_COMMON_ROOT/rtl/filelists/fub/*.f`, pulled by `top/gatling_core.f`). gatling instantiates them unchanged. This section states only what is gatling's: the instance, the parameters gatling sets and how the instance is wired. Each block's internals are its common-rv32i MAS chapter.

## rv32i_pkg

`gatling_core` imports the package (`import rv32i_pkg::*`) for the ALU operation type `alu_op_e`, which types the D-to-X register `x_alu_op`, and the halt causes `HALT_NONE`, `HALT_IALIGN`, `HALT_LALIGN` and `HALT_SALIGN`, which the X stage ORs into the decode cause. gatling adds one cause of its own, local to the core: `HALT_DONE = 4'h8` (ECTX), outside the package's set (0-5 and F). There is no gatling package.

Internals: [rv32i_pkg, common-rv32i MAS](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/01_rv32i_pkg.md).

## rv32i_decode (u_decode)

| Item | gatling |
|---|---|
| Instance | `gatling_core.u_decode`, in D |
| Parameters | none overridden: `M_EXT = 0`, `ZICSR = 0` (kestrel's build) |
| Input | `insn = d_insn` (`imem_rdata`, the word fetched in F) |
| Used outputs | `alu_op`, `alu_src_a_pc`, `alu_src_b_imm`, `rd_wen`, `dmem_req`, `dmem_we`, `branch`, `jump`, `jalr`, `halt_cause`, `csr_stub`: registered into X |
| Unconnected outputs | `imm_sel` (the immediate generator selects by opcode itself), `dmem_size` (funct3[1:0] is the size), `m_op`, `csr_op`, `mret` (constant 0 with both parameters 0) |

: Table 2.8: rv32i_decode in gatling_core

Xcell overrides three decode results for a custom-0 instruction with funct3 000-110 when `XCELL_EN = 1` (`d_is_xc`): the decode's illegal cause is dropped (`x_dec_cause = HALT_NONE`), its `dmem_req` is masked, and `x_rd_wen` is set for POP and CFG instead of taken from `rd_wen`. Funct3 111, and the whole opcode with `XCELL_EN = 0`, keep decode's `HALT_ILL`.

Internals: [rv32i_decode, common-rv32i MAS](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/02_rv32i_decode.md).

## rv32i_imm_gen (u_imm_gen)

| Item | gatling |
|---|---|
| Instance | `gatling_core.u_imm_gen`, in D |
| Parameters | none |
| Connections | `insn = d_insn`; `imm` -> `d_imm`, which feeds the D-stage PC adder (`x_pc_imm <= d_pc + d_imm`) and the D-to-X register (`x_imm`) |

: Table 2.9: rv32i_imm_gen in gatling_core

Internals: [rv32i_imm_gen, common-rv32i MAS](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/03_rv32i_imm_gen.md).

## rv32i_alu (u_alu)

| Item | gatling |
|---|---|
| Instance | `gatling_core.u_alu`, in X |
| Parameters | none |
| Connections | `op = x_alu_op`; `a = x_src_a_pc ? x_pc : x_rs1`; `b = x_src_b_imm ? x_imm : x_rs2`; `y` -> `alu_y`, which is the writeback value and the load/store address |
| Unconnected outputs | `eq`, `lt`, `ltu`: the branch decision uses the core's own comparator on `x_rs1` / `x_rs2` (one magnitude compare for signed and unsigned, as kestrel_core), so the branch does not wait for the operand muxes |

: Table 2.10: rv32i_alu in gatling_core

Internals: [rv32i_alu, common-rv32i MAS](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/04_rv32i_alu.md).
