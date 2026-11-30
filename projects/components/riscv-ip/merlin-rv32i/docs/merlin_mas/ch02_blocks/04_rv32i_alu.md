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


# rv32i_alu (shared)

`rv32i_alu` is a common-rv32i block, specified in the common-rv32i MAS: [rv32i_alu](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/04_rv32i_alu.md). Since common-rv32i TASK-001 it builds one 33-bit adder and one right shifter, which took merlin from 1,583 to 1,378 LUT at the time (ISSUE-001 row 1).

## Instance

| Item | merlin |
|------|--------|
| Instance | `u_alu` (`merlin_core.sv:449-457`), in EX |
| Parameters | none |
| `op` | `id_ex_q.alu_op` |
| `a` | `alu_a` = `id_ex_q.pc` if `alu_src_a_pc`, else 0 for LUI, else `ex_rs1_fwd` (`:444-446`) |
| `b` | `alu_b` = `id_ex_q.imm` if `alu_src_b_imm`, else `ex_rs2_fwd` (`:447`) |
| `y` | `alu_y_raw`; `alu_y = csr_stub ? 0 : alu_y_raw` (`:463`) |
| `eq`, `lt`, `ltu` | unconnected: merlin has its own branch comparator on the branch operands |

: rv32i_alu in merlin

## Use in merlin

The ALU computes every result that is not a load, the load / store address, and the target of a branch or JAL (`alu_src_a_pc` with the B- or J-immediate; `ex_target = alu_y` unless JALR, `:507`). For a jump, `alu_y` is replaced by `pc + 4` on its way into EX/MEM (`:554`), so the link value forwards like any ALU result. LUI forces operand A to 0 rather than taking a forwarded rs1: LUI's rs1 field is immediate bits, and the forwarding select is computed from the raw field (`:440-446`).

---

**Last Updated:** 2026-11-29
