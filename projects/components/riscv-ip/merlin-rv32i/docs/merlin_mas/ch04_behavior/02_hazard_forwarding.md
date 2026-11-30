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


# Forwarding

## The Paths

An instruction in EX can take each source operand from three places. The choice is the forwarding select, computed in ID and registered beside ID/EX ("merlin_hazard"). Two mux families in EX use the same select.

### Figure 4.2: Operand forwarding

![Operand forwarding](../assets/graphviz/merlin_forwarding.png)

**Source:** [merlin_forwarding.dot](../assets/graphviz/merlin_forwarding.dot)

| Select | ALU operand (`ex_rs1_fwd`, `ex_rs2_fwd`) | Branch operand (`br_rs1`, `br_rs2`) |
|--------|------------------------------------------|-------------------------------------|
| `FWD_IDEX` 00 | `id_ex_q.rs1_data` / `rs2_data` (register read in ID, with the WB-to-ID bypass) | same |
| `FWD_EXMEM` 01 | `ex_mem_q.alu_y`, the instruction one ahead | same |
| `FWD_MEMWB` 10 | `wb_rd_wdata`, the full writeback value of the instruction two ahead, including load data | `mem_wb_q.alu_y`, the non-load value only |

: The two operand-mux families (`merlin_core.sv:427-432`, `:473-478`)

- The **ALU operands** feed the ALU, the store data (`store_data = ex_rs2_fwd`), the load / store offset adder (`ex_rs1_fwd[1:0]`) and the RVFI source values (`rs1_rdata`, `rs2_rdata`).
- The **branch operands** feed the branch comparator, the JALR target (`(br_rs1 + imm) & ~1`) and the JALR misalign check. Their MEM/WB arm never carries load data, so the load-align logic is not in front of the redirect; the load-to-branch interlock ("Interlocks") guarantees no load is ever selected there.

`alu_y` from EX on is the instruction's non-load writeback value for every producer that can reach the branch MEM/WB arm: a jump's link (`pc + 4`) is written into it in EX (`merlin_core.sv:554`), LUI computes its immediate as `0 + imm` (`:444-446`), and the CSR stub forces it to 0 (`:463`). So `mem_wb_q.alu_y` equals `wb_rd_wdata` whenever the producer is not a load (`:465-469`).

## Priority and x0

EX/MEM wins over MEM/WB, because it is the newer value (PRD M3). A producer with `rd = x0`, a producer with `rd_wen = 0` and a bubble never forward (`merlin_hazard.sv:90-95`; `exmem_rd_wen` and `memwb_rd_wen` carry `valid`, `merlin_core.sv:365-367`).

## The WB-to-ID Bypass

A producer three ahead of its consumer is in WB while the consumer is in ID. The register file has not been written yet (the write happens at the end of the cycle), so ID takes `wb_rd_wdata` directly when `wb_rd_addr` matches the source field, the field is not x0 and `wb_rd_wen_eff` is set (`merlin_core.sv:262-268`). The bypassed value rides ID/EX like a register read. This is also how a load's value reaches a branch that waited for it (`stall_ldbr`).

## Why the Select Is Computed in ID

The select compares 5-bit register numbers. Computed in EX, those compares sat at the head of the EX cone: compare, operand mux, branch compare, redirect. merlin computes them in ID against the instructions that will be one and two ahead when the consumer reaches EX, and registers the result (`merlin_core.sv:332-345`, `:393-404`). The register holds under `mem_wait` with every pipeline register and resets / flushes to `FWD_IDEX` with ID/EX, so it always matches the instruction in EX (common-rv32i ISSUE-001 row 3a; merlin TASK-003, 1,378 -> 1,262 LUT with the other row-3a and row-2 changes).

## The CSR Stub and LUI

Two decode classes would otherwise forward the wrong value:

- A CSR-class instruction (`csr_stub = 1`) writes 0 to rd. Its raw ALU output is meaningless, so `alu_y` is forced to 0 in EX (`merlin_core.sv:459-463`) and the EX/MEM forward broadcasts the architectural value. `wb_rd_wdata` also forces 0 (`:670`). Regression: `cocotb_test_merlin_core_csr_forward`.
- LUI's rs1 field is immediate bits. The forwarding select is computed from the raw field, so operand A is forced to 0 for LUI rather than taken from the mux (`:440-446`).

## Decision Table

The workbook sheet `D fwd select` lists every combination of producer valid-and-writes, `rd != 0` and address match for both producers, with the one invariant that relates them (two matching producers have equal `rd`, so equal "non-zero" terms).

---

**Last Updated:** 2026-11-29
