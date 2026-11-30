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

# rv32i_alu (kestrel instance)

`rv32i_alu` is a `riscv-ip/common-rv32i` block (`common-rv32i/rtl/fub/rv32i_alu.sv`). Its operations, the one 33-bit adder shared by ADD/SUB/SLT/SLTU, the one shifter shared by SLL/SRL/SRA (common-rv32i ISSUE-001 row 1, 2026-11-19), the OR-combined result and its flag outputs are specified in the common-rv32i MAS, [rv32i_alu](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/04_rv32i_alu.md). This section records only how kestrel instantiates it, and one kestrel measurement.

## Instance and Connections

One instance, `u_alu` in `kestrel_core`. The block has no parameters.

| Port | Width | kestrel net | Use in kestrel |
|------|-------|-------------|----------------|
| `op` | `alu_op_e` | `alu_op` (decode) | operation select |
| `a` | 32 | `alu_src_a = alu_src_a_pc ? pc : rs1_data` | |
| `b` | 32 | `alu_src_b = alu_src_b_imm ? imm : rs2_data` | |
| `y` | 32 | `alu_y` | writeback default row; `dmem_addr = {alu_y[31:2], 2'b00}` |
| `eq` / `lt` / `ltu` | 1 / 1 / 1 | open | deliberately unconnected (below) |

: u_alu port connections

## The Flags Ruling

For branches decode drives `a = pc`, so the ALU's flags would compare pc against imm, not rs1 against rs2. The core leaves `eq/lt/ltu` unconnected and branches decide on its own comparator over `rs1_data`/`rs2_data` (kestrel_core chapter). This was a reviewed ruling (Task 4 review, SDD ledger); it is recorded here so nobody "fixes" the dangling pins. The ALU's `y` is likewise not used as a branch or jump target: the next-PC mux forms its own `pc + imm` and `rs1_data + imm`.

## Why the ALU is not in a DSP

A DSP48E1 option was built, verified and measured on kestrel, then removed (2026-10-20). It is recorded here, where it was measured, so it is not tried again without a new reason. The measurement predates the 2026-11-19 one-adder, one-shifter rework, which took a further 205 to 306 LUT out of each core in fabric; that rework only widens the margin against the DSP.

**What was built.** ADD, SUB, AND, OR, XOR, SLT and SLTU in one instantiated DSP48E1 with every register off: C = `a`, A:B = `b`, each extended to 48 bits (with the sign bit for SLT); OPMODE and ALUMODE chosen per op (the DSP's logic unit for AND/OR/XOR, the post-adder for ADD/SUB); SLT/SLTU taken from the sign of the 48-bit subtract, as in the DSP48E user guide's compare application (UG193). Shifts stayed in fabric. The idea of one DSP for the ALU came from the BRISKI barrel core. Vivado would not infer it (on xc7a100t it maps a lone add/sub but no DSP for a case that also selects the logic rows), so the slice was instantiated, with a behavioral model for simulation and formal that matched the Xilinx DSP48E1 model over 140,448 vectors. rv32ui passed 42/42 on the Nexys A7 and riscv-formal 42/42.

**Why it was removed.** It did not do what it was for: save LUTs and pack the core denser. Nexys A7, same netlist and `IMPL=explore` flow (2026-10-20 RTL):

| | Fabric ALU | DSP ALU |
|---|---|---|
| LUTs, synthesized | 1,908 | 1,905 |
| LUTs, routed | 2,026 | 2,029 |
| CARRY4 | 72 | 59 |
| Occupied slices | 656 | 674 |
| Worst slack at 100 MHz | -1.63 ns | -1.71 ns |

: Fabric vs DSP48E1 ALU on the Nexys A7 (xc7a100t), 2026-10-20

The ALU is too small for the move to pay. The 32-bit add is eight CARRY4 cells, and each logic row is one LUT per bit, which the OR-combined result merges with the row select. The DSP has fixed sites, so its 64 operand nets and 32 result nets travel to and from a DSP column: the few LUTs it absorbs come back as that routing, which spreads the core over 18 more slices and lengthens the path through the ALU. A fully combinational DSP48E1 is also the slice's slowest mode. An earlier add/sub-only version (inferred) saved 42 LUTs but cost about 0.3 ns, on the core as it stood before the x0, comparator and OR-result changes.

**What would change the answer.** A pipelined core, where the DSP's input and output registers sit on a stage boundary, or a design short of LUTs and rich in spare DSPs. Neither is kestrel, which is single-cycle and meant to stay simple and cheap.

---

**Last Updated:** 2026-11-29
