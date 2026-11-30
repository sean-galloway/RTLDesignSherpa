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


# Package Types and Top-Level Wiring

## rv32i_pkg (shared)

`rv32i_pkg` is common-rv32i's, specified in the common-rv32i MAS: [rv32i_pkg](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/01_rv32i_pkg.md). merlin imports it in `merlin_core` and in `merlin_pkg` and uses `alu_op_e` (the `alu_op` field of `id_ex_t`) and the `HALT_*` codes. It sets no parameters on it.

## merlin_pkg

`merlin_pkg` (`rtl/includes/merlin_pkg.sv`) holds the stage records and two small encodings.

| Constant | Value | Meaning |
|----------|-------|---------|
| `WB_ALU` | 2'b00 | Writeback the ALU result |
| `WB_LOAD` | 2'b01 | Writeback load data |
| `WB_LINK` | 2'b10 | Assigned to JAL / JALR in ID; not read in WB |
| `WB_LUI` | 2'b11 | Assigned to LUI in ID; not read in WB |
| `FWD_IDEX` | 2'b00 | Operand from ID/EX (the register file read, with the WB bypass) |
| `FWD_EXMEM` | 2'b01 | Operand forwarded from the instruction one ahead |
| `FWD_MEMWB` | 2'b10 | Operand forwarded from the instruction two ahead |

: merlin_pkg constants (`merlin_pkg.sv:28-37`)

WB tests only `wb_sel == WB_LOAD` (`merlin_core.sv:671`). Since merlin TASK-003 the link and LUI values are already in `alu_y` when they leave EX, so `WB_LINK` and `WB_LUI` no longer select anything; the field stays two bits wide.

### Stage Records

Fields marked **C** are control fields (reset and flush); the rest are payload ("Pipeline Registers").

| Field | if_id_t | id_ex_t | ex_mem_t | mem_wb_t | Notes |
|-------|:-:|:-:|:-:|:-:|-------|
| `pc [31:0]` | x | x | x | x | PC of the instruction |
| `insn [31:0]` | x | x | x | x | Instruction word (RVFI, the LUI test in EX) |
| `valid` | C | C | C | C | 0 = bubble |
| `rs1_data`, `rs2_data [31:0]` | | x | | | Register read with the WB bypass |
| `imm [31:0]` | | x | x | x | Read in EX only; carried in EX/MEM and MEM/WB but unread |
| `rs1_addr`, `rs2_addr [4:0]` | | x | | | Source fields |
| `rd_addr [4:0]` | | x | x | x | Destination |
| `funct3 [2:0]` | | x | x | x | Branch condition, access size and sign |
| `alu_op` (`alu_op_e`) | | x | | | |
| `alu_src_a_pc`, `alu_src_b_imm` | | x | | | ALU operand selects |
| `rd_wen` | | C | C | C | Writes rd |
| `wb_sel [1:0]` | | x | x | x | Only `WB_LOAD` is tested |
| `dmem_req`, `dmem_we` | | C | C | | Load / store |
| `branch`, `jump`, `jalr` | | C | | | Control transfer kind |
| `halt_cause [3:0]` | | C | C | C | `HALT_*`; EX ORs in IALIGN / LALIGN / SALIGN |
| `csr_stub` | | C | C | C | CSR-class instruction, writes 0 |
| `next_pc [31:0]` | | | x | x | `ex_next_pc`, for `rvfi_pc_wdata` |
| `alu_y [31:0]` | | | x | x | Result, address, or link |
| `store_data [31:0]` | | | x | | Forwarded rs2 for a store |
| `ls_misalign` | | | C | | Suppresses the data request |
| `rs1_rdata`, `rs2_rdata [31:0]` | | | x | x | Forwarded operand values, for RVFI |

: Stage record fields (`merlin_pkg.sv:39-113`)

The package comments on the `imm` fields of `ex_mem_t` and `mem_wb_t` still say "immediate for LUI writeback"; that use ended with TASK-003. Synthesis removes unread flops, so the cost is nil, but the comment is stale.

## Top-Level Wiring

Figure 1.1 shows the stages and the paths between them. The signals that cross stage boundaries without going through a pipeline register are the control loops:

| Signal | From | To | Effect |
|--------|------|----|--------|
| `ex_flush`, `ex_target` | EX | IF (`pc_d`), `u_hazard` | Redirect; flush IF/ID and ID/EX |
| `stall_ifid` | ID | IF (`pc_d`), IF/ID stall, ID/EX flush | Hold the front end one cycle, bubble into EX |
| `halt`, `halt_now` | WB | IF (`pc_d`), every flush, `dmem_req`, regfile write, `id_ex_d.valid` | Freeze and drain |
| `mem_wait` | port | every register, every flush, `dmem_req`, regfile write, RVFI | Hold |
| `wb_rd_wdata`, `wb_rd_addr`, `wb_rd_wen_eff` | WB | Register file, WB-to-ID bypass, EX forward (`FWD_MEMWB`) | Writeback and its two bypasses |
| `mem_wb_q.alu_y` | WB | EX branch operands (`FWD_MEMWB`) | Non-load forward for the branch compare |
| `ex_mem_q.alu_y` | MEM | EX operands (`FWD_EXMEM`) | One-ahead forward |
| `id_ex_q.rd_addr`, `ex_mem_q.rd_addr` (+ write enables, load flags) | EX, MEM | `u_hazard`, `stall_ldbr` | Select and stall compares in ID |

: Cross-stage control and bypass signals

---

**Last Updated:** 2026-11-29
