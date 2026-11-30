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


# RVFI Aggregation

## Retire Point

merlin retires in WB, in program order, at most one instruction per cycle (PRD §4.4). Every RVFI field is built from the MEM/WB record and the WB signals in the same cycle (`merlin_core.sv:701-772`); there is no RVFI-only pipeline.

| Field | Definition |
|-------|------------|
| `rvfi_valid` | `w_aresetn & mem_wb_q.valid & ~halt_q & ~mem_wait` |
| `rvfi_order` | `retire_count`, a 64-bit counter that increments after every valid beat |
| `rvfi_pc_rdata` | `mem_wb_q.pc` |
| `rvfi_pc_wdata` | `mem_wb_q.next_pc` (`ex_next_pc`: the target if taken, else `pc + 4`) |
| `rvfi_insn` | `mem_wb_q.insn` |
| `rvfi_trap` | `halt_now` |

: Retire fields

## Register Fields

| Field | Definition |
|-------|------------|
| `rvfi_rs1_addr` | `insn[19:15]` if the format reads rs1, else 0 |
| `rvfi_rs2_addr` | `insn[24:20]` if the format reads rs2, else 0 |
| `rvfi_rs1_rdata`, `rvfi_rs2_rdata` | `mem_wb_q.rs1_rdata` / `rs2_rdata` (the forwarded EX operand values) if read, else 0 |
| `rvfi_rd_addr` | `rd` if `rd_wen`, `rd != 0` and not halting, else 0 |
| `rvfi_rd_wdata` | `wb_rd_wdata` under the same condition, else 0 |

: Register fields

The source values are the operands EX actually used (`ex_rs1_fwd`, `ex_rs2_fwd`), carried to WB. A field the format does not read reports address 0 and data 0, as riscv-formal allows: since the load-use stall ignores unread fields, the value carried for one can be a stale forward (merlin ISSUE-001; the first run of `cocotb_test_merlin_hazard_raw_field` caught `rs2_rdata = 0x100` on an `addi`).

## Memory Fields

merlin follows `RISCV_FORMAL_ALIGNED_MEM` (`merlin_core.sv:742-772`): the address is the word address, the masks are byte lanes, and the data sits in its lanes.

| Field | Definition |
|-------|------------|
| `rvfi_mem_active` (internal) | `valid`, no halt cause, and the opcode is LOAD or STORE |
| `rvfi_mem_addr` | `{alu_y[31:2], 2'b00}` if active |
| `rvfi_mem_rmask` | load: size mask `<< alu_y[1:0]` |
| `rvfi_mem_wmask` | store: the same |
| `rvfi_mem_rdata` | load: `dmem_rdata` (the raw word) |
| `rvfi_mem_wdata` | store: `(rs2_rdata & size data mask) << 8 * alu_y[1:0]` |

: Memory fields

The size for the masks comes from `insn[13:12]`. A misaligned access halts and reports no memory operation.

## Trap Beat

The halting instruction's beat has `rvfi_valid = 1` and `rvfi_trap = 1` and no rd or memory fields. No valid beat follows it. Because of the halt-cause reload ("Halt"), `rvfi_trap` can pulse once more one cycle later with `rvfi_valid = 0`; a monitor that qualifies every field with `rvfi_valid`, as riscv-formal does, is not affected.

---

**Last Updated:** 2026-11-29
