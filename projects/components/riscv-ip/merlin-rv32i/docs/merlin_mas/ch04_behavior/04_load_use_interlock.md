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

# Load-Use Interlock

## Detection

`merlin_hazard` raises `stall_ifid` (`stall_lu` in `merlin_core`) when the instruction in EX is a valid load (`idex_is_load`), its rd is not x0, and the rd matches a source field the instruction in ID reads. The fields are the raw `insn[19:15]` and `insn[24:20]`; whether the format reads them comes from the opcode through `f_reads_rs1` / `f_reads_rs2`, driven into the unit as `id_rs1_used` / `id_rs2_used`. rs1 is read by R-type, I-type ALU, loads, stores, branches and JALR; rs2 by R-type, stores and branches. The fields of LUI, AUIPC and JAL and the rs2 field of an I-type hold immediate bits, so `lw x5, 0(x1)` followed by `addi x6, x2, 5` does not stall although imm[4:0] = 5 (merlin-rv32i ISSUE-001; `cocotb_test_merlin_hazard_raw_field`).

The forwarding selects are not qualified: a select on an operand the instruction does not use steers a value nowhere. For the same reason RVFI reports address 0 and data 0 for an unread field (PRD section 4.4).

## Stall and Bubble Injection

This section will describe how `stall_ifid` holds the PC and IF/ID, while `id_ex_flush_eff` injects a bubble into ID/EX so the consumer is retried after the load writes back.

## Load-to-Branch Interlock

The branch compare and the JALR target read `br_rs1` / `br_rs2`, which never take load data from WB, so the load-align logic stays out of the redirect path (merlin-rv32i TASK-004). `stall_ldbr` holds a branch or JALR in ID one cycle when its source would come from MEM/WB and the producer now in EX/MEM is a load; the next cycle it reads the value through the regfile's WB bypass. `stall_ifid` is the OR of this and the load-use stall. A load directly ahead of a branch costs two bubbles (load-use, then this one); a load two ahead costs one.

## Waveform 4.3: Load-Use Bubble

> **Placeholder:** A GTKWave screenshot or Wavedrom figure will be added in a follow-on task. The waveform will be captured from `projects/components/riscv-ip/merlin-rv32i/dv/tests/GTKW/merlin_tb_top/merlin_tb_top.gtkw` and will show `stall_ifid`, the one-cycle bubble, and the consumer finally seeing the load data via forwarding from MEM/WB.

---

**Last Updated:** 2026-11-28
