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


# Design Philosophy and Machine Organization

## From kestrel to merlin

merlin is kestrel's ISA, pipelined (PRD §1). It keeps kestrel's decode, immediate generator, ALU, register file, halt contract and RVFI interface, and splits the single-cycle datapath into five stages separated by four pipeline registers. Everything new in merlin exists because of that split:

- **Pipeline registers** (`merlin_if_id`, `merlin_id_ex`, `merlin_ex_mem`, `merlin_mem_wb`) carry one instruction's record from stage to stage. Each is a struct from `merlin_pkg`; the struct is the contract between two stages ("Package Types and Top-Level Wiring").
- **Forwarding** gives an instruction in EX the result of the instruction one or two ahead of it before that result reaches the register file (P&H §4.8; H&P6 Appendix C).
- **Two interlocks** cover what forwarding cannot: a load's data arrives too late for the instruction directly behind it (the load-use stall), and the branch compare is kept off the load-data path (the load-to-branch stall).
- **Flushes** discard the two instructions fetched behind a taken branch or jump, and everything behind a halting instruction.
- **A WB-to-ID bypass** lets ID read a register in the same cycle WB writes it.

merlin predicts not taken: it fetches PC + 4 until EX says otherwise (PRD M2). It has no traps, no CSRs beyond kestrel's stub, no caches and no branch predictor; those are peregrine's (PRD §2).

## Pipeline Organization

### Figure 1.1: merlin_core pipeline

![merlin_core pipeline](../assets/graphviz/merlin_pipeline.png)

**Source:** [merlin_pipeline.dot](../assets/graphviz/merlin_pipeline.dot)

| Stage | Work | Main signals | RTL |
|-------|------|--------------|-----|
| IF | The PC addresses the instruction memory; IF/ID captures `{pc, imem_rdata}` | `pc`, `pc_d`, `imem_addr`, `imem_addr_next` | `merlin_core.sv:141-199` |
| ID | Decode, immediate, register read with the WB bypass, forwarding selects, both interlocks | `id_ex_d`, `id_fwd_a/b`, `stall_lu`, `stall_ldbr` | `merlin_core.sv:201-404` |
| EX | Operand forwarding, ALU, branch compare, redirect, misalign checks | `ex_rs1_fwd`, `br_rs1`, `alu_y`, `ex_flush`, `ex_target` | `merlin_core.sv:420-583` |
| MEM | Data request, store lane shift and strobes | `dmem_req`, `dmem_addr`, `dmem_wstrb`, `dmem_wdata` | `merlin_core.sv:585-638` |
| WB | Load align and extend, writeback select, register write, halt, RVFI | `wb_rd_wdata`, `halt_now`, `rvfi_*` | `merlin_core.sv:640-772` |

: The five stages

## Design Decisions

| Decision | As built | Why | Where |
|----------|----------|-----|-------|
| Branch resolution | EX, predict not taken, 2 bubbles on every taken branch, JAL and JALR | PRD M2 | "Branch Resolution and Flush" |
| Forwarding | EX/MEM and MEM/WB to both EX operands, EX/MEM wins; x0 never forwards | PRD M3 | "Forwarding" |
| Forwarding select timing | Computed in ID against the two older instructions and registered beside ID/EX | Takes the 5-bit compares out of the EX cone (common-rv32i ISSUE-001 row 3a) | `merlin_core.sv:332-404` |
| Load-use | One bubble when a load in EX feeds a register the ID instruction reads | PRD M4; "reads" is decoded from the opcode (merlin ISSUE-001) | `merlin_hazard.sv:109-112` |
| Load to branch | A branch or JALR fed by a load in MEM waits one more cycle | Keeps load align out of the redirect path (merlin TASK-004, common-rv32i ISSUE-001 row 3) | `merlin_core.sv:376-390` |
| Writeback value | `alu_y` already holds the link (PC + 4) and LUI's immediate from EX; WB picks load data or `alu_y` | Shortens the WB forward path (TASK-003) | `merlin_core.sv:554`, `:670-672` |
| Pipeline register resets | Only control fields reset and flush; payload is a plain enable flop | 811 -> 134 FDCE (common-rv32i ISSUE-001 row 2) | "Pipeline Registers" |
| Register file | `kestrel_regfile`, combinational read, no reset; x0 written to 0 during reset | Distributed RAM; PRD M7 | "kestrel_regfile" |
| Memory | Registered-read data memory, address in MEM, data in WB; `mem_wait` freezes the core | PRD M5 | "Memory and mem_wait" |
| Halt | Decided in WB, latched in `halt_q`, PC frozen, younger instructions flushed | kestrel's contract, PRD M6 | "Halt" |

: Design decisions as built

## Cycle Costs at a Glance

| Event | Cycles lost | Shown in |
|-------|-------------|----------|
| Dependent ALU instruction, any distance | 0 | Figure 4.1 |
| Load followed directly by a user of its result | 1 | Figure 4.5 |
| Load followed directly by a branch or JALR using it | 2 | Figure 4.6 |
| Load, one instruction, then a branch or JALR using it | 1 | Figure 4.6 |
| Taken branch, JAL, JALR | 2 | Figure 4.3 |
| Each cycle of `mem_wait` | 1 | Figure 4.8 |

: Cycle costs (each figure is a simulation of the RTL)

---

**Last Updated:** 2026-11-29
