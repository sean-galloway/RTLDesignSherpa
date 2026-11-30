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


# gatling_core

## Purpose

The barrel core: the rotation, one PC per context, per-context halt and run control, the stage registers between F, D, X and W, and the RVFI retire port. It instantiates the common-rv32i decode, immediate generator and ALU (shared with kestrel), and `gatling_regfile`.

## Interface

| Port | Dir | Stage | Description |
|---|---|---|---|
| `clk`, `rst_n` | in | | Clock; asynchronous-assert reset, synchronized internally (`reset_sync`, N=3) |
| `hart_run[NUM_HARTS-1:0]` | in | all | Per context: 1 = run, 0 = hold at RESET_ADDR (kills any of its instructions in flight) |
| `imem_ctx`, `imem_addr` | out | F | Fetch request: context and PC |
| `imem_rdata` | in | D | The fetched word, one cycle after the request (registered read) |
| `dmem_req`, `dmem_ctx`, `dmem_addr`, `dmem_wstrb`, `dmem_wdata` | out | X | Data access; `dmem_addr` is word-aligned, strobes and data lane-rotated |
| `dmem_rdata` | in | W | The load word, one cycle after the request |
| `halted[NUM_HARTS-1:0]`, `halt_cause[NUM_HARTS-1:0][3:0]` | out | | Per-context halt state (rv32i_pkg causes, plus 8 = done) |
| `done[NUM_HARTS-1:0]` | out | | Halted by ECTX |
| `xc_req`, `xc_ctx`, `xc_funct3`, `xc_reg0`, `xc_rs1`, `xc_imm` | out | X | The Xcell instruction in X (`XCELL_EN = 1`) |
| `xc_ok` | in | X | 1 = the Xcell instruction completes; 0 = stall |
| `xc_rdata` | in | W | POP rd / CFG rd value, one cycle after `xc_ok` |
| `rvfi_*`, `rvfi_ctx` | out | W | One retirement per cycle at most, tagged with its context; `rvfi_order` counts that context's retirements |

: Table 2.1: gatling_core ports

Parameters: `XCELL_EN` (default 0: the custom-0 opcode is illegal, as in every barrel-only build; `gatling_tetrad` sets 1), `NUM_HARTS` (default 4, the tetrad; at least the pipeline depth of 4, checked at elaboration, and not necessarily a power of two since the rotation counter wraps explicitly -- the context-index ports are `$clog2(NUM_HARTS)` wide) and `RESET_ADDR` (default 0; the board and the rv32ui battery use 0x8000_0000). `gatling_regfile` and `gatling_mem_bram` take the same `NUM_HARTS` and size their context arrays from it.

## The stages

Figure 1.1 (Chapter 1) draws the stages and the lanes between them; the table names the work and the registers each stage leaves behind.

| Stage | Context | Work | Registers out |
|---|---|---|---|
| F | `sel_q` | PC of the context to the instruction RAM | `d_valid`, `d_ctx`, `d_pc` |
| D | `d_ctx` | Fetched word decoded (rv32i_decode) and its immediate built (rv32i_imm_gen); register read issued with `{d_ctx, rs1}`, `{d_ctx, rs2}`; PC+imm and PC+4 formed | control bundle, `x_pc_imm`, `x_pc4`, `x_imm`, `x_insn` |
| X | `x_ctx` | Operands arrive from the register file; ALU, branch comparator, next PC, misalignment and halt; data access issued; Xcell instruction presented on `xc_*` and answered (`xc_ok`); the context's PC (or halt) written unless it stalled | `w_*`: the writeback value, load and Xcell selectors, RVFI fields |
| W | `w_ctx` | Load word (or `xc_rdata`) arrives; load aligned and extended; register write `{w_ctx, rd}`; RVFI beat | |

: Table 2.2: Work per stage

PC+imm and PC+4 are formed in D because both operands are known there, which keeps the adders off X; X only selects.

The common-rv32i blocks sit in D (`u_decode`, `u_imm_gen`) and X (`u_alu`); "The common-rv32i Blocks in gatling" at the end of this chapter lists their parameters and connections. The register file `u_regfile` is read in D with `rs1_addr = d_is_xc ? d_insn[11:7] : d_insn[19:15]` and `rs2_addr = d_insn[24:20]`, and written from W.

## Per-context state

The PC file `pc_mem[c]`, with its flag `pc_fresh[c]`, and `halted_q[c]`, `cause_q[c]` and `order_q[c]` are the only per-context state besides the register file. `hart_run[c]` low wins every update: the PC returns to RESET_ADDR and the halt and order clear. Otherwise the X stage updates the context it holds -- its PC to the next PC, or, if the instruction halts, its halt bit and cause (the PC is not advanced, as kestrel).

The PC file is a NUM_HARTS x 32 distributed RAM: X writes it at `x_ctx` and F reads it asynchronously at `sel_q`. The rotation keeps those on different contexts. A RAM has no reset, so `pc_fresh[c]` does that job. Reset sets it, and so does `hart_run[c]` low. The context's first PC write clears it, and while it is set F reads RESET_ADDR. A halt writes no PC and leaves the flag alone, so a context that halts on its first instruction still shows that instruction's address. `halted_q` and `cause_q` stay flops because the `halted` and `halt_cause` ports present every context at once.

Validity is carried per stage (`d_valid`, `x_valid`, `w_valid`) and re-qualified by `hart_run` of the stage's context at every stage (`f_valid`, `d_live`, `x_live`, `w_live`), so stopping a context kills its in-flight instruction in whichever stage holds it: no store, no PC update, no register write, no retirement.

The update rule per context, in priority order: `hart_run[c]` low sets `pc_fresh[c]` and clears the halt; otherwise, for the context in X, a halt sets `halted_q` and the cause, ECTX sets `halted_q` with cause 8, a stall changes nothing, and anything else writes `pc_mem[x_ctx] <= next_pc` and clears `pc_fresh`. The PC write enable is `pc_we = x_live & ~halt_now & ~x_stall & ~x_ectx`. The workbook [REF-12] sheet "D X-stage commit" tabulates the rule over every legal combination and proves the write enable minimal.

`order_q[c]`, the per-context RVFI order, counts that context's retirements in W and clears while the context is held.

## Halts (context-lock)

The X stage raises a halt for decode's causes (ecall, ebreak, illegal -- including the whole custom-0 opcode when `XCELL_EN = 0`, and its reserved funct3 111 when 1), a misaligned control-flow target (IALIGN=32) and a misaligned load or store, exactly as kestrel. The halting instruction retires as an RVFI trap beat in W -- the same cycle `halted[c]` rises -- with no register write and no memory access. The context's next F slot sees `halted_q[c]` and fetches nothing; the other three contexts are unaffected.

## Xcell and the interlock stall

With `XCELL_EN = 1`, D recognizes custom-0 with funct3 000-110 as Xcell. Every Xcell instruction names its register in insn[11:7] (PRD 3.1), so for them D issues the rs1 read from insn[11:7] instead of insn[19:15], and decode's illegal cause is dropped. POP and CFG write that register; the others read it.

In X the instruction goes out on the `xc_*` port and `gatling_xcell` answers `xc_ok` in the same cycle. When `xc_ok` is 0 the instruction stalls: `w_valid` stays low (no retirement, no RVFI beat, no register write), the PC is not written and `pc_fresh` is left alone, so the context's next F slot fetches the same instruction and it is presented again NUM_HARTS cycles later. Nothing else in the barrel changes -- the rotation never skips (PRD 3.3), and a stalled context costs the others nothing because their slots were never shared.

POP rd and CFG rd return their value on `xc_rdata` one cycle after X, in W, where it is selected ahead of the load path. ECTX completes like a halt without being a trap: the PC is frozen, `halted[c]` rises with cause 8 (HALT_DONE, outside kestrel's 0-5 and F) and `done[c]` with it, and the retirement beat has `rvfi_trap = 0`. funct3 111 stays illegal.

With `XCELL_EN = 0` every Xcell term is a constant zero and the core is the barrel it was; `xc_ok` and `xc_rdata` are ignored, and the instances that do not build Xcell tie them to zero.

## Writeback and RVFI

W selects the register write data as `xc_rdata` for an Xcell instruction, else the aligned load data for a load, else `w_wb` (the CSR-stub zero, the LUI immediate, the link, or the ALU result, formed in X). An Xcell instruction never loads (`x_dmem_req` is masked), so the order of the first two arms never matters. The register is written when `w_live & w_rd_wb`, where `w_rd_wb` already excludes x0 and a halting instruction.

RVFI follows kestrel_core's field rules: rd fields are zero when nothing is written, and memory fields are zero for a misaligned (halting) access. Two Xcell details: for POP and CFG `rvfi_rs1_addr` is insn[19:15] while `rvfi_rs1_rdata` is the value of insn[11:7] (the register D read for every Xcell instruction), and an ECTX beat reports `rvfi_pc_wdata = pc + 4` although the PC is frozen. Neither is checked by riscv-formal, which does not model custom-0.
