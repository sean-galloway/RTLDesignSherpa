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

# Purpose and Scope

## What gatling is

gatling is the per-tetrad compute engine of the tile (PRD 1). It is one RV32I processor with `NUM_HARTS` hardware contexts (four by default: one per cell of the tetrad) sharing one datapath. Each context runs its own program from its own memory, and through the Xcell custom-0 instructions (PRD 3.1) it drives its own cell: it pops operand lines from the cell's input memory into the cell's alu-infer ALU or into a register, and it pushes ALU results or register values into the cell's result memory. Each context executes one instruction per `NUM_HARTS` clocks; together they execute one per clock.

The organization is the oldest form of hardware multithreading. Thornton's CDC 6600 ran its ten peripheral processors through one shared execution unit in strict rotation (papers, entry 16; H&P6 App. M.5). The Denelcor HEP let a process issue only when its previous instruction had left the pipeline (papers, entry 17). The textbooks call the scheme fine-grained multithreading: switch threads every cycle, round-robin (H&P6 §3.11; P&H §6.4; H&H §7.7.7). They present the interleave as a way to hide stalls. gatling fixes the thread count at or above the pipeline depth, and at that point the pipeline hazards are not hidden but gone. The barrel model [REF-3] works through the argument with measurements.

## Scope

| In scope (built and verified) | Out of scope |
|---|---|
| The RV32I base ISA, with kestrel's opcode map and halt contract (unpriv §2) | Traps, `mtvec`/`mepc`/`mcause`, interrupts, privilege modes |
| The seven Xcell instructions (POP, PUSH, ECTX, FLUSH, KICK, WAIT, CFG) on custom-0 | The M, A, C, F and Zicsr extensions; Zicntr counters |
| `NUM_HARTS` contexts (at least 4), each with its own PC, register file, halt state and run bit | Caches, a bus master port, more than one outstanding access |
| Per-context halts (context-lock) and per-context run control | The rest of the cell: delta node, rx demux, packetizer, credit block, cfg registers (compute-eng-ip cell TASK-001/002) |
| The riscv-formal RVFI retire port, tagged with its context | A debug module |
| A board memory system: one bank per context, an AXI4-Lite loader, per-context status registers | |

: Table 1.1: Scope

## The builds

| Build | Top | What it is |
|---|---|---|
| Barrel only | `gatling_core` (`XCELL_EN = 0`) | The core with integrator memories; custom-0 is an illegal instruction |
| Board barrel | `gatling_core` + `gatling_mem_bram` | Nexys A7 `build-bram`: the rv32ui battery on four contexts at once, loaded over UART |
| Tetrad | `gatling_tetrad` | The core with `XCELL_EN = 1`, the Xcell unit (`gatling_xcell`) and, per context, a cell's input memory, alu-infer ALU and result memory |
| Board tetrad | `gatling_tetrad` + `gatling_mem_bram` + a cell harness | Nexys A7 `build-tetrad`: the tetrad program on four cells, golden-identical |

: Table 1.2: The gatling builds

## Status

The barrel passes the riscv-tests rv32ui battery on all four contexts at once (168 runs, four different images side by side), riscv-arch-test 3.10.0 rv32i_m/I, a constrained-random fuzz battery against kestrel's golden interpreter and spike, and riscv-formal (42 checks on context 0 with the other contexts unconstrained). It runs at 100 MHz on the Nexys A7-100T. The tetrad runs a hand-assembled four-cell program against alu-infer's golden model in DV and on the board, and a bounded-liveness proof shows that no Xcell interlock can wait forever outside the program contract (Chapter 3). Chapter 7 summarizes the evidence; the MAS [REF-1] chapter 5 has the detail.

## How this book is organized

Chapter 2 places gatling in a system. Chapter 3 is what a program sees: the ISA, the per-context machine state, the Xcell instructions and the board address map. Chapter 4 is the port-level contract of each top. Chapter 5 gives the timing a program can rely on and the measured clock. Chapter 6 is the integrator's checklist, and Chapter 7 the verification summary. How each block is built is the companion GATLING MAS.
