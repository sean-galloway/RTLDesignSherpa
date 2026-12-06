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

# Performance

## Throughput

| Measure | Value |
|---|---|
| Clocks per instruction, per context | `NUM_HARTS` (4 by default), exactly; measured CYCLES/INSTRET 4.004-4.005 on the board (DV requires [4, 4.1) and checks every pair of beats is exactly one window apart) |
| Instructions per clock, core, all contexts running | 1 |
| Taken-branch penalty | 0 |
| Load-use penalty | 0 |
| Xcell instruction that completes | `NUM_HARTS` clocks, like any other |
| Xcell instruction that waits | `NUM_HARTS` clocks per turn it waits, its own context only |
| A held or halted context's slot | empty: not given to another context |

: Table 5.1: Throughput

The shape of the table is the fine-grained multithreading trade as the textbooks state it: throughput across threads is bought with the latency of each thread (H&P6 §3.11; H&H §7.7.7). A context runs at a quarter of the clock and the core retires one instruction per clock. gatling's addition is that the clocks are exact. Because the context count is at least the pipeline depth, a context's next instruction is fetched after its last one has written its PC and its register, so there is no load-use or taken-branch penalty to hide, only the window (MAS chapter 4; [REF-3]). A held, halted or waiting context leaves its slot empty, so the other contexts keep exactly their own rate.

## Clock and area on the Nexys A7-100T

| Build | Clock | Notes |
|---|---|---|
| `build-bram`: `gatling_core` + `gatling_mem_bram` + UART bridge | 100 MHz, WNS +0.152 ns (IMPL=explore, 2026-10-21) | rv32ui 168/168; 2,281 LUT / 1,742 FF for the board top; 100 MIPS peak, 0.688 IPC over the battery (rounds wait for their longest image) |
| `gatling_core` alone, out of context, 10 ns (after the PC file moved to distributed RAM, TASK-004) | WNS +0.424 / +0.506 / +0.660 ns over three placer directives | 1,200 LUT (22 of them LUTRAM), 772 FF |
| `gatling_xcell` alone, out of context, 10 ns | WNS +4.002 ns | 383 LUT, 687 FF |
| `build-tetrad`: `gatling_tetrad` with alu-infer's bf16 profile | 4.6875 MHz, WNS +54.762 ns | Set by alu-infer's combinational rows, not by gatling (alu-infer TASK-010); gatling's own logic closes 100 MHz |

: Table 5.2: Measured clock and area

The X stage sets gatling's clock: register-file read, branch compare and halt resolution, ending at the context-state write enables (MAS chapter 7). Splitting X to go above 100 MHz is filed and deferred (TASK-003, Micro Architect: 100 MHz is good enough).
