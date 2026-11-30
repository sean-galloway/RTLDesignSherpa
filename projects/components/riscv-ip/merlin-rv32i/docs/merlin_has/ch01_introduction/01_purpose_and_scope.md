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


# Purpose and Scope

## What merlin Is

merlin-rv32i is the second rung of the RISC-V falcon suite: kestrel's RV32I, pipelined into five stages (IF, ID, EX, MEM, WB), single issue and in order (PRD §1, M1). It is the rung where hazards appear: the lesson it teaches is the pipeline register, operand forwarding, the load-use bubble and the control-hazard flush. It also sets the stage boundaries, hazard unit and RVFI retire point that peregrine (rung 3) extends with traps, a predictor and an M unit.

merlin shares its ISA package, decode, immediate generator and ALU with the other falcons (common-rv32i) and uses kestrel's register file unchanged, so moving from kestrel to merlin changes the machine's timing, not its ISA: the same programs run, the same rv32ui battery passes, the same spike lockstep holds.

## What This Document Covers

| In scope | Where |
|----------|-------|
| RV32I base integer ISA and the CSR stub | ISA Scope |
| Programmer-visible state, reset, halt state | Programmer-Visible Machine State |
| Ports, parameter, timing classes | merlin_core Port Specification |
| Instruction and data memory timing, `mem_wait` | Memory Contract |
| Halt causes, halt timing, the trap beat | Halt and Trap Behavior |
| Cycle costs, FPGA area and timing | Performance |
| Filelists, instantiation, memories, RVFI | Integration |
| What the DV suite and formal checks cover | Verification Summary |

: Scope

## What merlin Is Not

These are deliberate (PRD §2):

- **No branch prediction**: predict not taken; every taken branch, JAL and JALR costs two cycles.
- **No traps**: an exception halts the core with a cause (kestrel's contract); machine-mode CSRs are peregrine's.
- **No M, A, F, D or C extension**; M encodings decode as illegal instructions.
- **No caches, no MMU, no bus protocol**: flat Harvard memory ports with a single hold input.
- **No counters** (Zicntr): CSR reads return 0.
- **Single issue, in order.**

---

**Last Updated:** 2026-11-29
