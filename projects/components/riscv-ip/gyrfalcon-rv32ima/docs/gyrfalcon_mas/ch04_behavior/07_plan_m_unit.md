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

# Plan: the M Unit (Stage 2)

**Planned.** PRD §4.4, G11. The design below is the proposal for review.

## What changes

- Decode with `M_EXT = 1`; `misa.M` reads 1; spike runs `rv32im`.
- M ops are steered to **ALU1's station** only (G11 keeps the spec's three stations). An M entry is eligible (`elig`) only while `rv32_mdu` is idle; ALU ops in the same station keep issuing past a waiting or running M op.
- On select, an M op goes to `rv32_mdu` (`start` with funct3 and the two operand values), not to ALU1's execute register; ALU1's execute register is empty that cycle. The unit's tag, ROB index and `has_rd` are latched beside it.
- The unit is non-pipelined with a busy bit (`idle = 0`): 33 cycles iterative, 1 on a divide early-out, 2 with `MUL_DSP`. Its result is held (`done`) until consumed.
- **CDB1 arbitration** (G11, LSU first, the loser holds a cycle): in a cycle, CDB1 is the LSU's B stage if it has a load, else the M unit's held result, else ALU1. ALU1's select is disabled when either the LSU (load in A) or the M unit (result done and not losing to the LSU next cycle) will need CDB1 next cycle. `consume` pulses when the M result drives CDB1; completion goes on port 1 with it.
- **Cancel**: a flush cancels the unit (`cancel`) whether or not the M op is the one discarded, because a flush in stage 2 is `FLUSH_RESTART`: everything in flight is discarded. Stage 4 changes this to an age compare (cancel only if the M op is younger than the mispredicted branch).
- **Interrupts during an M op**: an M op at the ROB head and not done is interrupted like any head instruction (the unit is cancelled by the flush) and re-executes after the handler. The mret progress rule makes it uninterruptible on its second run if it is the first instruction after the `mret`, which removes the stage-2 livelock peregrine found (peregrine TASK-007): an interrupt re-raised faster than 33 cycles can no longer cancel it forever.

## Gate

rv32um and riscv-arch-test M in spike lockstep; a directed test where independent ALU and load work executes past a busy divide (it cannot retire past it: commit is in order), counted off internal signals as completions of instructions younger than the M op while the unit is busy; a mispredict while the M unit is busy.

## Open question for review

- The `MUL_DSP` build's 2-cycle multiply could share the unit with the iterative divide (as in peregrine) or be a separate pipelined multiplier on ALU1. The proposal keeps one unit (peregrine's `rv32_mdu` unchanged).
