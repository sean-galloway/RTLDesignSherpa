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

# Trap and Interrupt Behavior

**Built (stage 1)** unless marked.

## Taking a trap

A trap is taken at the ROB head, never earlier:

1. The exception is recorded in the instruction's ROB entry when it is detected (decode, ALU, LSU address stage, or the head CSR unit for an illegal CSR access).
2. When the instruction is at the head and has completed, the core writes `mepc` (its PC), `mcause`, `mtval`, clears `mstatus.MIE` into `MPIE`, redirects fetch to `mtvec` and flushes every younger instruction.
3. The trapping instruction retires on RVFI as a trap beat: `rvfi_trap = 1`, no rd write, no memory access, `rvfi_pc_wdata = mtvec`, `rvfi_trap_cause = mcause`.

Nothing younger than the trapping instruction has written the committed map, the CSR file or memory: the store buffer's uncommitted entries are dropped by the flush; committed (older) stores still drain.

## Interrupts

Sampled at the head: when `rv32_csr`'s registered interrupt decision is pending and enabled and an instruction is at the head, that instruction is interrupted instead of committing (it reports as a trap beat with the interrupt `mcause`). An empty ROB takes no interrupt until an instruction arrives at the head. The registered decision is cleared for the cycle of a CSR write, a trap or an `mret`, so a write that disables interrupts is never followed by an interrupt on the old enables. After an `mret`, the next instruction is not interruptible until it leaves the head.

**Not yet tested**: interrupts are built in stage 1 but exercised only by the stage-5 interrupt suite (TASK-001 stage-1 record).

## mret and fence.i

Both are serializing: they dispatch into an empty ROB and execute at the head. `mret` restores `MIE` from `MPIE` and redirects to `mepc`; `fence.i` waits until the committed stores have drained, then redirects to the next instruction (stage 5 adds the D\$ clean-all and I\$ invalidate).

## Recovery from a mispredict

Not a trap. Under `FLUSH_RESTART` it uses the same machinery: a branch or JALR whose resolved next PC is not the one fetch followed commits normally and then flushes everything younger, and fetch restarts at its resolved target. Under `CKPT_RESTORE` (the default from stage 4) the machine returns to the branch's dispatch-time checkpoint one cycle after it resolves, keeping everything older; the branch later commits normally. Traps, `mret` and `fence.i` flush at the head in both modes.
