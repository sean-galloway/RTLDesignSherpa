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

1. The exception is recorded in the instruction's ROB entry when it is detected (decode, ALU, LSU address stage, or the head CSR unit for an illegal CSR access); an A op's fault (gyrfalcon-A, stage 6) is found by the head A unit, at the head.
2. When the instruction is at the head and has completed, the core writes `mepc` (its PC), `mcause`, `mtval`, clears `mstatus.MIE` into `MPIE`, redirects fetch to `mtvec` and flushes every younger instruction.
3. The trapping instruction retires on RVFI as a trap beat: `rvfi_trap = 1`, no rd write, no memory access, `rvfi_pc_wdata = mtvec`, `rvfi_trap_cause = mcause`.

Nothing younger than the trapping instruction has written the committed map, the CSR file or memory: the store buffer's uncommitted entries are dropped by the flush; committed (older) stores still drain.

## Interrupts

Sampled at the head: when `rv32_csr`'s registered interrupt decision is pending and enabled and an instruction is at the head, that instruction is interrupted instead of committing (it reports as a trap beat with the interrupt `mcause`). An empty ROB takes no interrupt until an instruction arrives at the head. The registered decision is cleared for the cycle of a CSR write, a trap or an `mret`, so a write that disables interrupts is never followed by an interrupt on the old enables. After an `mret`, the next instruction is not interruptible until it leaves the head.

Two more cases are not interruptible (stage 5, the cached build): an uncached load in the LSU's address or writeback stage (it is the head, and its read cannot be undone), and a `fence.i` whose cache sequence has started (`fencei_req`). A third in gyrfalcon-A (stage 6): an LR, SC or AMO once the head A unit has started it (its read or write has issued; an AMO re-executed would apply twice). The interrupt is taken on the next instruction. An interrupt (any trap) also clears the LR/SC reservation, so an SC after the handler fails.

**Tested (stage 5):** the CLINT's timer and software interrupts (`clint_basic`), TB-driven interrupts at random points (`irq_basic`: 66 to 81 per run, a quarter of them on a load or store) and aimed at a load or store waiting on the memory (`irq_lock`), and interrupt latency over long divides (the M latency test), in both recovery modes and on both builds.

## mret and fence.i

Both are serializing: they dispatch into an empty ROB and execute at the head. `mret` restores `MIE` from `MPIE` and redirects to `mepc`; `fence.i` waits until the committed stores have drained, then redirects to the next instruction. In the cached build it also waits, after the drain, for `gyrfalcon_top` to clean the D\$ and invalidate the I\$ (peregrine's P10 order), so code written by stores is fetched from memory.

## Bus errors (stage 5, the cached build)

| Source | Report |
|--------|--------|
| I\$ refill | Instruction access fault, precise: mcause 1, mtval the PC, `rvfi_insn = 0` |
| Load (amber fill or the uncached port) | Load access fault, precise: mcause 5, mtval the byte address |
| Store (its drain) | Imprecise: platform interrupt 16 (mcause `0x8000_0010`), `mbuserr` = the word address |
| LR's read (gyrfalcon-A) | Load access fault, precise: mcause 5, mtval the address; rd and the reservation untouched |
| AMO's read (gyrfalcon-A) | Store/AMO access fault, precise: mcause 7, mtval the address; no write issued, rd untouched |
| SC's or AMO's write (gyrfalcon-A) | Imprecise, as a store's: platform interrupt 16 |
| amber dirty write-back | Imprecise: platform interrupt 16, `mbuserr` = the line address |

: Bus-error reports

A store drains after it commits, so by the time its error arrives it and younger instructions have retired; it is reported the way amber's failed write-back already was (the stage-5 review's option a). `mbuserr` (`0x7C0`) reads `{addr[31:2], overflow, valid}`; a write clears it.

## Recovery from a mispredict

Not a trap. Under `FLUSH_RESTART` it uses the same machinery: a branch or JALR whose resolved next PC is not the one fetch followed commits normally and then flushes everything younger, and fetch restarts at its resolved target. Under `CKPT_RESTORE` (the default from stage 4) the machine returns to the branch's dispatch-time checkpoint in the cycle it resolves (a cycle later in the registered variant), keeping everything older; the branch later commits normally. Traps, `mret` and `fence.i` flush at the head in both modes.
