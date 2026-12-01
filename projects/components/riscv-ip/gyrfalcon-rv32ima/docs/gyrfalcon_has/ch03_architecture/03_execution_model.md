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

# Out-of-Order Execution Model

What follows is what an observer outside the core can rely on, and what it cannot.

## What is guaranteed

- **Program order at retire.** Instructions retire in program order, up to two a cycle (stage 3; one in the scalar build), and RVFI reports them in that order. Every retire is checked against spike in the TB.
- **Precise traps.** At a trap, all older instructions have committed and no younger instruction has changed architectural state (registers, CSRs, memory).
- **Stores reach memory in program order and only after commit.** A store executes speculatively into the store buffer; the buffer writes memory only for committed stores, oldest first. A store on a wrong path, or younger than a trap, never reaches memory.
- **A hart sees its own memory accesses in program order.** A load returns the value of the youngest older store to the same bytes, whether that store is still in the buffer (forwarded) or already in memory.
- **An A op is atomic and ordered** (gyrfalcon-A, stage 6). LR, SC and the AMOs execute alone at the ROB head, after every older store has drained: nothing older is in flight and no younger load has issued (a load dispatched behind an A op waits until it commits), so every `aq` / `rl` ordering holds by construction (PRD G21; on one hart they are unobservable anyway). No interrupt splits an AMO's read from its write, and an A op on a wrong path is removed before it executes. Younger non-load work (ALU, M, stores into the buffer) dispatches and executes around it.

## What is not guaranteed

- **Execution order.** Independent instructions execute in any order. A load may read memory before an older independent instruction executes.
- **Speculative reads.** A load on a wrong path may read memory and then be discarded. The cacheless and cached builds read only cacheable memory speculatively; the **uncached window** (stage 5, `UC_BASE` / `UC_MASK`) is read only by the instruction at the ROB head, with every committed store drained and no interrupt allowed while the read is in flight, because an MMIO read can have side effects that cannot be undone (G15).
- **Timing.** The number of cycles between two retirements depends on dependences, structural limits and recovery; it is reported, not specified (PRD §2).

## Memory disambiguation

Conservative (G14): a load issues only when every older store has its address. There is no memory-dependence prediction and no load replay on a violation, because a violation cannot happen. A load that partially overlaps an older store (the store covers some, not all, of its bytes) waits until that store has drained to memory.

## Serializing instructions

CSR instructions, `mret`, `ecall`, `ebreak` and `fence.i` dispatch only into an empty ROB, execute alone at the head and let the front end continue behind them (G17). Software sees ordinary in-order semantics; the cost is a pipeline drain at every such instruction, which CSR-heavy code pays in CPI.

## Recovery

A mispredicted branch or JALR is repaired, and the speculative state rolled back, one of two ways (G8, `RECOVERY_MODE`):

| Mode | When the repair happens | Stage |
|------|-------------------------|-------|
| `FLUSH_RESTART` | When the mispredicted branch reaches the ROB head: everything younger is discarded, the committed map becomes the speculative map, fetch restarts at the resolved target | **Built (1)** |
| `CKPT_RESTORE` | In the cycle the branch resolves (a registered variant, a cycle later, lost the G22 A/B): the checkpoint taken at its dispatch is restored in one cycle, younger work is discarded by an age compare, fetch redirects | **Built (4), the default** |

: Recovery modes

Both produce the same retire trace; only cycle counts differ, and the difference is a measured book result. Traps always recover the `FLUSH_RESTART` way, in both modes.
