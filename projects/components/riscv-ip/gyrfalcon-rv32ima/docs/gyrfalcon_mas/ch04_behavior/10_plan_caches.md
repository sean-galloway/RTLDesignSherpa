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

# Plan: Caches, Fabric and CLINT (Stage 5)

**Planned (reviewed 2026-11-29).** PRD §4.5, G15, G16. Decisions at review are recorded below.

## gyrfalcon_top

The core plus `rv32_icache` (`FETCH_W = 2`, `AXI_DW = 64`), amber (blocking, MESI with the snoop port tied idle, 1-cycle hit), `rv32_uc_axi` (the uncached window `UC_BASE` / `UC_MASK`), `rv32_clint` and `rv32_axi4_arb`, behind one AXI4 master: peregrine_top's interface, so the system glue (hive) serves both cores.

## Stalls: per port, not global (decided)

peregrine's cached build holds the whole core (`mem_wait`) on an I\$ or D\$ wait. For an out-of-order core that throws away the overlap the machine exists for: execution could continue while fetch waits on a refill, and ALU work could continue while one load waits on a D\$ miss. The proposal:

- **Fetch** waits on the I\$ (`stall`): the fetch buffer does not fill; dispatch, execute and commit continue on what is already in flight.
- **D-side** waits on amber: the LSU's stage B holds its load until amber answers (and A and the drain wait behind it); the ALUs, stations and commit continue. CDB1 arbitration already lets the load writeback wait.
- `mem_wait` stays as an input for the cacheless DV top and is tied low in `gyrfalcon_top`.

Decided at review (owner, 2026-11-29: "follow the choices leading to the best performance"): per-port stalls.

## Uncached window

A load to the window becomes eligible only when it is the ROB head (a station eligibility term); a store to it drains through `rv32_uc_axi` after commit. An uncached access never forwards from the buffer and never executes speculatively (G15).

## fence.i

At the head, after the committed stores drain: amber's clean-all, the I\$ invalidate, then the commit and the redirect to PC + 4 (peregrine's P10 sequence).

## Bus errors

- Instruction access fault: the I\$ refill error rides with the fetched word, completes at dispatch as `EXC_IFAULT` and traps at the head (precise).
- Load access fault: the D\$ or uncached error completes the load with `EXC_LFAULT`; precise at the head.
- Store access fault (**decided: option (a)**, owner 2026-11-29, best performance: no extra D\$ access per store). A store drains after it commits, so an error on its drain arrives when the store and younger instructions have retired: it cannot be precise the way peregrine's is (peregrine writes at its commit point). Options: (a) report a drain error as an imprecise bus error, platform interrupt 16 with `mbuserr`, like amber's failed write-back; (b) probe the store's line at execute (an extra D\$ access per store) so the fault is known before commit. The proposal is (a), the PRD's existing imprecise mechanism.

## Gate

Everything at `CACHE_EN = 1`, `fence.i` through the caches, the interrupt suite (peregrine's `irq_basic` / `irq_lock` programs and an interrupt during an M op, a D\$ miss and a wrong path), the bus-error suite.
