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

# Recovery

Two modes (`RECOVERY_MODE`, G8), both shipped and run on identical batteries. They differ only in how a mispredicted branch or JALR is repaired. Traps, `mret` and `fence.i` recover the `FLUSH_RESTART` way at the head in both.

## FLUSH_RESTART (stage 1)

A branch or JALR whose resolved next PC differs from the one fetch followed sets its ROB entry's mispredict bit. Before stage 4 that was always the fall-through; with the predictor it is the guess. Nothing happens until it reaches the head. When it commits:

- its own effects commit (a JALR's rd enters the committed map);
- the ROB, the three stations, both ALU execute registers, the M unit, the LSU's A and B stages and the uncommitted store-buffer entries are emptied;
- the speculative map takes the committed map (with this commit applied) and the free list's head returns to its committed head, which frees every in-flight allocation;
- the fetch buffer empties and the PC takes the resolved target.

Traps recover the same way, the trapping instruction included in what is discarded. The cost is the branch's wait to reach the head: work younger than the mispredicted branch runs on the wrong path in the meantime.

## CKPT_RESTORE (stage 4, the default)

A conditional branch or JALR takes a checkpoint at dispatch (the speculative map, the free-list head, the store-buffer tail; four of them, G13). When it resolves mispredicted, the machine returns to that checkpoint in the same cycle: everything younger than the branch is dropped, everything older carries on, and fetch restarts at the resolved target. The branch then commits normally. Nested mispredicts resolve oldest-wins; a younger one resolving behind an older restore is dropped. Chapter 4.9 has the mechanism, the registered variant it was measured against, and the measurements.

Neither mode needs a busy-bit restore: a flush leaves every register in the committed map written, and a restore leaves every register in the checkpoint written or still owed by an older instruction in flight.
