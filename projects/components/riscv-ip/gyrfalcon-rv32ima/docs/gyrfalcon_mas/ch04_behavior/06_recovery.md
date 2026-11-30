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

## FLUSH_RESTART (built, stage 1)

A branch or JALR that resolves to a next PC other than its fall-through sets its ROB entry's mispredict bit. Nothing happens until it reaches the head. When it commits:

- its own effects commit (a JALR's rd enters the committed map);
- the ROB, the three stations, both ALU execute registers, the LSU's A and B stages and the uncommitted store-buffer entries are emptied;
- the speculative map takes the committed map (with this commit applied) and the free list's head returns to its committed head, which frees every in-flight allocation;
- the fetch register empties and the PC takes the resolved target.

Traps recover the same way, the trapping instruction included in what is discarded. The cost is the branch's wait to reach the head: work younger than the mispredicted branch runs on the wrong path in the meantime.

## CKPT_RESTORE (planned, stage 4)

See Chapter 4.9.
