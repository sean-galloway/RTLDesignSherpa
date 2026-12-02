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

# The Life of an Instruction

**Built (stages 1-4).**

1. **Fetch.** The PC addresses the instruction port and the predictor; at the edge one or two words of the aligned pair enter the fetch buffer, as many as it has room for, each with its guess. A word predicted taken is the last one taken, and fetch continues at its target (stage 4).
2. **Dispatch** (one cycle, if not stalled; up to two a cycle, slot 0 older, from stage 3): decode; rename (sources from the speculative map, rd from the free list); a ROB entry at the tail; a station entry (ALU0 / ALU1 / LS), a store-buffer entry for a store; a checkpoint for a branch or JALR under `CKPT_RESTORE` (stage 4); nothing more for an instruction that completes at dispatch (a decode exception, a fence) or executes at the head (a serializing instruction).
3. **Wait** in the station until both sources are ready (and, for a load, every older store has its address).
4. **Issue.** The station selects it (oldest ready first); its operands come from the PRF or from this cycle's CDB.
5. **Execute.** ALU: one cycle, result on its CDB, completion on its port; a branch or JALR is checked against the next PC fetch followed, and under `CKPT_RESTORE` a mispredict restores its checkpoint in the same cycle (the default; `RESTORE_REG = 1` restores the next cycle). LSU: stage A (address, misalignment, store into the buffer, or the load's buffer search), stage B (the load's word, onto CDB1).
6. **Complete.** The ROB entry is marked done, with its exception, next PC and RVFI fields.
7. **Commit**, when it is the head and done (up to two a cycle from stage 3: the entry behind the head commits with it when both are plain done instructions): the committed map takes rd, the old mapping is freed, a store's buffer entry becomes committed, RVFI reports it. A trap, `mret`, `fence.i` or (under `FLUSH_RESTART`) a mispredict flushes everything younger and redirects fetch. A committing branch or JALR trains the predictor.
8. **Drain** (stores): from the buffer to memory, after commit, oldest first.

An instruction can be discarded at any point before commit by a flush or a restore from an older instruction; nothing it did is then architecturally visible (its register write landed in a physical register that the flush returns to the free list; its store entry is dropped; it never trained the predictor; a load it issued only read).
