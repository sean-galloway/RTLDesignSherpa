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

# Rename and the Free List

**Built (stage 1)**; the structure is in Chapter 2.2.

## Why renaming removes WAR and WAW

Each write of an architectural register gets a fresh physical register, so a later write can never overwrite a value an earlier reader still needs (WAR), and two writes never race for the same storage (WAW). Only true dependences remain, carried as physical tags. The stage-1 rename suite checks both: a register written five times in a row, readers between the writes see the write before them; a reader that waits on a load still sees the old value after an independent younger write to the same register executes first.

## x0

x0 never renames: decode never allocates for rd = x0 (`d_has_rd` is 0), so the instruction's result goes nowhere, and every read of x0 renames to p0, which is never busy and reads zero.

## Commit and freeing

The previous mapping of rd (`pd_old`, read at dispatch) is freed when the instruction commits, not earlier: until then an older instruction, or a flush back to the committed state, may still need it.

Under `CKPT_RESTORE` (stage 4) a branch or JALR snapshots the speculative map and `r_head` at dispatch (after its own rename); a restore puts both back, which returns every register a younger instruction popped. The slots between the checkpoint's head and `r_head` are untouched in the meantime: commits push at `r_tail`, which only reaches slots popped by instructions older than the branch.

## Free-list exhaustion

The free list is empty exactly when `ROB_ENTRIES` instructions that each allocated are in flight, which is a full ROB. The rename suite's test 5 builds that state (a head load waiting on a partial overlap, the buffer unable to drain while younger loads keep the data port busy) and counts the cycles with the ROB full and the free list empty (8 at stage 1).
