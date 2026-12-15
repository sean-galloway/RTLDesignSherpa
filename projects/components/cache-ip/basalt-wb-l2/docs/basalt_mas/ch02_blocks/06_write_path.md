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

# Write Path

**Unit:** `basalt_ctrl`, the **write slots**: `WR_SLOTS` of them (2 to 4; two since ISSUE-005, the parameter since TASK-003), so that many upstream writes at a time. The AW, W, W-head and B pointers each step through the slots in turn, so writes are taken, fed and answered in AW order. `s_axi_awready` is high while the slot the next AW goes to is idle, and a slot returns to idle when its `BRESP` is taken. The W line buffer holds `WR_SLOTS` lines, rounded up to a power of two (16 beats at 2 slots, 32 at 3 or 4). Each slot runs the sequences below for its write.

| Class | Verdict | Sequence | `BRESP` |
|---|---|---|---|
| `LINE` | `HIT` | the slot owns the way; Dirty set at the verdict; fence; 8 beats from the W line buffer into the way, each as soon as it is in | after the last beat is written |
| `LINE` | `ALLOC` | the victim way takes the new tag (Valid, Dirty) at the verdict; a dirty victim takes a victim entry; after the copy and the fence, 8 beats into the way | after the last beat is written |
| `PART` | `HIT` | the slot owns the way; Dirty set; fence; the beats merged under their strobes, each as soon as it is in | after the last beat is written |
| `PART` | `PASS` | the slot owns the line; AW and W to the master write side | memory's `BRESP` |
| `EP` | `TAKE` | the slot owns the burst's line range and walks it (Chapter 2.2); then AW and every W beat to memory, unsplit | memory's `BRESP` |

: Table 2.7: Writes

**The early lookup (ISSUE-002).** A write is looked up from the cycle after its AW, while its W beats are still arriving. A hit does not depend on the strobes: a whole-line hit and a merge both write each beat under its strobes. So a hit takes the way at that verdict, and the array takes each beat the cycle after it enters the W line buffer. A miss does depend on them, since `ALLOC` needs a whole line and every strobe. A miss whose beats are not all in at the compare is therefore deferred (`DEFER`, no state change but a flag), and the slot is looked up again once `WLAST` is in. The class, and with it whether the hit counts as `cnt_wr_hit` or `cnt_wr_merge`, is known only at `WLAST`. So an early hit's event is held until then and sent in the next cycle with no verdict (Chapter 4.1); its `BRESP` waits for that event. A whole-line write hit with the beats back to back gives `BRESP` 12 cycles after the AW, against 21 before (Chapter 3.1).

**The copy starts at the verdict (2026-12-06).** A slot that takes `HIT` or `ALLOC` sets its `go` at the verdict when no unfinished read-hit job holds the {set, way} (the fence). The lookup port is shared, so no new hit job can appear in the same cycle. Otherwise `W_ARR` sets `go` once the fence clears.

**The copy follows the victim's copy-out (TASK-004, 2026-12-07).** A dirty victim no longer holds `go`. An allocation that evicted a dirty line writes each beat into the way only once the victim copy engine has read that beat of the way on an earlier cycle (`vic_rd_e` names the slot's entry and the beat is below `vic_rd_n`), so the copy-out always reads the old data, for INCR and WRAP 8 beat orders alike. The write follows the copy-out about two cycles behind instead of waiting the whole 11 for `copied`; once the slot sees its victim copied it drops the hold (`r_ws_vh`), so a later reservation of the entry cannot stall it. A dirty allocation's slot time fell from 30 to 21 cycles in the latency probe. This saves one cycle on every write that copies (Table 3.2). The write stream is still bound at about 11 cycles a line by the two slots, each held from AW to `BRESP`: basalt ISSUE-006. onyx's write port carries one write from selection to `BRESP` (onyx MAS 2.6), so every cycle cut here is serial across the masters.

A write slot reserves its way while it writes, so no allocation chooses it; its line, or its range, is owned until the last array beat or memory's `BRESP`. A write needs no MSHR.

**Two write slots (ISSUE-005).** With one slot, an allocating write held the port from its AW to its `BRESP`: the beats came in, the lookup ran after `WLAST` (a miss waits for the strobes), the 8 beats were copied, and only then was the next AW taken. On the Nexys A7 rig that was 22 cycles per line against the bypass's 8.3, at any queue depth from 4 up. The second slot takes the next write while the first finishes, so its beats come in and its lookup runs during the first one's copy. Three one-bit pointers, each alternating between the slots, keep the order:

- AW goes to slot `r_wa`, and W beats to slot `r_ww` until its `WLAST` (AXI gives W in AW order);
- the W line buffer holds two lines, and only slot `r_wd`, whose beats are at its head, copies them into the array or sends them to memory;
- `BRESP` comes from slot `r_wb`, the oldest write, so B is in AW order.

A write is a lookup candidate only once every older write (AW order, from the B pointer) has its verdict, and the pick takes the oldest candidate. From its verdict an older write owns its line (or range), so a younger write to the same line waits on the older's busy bit and cannot overtake it. Each slot has its own busy bit (the busy vector is `M + V + 2 x WR_SLOTS + 1` wide: each slot also has a claim bit, set while it waits after a `WAIT` verdict, Chapter 2.2), so a read waiting on one write is offered again when that write is done, not when every slot is idle. An end-point write waits on every other slot whose range overlaps its own. A pass-through or end-point write goes to memory only while no other slot has one waiting for memory's `BRESP`: the master port takes one write per ID at a time. At `WR_SLOTS` 2 every one of these rules is the ISSUE-005 RTL, cycle for cycle.

Measured: on the Nexys A7 rig the write pass of a cold region that fits went from 22.0 to 11.0 cycles per line (the bypass 8.3), from 2.6x the bypass to 1.3x; over capacity from 3.2-3.6x to 1.8-2.2x. In simulation 16 allocating writes from four writers took 183 cycles from the first AW to the last `BRESP`, against 351 with one slot (Chapter 3.1); 175 since the copy starts at the verdict; 140 (8.75 a line) with three slots, and 140 with four, where the W channel and the one copy engine bound it (TASK-003). On the onyx rig nothing moved: onyx's write port carries one write at a time, so basalt never holds two there.

**Why the early `BRESP` is safe (T4).** basalt is the point of coherency for its address range (HAS 2.3): every read of the line, by anyone, enters basalt and finds the line either in the array with the new bytes or owned, and waits. Memory is stale while basalt holds a dirty line, and nothing may read memory except through basalt.

**What a write's `BRESP` depends on:** the W line buffer, the fence (bounded, Chapter 2.3), the write port (at most one fill burst), a victim entry and the copy for an allocation, memory's W and B for a pass-through. Never upstream R (Chinnakonda §7.7.1, §10.8.2: once accepted, a write must complete without depending on any other operation), with the one exception of a write that waits on a pass-through read longer than 8 beats to the same line (Chapter 2.3).
