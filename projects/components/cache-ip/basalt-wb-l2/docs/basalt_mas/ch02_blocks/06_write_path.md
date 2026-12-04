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

**Unit:** `basalt_ctrl`, the **write slot**. One upstream write at a time: `s_axi_awready` is high only while the slot is idle, and the slot returns to idle when its `BRESP` is taken.

| Class | Verdict | Sequence | `BRESP` |
|---|---|---|---|
| `LINE` | `HIT` | the slot owns the way; Dirty set at the verdict; fence; 8 beats from the W line buffer into the way, each as soon as it is in | after the last beat is written |
| `LINE` | `ALLOC` | the victim way takes the new tag (Valid, Dirty) at the verdict; a dirty victim takes a victim entry; after the copy and the fence, 8 beats into the way | after the last beat is written |
| `PART` | `HIT` | the slot owns the way; Dirty set; fence; the beats merged under their strobes, each as soon as it is in | after the last beat is written |
| `PART` | `PASS` | the slot owns the line; AW and W to the master write side | memory's `BRESP` |
| `EP` | `TAKE` | the slot owns the burst's line range and walks it (Chapter 2.2); then AW and every W beat to memory, unsplit | memory's `BRESP` |

: Table 2.7: Writes

**The early lookup (ISSUE-002).** A write is looked up from the cycle after its AW, while its W beats are still arriving. A hit does not depend on the strobes: a whole-line hit and a merge both write each beat under its strobes. So a hit takes the way at that verdict, and the array takes each beat the cycle after it enters the W line buffer. A miss does depend on them, since `ALLOC` needs a whole line and every strobe. A miss whose beats are not all in at the compare is therefore deferred (`DEFER`, no state change but a flag), and the slot is looked up again once `WLAST` is in. The class, and with it whether the hit counts as `cnt_wr_hit` or `cnt_wr_merge`, is known only at `WLAST`. So an early hit's event is held until then and sent in the next cycle with no verdict (Chapter 4.1); its `BRESP` waits for that event. A whole-line write hit with the beats back to back gives `BRESP` 13 cycles after the AW, against 21 before (Chapter 3.1). onyx's write port carries one write from selection to `BRESP` (onyx MAS 2.6), so every cycle cut here is serial across the masters.

The write slot reserves its way while it writes, so no allocation chooses it; its line, or its range, is owned until the last array beat or memory's `BRESP`. A write needs no MSHR.

**Why the early `BRESP` is safe (T4).** basalt is the point of coherency for its address range (HAS 2.3): every read of the line, by anyone, enters basalt and finds the line either in the array with the new bytes or owned, and waits. Memory is stale while basalt holds a dirty line, and nothing may read memory except through basalt.

**What a write's `BRESP` depends on:** the W line buffer, the fence (bounded, Chapter 2.3), the write port (at most one fill burst), a victim entry and the copy for an allocation, memory's W and B for a pass-through. Never upstream R (Chinnakonda §7.7.1, §10.8.2: once accepted, a write must complete without depending on any other operation), with the one exception of a write that waits on a pass-through read longer than 8 beats to the same line (Chapter 2.3).
