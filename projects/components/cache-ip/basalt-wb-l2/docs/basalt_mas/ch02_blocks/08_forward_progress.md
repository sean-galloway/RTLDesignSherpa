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

# Forward Progress

The dependencies between the actions, and why they form no cycle (T6). Chinnakonda §8.2 item 4: reserve entries so a buffer never fills with entries that cannot leave.

| Waiter | Waits for | Bounded by |
|---|---|---|
| a waiting request | a bit of its wait vector (an owner or a resource) to clear | the owner's completion (rows below) and the pick's overtake bound |
| a fill AR | its victim copy and the fence | port B, the hit engine's backlog |
| a fill's beats | the write port | at most one write burst |
| a victim copy | port B | nothing else |
| a hit job | port A | the other hit jobs ahead of it |
| a write's array beats | the victim copy, the fence, the write port; for a hit looked up before its `WLAST`, its own upstream W beats | the rows above; at most one fill burst; the upstream W of that write |
| a victim drain or pass-through write | the master write side, memory W / B | memory (and, for a pass-through write, the upstream W beats of that write) |
| a pass-through read | memory R; a ring longer than 8 beats, upstream R | memory |
| a read's beats upstream | onyx accepting R | onyx (Chapter 2.5) |
| a new read | a free read-table entry | the last row |

: Table 2.9: What waits on what

A request that waits on the write slot as its line's owner can therefore wait on that write's upstream W, as it already could behind a pass-through write. That is a wait on the write's own beats. AXI's dependency rules only forbid a master from waiting on `AWREADY` or `WREADY` before it sends W; they do not forbid it holding W on a read of its own. A master that gives basalt a write's AW and then holds that write's W until a read of the same line returns would deadlock with basalt. Neither onyx nor the rigs' engines do that.

Nothing in the table waits on upstream R except the last two rows and a pass-through read longer than 8 beats, and only new reads wait on those. A write's `BRESP` therefore never depends on `s_axi_rready`, and memory's R channel never does either, outside that recorded limit.

**Resources are taken whole or not at all.** An allocation takes its MSHR (reads), its victim entry and its way at the verdict or waits; no structure holds data while waiting for a slot.

**No breakers by design.** basalt has no internal watchdog or hang-recovery path. Chinnakonda §8.0 recommends designing breakers liberally; the house rule puts hang detection in the AXI monitor on the ports instead (timeouts belong to the monitor), so basalt's job is the bounded waits above. The formal harness holds the memory-R side of them (`ap_mem_r_why`, `ap_mem_r_free`) and the read table's overtake bound (`ap_park_ovt`); the bounds harness proves the MSHR, victim and write-response time bounds under a fair environment (Chapter 5.2, cache-ip/basalt-wb-l2 ISSUE-001).
