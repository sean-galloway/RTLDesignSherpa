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
| a parked piece | its line's owner to retire | the owner's completion (rows below) and the pick's overtake bound |
| a fill AR | its victim job | port B and the fence (bounded) |
| a fill's beats | the write port | first priority; bounded |
| a victim copy | port B, the fence | the fence: two hit jobs' array reads |
| a hit job's array read | port A | nothing else |
| a write's array beats | the fence, the write port | the fence; at most one fill burst |
| a victim drain or pass-through write | the master write side, memory W / B | memory |
| a pass-through read | memory R | memory |
| an upstream R piece | onyx accepting R | onyx (Chapter 2.5) |

: Table 2.8: What waits on what

Nothing in the table waits on upstream R except the last row, and nothing waits on that row: hit buffers are reserved before a read is offered, so no parked piece waits for one. A write's `BRESP` therefore never depends on `s_axi_rready`, and memory's R channel never does either.

**Resources are taken whole or not at all.** An allocation takes its MSHR and its victim slot at the act stage or parks; no structure holds data while waiting for a slot. A full park list stops new pieces and drains through retires.

**No breakers by design.** basalt has no internal watchdog or hang-recovery path. Chinnakonda §8.0 recommends designing breakers liberally; the house rule puts hang detection in the AXI monitor on the ports instead (timeouts belong to the monitor), so basalt's job is the bounded waits above, which the formal harness states (Chapter 5.2).

**Bounds the harness states,** with memory's response delay bounded by `E` cycles: an MSHR retires within its victim job, `E` and 8 beats; a victim drains within the write side's round-robin and `E`; a ready parked piece is passed at most `(SLOT_PICK_T + 1)(PARK_DEPTH - 1)` times; a write's `BRESP` follows its last W beat within a bound that assumes nothing about `s_axi_rready`.
