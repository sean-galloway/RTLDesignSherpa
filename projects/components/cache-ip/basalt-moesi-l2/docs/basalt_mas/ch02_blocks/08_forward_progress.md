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

The dependencies between the actions, and why they form no cycle (T6).

| Waiter | Waits for | Which depends on |
|---|---|---|
| a parked piece | its line's owner to retire | the owner's own completion (rows below) |
| an MSHR's fill beats | its victim job; the write port; (forwarding) the R pick | port B and the fence (hit jobs on port A, which need only upstream R); write beats finish in bounded time |
| a victim job (copy) | port B, and the fence | nothing but older hit jobs |
| a hit job | upstream R | onyx's R acceptance |
| a victim drain | the master write sequencer, memory W / B | memory |
| a pass-through | memory, and for a read the R pick | memory, onyx's R acceptance |
| a write piece's beats | the write port (fills first), the fence | fills retire (above); hit jobs |

: Table 2.7: What waits on what

**The forward rule closes the one cycle that could form.** Without it: a fill F holds the upstream R pick; F's beats wait for its victim copy; the copy waits behind the fence for a hit job H; H waits for the R pick, which F holds. The rule grants F the pick only after its victim job is done, so F never holds the pick while waiting for a copy, and a fill that finds the pick busy is installed without forwarding rather than holding memory's R.

**Resources are reserved before they are needed.** An allocation takes its MSHR and its victim slot at the act stage or not at all, so no structure holds data while waiting for a slot (Chinnakonda §10.10.3.1.1). The park list stops new pieces when full and drains through retires.

**Bounds the formal harness states** (Chapter 5.2), with memory's response delay bounded by `E` cycles in the environment: an MSHR retires within its fill's `E` plus its victim copy plus 8 beats; a victim drains within `E` of the sequencer's turn, and the sequencer's round-robin over two writers bounds the turn; a ready parked piece is passed at most `(SLOT_PICK_T + 1)(PARK_DEPTH - 1)` times.
