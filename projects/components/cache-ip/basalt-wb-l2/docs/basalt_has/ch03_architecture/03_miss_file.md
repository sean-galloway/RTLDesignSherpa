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

# Miss File

`MSHR_COUNT` entries (1 to 16, default 8; PRD D6). Each entry holds the line, the reserved set and way, the waiting requester's ID and class, and its progress.

- **Allocation.** An allocating miss takes a free entry and a way; a dirty victim takes a victim-buffer slot at the same moment (Chapter 3.4). If no entry is free, the allocating miss parks and everything else continues (jet J6), as long as the park list has room (Chapter 3.2).
- **Victim first.** A dirty victim is read out of the array before the fill is sent; an invalid or clean victim needs only the fence (Chinnakonda §9.10.2, §10.10.4: read the victim out before the miss goes out). The fill's beats then wait for nothing but the array's write port, so memory's R channel is never held by a fill.
- **Fill.** One AXI4 read of the line from its base (beat 0 first, Chinnakonda §10.3.3), with `ARID` = the entry index (jet-prime JP3), so fills complete in any order and are demuxed by ID.
- **Forward.** Each fill beat is written into the array and, when the forward buffer is free at the first beat, into the forward buffer too, from which it goes upstream. Otherwise the line is installed without forwarding and the read replays as a hit. Upstream R never holds memory's R channel (MAS 2.5).
- **Retire.** After the last beat the entry installs the tag (Valid, clean for a read) through the lookup's retire slot, releases the way, and wakes its waiters. A fill that returned an error installs nothing; its read receives the error once, forwarded or from the reserved way, and is not re-fetched (Chinnakonda §8.1).
- **Write allocation** uses an entry too, without a fill: the entry owns the line while the W beats land, then installs Valid + Dirty.

**Sizing.** Chinnakonda §10.10: entries x 64 B / loaded latency = bus bytes per cycle. At 8 B per cycle, 8 entries cover a loaded memory latency of 64 cycles. The rig's latency sweep (Chapter 6.2) measures where the default stops being enough, and `MSHR_COUNT` is swept 1 / 2 / 4 / 8 / 16 the way jet J7 swept its MSHRs, which also stands in for the book's 2-3 entries of margin (§9.10.4).

**Blocking configuration.** `MSHR_COUNT = 1` is the bring-up and formal configuration. It is a measured point, not the product: with one entry basalt serializes the 18 reads onyx keeps in flight.
