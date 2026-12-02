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

`MSHR_COUNT` entries (1 to 16, default 8; PRD D6). Each entry holds the line, the reserved set and way, the waiting requester's ID and class, and its progress (fill issued, beats landed, installed).

- **Allocation.** An allocating miss takes a free entry and a way; a dirty victim takes a victim-buffer slot at the same moment (Chapter 3.4). If no entry is free, new allocating misses stall and everything else continues (jet J6: MSHR full stalls new misses only).
- **Fill.** The entry's fill is one AXI4 read of the line with `ARID` = the entry index (jet-prime JP3), so fills complete in any order and are demuxed by ID.
- **Forward.** Each fill beat is written into the data array and, for a read, forwarded to the requester as it lands, when the upstream R channel is free for it at the first beat and the fill's victim copy is done. Otherwise the line is installed without forwarding and the read replays as a hit. That rule keeps memory's R channel from waiting on upstream R and closes the one dependency cycle the design could form (MAS 2.5, 2.8).
- **Retire.** After the last beat the entry installs the tag (Valid, clean for a read) through the lookup stage's retire slot, releases the way, and wakes its waiters.
- **Write allocation** uses an entry too, without a fill: the entry owns the line while the W beats land, then installs Valid + Dirty.

**Sizing.** Chinnakonda §10.10: entries x 64 B / loaded latency = bus bytes per cycle. At 8 B per cycle, 8 entries cover a loaded memory latency of 64 cycles. The rig's latency sweep (Chapter 6.2) measures where the default stops being enough, and `MSHR_COUNT` is swept 1 / 2 / 4 / 8 / 16 the way jet J7 swept its MSHRs.

**Blocking configuration.** `MSHR_COUNT = 1` is the bring-up and formal configuration. It is a measured point, not the product: with one entry basalt serializes the 18 reads onyx keeps in flight.
