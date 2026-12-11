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

`MSHR_COUNT` entries (1 to 16, default 8; PRD D6). Each entry holds the line, the reserved set and way, the waiting read's read-table entry, and its progress.

- **Allocation.** An allocating miss takes a free entry and a way; a dirty victim takes a victim-buffer slot at the same moment (Chapter 3.4). If no entry is free, the allocating miss waits and everything else continues (jet J6).
- **Victim beside the fill.** A dirty victim's copy-out starts no later than the fill's AR (with an idle copy engine both begin the cycle after the verdict), and it reads every beat at least a cycle before the fill can overwrite it; an invalid or clean victim needs only the fence (TASK-007: the victim's drain overlaps the fill, as the book's front-end victimization intends, §10.10.3.2; the read-out-before-the-miss sequence of §9.10.2 is not kept, its purpose is; the fill waited for the whole read-out, 11 cycles, before). The fill's beats then wait for nothing but the array's write port, so memory's R channel is never held by a fill.
- **Speculative AR (`SPEC_EN`, on in the default build).** The fill's memory read may leave at the lookup's pick, two cycles before the verdict, when basalt's `cfg_spec_mode` input allows it (the rig's client register drives it; mode 1, predicted, on the Genesys2 rig). A miss adopts that read; any other verdict drops it and its beats are discarded. A miss whose victim needed a job (dirty, or its way fenced by a hit job) cannot keep the burst, because its beats could reach the way before the copy-out: the burst is skipped, and the fill AR is reissued once the skipped burst is in and the copy-out has started (MAS 2.4; TASK-006).
- **Fill.** One AXI4 read of the line from its base (beat 0 first, Chinnakonda §10.3.3), with `ARID` = the entry index (jet-prime JP3), so fills complete in any order and are demuxed by ID.
- **Forward.** Each fill beat is written into the array and, in the same cycle, into the waiting read's own line buffer, from which it goes upstream: every fill is forwarded. Upstream R never holds memory's R channel (MAS 2.5).
- **Retire.** The new tag was written, owned, at the allocation; after the last beat the entry simply releases the line and its way, which wakes its waiters. A fill that returned an error has sent its error upstream with the beats; the entry then invalidates the way and frees. The read is answered once and not re-fetched (Chinnakonda §8.1).
- **Write allocation** needs no entry: the write's slot owns its line and way itself (MAS 2.6).

**Sizing.** Chinnakonda §10.10: entries x 64 B / loaded latency = bus bytes per cycle. At 8 B per cycle, 8 entries cover a loaded memory latency of 64 cycles. The rig's latency sweep (Chapter 6.2) measures where the default stops being enough, and `MSHR_COUNT` is swept 1 / 2 / 4 / 8 / 16 the way jet J7 swept its MSHRs, which also stands in for the book's 2-3 entries of margin (§9.10.4).

**Blocking configuration.** `MSHR_COUNT = 1` is the bring-up and formal configuration. It is a measured point, not the product: with one entry basalt serializes the 18 reads onyx keeps in flight.
