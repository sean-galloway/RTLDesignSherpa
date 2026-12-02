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

# Purpose

basalt is the cache-ip family's shared last-level cache. It inserts between onyx's memory-side AXI4 master and the house memory path, so every line the coherent caches read from memory, and every line they write back, passes through it.

The research question (PRD Section 1): what does a shared last-level cache buy a small coherent system -- in hit rate, in DRAM traffic, in cycles per transaction at each depth, and in area -- measured on the same sweeps that measured amber, jet, jet-prime and onyx.

Two effects are expected and both are measured rather than assumed:

- **Reads that miss both L1s and hit basalt** return after basalt's lookup instead of after memory's latency. The sweep rows whose working set thrashes the L1s but fits basalt (`r64k_*`, `r128k_we64` at the default 128 KiB) are where this shows.
- **Writes complete earlier.** onyx holds its one memory write port from selection to `BRESP`. An allocating write in basalt returns `BRESP` once its last beat is in the array, so onyx's write port frees sooner and write-backs stop queuing behind memory.

The cost is basalt's lookup added to every miss and its area. On the reference rig as built, whose memory is block RAM a few cycles away, the cost is all there is; the measurement therefore needs memory with DRAM-like latency behind basalt (Chapter 6.2).
