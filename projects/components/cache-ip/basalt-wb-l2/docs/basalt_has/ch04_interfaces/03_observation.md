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

# Observation: MonBus and Counters

Behind `USE_MONITOR` (PRD D9), in `basalt_top`: `basalt_monlite` turns event taps into MonBus packets with drop-and-count (never stalling a measured path, amber D8), and `basalt_counters` keeps exact counts the way `onyx_counters` does.

| Event class | When |
|---|---|
| `RD_HIT` | a read's lookup hits |
| `RD_MISS` | a whole-line read allocates |
| `WR_ALLOC` | a whole-line write allocates |
| `WR_MERGE` | a write hits a held line (whole or partial) |
| `PASS` | an access passes through, or a Device or odd-shaped access starts its walk |
| `EVICT` | a Device or odd-shaped access's walk evicts a held line |
| `FILL` | a fill issues on the master port |
| `VICTIM` | a victim drain completes |
| `VICT_ERR` | a victim drain is answered with an error |
| `MSHR_FULL` | an allocating read waits for an entry |
| `VICT_FULL` | an allocation or a walk waits for a victim entry |

: Table 4.2: MonBus event classes

The counters add MSHR occupancy (sum and maximum), the victim choices diverted from `l1_repl`'s because the chosen way was reserved (Chapter 3.5), and the master port's read and write burst counts, so DRAM-traffic reduction is a counted number against the no-L2 baseline's onyx counters, not an inference (PRD criterion 5).
