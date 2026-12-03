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

# Simulation

Pattern-B cocotb under `dv/`, at gate / func / full, through the area Makefile (`make clean-all && make run-all-*-parallel`).

| Test | Drives | Checks |
|---|---|---|
| `test_basalt_top` | RDS-DV AXI4 masters above (four readers on three IDs, two writers), AXI4 slave BFMs with a MemoryModel below (out of order, R interleaved, randomized ready and latency), a randomized MonBus ready | every read byte against the shadow plus the writes in flight with it; a final exact read-back of every touched line; every read and write given exactly one verdict (counter conservation); every MonBus class against its counter, net of the drop reports |
| `test_basalt_parity` | a committed cache_sim trace (common-ip `dv/traces/`) replayed as one serial stream of whole-line write-back reads at `MSHR_COUNT = 1` | `cnt_rd_hit` and `cnt_rd_miss` equal the cache_sim JS golden's hits and misses exactly, for LRU, FIFO and RANDOM (the recorded LFSR extension), with no replacement fallback; every read's data against the shadow |
| `test_basalt_counters` | a directed sequence at the 16-set geometry, `USE_MONITOR` 1 and 0 | each step's exact counter deltas and MonBus packets: miss and fill, hit, write hit, merge, allocations with a clean and a dirty victim, a non-cacheable pass-through, Device read and write over held dirty lines, an errored fill (SLVERR once, the line re-fetched after), the perf mask, the address window |

: Table 5.1: Tests

The `test_basalt_top` FULL grid crosses `CACHE_KB` / `WAYS` {2 KB / 2 (the 16-set formal geometry), 32 KB / 4, 128 KB / 8} x `REPL_POLICY` {LRU, FIFO, RANDOM} x `MSHR_COUNT` {1, 2, 8, 16} x `VICTIM_DEPTH` {1, 2, 4}, 6000 accesses a cell; FUNC adds two cells with a starved MonBus (15% ready: drops reported exactly; 2%: drops past the 8-bit count's ceiling). The memory BFM cannot answer a write with an error, so the drain-error path (`VICT_ERR`) is checked in formal (Chapter 5.2: the `cp_vict_err` cover and `ap_vict_err`), not simulated. Then onyx's pair-rig grid runs with `basalt_top` on onyx's memory port, unchanged.
