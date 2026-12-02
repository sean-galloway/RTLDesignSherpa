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
| `test_basalt_top` | RDS-DV AXI4 master BFM above, AXI4 memory-slave BFM below with randomized ready and latency | the shadow-memory scoreboard on every read beat; `BRESP` only after the write is observable; per-ID order |
| `test_basalt_parity` | a single request stream from the trace suite at `MSHR_COUNT = 1` | hit and miss counts equal the cache simulator's for LRU / FIFO / RANDOM |
| `test_basalt_counters` | directed sequences | every counter and MonBus class against a model count |

: Table 5.1: Tests

The grid crosses `CACHE_KB` / `WAYS` (including the 16-set / 2-way formal geometry) x `REPL_POLICY` x `MSHR_COUNT` (1, 2, 8, 16) x `VICTIM_DEPTH` (1, 2, 4) x traffic (line reads and writes; partial, multi-line, WRAP and FIXED bursts; non-modifiable accesses; reused and distinct IDs). The FULL level runs the largest seeds per cell. Then onyx's pair-rig grid runs with `basalt_top` on onyx's memory port, unchanged.
