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

# Key Features

| Feature | Detail | PRD row |
|---|---|---|
| Position | Below the coherency point; plain AXI4 on both sides | D1 |
| Line state | Valid, Dirty; transients live in MSHR and victim entries | D2 |
| Inclusion | Non-inclusive, non-exclusive | D3 |
| Geometry | 128 KiB / 64 B / 8 ways default; 32 to 512 KiB, 4 to 16 ways; 16 sets / 2 ways for formal | D4 |
| Banking | One bank default; `BANKS` 1, 2, 4 reserved | D5 |
| Misses | `MSHR_COUNT` 1 to 16 (default 8), CAM by line, hits under misses, one back-side ID per MSHR | D6, D10 |
| Writes | Write-back; full-line writes allocate without a fetch; partial writes merge on a hit and pass through on a miss | D7 |
| Attributes | Only write-back-allocate traffic allocates; Device accesses evict and complete at memory | D7 |
| Victims | Copied out of the array beside the fill (each beat before the fill can overwrite it), drained oldest-first, several outstanding, `VICTIM_DEPTH` 1 to 8 (default 2) | D7 |
| Completion | Allocating writes: `BRESP` at the last array beat (basalt is the point of coherency); pass-through and Device writes: memory's `BRESP` | D7 |
| Return path | Every upstream R source lands in a line buffer, so memory's R channel and every write's `BRESP` are independent of upstream R | D6, D7 |
| Replacement | LRU (default), tree-PLRU, FIFO, RANDOM via `l1_repl` | D8 |
| Observation | `basalt_counters` always built; the `basalt_monlite` MonBus observer behind `USE_MONITOR` | D9 |

: Table 2.1: Key features
