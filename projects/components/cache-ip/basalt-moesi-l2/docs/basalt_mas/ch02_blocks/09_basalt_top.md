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

# basalt_top

`basalt_top` instantiates `basalt_front`, `basalt_ctrl`, `basalt_tag_array`, `l1_data_array`, `l1_repl`, `basalt_mshr`, `basalt_victim`, `basalt_mem` (with `axi4_master_rd` / `axi4_master_wr`), and, under `USE_MONITOR`, `basalt_monlite` and `basalt_counters`. With `USE_MONITOR = 0` the observer's outputs are tied off and nothing is driven back into the cache; the counters remain (as `onyx_top`'s do), so the area row can be read with and without the observer.

Filelists: `rtl/filelists/basalt_top.f` and one per block, each registered in `bin/filelists.toml`; the common-ip blocks are included through common-ip's own filelists, never hand-listed.
