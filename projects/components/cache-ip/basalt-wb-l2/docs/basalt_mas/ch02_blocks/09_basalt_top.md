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

`basalt_top` instantiates `basalt_rtab`, `basalt_ctrl`, `basalt_tag_array`, `l1_data_array`, `l1_repl`, `basalt_victim`, `basalt_counters`, `basalt_monlite`, and the house `axi4_master_rd` / `axi4_master_wr` skids on the memory side.

| Unit | Job |
|---|---|
| `basalt_rtab` | AR skid, read table (park list and ID-order table), per-entry line buffers, hit engine on port A, R pick and R skid |
| `basalt_ctrl` | pick, lookup and verdict, MSHRs, the `WR_SLOTS` write slots (AW, W line buffer, `BRESP`), read slot, memory AR mux, memory R routing, the data array's write port |
| `basalt_tag_array` | Valid / Dirty / tag, one block RAM per way |
| `basalt_victim` | victim buffer, copy engine on port B, master write sequencer |
| `basalt_counters` | exact counters (Chapter 4.2) |
| `basalt_monlite` | the D9 MonBus observer (Chapter 4.1) |

: Table 2.10: basalt_top units (as built)

With `USE_MONITOR = 0` the observer is tied off and drives nothing back into the cache; the counters are built regardless (as `onyx_top`'s are), so the area can be read with and without the observer.

Filelists: `rtl/filelists/basalt_top.f` and one per unit, the area registered in `bin/filelists.toml` as `basalt` with root variable `BASALT_ROOT`; the common-ip blocks are included through common-ip's own filelists, never hand-listed.
