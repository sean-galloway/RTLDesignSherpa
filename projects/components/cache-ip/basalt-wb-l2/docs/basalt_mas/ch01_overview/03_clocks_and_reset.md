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

# Clocks and Reset

One clock, `aclk`, shared with onyx and the memory side; no clock crossing inside basalt. Reset is `aresetn`, active low, on the `ALWAYS_FF_RST` / `RST_ASSERTED` macros for every control flop.

Arrays carry no reset (house SRAM rule). After reset the tag array's contents are undefined, so an **init sweep** writes Valid = 0 into every set, one set per cycle, before the slave port raises any ready: `SETS` cycles (256 at the default). The replacement state is reset by `l1_repl` itself.
