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

# Appendix D: Open Design Items

These must be resolved before this draft can be implemented or verified.

| Area | What is missing |
|---|---|
| Rerouting | Detecting a dead or stuck router |
| Transfer retry | RAPIDS support for cancelling a descriptor and reading a channel byte count, and how a compute element is told to resend |
| Multicast | `next_tile_in_mask`, clearing delivered mask bits, branch replication and output selection |
| Monitor path | How the router monitor bus streams are gathered and connected to HIVE-C |
| Alternate topologies | Routing, buffering and deadlock rules for systolic, tree and custom modes |
| Control interface | Host bus, per-tile address map and filter reset values. The filter commands appear only in Appendix B |
| Estimates | LUT, FF, BRAM, throughput, power and frequency figures have no synthesis, simulation or board source. The resource tables still assume a 5×5 crossbar and output buffers |

: Open design items

---

**Back to:** [Index](delta_index.md)
