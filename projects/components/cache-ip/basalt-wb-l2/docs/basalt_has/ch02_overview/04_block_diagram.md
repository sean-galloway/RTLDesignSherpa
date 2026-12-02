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

# Block Diagram

### Figure 2.1: basalt as planned

![basalt block diagram](../assets/graphviz/01_block_diagram.png)

**Source:** [01_block_diagram.dot](../assets/graphviz/01_block_diagram.dot)

Requests enter through the front end on the top row. A single lookup stage reads the tags and compares against every owner of a line in the same cycle; its verdict starts one action: a hit job from the data array, an allocation (an MSHR, a reserved way and possibly a victim copy), a write into the array, an eviction for a Device access, or a pass-through. A fill is sent once its victim is read out; its beats return into the data array and, in the same cycle, into the waiting read's line buffer. Every upstream R source lands in its read's own line buffer before the R pick, so nothing inside basalt waits on onyx accepting R. Victim drains and pass-through writes share the master port's write channel, several outstanding.

The classes follow the house key: the arrays, the miss file and the victim buffer are Storage; the lookup's request pick and the upstream R pick are picks; the master write side's burst sequencer is the one FSM; the front end's skid buffers make it Registered.
