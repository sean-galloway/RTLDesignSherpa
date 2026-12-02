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

Requests enter through the front end on the top row. A single lookup stage reads the tags and compares against the miss file and the victim buffer in the same cycle; its verdict starts one of four actions: a hit burst from the data array, an allocation (an MSHR and possibly a victim capture), a write into the array, or a pass-through. Fills return from the master port into the data array and are forwarded to the requester as they land. Victim drains and pass-through writes share the master port's write channel one burst at a time.

The classes follow the house key: the arrays, the miss file and the victim buffer are Storage; the lookup's request pick and the upstream R pick are picks; the write sequencer is the one FSM; the front end's skid buffers make it Registered.
