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

### Figure 2.1: basalt as built

![basalt block diagram](../assets/graphviz/01_block_diagram.png)

**Source:** [01_block_diagram.dot](../assets/graphviz/01_block_diagram.dot)

Requests enter on the top row: writes into the write slots (in AW order, their beats into the W line buffer), reads into the read table. A single lookup stage (three cycles: pick, compare, verdict) reads the tags and checks every owner of the line; its verdict starts one action: a hit job from the data array, an allocation (an MSHR or a write slot, a reserved way and possibly a dirty victim's entry), a pass-through, or the walk of an end-point access. A fill's AR is sent once its victim's copy-out has started (TASK-007); its beats go into the data array and, in the same cycle, into the waiting read's line buffer. Every upstream R source lands in its read's own line buffer before the R pick, so nothing inside basalt waits on onyx accepting R. Victim drains and pass-through writes share the master port's write channel, several outstanding.

The classes follow the house key and the RTL: the read table (with its AR skid), the arrays, the MSHRs and the victim buffer are Storage; the lookup's verdict logic is Registered; the request pick and the upstream R pick are picks; the write slots (per slot `W_IDLE` .. `W_B`) and the victim side's burst sequencer are FSMs (so is the read slot inside the verdict logic, `R_IDLE` .. `R_DATA`); the observer is optional.
