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

# Wakeup, Select and Bypass

**Built (stage 1).**

In one cycle a station: compares every waiting source tag with the two CDB tags (wakeup); picks, among entries whose sources are ready or being broadcast now, the one with the oldest ROB index (select); and sends it to its unit with its operands, read from the PRF or taken from the CDB that is broadcasting them (bypass). The selected instruction executes the next cycle.

Consequences:
- A dependent ALU op is selected in the cycle its producer executes and executes in the next: back-to-back execution, the producer's result bypassed from the CDB into the consumer's execute register.
- A source that became ready in an earlier cycle is read from the PRF, which the CDB wrote at that cycle's edge.
- The dispatching instruction also checks the CDBs: a source being broadcast in its dispatch cycle is ready in its station entry from the start.

ALU1's select is disabled (`sel_en = 0`) in any cycle the LSU has a load in stage A: that load will drive CDB1 from stage B next cycle, where ALU1's selected op would also be (the LSU-first rule, G11). The cost is an ALU1 slot whenever a load is in A, including a load that then replays.

The oldest-first select is by `rob - rob_head` modulo the ROB size: every live entry is within `ROB_ENTRIES` of the head, so the modular difference orders them.
