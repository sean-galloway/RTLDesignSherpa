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

# Master Port Timing

The master port is `axi4_master_rd` / `axi4_master_wr`, whose skids register every output.

**Reads.** A fill's AR is loaded once its victim copy and fence are done (Chapter 2.4) and held until taken. Up to `MSHR_COUNT` fills and one pass-through read are outstanding; `RID` routes each beat (the entry index, or `MSHR_COUNT` for the pass-through). `m_axi_rready` is high except while a fill beat waits for the data array's write port (at most 8 cycles, Chapter 2.3) or a pass-through read's ring is full (reads longer than 8 beats only).

**Writes.** Bursts issue one at a time from the master write sequencer, with up to `VICTIM_DEPTH + 1` outstanding (Chapter 2.7); `m_axi_bready` is always 1. `AWID` is the victim entry, or `VICTIM_DEPTH` for the pass-through write.

**Attributes.** Fills and drains: `AxCACHE` = `4'b1111`, `AxPROT` = `3'b000`, `AxQOS`, `AxREGION`, `AxUSER`, `AxLOCK` zero, INCR, full width. Pass-throughs: the upstream access's fields, except `AxLOCK` forced to 0 (basalt does not support exclusives and never returns `EXOKAY`, Chinnakonda §7.12, §14.36); an `EXOKAY` from memory is returned as `OKAY`.
