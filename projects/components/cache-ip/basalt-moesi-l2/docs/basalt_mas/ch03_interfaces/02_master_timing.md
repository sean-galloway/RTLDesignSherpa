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

**Reads.** A fill's AR is offered at its act stage and held until taken. Up to `MSHR_COUNT` fills and one pass-through read are outstanding; `RID` routes each beat (entry index, or `MSHR_COUNT` for the pass-through). `m_axi_rready` per beat follows Chapter 2.4 (a fill) or the R pick (a pass-through).

**Writes.** One burst at a time from the master write sequencer (Chapter 2.7). `m_axi_bready` is high in state `B`.

**Attributes.** Fills and drains: `AxCACHE` = `4'b1111`, `AxPROT` from the causing request, `AxQOS`, `AxREGION`, `AxUSER`, `AxLOCK` zero, INCR, full width. Pass-throughs: the upstream piece's fields unchanged.
