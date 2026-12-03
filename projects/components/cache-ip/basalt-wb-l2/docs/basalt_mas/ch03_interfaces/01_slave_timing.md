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

# Slave Port Timing

| Signal | Source | Combinational path from an input? |
|---|---|---|
| `s_axi_arready` | AR skid | no |
| `s_axi_awready` | the write slot is idle and the reset sweep done (flops) | no |
| `s_axi_wready` | W line buffer not full, and the current write's `WLAST` not yet taken (flops) | no |
| `s_axi_rvalid`, `s_axi_r*` | R skid | no |
| `s_axi_bvalid`, `s_axi_b*` | the write slot's `BRESP` state | no |

: Table 3.1: Slave port output sources

**Read hit.** The AR is in the skid at cycle 0; it enters the read table at 1 and is picked at 2 at the earliest; its tags are compared at 3 and the verdict is at 4; the hit engine presents beat 0 at 5 and captures it at 6; the R pick names it at 7 and the read stage writes it into the R skid at 8, which presents it at 8 or 9. Beats follow one per cycle while `s_axi_rready` is high.

**Allocating write.** The AW is taken at cycle 0; with W beats back to back the eighth is in at 8; the write is picked at 9, compared at 10 and decided at 11; with no victim and no fence the beats are written from 12 or 13 to 19 or 20 (if no fill holds the write port), and `BRESP` presents the cycle after the last.

These are the RTL's paths at the default parameters, read from the design; the measured numbers are PRD criterion 5's.
