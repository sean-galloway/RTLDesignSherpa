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
| `s_axi_awready` | AW skid, gated by the one-write flag (a flop) | no |
| `s_axi_wready` | W line buffer not full | no |
| `s_axi_rvalid`, `s_axi_r*` | R output skid | no |
| `s_axi_bvalid`, `s_axi_b*` | B register | no |

: Table 3.1: Slave port output sources

**Read hit, first beat.** AR accepted at cycle 0 into the skid; the piece is picked at cycle 1 (L0), L1 at 2, act at 3, port A's registered read lands in the hit buffer at 4, the R pick takes the buffer at 5 and the R skid presents at 6. Beats follow one per cycle while `s_axi_rready` is high.

**Allocating write.** AW at cycle 0; the eighth W beat enters the buffer at cycle 8 at the earliest; the piece is picked at 9, act at 11, the beats are written at 12 to 19 (if no fill holds the write port), and `BRESP` presents at 21.

These are design targets for the first RTL (Chapter 1.1), not measurements.
