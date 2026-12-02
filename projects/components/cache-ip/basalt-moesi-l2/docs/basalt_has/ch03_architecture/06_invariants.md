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

# Transparency Invariants

These restate the PRD's proposed invariants against the architecture above. Each is a formal obligation (Chapter 6.1).

| # | Invariant | Held by |
|---|---|---|
| T1 | Every read beat equals the bytes memory would return had every write that received its `BRESP` before the read's AR been applied in `BRESP` order | the one-owner rule, allocation order, early `BRESP` only for array writes |
| T2 | A dirty line leaves basalt only as a completed memory write of its full bytes | victim capture before the way is overwritten; entry freed only at memory's `BRESP` |
| T3 | Responses on one ID return in request order | an ID-order stall at the front end for reads; one write at a time |
| T4 | `BRESP` only when a later read would return the written bytes | `BRESP` after the last array beat, or memory's `BRESP` for a pass-through |
| T5 | At most one owner per line | the hazard CAMs at lookup |
| T6 | No fill waits on a drain that waits on the fill | victim slot reserved at miss start; drains depend only on memory's W / B |

: Table 3.3: Invariants and what holds them
