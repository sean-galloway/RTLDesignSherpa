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

# Event Classes and Payloads

`basalt_monlite` (the `*_monlite` pattern, amber D8): one tap per class, packed into 128-bit MonBus packets with the family's UNIT / AGENT IDs, a holder per class with drop-and-count when the bus is busy. The observer never stalls a measured path.

| Class | Tap | Payload |
|---|---|---|
| `RD_HIT` | verdict `HIT` on a read piece | line, ID |
| `RD_MISS` | verdict `ALLOC` on `RD_LINE` | line, MSHR entry |
| `WR_ALLOC` | verdict `ALLOC` on `WR_LINE` | line |
| `WR_MERGE` | verdict `HIT` on a write piece | line, strobe count |
| `PASS` | verdict `PASS` | line, read / write, Device |
| `EVICT` | verdict `EVICT` (a Device access met a held line) | line, dirty |
| `FILL` | fill AR handshake on the master port | line, ARID |
| `VICTIM` | victim drain `BRESP` | line |
| `VICT_ERR` | victim drain `BRESP` not `OKAY` | line, response |
| `MSHR_FULL` | allocating miss parked for an entry | line |
| `VICT_FULL` | allocating miss parked for a victim slot | line |

: Table 4.1: MonBus event classes
