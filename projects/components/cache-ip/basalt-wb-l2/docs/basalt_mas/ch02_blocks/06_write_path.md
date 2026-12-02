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

# Write Path

One upstream write burst at a time: `s_axi_awready` falls when an AW is taken and rises when its `BRESP` is sent.

| Piece | Verdict | Sequence | `BRESP` |
|---|---|---|---|
| `WR_LINE` | `HIT` | write-hit owner; fence; 8 beats from the W buffer into the way (full enables); Dirty set | after the last beat is written |
| `WR_LINE` | `ALLOC` | MSHR (`WRITE`), way reserved and invalidated, victim job; after `vic_done`, 8 beats into the way; retire installs Valid + Dirty | after the last beat is written |
| `WR_PART`, `WR_NA` | `HIT` | write-hit owner; fence; the piece's beats merged under their strobes; Dirty set | after the last beat is written |
| `WR_PART`, `WR_NA` | `PASS` | write pass-through register; the piece's AW / W to the master write side | memory's `BRESP` |
| `WR_DEV` | `EVICT`, then `PASS` | evict any held line (a dirty one drains); then the whole burst to memory unsplit | memory's `BRESP` |

: Table 2.6: Write pieces

A burst of several pieces returns one `BRESP` after its last piece, with the worst response of its pieces (`SLVERR` over `OKAY`).

**Why the early `BRESP` is safe (T4).** basalt is the point of coherency for its address range (HAS 2.3): every read of the line, by anyone, enters basalt and finds the line either in the array with the new bytes or owned, and waits. Memory is stale while basalt holds a dirty line, and nothing may read memory except through basalt.

**What a write's `BRESP` depends on:** the W line buffer, the fence (bounded, Chapter 2.3), the write port (bounded), a victim slot and memory's W / B for an allocation or a pass-through. Never upstream R (Chinnakonda §7.7.1, §10.8.2: once accepted, a write must complete without depending on any other operation).
