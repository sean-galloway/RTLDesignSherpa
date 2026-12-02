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

# Document Information

This document is the Micro-Architecture Specification (MAS) for `basalt`, the shared last-level cache on onyx's memory side: one AXI4 slave port, one AXI4 master port, a write-back set-associative array, a miss file and a victim buffer. The binding architecture lives in the [basalt HAS](../../basalt_has/basalt_has_index.md) (v0.1).

**Written before the RTL.** This book is the contract the first RTL is written against. Cycle counts are design targets; each becomes a measured number, or a corrected one, when the RTL exists.

## References

| Source | Title | Version |
|---|---|---|
| RTL Design Sherpa | basalt Product Requirements Document | 0.4 |
| RTL Design Sherpa | basalt Hardware Architecture Specification | 0.1 |
| RTL Design Sherpa | onyx MAS (the traffic above; the slot pick reused) | 0.1 |
| RTL Design Sherpa | jet MAS (MSHR and victim buffer precedents) | 0.1 |
| ARM | AMBA AXI and ACE Protocol Specification | IHI0022H |

: Related documents and specifications

## Terminology

**Piece.** The beats of one burst that fall in one line (HAS 3.1).

**Verdict.** The lookup's decision for a piece: `HIT`, `ALLOC`, `PASS` or `WAIT`.

**Owner.** The one structure holding a line in flight: an MSHR, a victim entry, the write-hit owner, or a pass-through register (one for reads, one for writes) (HAS 3.2).

**Hit job.** A queued read of a line from the data array for the upstream R channel.

**Victim job.** The copy of a dirty victim from the data array into the victim buffer, or for a clean victim a fence with no data.

**Fence.** The rule that no array write to a `{set, way}` starts while an older hit job still reads it (Chapter 2.3).

**Device access.** A non-modifiable access (`AxCACHE[1]` clear). It completes at memory, never in basalt's array; a line basalt holds is evicted first (Chapter 2.2).

**R line buffer.** A line-deep buffer between a data source and the upstream R pick, so the array and memory never wait on `s_axi_rready` (Chapter 2.3).

## Revision history

| Version | Date | Change |
|---|---|---|
| 0.1 | 2026-12-01 | First book, against PRD v0.3 and HAS 0.1. |

: Revision history
