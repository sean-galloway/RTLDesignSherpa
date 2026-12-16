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

**Reconciled to the RTL.** Written before the RTL as its contract, then updated to the step-1 RTL of basalt TASK-001 (2026-12-02), which kept every invariant and changed several mechanisms; the revision history lists them. Where the two differ, the RTL is right and this book is corrected.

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

**Regular burst.** A full-width INCR or WRAP burst inside one line; it is looked up once (Chapter 2.1).

**End-point (EP) access.** A Device access, or any burst that is not regular (narrow, FIXED, line-crossing). Its lines are walked to evict any held copy, then it goes to memory whole (Chapter 2.2).

**Verdict.** The lookup's decision: `HIT`, `ALLOC`, `PASS`, `TAKE` or `WAIT`.

**Owner.** The one structure holding a line in flight: an MSHR, a victim entry, a write slot or the read slot (a slot may own a range of lines) (HAS 3.2).

**Wait vector.** The owner and resource busy bits a waiting request is waiting on; it is offered again when one clears, and stays offered until its next verdict (the sticky wake).

**Hit job.** A read of a line from the data array into a read-table entry's hit buffer.

**Fence.** The rule that no array write to a `{set, way}` starts while an older hit job still reads it (Chapter 2.3).

## Revision history

| Version | Date | Change |
|---|---|---|
| 0.1 | 2026-12-01 | First book, against PRD v0.3 and HAS 0.1. |
| 0.1 | 2026-12-02 | Reconciled to the step-1 RTL (basalt TASK-001), at the same revision (unreleased book): bursts are not split (regular bursts looked up once, everything else walked and passed whole); one lookup per two cycles, no set-conflict squash; the read table replaces the ID table, the park list and the four shared R buffers, with two line buffers per entry and every fill forwarded; writes use the write slot, not an MSHR; an allocation writes its tag at the verdict; the victim way is `l1_repl`'s, no invalid-way preference; a way stays reserved while its victim is copied out; the R pick interleaves across IDs (a FUNC hang); master IDs are entry indices; the tag array is a plain block RAM per way (`sdpram_core` is an AXI slave). |
| 0.1 | 2026-12-02 | The observer as built (TASK-001 step 2): codes `0x30`-`0x3A`, agent `0x00A4`; `RD_HIT` carries the read-table entry (not the ID), `WR_MERGE` the beats and a whole-line flag (not a strobe count), `EVICT` the slot; `WR_MERGE` covers every write hit; the class-to-counter identities (Chapter 4.1); the port list's MonBus and configuration ports. |

: Revision history
