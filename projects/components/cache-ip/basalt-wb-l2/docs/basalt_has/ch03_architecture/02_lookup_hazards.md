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

# Lookup, Hazards and the One-Owner Rule

## One lookup at a time

All requests reach the tags through one lookup stage, the point of serialization (Chinnakonda §10.9: the point of serialization is in the bank). A lookup takes three cycles: the pick (the set goes to the tag array), the compare (the hit compare and the replacement's choice) and the verdict (the owners' busy bits, the reserved ways, the final victim way and the verdict). The verdict's tag write lands the cycle after, and no pick is taken then, so there is one lookup per three cycles, or four after a tag write: still at least two per line transfer at the slave port (MAS 1.1). In each pick cycle (MAS 2.2):

1. **An errored fill's invalidation** takes the cycle first: one tag write, no lookup.
2. Otherwise the pick goes **round robin by class** among the read table, the write slots (the oldest write without a verdict: its first lookup from the cycle after its AW, a deferred lookup once its `WLAST` is in, or a step of its walk), and the read slot's walk.
3. **Within the read table**, onyx's hybrid slot pick (`SLOT_PICK_T`): the lowest eligible entry, or the turn-holder once the overtake count reaches `SLOT_PICK_T`, so an eligible entry is passed at most `(SLOT_PICK_T + 1)(RD_INFLIGHT - 1)` times while it stays eligible. The book asks for the oldest ready entry (§9.3); this is a bounded form, not oldest-first: a read in a freed low entry can be looked up ahead of older waiting reads (AXI allows it across IDs).

An owner's release needs no lookup: the tag was written at the verdict, so a retire touches no tag and only clears the owner's busy bit, which offers its waiters to the pick again. 

## The one-owner rule (T5)

At any time a line has at most one owner among:

- **an MSHR** (a fill in flight),
- **a victim-buffer entry** (a dirty line on its way to memory, until memory's `BRESP`),
- **a write slot** (`WR_SLOTS` upstream writes in flight: a hit or allocation until its last array beat, a pass-through until memory's `BRESP`; an end-point write owns every line it touches until memory's `BRESP`),
- **the read slot** (a pass-through or end-point read, until memory's last beat; an end-point read over every line it touches).

A request that finds its line owned waits and is looked up again when the owner releases it. No two structures can hold different versions of the same bytes, and no read can overtake a write to the same line in basalt. Writes reach the lookup in AW order, so a younger write to a line waits for the older one. The read-after-write check against an outstanding write is made here, in the L2, not in the bus interface, which stays shallow and posted (Chinnakonda §10.12.1, §10.10.1). The rule serializes accesses to one line, as the book asks (§10.9: different addresses may be picked in any order). It does not order waiters by age: writes reach the lookup in AW order, but when an owner releases a line, the reads waiting on it are offered again together and the read table's index pick, not age, chooses which goes first.

## Way reservation

An allocation picks a victim way and reserves it until its owner (an MSHR or a write slot) has the line's data in, and a dirty victim keeps its way reserved until it is copied out; the replacement choice for any later miss in that set skips reserved ways. If every way of a set is reserved, a miss to that set waits until one is released (Chinnakonda §10.10.3.2).

## Why a second read waits rather than merges

jet J3 merges same-line misses. basalt's upstream is onyx, which never has two reads of one line in flight (onyx's per-line lock), so a same-line second request is rare: an IO access, or a write behind a read. Waiting keeps the one-owner rule exact and the formal surface small; a merge can be added if the counters show the waits matter.

## When the read table is full

Every accepted read holds a read-table entry (`RD_INFLIGHT`, default `MSHR_COUNT + 4`) from its AR until its last beat leaves, and the table is also where reads wait (MAS 2.1). When it is full, new ARs wait in the skid; writes are unaffected (they wait in their slots). "MSHR full stalls only new misses" (Chapter 3.3) holds while the table has room.
