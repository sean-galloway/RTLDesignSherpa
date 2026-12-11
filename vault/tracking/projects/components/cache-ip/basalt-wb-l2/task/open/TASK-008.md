# TASK-008: refresh the book-conformance chapter against the current MAS; repair the owner-rule rename

> Source: the Chinnakonda conformance review of the cache-ip HAS/MAS (external review, 2026-12-10), each finding verified against the book (print section numbers) and the docs/RTL by the cache-ip session the same day.

**Priority:** P2
**Status:** open
**Owner:** cache-ip

## Why

Verified findings of the review against `basalt_has/ch06_integration/04_book_conformance.md`:

- §9.10.7 / §10.9.1 (Device order): the book requires a Device load to wait for earlier Device writes' BRESP "at all levels of the caches"; basalt has no such check, and the row's reason ("one piece at a time; Device bursts unsplit") is false against the MAS. basalt does return a Device write's BRESP only after the end point's, so an issuer that waits for BRESP keeps program order through it: rewrite the row on that basis or record a divergence. §10.9.1's reason (banks) does not apply to one bank.
- §10.9 / §9.3 (oldest first): the pick is by entry index with an overtake bound (MAS 2.2), not by age: a bounded form, not "Followed".
- §10.14 (RRIP) and §10.10 / §9.10.4 (8 MSHRs against onyx's 18) sit under "Followed" while stating their own divergence: move them.
- HAS/MAS drift: line pieces (HAS 3.1) vs bursts not split (MAS 2.1); invalid-way preference (HAS 3.5) vs none (MAS 2.2); drain errors cited to §10.13.3 (WFI; the book's asynchronous-write-error text is in §10.13.4, about CPU sleep).
- Latency (§9.10.3): MAS 3.1's numbers are handshake latencies at the slave port; label them.
- The 2026-12 "Micro Architect" rename turned "one-owner rule" into "one-Micro Architect rule" in five places (HAS 3.2 x2, HAS 3.6, HAS 6.4, MAS 1.1).
- TASK-007 changed §9.10.2 / §10.10.4 (fill AR once the copy-out has started); that row is already rewritten in TASK-007.

## Progress (2026-12-10)

Three rounds of fresh-reviewer validation against the RTL, the MAS and the book. The rewrite now covers:
- the conformance chapter, with a "Followed in part" table;
- the HAS request flows, lookup and hazards, write path, slave port, miss file, replacement and invariants, brought to the MAS and RTL;
- a MAS 2.4 section on the speculative AR (missing since TASK-006);
- the parameter table;
- the PRD D7 and D9 notes;
- the owner-rule repair;
- the block diagram redrawn as built.

Still open:
- **Diagram layout.** Four labels touch lines (fill AR, all memory R beats, fill beats, pass / EP write). House-style rules 1, 2 and 6 are not met: separate command and data arrows, return data running upward, no same-rank edges. That needs a layout pass, not a content one.
- **One more validation round** after that.

## Done when

Every row matches the current MAS and RTL, divergences are in the divergence table with reasons, the HAS chapters that drifted match the MAS, and the owner rule is restored.

Validated in a small batch by a fresh reviewer given the book sections and the changed files, not this item's conclusions; the verdict is recorded here.
