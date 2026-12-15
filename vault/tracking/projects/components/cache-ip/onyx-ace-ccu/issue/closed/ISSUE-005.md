# ISSUE-005: D8 rests on a PROPOSED invariant; N3 (pending-fill rule) still open

> Source: the Chinnakonda conformance review of the cache-ip HAS/MAS (external review, 2026-12-10), each finding verified against the book (print section numbers) and the docs/RTL by the cache-ip session the same day.

**Priority:** P2
**Status:** CLOSED 2026-12-14 (on the Micro Architect's word)
**Owner:** cache-ip

## What was seen

onyx's D8 (barriers ignored; `PRD.md:148`, DECIDED) justifies itself with "multi-copy-atomic stores, invariant 5", but invariant 5 is still PROPOSED (`PRD.md:179`). A decided item resting on an unratified invariant is not established.

N3 (`PRD.md:154`), the end-to-end pending-fill snoop rule (Chinnakonda §7.8), is still open; amber BUG-009 is the cache side of it.

## Progress (2026-12-11)

- Invariant 5 ratified by the Micro Architect, 2026-12-11 (PRD v0.9; HAS 4.3 marks it decided). D8 now rests on a decided invariant.
- Still open: N3. amber BUG-009 (the cache side, 154179b55) is fixed in RTL and DV; its formal target and the N3 ruling remain.

## Resolves into

The Micro Architect ratifies invariant 5 (or D8 is reopened); N3 is decided together with amber BUG-009's fix.

Validated in a small batch by a fresh reviewer given the book sections and the changed files, not this item's conclusions; the verdict is recorded here.

## Closure (2026-12-14)

Closed on the Micro Architect's word. Invariant 5 was ratified 2026-12-11. N3 decided 2026-12-14: the §7.8 rule as implemented in amber, jet and jet-prime (no beat landed answers not present; the answer never depends on another event), cache half proven by amber BUG-009's `prove_pfg` and the jet / jet-prime `ap_zero_beat_i`. PRD N3 row marked DECIDED. The remaining fabric-liveness half is ISSUE-006.
