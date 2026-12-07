# TASK-003: a third write slot (`WR_SLOTS`, 2 to 4)

**Priority:** P2
**Status:** active (2026-12-06)
**Owner:** TBD

Filed 2026-12-06 from basalt ISSUE-006, by the Micro Architect's decision:
add a third write slot. ISSUE-006 measured the allocating write pass at
about 11 cycles a line against the bypass's 8. Each write holds one of the
two slots from AW to `BRESP` for about 21 cycles (AW, 8 W beats, the
deferred lookup, the copy, B).

Scope:

- `basalt_ctrl`'s write slots become `WR_SLOTS` (2 to 4, an elaboration
  parameter; the PRD gives the range only). This covers:
  - the per-slot state arrays;
  - the slot pointers (next AW, W arrival, W-buffer head, next B) from a
    toggle to a counter modulo `WR_SLOTS`;
  - the older-first lookup rule over every older slot;
  - the busy vector and lookup key widths;
  - the W line buffer sized to `WR_SLOTS` lines.
- `WR_SLOTS = 2` must stay the RTL it is today, cycle for cycle (the latency
  probe's numbers unchanged), so rig (b) and the existing proofs are a
  regression check.
- DV: the latency probe at 2 and 3 slots, `test_basalt_top` cells at 3 and
  4, the func regression.
- Formal: the harness's per-slot properties generalised; the suite at the
  formal geometry; time-boxed.
- The Genesys2 rig: a `BASALT_WR_SLOTS` geometry define and `GEOM` field;
  bitstreams, three placements, the A/B on the board.
- MAS 2.6 / 3.1 / 5 and the book.

Done when: the board shows the write pass's cycles at 3 slots against 2,
timing closes over three placements, and the Micro Architect picks the
rig's value.
