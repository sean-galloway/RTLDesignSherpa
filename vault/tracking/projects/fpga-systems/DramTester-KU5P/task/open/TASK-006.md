# TASK-006: design review and fabrication package

**Priority:** P2
**Status:** open
**Owner:** TBD

Filed 2026-12-06 at the Micro Architect's request (area created the same day; see the area INDEX for the decisions settled at creation).

Release the carrier for fabrication.

Scope:

- a review pass against a written checklist: power sequencing, the VCCO interlock, JTAG/UART bring-up path, configuration flash boot, testbed connector keying, test points for every rail and the memory reference voltages;
- fab outputs: Gerbers, drill, stackup, BOM with manufacturer part numbers and alternates, pick-and-place, assembly drawings;
- quotes from at least two fab/assembly houses for a small prototype run, with the XCKU5P sourced (or consigned) and the lead time stated;
- the release is tagged in git with the outputs committed.

Done when: the package is committed and tagged and the Micro Architect approves the order. Ordering is the Micro Architect's decision, not this task's.
