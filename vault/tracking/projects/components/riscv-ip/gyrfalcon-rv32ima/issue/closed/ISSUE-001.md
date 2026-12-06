# ISSUE-001: `fence` lets younger cached loads issue before older stores drain; PRD §4.5 says it does not

**Priority:** P3
**Status:** closed (2026-12-02)
**Owner:** Micro Architect decision (filed by Claude 2026-12-02, found while writing the TASK-005 book)

## What

PRD §4.5: "`fence` drains the store buffer before younger memory
operations issue." G17: "`fence` only drains the store buffer."

The RTL (`rtl/top/gyrfalcon_core.sv`): a fence completes at dispatch
(`w_alloc_done = d_exc || d_fence`, line 867) and commits only when the
store buffer is empty (`c_fence_go = ... h_fence && sq_drained`, line
1499). Nothing holds a younger load in the LS station behind it, so a
younger cached load can issue and read memory while older committed
stores are still in the buffer. The MAS memory page describes the RTL.

## Why nothing breaks today

- One hart: a younger load to the same address forwards from the store
  buffer (or waits on an unknown older address, G14), so the program sees
  program order.
- MMIO: uncached accesses execute only at the ROB head (G15), i.e. after
  the fence has committed with the buffer drained.
- Only another observer of memory (a second hart, DMA, the coherent rig of
  PRD §4.9) could see the load pass the stores. None exists in gyrfalcon.

## To decide

1. Amend PRD §4.5 to the RTL's behaviour (fence orders the store buffer
   against the fence's own commit; cached loads are unconstrained on one
   hart) - no RTL change; or
2. make younger loads wait behind an uncommitted fence (an LS-station
   eligibility term), needed before any second agent (the §4.9 hook).

The book (TASK-005, Chapter 7) teaches the RTL as built and uses this as
the example of an ordering one hart cannot observe.

## Resolution (2026-12-02, owner)

Owner: "amend the PRD to match the RTL, or add the load hold before any
second agent exists." Read as both halves: PRD §4.5 and G17 now describe
the RTL (a fence commits on an empty store buffer; younger cached loads
are not held), and the load hold is written into §4.5 and §4.9 as a
precondition of the coherent-rig hook, to be built before any second
agent observes memory. No RTL change.
