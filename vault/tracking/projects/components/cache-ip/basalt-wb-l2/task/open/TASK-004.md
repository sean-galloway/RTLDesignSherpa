# TASK-004: investigate restructuring the write path to reach 8 cycles a line

**Priority:** P3
**Status:** open
**Owner:** TBD

Filed 2026-12-06 from basalt ISSUE-006, by the Micro Architect's decision:
an investigation, not an implementation. TASK-003's third slot overlaps
writes, but the single copy engine (8 beats a line plus its turnaround)
and the per-write lookup after WLAST stay serial.

Questions to answer with measurements, then a recommendation:

- **Slot at WLAST.** AWs queue in a small FIFO and the W beats stream into
  the W buffer, so a slot is held only for lookup, copy and `BRESP`
  (about 14 cycles). The early lookup for hits (ISSUE-002) still takes a
  slot at AW when one is free. What does it cost in area, and what does it
  do to the formal surface?
- **Copy while the beats arrive, for allocating writes.** A whole-line,
  write-back-allocate write could take its way at AW, like a hit does. That
  needs a way to back out when a strobe turns out partial: the way is not
  validated until WLAST, and the write is then passed through from the W
  buffer.
- **The lookup after WLAST:** can the deferred lookup start on the WLAST
  cycle itself without a new path from an input pin?
- **What bounds the stream after each change:** the W channel (8 a line),
  the copy engine, or the array write port shared with fills.

Output: a short write-up in this file. For each structure: the cycles a
line measured in `test_basalt_latency`'s stream (a prototype in a branch is
fine), area out of context, and the formal changes it needs. Then a
recommendation for the Micro Architect.
