# ISSUE-006: a pass of allocating writes still takes 11 cycles a line against the bypass's 8 at depth 4 and 16

**Priority:** P2
**Status:** closed (2026-12-06)
**Owner:** TBD

Filed 2026-12-06 from basalt TASK-002's Genesys2 board run and perf pass.
ISSUE-005's second write slot took the allocating write pass from 22.0 to
11.0 cycles a line. The Genesys2 rig shows that 11.0 is still the bound:
`wr` 2,832 cycles for 256 lines through basalt against 2,071-2,199 through
the bypass (16k, depth 4 and 16; the same at 64k and 128k), 0.73-0.78x.

## What the trace shows

`test_basalt_latency`'s write stream (16 allocating line writes, 4 writers)
reproduces it: 183 cycles, 11.4 a line. Traced on the slot states, each
write holds a slot from AW to B for 22 cycles:

| Cycles | What the slot does |
|---|---|
| 1 | AW handshake (the slot must be IDLE) |
| 8 | the W beats come in |
| 3 | the deferred lookup: the miss is re-looked-up after WLAST, once the strobes settle alloc against pass |
| 9 | W_ARR: one cycle to set `go`, then the 8-beat copy from the W buffer |
| 1-2 | B, then IDLE |

With two slots that is 11 cycles a line. The W channel sits idle 6 of every
22 cycles: the third write's AW waits for the first slot's B.

## Taken so far (TASK-002 perf pass, 2026-12-06)

- `go` is set at the verdict when no dirty victim and no fence holds the
  copy. Every copying write kind is one cycle shorter: line alloc AW-to-B
  21 to 20, line hit 13 to 12, partial hit 6 to 5. The stream goes 183 to
  175. basalt func 33/33; formal init and every prove task pass.

## What would reach 8

The copy is one engine, 8 beats a line. Two directions, either needing a
MAS change and the formal suite again:

1. **A third write slot** (`WR_SLOTS` as a parameter). AW and W keep flowing
   while two writes look up and copy. With the go trim, the stream is
   bound by the copy (8 a line). Cost: one more slot's state (about
   address, ID, attributes and a set/way), a 24-beat W buffer, and the
   slot pointers generalised from a toggle to a counter, with the
   older-first lookup rule over three slots.
2. **Taking the slot at WLAST, not AW.** AWs queue in a small FIFO and the W
   beats stream into the W buffer, so a slot is held only for lookup, copy
   and B (about 14 cycles). The early lookup for hits (ISSUE-002) still
   takes a slot at AW when one is free.

Resolves into a task once the Micro Architect picks a direction (or
records that 11 is acceptable).

## Resolved (2026-12-06)

The Micro Architect chose the third write slot, basalt TASK-003 (active), and
an investigation of restructuring to reach 8 cycles a line, basalt TASK-004
(open). The copy-start trim is in (84f90fc24).
