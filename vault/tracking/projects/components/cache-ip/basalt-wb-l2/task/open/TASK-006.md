# TASK-006: investigate a memory AR issued in parallel with the lookup

**Priority:** P3
**Status:** open (filed 2026-12-09)
**Owner:** TBD

Filed 2026-12-09 at the Micro Architect's request, when TASK-005 closed.
This is an investigation, not an implementation, in the same form as
TASK-004.

## Why

After TASK-005, a read miss takes 12 cycles from AR to the first R in sim.
Memory accounts for 2 of them and basalt for the other 10. Of basalt's 10,
4 are the lookup (AR skid, read table, pick, the three-cycle compare and
verdict of ISSUE-003/004). They sit in front of every miss, so the
over-capacity rows cannot reach the bypass: on the board, rd2 is 1.277x
the bypass at 1m d4 counter (`build-gabbro/results/gabbrofix_2026-12-09/`).
TASK-005's (c) and (d) trim the return path and the pins, but never the
lookup.

The idea: when a read is picked, send its line's AR to memory at once,
before the verdict, on a memory ID of its own. A miss then finds its data
already on the way, and the verdict adopts the in-flight read as its fill.
On a hit, the read is useless: it is drained and its beats dropped.

## Projection (not a measurement)

At depth 1-4, a counter row is about (latency + 10) / depth cycles a line
(TASK-005's fit). If up to 4 lookup cycles are hidden, 1m d4 counter moves
from about 11.4 cycles a line (35.5 latency) to about 10.4, roughly 1.17x
the bypass instead of 1.28x. Fixed-ID rows gain the same latency, but stay
bound by one read per ID. The measurement on the latency testbench decides
the real number.

## What a speculative AR has to respect

These are the questions to answer before any RTL:

1. **Stale data.** Memory is not yet current for a line whose dirty victim
   sits in a victim entry (memory BRESP not yet returned), or for a line a
   write slot is writing through. An AR issued before the lookup does not
   know this, so it can return stale data. Either the issue checks the
   victim entries and write slots by address first (a compare over V + WS
   lines), or the verdict refuses to adopt the read when the line had an
   owner (T5 wait) and drains it instead. Which is cheaper, and what does
   formal need to see (`ap_fill_ar_after_vic`, the fence, T5)?
2. **Device and non-modifiable accesses.** A read with side effects must
   never be issued speculatively. The issue must be gated on the outer
   attributes (D7): normal, modifiable memory only.
3. **The memory ID.** `m_arid` is the MSHR index, or M for the pass slot.
   A speculative read has no MSHR yet. Options: allocate the MSHR at the
   pick and free it on a hit, or add speculative IDs and rename on
   adoption. This interacts with MSHR full (a hit must not wait for an
   MSHR it will not use).
4. **Data before the verdict.** At low memory latency (sim profile 'fast':
   AR to first R in 2), beats can arrive before the verdict picks the way.
   Where do they wait? The memory buffer and `r_brdy`, the fill-beat
   priority on the write port, and the `ap_mem_r_free` bound (RREADY low at
   most FILL_BEATS cycles) all have to hold.
5. **The cost on hits.** Every hit wastes one line of memory read
   bandwidth and holds an ID until it drains. On a hit-heavy stream that
   can slow writes and victims, and it can starve the controller (gabbro
   schedules every read it is given). A mode setting is expected, as a
   runtime CSR field (off / always / on recent misses), defaulting to
   whatever the measurements recommend.
6. **Merges.** A read whose line already has an MSHR in flight (T5 today)
   must not issue a second memory read, or the drain path has to absorb
   it.
7. **Order (T3).** Memory R order per ID, and the slave-side R order of the
   read table, are unchanged by an adopted read, and a dropped one leaves
   no trace on the slave port.

## Measurements to make, then a recommendation

- The latency testbench (`test_basalt_latency`, the TASK-005 stage probe)
  with an ideal-speculation model: how many of the 4 lookup cycles a miss
  actually saves, at the 'fast' profile and at board-like memory latency.
- The cost side on the board A/B sequences: memory reads per hit, write
  pass and fit rows (no regression), and gabbro queue behaviour with
  wasted reads mixed in.
- Area and timing on both rigs (Genesys2 at 100 MHz, Nexys A7 rig (b) at
  75 MHz), since the pick-to-AR path is new.
- Formal impact: which properties change (fill ordering, fence, T3, T5,
  `ap_mem_r_*`) and whether the harness can still reach them.

Output: the write-up in this file and a recommendation for the Micro
Architect: take it (with which mode default), take it gated, or drop it.
The alternative also raised on 2026-12-09, a streaming / no-allocate read
policy for reads that miss with no reuse, is not part of this task.
