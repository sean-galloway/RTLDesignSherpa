# ISSUE-004: onyx's absorption writes go to memory as Device (AWCACHE 0000), so an L2 below onyx treats each one as a Device write

**Priority:** P3
**Status:** closed 2026-12-03 -- duplicate of onyx BUG-009, fixed the same day
**Owner:** TBD

Filed 2026-12-02 from cache-ip/basalt-wb-l2 TASK-001 step 5 (basalt on
onyx's memory port in onyx's pair rig).

## What was seen

`onyx_ccu` drives `mem_awcache = 4'b0000` for an absorption (the
PassDirty write of a line forwarded between caches; `w_cur_abs`), a value
inherited from `jet_prime_pair_fabric`. The caches' own write-backs carry
`AMBER_ACE_AX_CACHE` (`4'b1111`, write-back allocate).

basalt classes any non-modifiable access as an end point (PRD D7): it
walks the line range, evicts its copy (dirty ones drained first), then
sends the write to memory. In the first basalt rig cell (16 sets / 2 ways,
basalt 2 KiB / 2 ways, gate level) that was 24 pass-through writes with
22 Device evictions, against 6 write allocations.

## Why it matters

It is correct: memory ends with the right bytes, and the cell passed with
0 mismatches. But every absorption both bypasses the L2 and removes the
L2's copy of a line that a cache will likely read again, so it costs the
measured claim (PRD criterion 5, basalt TASK-001 step 6).

## To decide

Whether an absorption is a write-back of dirty data (`4'b1111`, as a
cache write-back) or must stay Device. When memory is the coherence
point, nothing below onyx distinguishes the two; with an L2 below, the
attribute chooses between allocating the line and evicting it. A change
is an onyx RTL change (`onyx_ccu.sv`, the `w_cur_abs` term) and reruns
onyx's suites and formal.

## Closed (2026-12-03)

A duplicate of onyx BUG-009 (filed 2026-12-01), which already named the fix:
`AWCACHE = 4'b1111` and the requester's AWPROT. It landed with basalt
TASK-001 step 6; the board evidence is in BUG-009.
