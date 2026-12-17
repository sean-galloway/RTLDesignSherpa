# ISSUE-017: read-chain slow hops: c31 3.35% vs i29 1.39% (strict xfail)

> Filed 2026-12-15 (Micro Architect). Carried out of MC-043 (closed 2026-12-15); the bl4 -2.80% cell was ACCEPTED by the Micro Architect 2026-12-12.

**Priority:** P3
**Status:** closed 2026-12-16, no action (Micro Architect). The cost stays accepted; the strict xfail keeps citing this item.
**Owner:** TBD

## What was seen

`char_col_major_interleaved_bl4` (board-geometry sid_chain, tREFI 585)
asserts <= 2% slow hops: i29 1.40%, record store 3.35-3.46%. Strict xfail
citing this issue. A same-id chain over 4 banks changes row every 8 ARs per
bank; the successor's column lands +5 instead of +4 about 1 hop in 16. i29 hid
it with out-of-order same-id issue plus a return reorder, which the
plain-FIFO return ruling excludes.

## Parked fixes

c11/c13 recovered it (-0.59%) but cost multi-id bank_interleave up to -4.3%.
Detail: closed/MC-043.md, "bl4 -2.80% ACCEPTED".

## Resolves into

A task if a fix is found that costs no other cell, or a recorded no-action.

## Closed 2026-12-16: recorded no-action

Micro Architect, 2026-12-16: close as a recorded no-action. The only fixes
found (c11 / c13) cost multi-id bank_interleave up to -4.3%, and the
plain-FIFO return ruling excludes i29's out-of-order same-id issue. The
cell's strict xfail stays, citing this closed item, so a change that moves
the slow-hop rate either way is still seen.
