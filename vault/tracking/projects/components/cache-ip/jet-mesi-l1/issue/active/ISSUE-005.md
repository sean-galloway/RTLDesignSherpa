# ISSUE-005: jet's core observer saturates on the Genesys2 jet rig: every dual cell drops events (GROUP_QUEUE=0)

**Priority:** P3 (observability only; no functional effect).
**Status:** active (the Micro Architect ruled option 1, 2026-12-14: port GROUP_QUEUE=1)
**Owner:** cache-ip

Found 2026-12-14 in the jet BUG-014 board A/B (jet rig bin26 against bin25, TS 20261214T171136Z against 20261213T073123Z).

## What was seen

jet's `l1_monlite` runs with GROUP_QUEUE=0, the single-event queue. jet-prime moved to GROUP_QUEUE=1 in its delta 07; the ref rig's jet-prime SELs build that.

On the jet rig, the core observer's drop report (tally bin 10) is nonzero in both runs:
- 55 of 55 dual cells
- 52 of 55 single cells

In those cells the total core packet count (bins 0-3 and 5-9) is the same in both runs: within 3.5% on dual and 0.2% on single. For example, r64k_we255 at outstanding 1 has 74,217 packets before and 74,220 after. BUG-014 adds MISS packets but only changes which events get through, not how many:

| Cell | MISS | FILL_START | DRAIN_START |
|---|---|---|---|
| r64k_we255 o1, bin25 | 608 | 7,449 | 0 |
| r64k_we255 o1, bin26 | 3,387 | 681 | 5,317 |

The drop counter saturates, so 3 reports can stand for many lost events.

The jet-prime rigs, with GROUP_QUEUE=1, show no drop cells. There, MISS rose from about 1% to about 99% of FILL_START, and FILL_START rose about 20%.

So any MonBus event count taken from the jet rig undercounts. Which events are missing depends on what else fires in the same cycle.

## Options

1. Port jet-prime delta 07 to jet: GROUP_QUEUE=1 on both jet observers, with the group-queue depth parameter. It costs LUT/RAM on the jet rig; jet-prime sized it at 32 entries of distributed RAM.
2. Leave jet at GROUP_QUEUE=0 and record that the jet rig's MonBus counts are lower bounds.

Recommendation: option 1. jet-prime already proved it, and BUG-014's MISS packets increase the load on the single-event queue.

## Ruling (2026-12-14)

The Micro Architect: port jet-prime's grouped observer queue (`GROUP_QUEUE=1`, delta 07) to jet. Order: sim, then the jet rig board pass with timing, then formal if any property is touched.
