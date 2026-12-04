# ISSUE-004: basalt's Artix-7 timing margin at 75 MHz depends on the implementation flow; the response table's R pick is 17-18 levels

**Priority:** P2
**Status:** closed 2026-12-03 (four structural cuts; every out-of-context run meets)
**Owner:** TBD

Filed 2026-12-03 from basalt TASK-001 step 8 (cost). Out of context, under the
house 0.2 ns uncertainty budget, `basalt_top` at the PRD default:

| Flow | Observer | WNS | Worst path |
|---|---|---|---|
| Vivado default directives | with | -0.172 ns | `u_rtab/r_kout` to `r_rp_ptr` CE, 18 levels |
| Vivado default directives | without | -0.136 ns | `u_rtab/r_mcnt` to `r_rp_e` CE, 18 levels |
| board flow, AltSpreadLogic_high | with | +0.051 ns | `u_mon/r_pick_rr` to `r_dropped`, 18 levels |
| board flow, ExtraTimingOpt | with | +0.124 ns | `u_rtab/r_mcnt` to `r_rp_ptr` CE, 18 levels |
| board flow, Explore | with | +0.147 ns | `u_rtab/r_mcnt` to `r_rp_ptr` CE, 17 levels |
| board flow, AltSpreadLogic_high | without | +0.204 ns | `u_rtab/r_kout` to `r_rp_ptr` CE, 17 levels |
| board flow, ExtraTimingOpt | without | +0.054 ns | `u_ctrl/r_lk_line` to the tag RAM WE, 16 levels |
| board flow, Explore | without | +0.121 ns | `u_ctrl/r_lk_line` to `r_m_way` CE, 16 levels |

: basalt_top on xc7a100tcsg324-1 at 13.333 ns, 0.2 ns uncertainty

The board flow is rig (b)'s: phys_opt AggressiveExplore before and after
routing, route Explore. Reports are under
`projects/fpga-systems/Genesys2/cache-ip/ref/results/ooc/basalt_a7{,_nomon}/`.

## What is known

- PRD criterion 6 holds under the board flow. All six placements meet with
  the 0.2 ns budget and 0 failing endpoints. Rig (b) itself met at +0.102 to
  +0.340 ns (ISSUE-003).
- The margin beyond the budget is 0.05-0.20 ns, and the default flow
  misses by 0.14-0.17 ns. The closure therefore holds only under the board
  flow, on the part and clock the PRD names. A synthesis change elsewhere
  in a rig could take the margin away.
- The recurring path is the response table's R pick. It starts at the
  per-entry beat counters (`r_mcnt`, `r_kout`) and ends at the pick
  registers' clock enable (`r_rp_ptr`, `r_rp_e`). ISSUE-003 split the R pick
  from the buffer read, but the pick itself (eligibility over 12 entries,
  the round-robin, the enable) is still one cycle.
- The Genesys2 rows (Kintex-7 -2, 100 MHz, default flow) meet at +0.714
  ns without the observer and +1.007 ns with it.

## What would settle it

Either a structural cut in the R pick (registering eligibility per entry
from the beat counters a cycle ahead), with three default-flow placements
meeting, or a recorded decision that the Artix-7 point is the board flow's
point. The cut costs read-hit latency only if it lengthens the hit path; the
eligibility of an entry that just received its last beat would be a cycle
late.

## Result (2026-12-03)

Four structural cuts. After each, the out-of-context Artix-7 run showed the
next path in line, and the next cut went there:

1. **The R pick's readiness** (`basalt_rtab`). "Next beat is in" is a flop
   per entry (`r_brdy`). Each cycle computes its next value from every
   count's next value, for both outcomes of the push. The push selects
   between the two after the pick, so the pick starts from a flop. Exact:
   `test_basalt_latency`'s read numbers did not move.
2. **The verdict's owner compares** (`basalt_ctrl`). Each MSHR's and victim
   entry's line and set, and the write and read slots' ranges, are compared
   in the lookup's compare cycle and registered. The verdict combines them
   with the live busy and state bits. Also exact: every compared field is
   written only by a verdict (seen from the next pick) or by an AW (with the
   write slot idle, so it owns nothing at the verdict).
3. **The tag write** (`basalt_ctrl`). Registered, so it lands the cycle
   after its verdict, and no pick is taken in that cycle (the tag RAM reads
   the old entry of a set being written). The cost is one lookup per four
   cycles after a verdict that writes a tag, against one per three; that is
   still two lookups per line transfer.
4. **The event strobes into the counters and the observer's drop count**
   (`basalt_counters`, `basalt_monlite`). Both are registered, so a count
   lands a cycle after its event. The drop count also saturates now from any
   value: from 0xF5..0xFD it used to wrap on a cycle losing three or more
   events. The same wrap is in four other observers (common-ip BUG-002).

`basalt_top` at the PRD default, out of context, 0.2 ns uncertainty, after
all four:

| Part, clock | Observer | Default flow | Board flow: AltSpreadLogic_high / ExtraTimingOpt / Explore |
|---|---|---|---|
| Artix-7 -1, 75 MHz | with | +0.373 ns | +0.252 / +0.252 / +0.226 ns |
| Artix-7 -1, 75 MHz | without | +0.314 ns | +0.142 / +0.520 / +0.425 ns |
| Kintex-7 -2, 100 MHz | with | +1.182 ns | |
| Kintex-7 -2, 100 MHz | without | +0.954 ns | |

: After ISSUE-004, WNS beyond the 0.2 ns budget, 0 failing endpoints in every run

Before: -0.172 / -0.136 ns under the default flow, and +0.051..+0.204 ns on
the board flow. Every run now meets, the default flow included.

In the rigs: rig (b)'s three placements are +0.357 / +0.170 / +0.465 ns
(before +0.240 / +0.340 / +0.102), 0 failing endpoints, 45,337 LUTs. Rig (a)
SEL 6 (l2d) meets at +0.100 ns at 100 MHz; its worst path is in the jet-prime
L1, and the worst through basalt is +0.639 ns.

Cost of the cuts: about +300 LUTs and +40 FFs in each rig (basalt in rig (a)
6,250 -> 6,554 LUTs; in rig (b) 6,915 -> 7,335 LUTs).

Formal, the full suite on the final flat (md5 2192771f): no property
failure in the design. The registered tag write moved the victim
reservation one cycle ahead of the eviction it covers, so the harness's
`ap_t2_rsv` checks the previous cycle's reservation; p_t2 on it is clean
through step 37, and a mutant without the reservation fails at step 25.
Depths in the `basalt_top.sby` header.
