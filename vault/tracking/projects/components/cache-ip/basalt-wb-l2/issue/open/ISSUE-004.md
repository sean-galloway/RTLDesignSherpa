# ISSUE-004: basalt's Artix-7 timing margin at 75 MHz depends on the implementation flow; the response table's R pick is 17-18 levels

**Priority:** P2
**Status:** open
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
