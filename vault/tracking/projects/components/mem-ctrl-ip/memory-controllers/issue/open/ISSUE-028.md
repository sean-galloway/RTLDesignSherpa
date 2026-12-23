# ISSUE-028: mc_cmd_arb_bank's speculation chain can starve the fresh pick when a timing fits in LA_SHORT

> Filed 2026-12-23 during MC-051 step 2 (aplite RTL).

**Priority:** P2
**Status:** open
**Owner:** Claude (for the Micro Architect)

## Observation

Every speculation branch in `mc_cmd_arb_bank` names the command that comes
AFTER the current winner: ACT then COL, PRE then ACT, last COL then PRE, and COL
then COL on the same row. None of them checks that the winner actually fired.
When a winner neither fires nor is held (`w_hold_next` is 0: its class no
longer applies, or its bank is gated beyond the lookahead), the next cycle's
winner is the speculation made from it. Under `REC_LOCK = 0` the chain
ACT -> COL -> PRE -> ACT can then run on one pair indefinitely while another
bank's ready column is never picked.

Seen in the store/arbiter contract TB at `LA = 2` with the TB's zero timings
(tRCD = tRP = tWR = tCCD = 0, so every branch is live), on the aplite in-order
store: cell `interleaved_banks_live`, SEED 8 and 9. A dump at the stall showed
the speculation taken every cycle on pair 14 (`w_class_ok = 0`) and the fresh
pick (bank 4's write column) ignored.

## Where it stands

- **aplite (`GATED_ROW = 1`):** fixed in MC-051 step 2. A speculation is taken
  only on its winner's fire (`w_spec_take`). The contract cell passes 40 of 40
  seeds.
- **granite, pumice, gabbro (`GATED_ROW = 0`):** unchanged, so the build stays
  bit-identical. The ACT / PRE / last-COL branches need tRCD, tRP or tWR to be at
  most `LA_SHORT` (1) clock. At 75 and 100 MHz each is 2 or more (MC-043
  measured the branches dead across all 285 cells). In the same contract cell the
  per-bank stores pass 24 of 24 seeds. Their records break the chain, though no
  argument shows that they always will.
- **Live exposure:** a board clock where one of those timings rounds to 1 clock.
  At 50 MHz (the fallback anchor), tRCD = 15 ns is 1 clock. Nothing has hung
  there; neither the margin nor the hazard is measured.

## Resolves into

A ruling: either apply the fire condition (`w_spec_take`) to the
`GATED_ROW = 0` builds too (a perf A/B on granite, then a board pass), or
record why the per-bank records always break the chain. The contract cell at
`PICK_LA = 2` with timings at 1 is the test either way.
