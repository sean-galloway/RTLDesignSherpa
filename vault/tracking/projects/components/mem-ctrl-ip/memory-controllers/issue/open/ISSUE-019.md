# ISSUE-019: board cells swing up to +-16% between runs of the same bitstream (granite, gabbro)

> Filed 2026-12-15 (Micro Architect), from the converters BUG-017 / rtl/common
> BUG-014 board pass.

**Priority:** P2 -- a board compare cannot see a change smaller than the swing.
**Status:** open
**Owner:** TBD

## What was seen

Two runs of the same bitstream, same board, same day, txn-scale 4000:
- granite (FIFO store build) bank_interleave `every` cells, read side only:
  -13.6% to +15.5%.
- gabbro (Genesys2) every / windows / half_burst8 cells: -5.3% to +7.4%.
Pre-fix and post-fix builds move the same cells by the same amounts, so it is
not the BUG-017 change. Not a flake: find the mechanism. Candidates to test:
the two-level cells of pumice ISSUE-009 (per-programming bimodality), refresh
phase, host timing. CSVs: the `*bug017*` and `*base*` board CSVs of
2026-12-15 (6380b9bc2, 66d7a47f4).
