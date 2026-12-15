# ISSUE-018: DIR_ADAPT: a turn can be undone the next cycle (stale r_starved / r_stalled)

> Filed 2026-12-15 from MC-045 formal (granite on the record store).

**Priority:** P2
**Status:** open; ruled 2026-12-15 (Micro Architect): FIX it after MC-049 lands
(no two common-ip changes in flight), with pumice re-proved (285 perf cells,
board, formal).
**Owner:** TBD

## What was seen

`mc_cmd_arb_bank` DIR_ADAPT (`g_dir_adapt`): the switch permission
`w_adapt_go` reads `r_stalled` and `r_starved`, which are registered from
`r_cur_idle` / `r_oth_wait`. A turn (`w_dir_nxt != r_dir`) clears the two
counters at its edge, but the two flags are loaded from the counters' OLD
values at that same edge. For one cycle after a turn they still describe the
hold that just ended -- now read against the new direction -- so with the old
side still requesting a column, `w_adapt_go` turns the bus straight back.

Formal (`formal/mc_common/mc_dir_adapt`, granite's configuration, free
inputs): a serve property ("a side that keeps live work and a column request
fires a column within dir_starve + 8") failed at step 13 with the bus turning
0 -> 1 -> 0 every few cycles on a stale `r_starved` and no column firing. With
`dir_starve` 6..8 the trace was confounded by the harness's free row image (a
serve bound needs a DRAM-side model), so the property was not kept; the
turn bound itself, DA_STARVE, holds (BMC 40, mutant killed at step 7).

## Why it matters for granite

MC-045 set `GRANITE_DIR_BATCH_MAX` to 0: under DIR_ADAPT the hold of the
direction that has the bus is now bounded only by the switch terms
(SCHED_DIR_STARVE, the drought). If a starvation turn is undone before the
waiting side's column fires, that side gets about one column per
`dir_starve` + 2 cycles while the other streams. Not seen in the char perf
suite or on the board (every mixed cell within 1% or ahead), but no cell
targets a one-sided stream against a waiting other side. pumice runs the same
switch with read priority (`rd_prio_en` 1): its write-starvation flip (the rp
branch) is followed by the same adapt branch, so the same reasoning applies
to its writes (not measured).

## Candidate fix (not applied)

Clear `r_stalled`, `r_starved` and `r_own_blk` on a turn (or gate
`w_adapt_go` with `!r_dir_flip`). A common-ip change: pumice's 285 perf
cells and regressions need re-proving (cycle changes expected where turns
happen), and a serve property with a DRAM-side model to prove it.

## Resolves into

A bug (with the fix and the serve proof) or a recorded no-action if
measurement shows the flip-back never costs a cell.
