# ISSUE-020: DIR_ADAPT: the write-drain term can undo a starvation turn the next cycle

> Filed 2026-12-16 from the ISSUE-018 fix review (Micro Architect ruling: file,
> no RTL change).

**Priority:** P3 (unreachable at reset on pumice and granite)
**Status:** closed 2026-12-17
**Owner:** TBD

## What was seen

`mc_cmd_arb_bank` `g_dir_adapt`: the switch permission is

    w_adapt_go = w_oth_live && (!w_cur_live || r_stalled || r_starved
                                || (!r_dir && r_drain)
                                || (r_dir && !r_drain && w_dir_batch_done))

`r_drain` is the write-depth watermark (set at `w_wr_depth >= dir_wr_hi`,
cleared at `<= dir_wr_lo`); it is not a counter compare, so the ISSUE-018 fix
(the three flags load their compare on the cleared counter at a turn) does not
touch it, and it is not stale: it is still 1 because the writes are still
deep.

The sequence: `dir_wr_hi != 0`, the writes are at or above the high
watermark (`r_drain` 1) and hold the bus (`r_dir` 1); the reads wait
`dir_starve` cycles and `r_starved` turns the bus to them (`r_dir` 0). On the
next cycle `w_adapt_go = w_oth_live && r_drain` is 1, and with a write column
requested (`w_wr_col_any`) the bus turns straight back to the writes -- before
the read column picked under the old direction can fire. The reads then get
about one column per `dir_starve` + 2 cycles while the writes stay above
`dir_wr_lo`: the ISSUE-018 symptom through a term that is behaving as
written. A stall turn (`r_stalled`) away from draining writes ends the same
way.

## Reach

- Not at reset: `dir_wr_hi` resets to 0 on pumice (`pumice_csr.rdl`,
  `SCHED_DIR_ADAPT.wr_hi`) and granite (`granite_core` default 0), which
  forces `r_drain` to 0. Reachable by a CSR write of `wr_hi`.
- Not covered by formal: `formal/mc_common/mc_dir_adapt` ties `dir_wr_hi_i`
  to 0 in every task, SERVE included.
- gabbro, scoria and andesite build `DIR_ADAPT` 0: not affected.

## The question (design, for the Micro Architect)

Does the write drain outrank the read starvation bound? Two readings:

1. **Drain wins** (the term as written): a deep write queue may hold the bus
   against starving reads until it falls to `dir_wr_lo`. Then record that
   SCHED_DIR_STARVE is not a bound while the drain is armed, and leave the RTL.
2. **Starvation wins**: the turn the starvation term makes must stand long
   enough for the waiting side's column, e.g. the drain term masked on the
   cycle after a turn (`!r_dir_flip`) or until the turned-to side has fired
   one column. Then the RTL changes and a SERVE task with `dir_wr_hi` free
   proves it.

## Resolves into

A recorded no-action (reading 1) or a bug with the fix and a SERVE task that
leaves `dir_wr_hi` free (reading 2).

## Ruling and fix, 2026-12-16

Micro Architect ruling: **starvation wins** (reading 2). RTL change, a SERVE
formal task with `dir_wr_hi` free, sim and both boards.

Fix (`mc_cmd_arb_bank` `g_dir_adapt`): a flop `r_rd_turn` sets while the
direction is write and clears when the direction flips or a read column
fires. The drain term of `w_adapt_go` is `!r_dir && r_drain && !r_rd_turn`:
once a read turn is taken, the drain cannot flip back until a read column
has fired. Writes are held out at most the stall threshold
(max(dir_idle, tRTW) + 1). This is a latency bound, not a bandwidth share.
Cycle-identical at `dir_wr_hi` = 0 (the reset value on pumice and granite);
independent RTL review found no defect.

Evidence (sim):
- `pumice/dv/tests/top/test_pumice_dir_drain.py` (new): 24 write workers
  against 4 read workers, drain armed and the starvation bound set by name.
  Fixed RTL passes GATE / FUNC / FULL (GATE: max read latency 414 cycles,
  1 bounce in 64 turns). Old HEAD fails (220 / 242 bounces); ablation
  (term without `!r_rd_turn`) fails (281 / 303, max latency 3,627).
- From-clean FULL regression: common fub 335, common macro 55 + 6 xfail,
  pumice (all suites) green, granite 65 + 1 xfail, gabbro 21, gabbro char 8,
  ddr2 char 231 + 2 xfail. No reruns.

Formal harness ready, not yet run (order: sim, board, then formal):
`formal/mc_common/mc_dir_adapt` adds `serve_drain` (bmc 40),
`serve_drain_cover` and `serve_drain_mutant` (the `!r_rd_turn` term removed by
sed; must FAIL), with `dir_wr_hi` an anyconst in 1..4 above `dir_wr_lo`.

Remaining: perf proxy A/B (expect cycle-identical), pumice + granite boards,
then formal.

## Closed 2026-12-17

The ruling's fix (bf0cfbf27) on the board and in formal. Board, from c0d1128fd, txn-scale 4000, eight profiles, two programmings each (b3a49a006): granite and pumice Nexys A7 75 MHz 285 / 285 cells, 0 mismatched, within -1.06..+0.99% of `sku75iss018`; gabbro Genesys2 100 MHz 189 / 189, 0 mismatched. Builds met timing with the 0.2 ns uncertainty (granite +0.027, pumice +0.039, gabbro +0.658 ns). Formal (b3a49a006): `mc_dir_adapt` serve_drain clean to step 34 in the 21-minute box, serve_drain_cover PASS, serve_drain_mutant FAIL at step 31; `mc_cmd_arb_bank` full suite 16 / 16 PASS.
