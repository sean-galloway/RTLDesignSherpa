# ISSUE-020: DIR_ADAPT: the write-drain term can undo a starvation turn the next cycle

> Filed 2026-12-16 from the ISSUE-018 fix review (Micro Architect ruling: file,
> no RTL change).

**Priority:** P3 (unreachable at reset on pumice and granite)
**Status:** CLOSED 2026-12-16, no action: reading 1, drain wins (Micro Architect)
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

## Resolution 2026-12-16

Micro Architect: **drain wins** (reading 1). A deep write queue (at or above
`dir_wr_hi`) may hold the bus against starving reads until it falls to
`dir_wr_lo`. SCHED_DIR_STARVE is therefore NOT a bound on the reads while the
drain is armed; this is intended behaviour. No RTL change. The SERVE tasks of
`formal/mc_common/mc_dir_adapt` stay with `dir_wr_hi` 0, which is the only
configuration in which the starvation bound is claimed.
