# ISSUE-015: mc_cmd_arb_bank restart formal fails at basecase: a timeout PRE fires while init_done is low (RESTART_QUIESCE)

> Source: MC-043 Phase D formal pass, 2026-12-13 (c30). Predates MC-043's c13..c30
> work: fails identically on c10 (649922b62).

**Priority:** P2 -- a property of gabbro's runtime-restart quiesce fails; the
behaviour may be harmless (a PRE into an open bank) but the property says it
must not happen, and nobody has ruled which is right.
**Status:** open
**Owner:** Micro Architect (decision); gabbro is the only RESTART_QUIESCE build

## What was seen

`formal/mc_common/mc_cmd_arb_bank`, task `restart` (formal_cmd_arb_bank_dual.sv
with RESTART_QUIESCE = 1): `a_rq_no_dmd` fails in the basecase at step 1. The
trace: reset releases with `init_done` low, `timeout_pre_req_i` is high, and
the timeout PRE fires (`cmd_timeout_pre` = 1, `cmd_op` = PRE, bank 5) in the
first cycle. `a_rq_no_dmd` forbids any demand command -- ACT, column, timeout
PRE, row-lane command -- while `init_done` is low; the timeout-PRE path in
`mc_cmd_arb_bank` is not gated by RESTART_QUIESCE / `init_done`
(`w_dmd_en` gates demand, not the timeout PRE). `restart_cover` passes.

## Why not fixed now

RESTART_QUIESCE is gabbro's option. Gating the timeout PRE changes gabbro's
behaviour, and MC-043 keeps granite / gabbro / scoria bit-identical. Either the
property is wrong (a timeout PRE into an open, pre-ready bank is as safe as the
quiesce's own PRE, which the property allows) or the RTL is.

## Next

The Micro Architect rules which side moves: relax `a_rq_no_dmd` to allow a
timeout PRE into a bank whose live pre-ready gate is open, or gate the timeout
PRE with `w_dmd_en` (gabbro behaviour change, board recheck on the Genesys2).
