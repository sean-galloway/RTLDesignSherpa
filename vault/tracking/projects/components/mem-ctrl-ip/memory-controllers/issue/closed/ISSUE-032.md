# ISSUE-032: DDR3 ZQCS deferral is dead: `mc_xddr3_training_plane` ties the ZQ client's demand to 0

**Priority:** P3
**Status:** closed 2027-01-02, fixed by BUG-022
**Owner:** TBD
**Filed:** 2026-12-28 (found while rewriting the common MAS training-shell chapter)
**Affects:** gabbro, scoria

## Observed

`common-ip/rtl/macro/mc_xddr3_training_plane.sv:106` connects the ZQ client's
`demand_i` to `1'b0` with the comment "mc_xddr3_zq_ctrl does not use demand".
`common-ip/rtl/fub/mc_xddr3_zq_ctrl.sv` reads `demand_i` at `:152`, `:176`
and `:194`: it is the term that defers a ZQCS while the scheduler has work
(`placement_i == 1`) and that counts overdue intervals.

With demand constant 0 the deferral never happens: ZQCS is requested at the
interval whatever the traffic, and `zq_placement`, `zq_overdue_max` and the
overdue status do nothing on both DDR3 controllers. This is the DDR3 twin of
pumice ISSUE-021 (closed).

## Not done

Not simulated. No test drives `zq_placement` 1 on DDR3. The fix is to wire
the scheduler's busy view to the client as the DDR2 plane does; it changes
when ZQCS lands under load, so it needs the board rule (gabbro and scoria).

## Also seen in the same blocks (not confirmed defects)

- `mc_xddr3_wrlvl_ifc` never reads `dfi_phylvl_ack_cs_n_i` or `t_wloe_i`.
- `cs_sel_i < CSW'(NUM_CS)` (`mc_xddr3_training_plane.sv:235`) truncates to 0
  when `NUM_CS` is 2 or 4; only 1 is built.

## Closed 2027-01-02

Same defect as memory-controllers BUG-022: the training plane now takes the
scheduler's demand on gabbro and scoria (`a1bd9f5ce`). Cells
`test_gabbro_core_maint[zq_immediate / zq_defer / zq_defer_cap]`. The two items
under "Also seen" were not looked at.
