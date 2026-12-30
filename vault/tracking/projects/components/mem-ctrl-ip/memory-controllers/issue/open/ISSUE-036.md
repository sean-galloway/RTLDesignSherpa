# ISSUE-036: `mc_xddr4_training_plane` feeds a combinational case-mux into `cdc_synchronizer`

**Priority:** P2
**Status:** open 2026-12-29 (found in the DDR4 review, not fixed)
**Owner:** TBD
**Filed:** 2026-12-29 (review of the uncommitted DDR4 work: shared `mc_xddr4_*` blocks, andesite and diorite tops, MC-066)
**Affects:** andesite, diorite (`common-ip/rtl/macro/mc_xddr4_training_plane.sv`)

## Observed

`mc_xddr4_training_plane.sv`, the "DFI training pin mux (controller domain)"
block (about line 369): an `always_comb` `unique case (r_state)` builds
`w_dfi_req_n`, `w_dfi_wrlvl_cs_n`, `w_dfi_strobe` and the read-leveling
selects, and those `w_` values go into `cdc_synchronizer` instances. The
source of a synchroniser must be a flop: a mux output can glitch as `r_state`
and the per-engine requests change, and the destination clock can sample the
glitch as a pulse that was never sent.

## Open question

Whether the destination can act on a one-cycle false value (a training request
or strobe to the PHY) or whether every consumer is level-qualified. The safe
form either way is to register the mux outputs in the controller clock before
the synchronisers (one cycle of latency on training requests).

## Not done

Nothing changed (the block is shared `common-ip` RTL outside the review's edit
boundary). Not simulated: an RTL simulation cannot show the glitch. No CDC
tool run.
