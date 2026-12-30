# ISSUE-035: `mc_dfi_4p0_plane` and the DDR4 tops: signals cross from aclk to dfi_clk without a synchroniser or a constraint

**Priority:** P2
**Status:** open 2026-12-29 (found in the DDR4 review, not fixed)
**Owner:** TBD
**Filed:** 2026-12-29 (review of the uncommitted DDR4 work: shared `mc_xddr4_*` blocks, andesite and diorite tops, MC-066)
**Affects:** andesite, diorite (the geared tops, where `aclk` and `dfi_clk` are two clocks)

## Observed

Reported by the review of the geared DDR4 path (`mc_dfi_4p0_plane`,
`andesite_core`, `diorite_core`, the two `*_top_geared`). The CKE flop was
re-read when this item was filed (`mc_dfi_4p0_plane.sv`, `dfi_cke_o <= cke_i`);
the other two entries are recorded as reported. No CDC tool was run.

- **CKE on one flop.** `mc_dfi_4p0_plane` registers `cke_i`, an `aclk` value,
  straight onto `dfi_cke_o` in the DFI clock: one flop, no second stage.
- **`dfi_reset_n` straight from an `aclk` flop.** The init sequencer's RESET_n
  leaves on the DFI bus without being retimed into `dfi_clk`.
- **Quasi-static controls read raw in `dfi_clk`.** The DBI enables (now tied
  0, BUG-028), the parity enable, `memtype`, the gear ratio and the PHY delay
  fields (`t_phy_wrlat`, `t_rddata_en`, ...) are CSR or `aclk` values used by
  `dfi_clk` logic as they are.

With `aclk` and `dfi_clk` phase-aligned from one MMCM (the DDR2 / DDR3 boards'
arrangement) these are synchronous paths and timing analysis covers them. As
two unrelated clocks they are not.

## Open question

Which is it for the DDR4 boards? If phase-aligned: state it as a requirement
in the tops' headers and the board XDC, and nothing else changes. If not:
CKE and RESET_n need two-flop synchronisers (both are level signals with long
JEDEC holds), and the quasi-static fields need either `set_false_path` from
the configuration registers (the standing rule for config CSRs) with a
"change only while idle" contract, or synchronisers.

## Not done

Nothing changed. No board exists for either controller, so no XDC exists.
See ISSUE-036 for the training plane's crossing.
