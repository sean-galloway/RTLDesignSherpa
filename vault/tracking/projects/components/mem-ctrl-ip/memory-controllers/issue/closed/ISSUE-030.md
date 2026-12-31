# ISSUE-030: andesite on the BANK_PICK core has no bank-group view (every pair spaced at the same-group value)

**Priority:** P3
**Status:** closed 2026-12-31 (ruled: choice 1, no change)
**Owner:** TBD
**Filed:** 2026-12-27 (MC-060, andesite port to the single axi4-plane and `mc_store_cam`)

## Observed

DDR4 has two column-to-column and two activate-to-activate spacings: the short
one between different bank groups (tCCD_S, tRRD_S) and the long one inside a
bank group (tCCD_L, tRRD_L). `mc_store_cam` needs the BANK_PICK pick core, and
under BANK_PICK the common scheduler has no bank-group view:

- `mc_scheduler_plane` ties the command's bank group to 0 and leaves the
  per-group windows unread (`common-ip/rtl/macro/mc_scheduler_plane.sv:1667-1672`).
- `mc_cmd_arb_bank` does not read `w_tccd_l_ok` / `w_trrd_l_ok`.

The port works round it in andesite's wrapper
(`research-ip/andesite-ddr4-lpddr4/rtl/macro/andesite_scheduler_plane.sv:347-355`):
with `REC_STORE = 1` and `NUM_BG > 1` the pick core is given
max(tCCD, tCCD_L) and max(tRRD, tRRD_L), and `cmd_bg_o` is the upper bits of
the bank. Every pair is spaced at the same-group value. This is legal on the
DRAM and slower than DDR4 allows: tCCD_S and tRRD_S are never used.

## Not measured

- The bandwidth cost. No Ramulator2 run and no simulation A/B was made.
- The bank-group pin on DFI is not checked by any test; the macro test still
  runs `REC_STORE = 0`.

## Related finds from the andesite MAS (2026-12-27), same area

- The address mapper carves a 2-bit bank-group field (`HAS_BG 1`,
  `BG_WIDTH 2`, `andesite_core.sv:477-478`) but both record intakes leave
  `bg_o` open: addresses that differ only in those bits map to the same DRAM
  location. The top TB decodes the same way, so no test sees it.
- The command-history checker is not given T_CCD_L/S or T_RRD_L/S.
- The remaining finds are listed in the andesite MAS, chapter "Open questions
  and known gaps".

## Choices

1. Leave it (andesite is research, no board): legal, slower.
2. Give `mc_cmd_arb_bank` a bank-group view (per-group last-column and
   last-ACT windows). Model first in Ramulator2 (DDR4 preset) for the gain.
3. Carry the bank group in the record so the address field is not dropped
   (needed whatever is chosen for spacing).

## Done when

The Micro Architect has ruled, and the bank-group field is either carried and
tested or removed from the address map.

## Ruling, 2026-12-31

The Micro Architect: "this should be the same a[s] pumice. For consistency, the
ddr3/dr4 models should follow the ddr2 usage." Choice 1: andesite and diorite
schedule on flat banks with one tCCD and one tRRD, as the DDR2 controllers do;
no bank-group view in `mc_cmd_arb_bank`. The stand-in in `mc_scheduler_plane`
stays because it is what keeps the flat view JEDEC-legal on DDR4.

The bank-group address field is off the address map since BUG-026 (2026-12-29):
the group is part of the 16-bank flat index, tested by
`bank_group_and_bank_address_do_not_alias` (andesite) and `bank_groups`
(diorite). RTL comments and book sources updated; PDFs not rebuilt yet.
