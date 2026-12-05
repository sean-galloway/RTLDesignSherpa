# ISSUE-010: a timing CSR above a narrow timer's range is enforced SHORTER than programmed

> Source: gabbro TASK-001 review follow-up, 2026-12-03 (documenting the
> per-bank timer ceiling in gabbro_csr.rdl).

**Priority:** P3
**Status:** active 2026-12-05 (owner: fix)
**Owner:** TBD
**Where:** `projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_bank_timers.sv`
(`sat_tw`, the `TW` parameter note) and `mc_cmd_arb_bank.sv` (`sat_rfc`, the
`RFC_W` parameter note).

## What was seen

`mc_bank_timers` narrows each 8-bit per-bank timing CSR (tRCD, tRP, tRAS,
tRC, tWR, tRTP, tRP_AP_*) to `TW` bits with `sat_tw`, and `mc_cmd_arb_bank`
narrows the 16-bit tRFC / tZQCS to `RFC_W` bits with `sat_rfc`. A value above
the range saturates to the maximum. Both parameter notes call that
"conservative, never unsafe". It is not: a programmed 40 on a `TW = 5` timer
is enforced as 31, nine cycles SHORTER than the window software asked for. It
is only safer than a wrap.

Builds affected: gabbro (`BANK_TW = 5`, `RFC_W = 8`) and granite (same knobs).
At their board clocks every JEDEC window is far below the ceiling (gabbro tRC
5, tRFC 22), so no shipped configuration is wrong today; a faster clock or a
slower part programmed through the CSRs would be, silently.

gabbro_csr.rdl now states the ceiling per field (31 for the bank windows, 255
for tRFC / t_zqcs). Granite's RDL does not.

## Options

1. Correct the two comments and document the ceiling in every product RDL
   (no RTL change).
2. Make an out-of-range value visible: a sticky status bit when any timing CSR
   exceeds its timer's range.
3. Size the timers from the CSR width (cost: the area MC-007 / MC-011 bought).
