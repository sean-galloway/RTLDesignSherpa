# ISSUE-009: three pumice board cells are bimodal per programming, whatever the bitstream, and REF_ALIGN does not pin them

> Source: memory-controllers MC-033 cut 1's board check, 2026-12-01.

**Priority:** P2 -- an A/B of two pumice bitstreams can show a 2-4 % change
on these cells that neither bitstream causes; MC-032 recorded one as an
"unexplained loss". Until the mechanism is named, a board A/B on pumice has
to compare these cells within one programming, or not at all.
**Status:** CLOSED 2026-12-05, no action (Micro Architect)
**Owner:** TBD

## The observation

75 MHz, `--txn-scale 4000`, write / read MB/s. Each column is one
`make program`; every profile run after it lands in the same mode.

| cell | MC-032 bit: 11-30 | 12-01 10:01 | 12-01 10:46 (REF_ALIGN 0) | MC-033 bit: 09:17 | 10:24 | 11:09 (REF_ALIGN 0) |
|---|---|---|---|---|---|---|
| `defaults` `col_major_bl4` | 234 / 289 | 230 / 289 | 230 / 289 | 230 / 289 | 230 / 289 | 234 / 289 |
| `multigen` `open_page` `col_major_interleaved_bl8` | 168 / 337 | 164 / 328 | 164 / 328 | 164 / 328 | 164 / 328 | 168 / 337 |
| `windows` `close_page` `mixed_bl8` | 107 / 101 | 108 / 104 | 108 / 104 | 108 / 104 | 108 / 104 | 112 / 106 |

At `TEST_REF_ALIGN = 0`, `multigen` `open_page` `incremental_bl8` also split
(155 / 309 against 151 / 302). The rest of `every` / `multigen` / `windows`
(85 cells) agrees within 1 MB/s across all six; 0 mismatched everywhere.

The two bitstreams are cycle-identical in the controller: MC-033 cut 1 is
proven equal (`make equiv_pumice`, `formal/mc_common/mc_row_hit_track`), and
the perf proxy gives byte-identical dumps on `col_major` BL4, two-generator
`col_ilv`, close-page `mixed` and the default families. So the mode is
chosen outside the scheduler's logic, once per programming.

## Questions

- What is set once per configuration and differs run to run: the DFI clock
  domain's phase against `aclk` at the `mc_dfi_cdc` crossing (a cycle of
  read-return latency), the read-path leveling's result (the logs show the
  same `rddata_delay 7, offset 1` every time), the refresh counter's phase
  that `REF_ALIGN` re-seeds?
- Is this granite ISSUE-005 (bank-interleaved `row_major` reads 436 / 570 on
  one bitstream) on another set of cells?

## Done when

The mechanism is named; either it is removed (a deterministic phase at
bring-up) or the harness records the mode per pass so an A/B can be matched
mode for mode; and MC-032 / MC-033's board tables are re-stated against it.

## Closed 2026-12-05, no action

Owner: close it out. The two levels are a property of the board programming,
not of either bitstream (the controllers were proven cycle-identical), so no
RTL change follows. Standing rule kept: compare these three cells within one
programming, or not at all, in any pumice board A/B.
