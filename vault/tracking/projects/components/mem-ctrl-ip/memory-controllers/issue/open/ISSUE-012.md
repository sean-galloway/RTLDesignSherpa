# ISSUE-012: FR-FCFS writes 10 % behind BANK_PICK on bank_interleave col_major AxLEN 16 -- explicit PREs where every column should auto-precharge

**Priority:** P2
**Status:** open (filed 2026-12-04 from memory-controllers BUG-007)
**Owner:** TBD

## Observation

Perf proxy, pumice board geometry, 75 MHz, bank_interleave preset
(`TEST_ADDR_SCHEME=2`, legacy policy CLOSE, page mode 0), `col_major`
AxLEN 16, MB/s write / read; 0 model violations, 0 mismatches everywhere:

| build | write | read |
|---|---|---|
| FR-FCFS at HEAD 347f2f11a | 482.4 | 571.3 |
| FR-FCFS with the BUG-007 knobs (pumice_core defaults 2026-12-04) | 486.9 | 568.4 |
| BANK_PICK with the MC-034 knobs | 542.6 | 568.9 |

Not one of BUG-007's preset cells (those are AxLEN 4 / 8, where FR-FCFS is
level or ahead), but the board's `every` profile runs AxLEN 16.

## What the command trace shows

Write phase, whole run (`PERF_CMD_TRACE`): FR-FCFS fires about 1,500 explicit
PREs, BANK_PICK about 40 (refresh drains only). Under the static close page
every column carries auto-precharge (`r_ap_out`), so an explicit PRE means the
fire stage DEMOTED the AP (`w_ap_sibling`: a same-(bank, row) entry live in
either direction, valid or pending) and the row was later closed by a demand
PRE. FR-FCFS write gaps: 3,360 of 1, 666 of 2, 61 of 3; BANK_PICK: 3,839 of 1,
249 of 2. Reads are level (a read burst's columns are all schedulable at
insert; a write burst's land beat by beat as `wr_sch_pend_i`).

## Suspected mechanism (not traced to the cycle)

A 16-beat write burst under bank interleave puts several columns on each of
four banks' rows. While later beats of the burst are still pending, every
fired column has a pending same-row sibling, so the AP is demoted; if the last
beat's column then fires on a row the image no longer serves in order (or the
pending entry is a different burst's), the row closes by demand PRE instead.
BANK_PICK's `AP_SIBLING_HOLD` reads the records' `behind_same_row` and the
other direction's head, not the pending pool.

## Next

Trace one bank's row in the write phase (arbiter probe, `PERF_ARB_TRACE`)
and count demoted APs against rows that later took a demand PRE. Files
under BUG-007's knobs; `mc_cmd_arb_frfcfs` only.
