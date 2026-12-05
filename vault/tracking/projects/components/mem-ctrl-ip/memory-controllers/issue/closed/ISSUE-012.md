# ISSUE-012: FR-FCFS writes 10 % behind BANK_PICK on bank_interleave col_major AxLEN 16 -- explicit PREs where every column should auto-precharge

**Priority:** P2
**Status:** closed 2026-12-05 (fixed)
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

## Resolution (2026-12-05): fixed (`PRE_HOLD_HIT`), board-confirmed

**Mechanism (fire-trace probe).** A demand PRE for another row closed a row
that still had a live same-row sibling, and the row was re-ACTed 2 cycles
later. There were 568 such write cases in the cell; after the fix, 0.

**Fix.**

- `mc_cmd_arb_frfcfs`: `PRE_HOLD_HIT`. `w_bk_pre_ok` also requires
  `!w_bk_open_own[b]`, the open-row live-demand scan, now computed without
  the `PRE_EARLY` gate.
  - `w_bk_open_dmd = PRE_EARLY ? w_bk_open_own : 0`.
  - Refresh / ZQ drain PREs are not held.
- The knob is `FR_PRE_HOLD_HIT` in `mc_scheduler_plane`. It defaults to 0, and
  pumice_core turns it on.
- **Formal.**
  - Knob = 0 is proven equivalent to HEAD (3,126/3,126 and 3,650/3,650
    cells).
  - `prove_fr38` passes at depth 30; `cover_fr38` 20/20.

**Proxy.** The cell's write/read goes from 486.9 / 568.4 to 575.0 / 573.0
MB/s, level with BANK_PICK. No other cell drops by more than 0.2 MB/s, and
there are 0 violations and 0 mismatches in all 25 cells.

**Board.** fr38, 75 MHz, `--txn-scale 4000`, 2026-12-05, against fr37
(2026-12-04):

| Cell | fr37 write / read | fr38 write / read |
|---|---|---|
| `every` bank_interleave `col_major_bl16` | 475.9 / 570.7 | **577.1 / 576.4** (+21 % write) |

- Across all 141 cells: no cell is below fr37 and the geomean is 1.002x.
- Gains on the bank_interleave col_major and col_major_interleaved cells and
  on the windows random cells: +2 % to +10 % on the cell total.
- Pumice against granite sku75head: 1.47x geomean.
- 0 not-ok and 0 mismatched across every reader (the ISSUE-013 host).
- Timing: WNS +0.037 ns with the 0.2 ns uncertainty, WHS +0.018. The worst
  path is the open-row demand scan.

CSVs: `char_pumice_sku75fr38s4k_*_2026-12-05.csv`.
