# Granite at pool depth 8 against 16 -- area and bandwidth, 75 MHz, Nexys A7

> **Superseded (status 2026-12-20).** A dated record; current figures are in `compare_three_way_2026-12-22.md` beside this file. Granite has run the per-bank FIFO store again since 2026-12-18 (959490acf), with the close-page sibling hold and per-cell host tuning.

Measured 2026-11-30 / 12-01. What changes when granite's request pool is 8
entries per direction instead of 16 (the FPGA SKU default since 2026-11-16,
memory-controllers MC-015).

## The knob

`granite_core` / `granite_top_geared` parameter `NUM_ENTRIES`, default
`GRANITE_SEAM_N` = 16 (`granite_pkg.sv`). The board build overrides it with
the Vivado define `GRANITE_NUM_ENTRIES` (env var of the same name at
`make bitstream`, `targets/granite`). `BANK_FIFO_DEPTH` = 0, the default,
follows it: the per-(direction, bank) queues are `NUM_ENTRIES` deep, so
depth 8 shrinks the pool and every bank queue together.

## What was run

| | depth 16 | depth 8 |
|---|---|---|
| bitstream | `ddr2_char_granite_sku75_head_2026-11-29.bit` | `ddr2_char_granite_sku75_n8_2026-11-30.bit` |
| defines | `PUMICE_SYS_75` | `PUMICE_SYS_75`, `GRANITE_NUM_ENTRIES=8` |
| RTL | granite unchanged between the two builds (the only common-ip change since, MC-031 / MC-032, is in the FR-FCFS core granite does not build) | |
| setup slack, 0.2 ns uncertainty budgeted | +0.672 ns | +0.879 ns |
| board passes | 11-29, eight profiles | 11-30 / 12-01, the same eight profiles |

Both at 75 MHz, DDR2-300, `--txn-scale 4000`; every cell moved the same
transaction count on both builds, and every cell passed (ok, 0 mismatched).
A control re-ran depth 16's `every` and `concurrent` on 12-01 to separate a
depth effect from drift: 65 of 76 cells within 1 MB/s. Of the other 11,
four are the bimodal cells below; the rest are `bank_interleave` cells off by
2-15 MB/s (`col_major_interleaved_bl8` read 436 -> 451 on the same
bitstream), so a `bank_interleave` difference under about 15 MB/s is not a
depth effect.

## Area

Vivado `report_utilization -hierarchical`, routed checkpoint, controller only
(`granite_top_geared`), the same measure as the 2026-12-05 three-way comparison (`../../docs/Archived/LiteDRAM_granite_pumice_Comparison_2026-12-05.pdf`).

| | depth 16 | depth 8 | change |
|---|---|---|---|
| LUT | 7,206 | 6,275 | -931 (-13 %) |
| of which LUTRAM | 414 | 412 | -2 |
| FF | 5,561 | 4,888 | -673 (-12 %) |
| RAMB36 / RAMB18 | 2 / 0 | 2 / 0 | none |
| per-bank queue store | 2,953 | 2,037 | -916 |
| scheduler plane | 2,393 | 2,360 | -33 (bank pick 983 -> 937) |
| AXI / DFI / init planes | 996 / 411 / 138 | 997 / 405 / 146 | noise |
| whole design (all of `ddr2_char_top`) | 36,918 | 35,986 | -932 (-2.5 %) |

: Depth costs almost nothing but the queue store: 16 queues of half the
  depth. The pick logic barely moves because granite's bank core picks over
  per-bank heads, not over the whole pool (pumice's FR-FCFS core, which does,
  went 3,851 -> 6,705 LUT for the same 8 -> 16 step, MC-031).

## Bandwidth

Depth 8 over depth 16, geometric mean of the per-cell ratio, and the count of
cells that moved by more than 3 MB/s. The bank-interleaved `row_major` cells
are left out (see below).

| profile | cells | write | read | worse | better |
|---|---|---|---|---|---|
| every | 64 | 0.958 | 0.972 | 15 | 3 |
| half_burst | 12 | 0.994 | 0.995 | 0 | 0 |
| half_burst8 | 12 | 0.966 | 0.995 | 4 | 0 |
| half_gap | 24 | 0.997 | 0.998 | 1 | 0 |
| half_threads | 48 | 0.959 | 0.998 | 12 | 0 |
| concurrent | 8 | 0.999 | 0.999 | 0 | 0 |
| multigen | 8 | 0.985 | 0.985 | 2 | 0 |
| windows | 9 | 0.869 | 0.916 | 6 | 0 |

Where depth 16 earns its area (wr / rd MB/s, 16 -> 8):

- **Close-page bank-interleaved column walks**: `close_page`
  `col_major_interleaved_bl4` 401 / 454 -> 238 / 291, `_bl8` 259 / 331 ->
  167 / 201, `_bl16` 173 / 203 -> 116 / 134. Every access opens and closes a
  row, so keeping all eight banks busy needs several requests per bank in
  flight; eight entries spread over eight banks is about one.
- **Many-stream windows**: `close_page` `row_thrash_bl8` 258 / 295 -> 167 /
  200, `random_bl8` 202 / 236 -> 141 / 166; `defaults` / `open_page`
  `random_bl8` about 545 / 563 -> 480 / 545.
- **Writes from four or more threads**: `open_page` `half_*_thr4..8`
  288 -> 241 (reads unchanged at 288). Writes need the pool to batch behind
  the read-priority turn; at 8 the write side runs dry. Two threads: 290 ->
  279.
- **Open-page interleaved writes**: `defaults` / `open_page`
  `col_major_interleaved_*` writes 574-579 -> 513-546 (reads +3 to +6).
- **Bank-interleaved `row_major` writes**: 436 -> 383 (bl4, bl8).

Where depth 8 is as good or better:

- single-stream and half-burst traffic (`half_burst`, `half_gap`,
  `concurrent`): within 1 %;
- `bank_interleave` `col_major_bl8` read 437 -> 470, `_bl16` 436 -> 464
  (the depth-16 control reads 437 again, and the gap is twice the
  bank-interleave spread above). Not traced.

## The bimodal cells (granite ISSUE-005)

`bank_interleave` `row_major_*` reads on the SAME depth-16 bitstream read 436
on one pass and about 570 on the other (11-29: bl16 573, bl4 / bl8 436;
12-01 control: bl16 436, bl4 570, bl8 564). The depth-8 pass shows the same
two levels. These cells say nothing about depth until the mode is
understood; filed as granite ISSUE-005.

## What each setting gives you

- **16 (the SKU default)**: the bandwidth above; 7,206 LUT.
- **8**: 931 LUT and 673 FF back (13 % of the controller, 2.5 % of this
  board's design) and 0.2 ns more slack, for about 3-4 % on the broad
  `every` sweep, 4 % on multi-thread writes, 9-13 % on the window mixes, and
  up to 40 % on close-page interleaved column walks. Fine where the traffic
  is a few in-order streams; not where it is many banks under close page.

## Data

`csv/char_granite_sku75head_*_2026-11-29.csv` (depth 16, kept as published),
`csv/char_granite_sku75n8s4k_*_2026-11-30.csv` (depth 8),
`csv/char_granite_sku75n16ctl_{every,concurrent}_2026-11-30.csv` (depth-16
control). Bitstreams in `targets/granite/fpga/bitstream/`.

## Appendix: every cell

| profile | config | scenario | depth 16, 11-29 (wr / rd) | depth 16 control, 12-01 | depth 8 | delta wr / rd |
|---|---|---|---|---|---|---|
| every | bank_interleave | col_major_bl16 | 436 / 436 | 436 / 436 | 436 / 464 | +0 / +28 |
| every | bank_interleave | col_major_bl4 | 332 / 394 | 332 / 391 | 332 / 387 | +0 / -7 |
| every | bank_interleave | col_major_bl8 | 436 / 437 | 436 / 436 | 436 / 470 | -0 / +32 |
| every | bank_interleave | col_major_bl8_gap | 282 / 300 | 282 / 300 | 282 / 300 | -1 / +0 |
| every | bank_interleave | col_major_bl8_multiid | 436 / 448 | 436 / 448 | 436 / 470 | +0 / +22 |
| every | bank_interleave | col_major_interleaved_bl16 | 436 / 436 | 436 / 436 | 436 / 436 | -0 / -0 |
| every | bank_interleave | col_major_interleaved_bl4 | 267 / 302 | 265 / 302 | 267 / 300 | +0 / -2 |
| every | bank_interleave | col_major_interleaved_bl8 | 436 / 436 | 435 / 451 | 436 / 436 | +0 / +0 |
| every | bank_interleave | col_major_interleaved_bl8_multiid | 436 / 438 | 436 / 436 | 436 / 436 | +0 / -2 |
| every | bank_interleave | incremental_bl16 | 436 / 437 | 436 / 439 | 436 / 436 | -0 / -1 |
| every | bank_interleave | incremental_bl4 | 435 / 436 | 436 / 436 | 424 / 436 | -11 / -0 |
| every | bank_interleave | incremental_bl8 | 436 / 437 | 436 / 436 | 436 / 436 | -0 / -1 |
| every | bank_interleave | incremental_bl8_multiid | 436 / 436 | 436 / 436 | 431 / 436 | -5 / -0 |
| every | bank_interleave | row_major_bl16 | 436 / 573 | 436 / 436 | 436 / 436 | +0 / -137 |
| every | bank_interleave | row_major_bl4 | 436 / 436 | 436 / 570 | 383 / 436 | -53 / +0 |
| every | bank_interleave | row_major_bl8 | 436 / 436 | 436 / 564 | 383 / 436 | -52 / +0 |
| every | bank_interleave | row_major_bl8_multiid | 436 / 436 | 435 / 569 | 436 / 436 | +0 / -0 |
| every | close_page | col_major_bl16 | 66 / 75 | 66 / 75 | 66 / 75 | +0 / +0 |
| every | close_page | col_major_bl4 | 69 / 81 | 69 / 81 | 69 / 81 | +0 / +0 |
| every | close_page | col_major_bl8 | 67 / 77 | 67 / 77 | 67 / 77 | +0 / +0 |
| every | close_page | col_major_bl8_gap | 67 / 77 | 67 / 77 | 67 / 77 | +0 / +0 |
| every | close_page | col_major_bl8_multiid | 67 / 77 | 67 / 77 | 67 / 77 | +0 / +0 |
| every | close_page | col_major_interleaved_bl16 | 173 / 203 | 173 / 203 | 116 / 134 | -58 / -70 |
| every | close_page | col_major_interleaved_bl4 | 401 / 454 | 401 / 454 | 238 / 291 | -163 / -163 |
| every | close_page | col_major_interleaved_bl8 | 259 / 331 | 259 / 331 | 167 / 201 | -92 / -130 |
| every | close_page | col_major_interleaved_bl8_multiid | 259 / 328 | 259 / 331 | 167 / 197 | -92 / -131 |
| every | close_page | incremental_bl16 | 69 / 78 | 69 / 78 | 67 / 75 | -2 / -3 |
| every | close_page | incremental_bl4 | 69 / 78 | 69 / 78 | 67 / 75 | -2 / -2 |
| every | close_page | incremental_bl8 | 69 / 78 | 69 / 78 | 67 / 75 | -2 / -3 |
| every | close_page | incremental_bl8_multiid | 69 / 78 | 69 / 78 | 67 / 75 | -2 / -3 |
| every | close_page | row_major_bl16 | 65 / 73 | 65 / 73 | 65 / 73 | +0 / +0 |
| every | close_page | row_major_bl4 | 65 / 73 | 65 / 73 | 65 / 73 | +0 / +0 |
| every | close_page | row_major_bl8 | 65 / 73 | 65 / 73 | 65 / 73 | +0 / +0 |
| every | close_page | row_major_bl8_multiid | 65 / 73 | 65 / 73 | 65 / 73 | +0 / +0 |
| every | defaults | col_major_bl16 | 427 / 468 | 427 / 468 | 427 / 468 | +0 / +0 |
| every | defaults | col_major_bl4 | 234 / 291 | 234 / 291 | 234 / 291 | +0 / +0 |
| every | defaults | col_major_bl8 | 333 / 390 | 334 / 390 | 334 / 390 | +1 / +0 |
| every | defaults | col_major_bl8_gap | 282 / 300 | 282 / 300 | 282 / 300 | +0 / +0 |
| every | defaults | col_major_bl8_multiid | 333 / 390 | 334 / 390 | 334 / 390 | +1 / +0 |
| every | defaults | col_major_interleaved_bl16 | 579 / 578 | 579 / 578 | 546 / 581 | -33 / +3 |
| every | defaults | col_major_interleaved_bl4 | 572 / 569 | 572 / 569 | 513 / 574 | -59 / +6 |
| every | defaults | col_major_interleaved_bl8 | 574 / 574 | 574 / 574 | 517 / 580 | -57 / +5 |
| every | defaults | col_major_interleaved_bl8_multiid | 574 / 574 | 574 / 574 | 517 / 580 | -57 / +5 |
| every | defaults | incremental_bl16 | 580 / 580 | 580 / 580 | 578 / 580 | -2 / +0 |
| every | defaults | incremental_bl4 | 580 / 580 | 580 / 580 | 578 / 580 | -2 / +0 |
| every | defaults | incremental_bl8 | 580 / 580 | 580 / 580 | 578 / 580 | -2 / +0 |
| every | defaults | incremental_bl8_multiid | 580 / 580 | 580 / 580 | 578 / 580 | -2 / +0 |
| every | defaults | row_major_bl16 | 580 / 583 | 581 / 583 | 581 / 583 | +0 / +0 |
| every | defaults | row_major_bl4 | 580 / 582 | 580 / 583 | 580 / 583 | +0 / +0 |
| every | defaults | row_major_bl8 | 580 / 583 | 580 / 583 | 580 / 583 | -0 / +0 |
| every | defaults | row_major_bl8_multiid | 580 / 583 | 580 / 583 | 580 / 583 | +0 / -0 |
| every | open_page | col_major_bl16 | 427 / 468 | 427 / 468 | 427 / 468 | -0 / +0 |
| every | open_page | col_major_bl4 | 234 / 291 | 234 / 291 | 234 / 291 | +0 / +0 |
| every | open_page | col_major_bl8 | 333 / 390 | 334 / 390 | 333 / 390 | +0 / +0 |
| every | open_page | col_major_bl8_gap | 282 / 300 | 282 / 300 | 282 / 300 | +0 / +0 |
| every | open_page | col_major_bl8_multiid | 333 / 390 | 333 / 390 | 334 / 390 | +1 / +0 |
| every | open_page | col_major_interleaved_bl16 | 579 / 580 | 579 / 580 | 546 / 583 | -33 / +3 |
| every | open_page | col_major_interleaved_bl4 | 574 / 574 | 574 / 574 | 517 / 579 | -57 / +4 |
| every | open_page | col_major_interleaved_bl8 | 578 / 577 | 578 / 577 | 517 / 583 | -61 / +5 |
| every | open_page | col_major_interleaved_bl8_multiid | 578 / 577 | 578 / 577 | 517 / 581 | -61 / +4 |
| every | open_page | incremental_bl16 | 580 / 582 | 580 / 582 | 578 / 583 | -2 / +0 |
| every | open_page | incremental_bl4 | 580 / 582 | 580 / 582 | 578 / 583 | -2 / +0 |
| every | open_page | incremental_bl8 | 580 / 582 | 580 / 582 | 578 / 583 | -2 / +0 |
| every | open_page | incremental_bl8_multiid | 580 / 582 | 580 / 582 | 578 / 583 | -2 / +0 |
| every | open_page | row_major_bl16 | 581 / 583 | 581 / 583 | 580 / 583 | -0 / +0 |
| every | open_page | row_major_bl4 | 580 / 582 | 580 / 582 | 580 / 582 | +0 / +0 |
| every | open_page | row_major_bl8 | 580 / 583 | 580 / 583 | 580 / 583 | +0 / +0 |
| every | open_page | row_major_bl8_multiid | 580 / 583 | 580 / 583 | 580 / 583 | +0 / +0 |
| half_burst | close_page | half_oct | 34 / 38 | - | 33 / 37 | -1 / -1 |
| half_burst | close_page | half_oct_sweep | 34 / 38 | - | 33 / 37 | -1 / -1 |
| half_burst | close_page | half_pair | 34 / 38 | - | 33 / 37 | -1 / -1 |
| half_burst | close_page | half_pair_sweep | 34 / 38 | - | 33 / 37 | -1 / -1 |
| half_burst | defaults | half_oct | 290 / 290 | - | 290 / 290 | -0 / +0 |
| half_burst | defaults | half_oct_sweep | 55 / 67 | - | 55 / 67 | +0 / +0 |
| half_burst | defaults | half_pair | 290 / 290 | - | 289 / 290 | -0 / +0 |
| half_burst | defaults | half_pair_sweep | 55 / 67 | - | 55 / 67 | +0 / +0 |
| half_burst | open_page | half_oct | 290 / 291 | - | 289 / 291 | -1 / +0 |
| half_burst | open_page | half_oct_sweep | 55 / 67 | - | 55 / 67 | +0 / +0 |
| half_burst | open_page | half_pair | 290 / 291 | - | 289 / 291 | -1 / +0 |
| half_burst | open_page | half_pair_sweep | 55 / 67 | - | 55 / 67 | +0 / +0 |
| half_burst8 | close_page | half_oct | 130 / 147 | - | 129 / 146 | -1 / -1 |
| half_burst8 | close_page | half_oct_sweep | 130 / 147 | - | 129 / 146 | -1 / -1 |
| half_burst8 | close_page | half_pair | 130 / 147 | - | 129 / 146 | -1 / -1 |
| half_burst8 | close_page | half_pair_sweep | 130 / 147 | - | 130 / 146 | -1 / -1 |
| half_burst8 | defaults | half_oct | 287 / 287 | - | 287 / 287 | -0 / +0 |
| half_burst8 | defaults | half_oct_sweep | 218 / 264 | - | 216 / 261 | -2 / -3 |
| half_burst8 | defaults | half_pair | 287 / 287 | - | 287 / 287 | -0 / +0 |
| half_burst8 | defaults | half_pair_sweep | 218 / 264 | - | 216 / 261 | -2 / -4 |
| half_burst8 | open_page | half_oct | 288 / 288 | - | 241 / 288 | -47 / +0 |
| half_burst8 | open_page | half_oct_sweep | 218 / 264 | - | 216 / 261 | -2 / -3 |
| half_burst8 | open_page | half_pair | 288 / 288 | - | 241 / 288 | -47 / +0 |
| half_burst8 | open_page | half_pair_sweep | 218 / 264 | - | 216 / 261 | -2 / -3 |
| half_gap | close_page | half_pair_gap0 | 33 / 37 | - | 33 / 37 | -0 / -0 |
| half_gap | close_page | half_pair_gap1 | 33 / 37 | - | 33 / 37 | -0 / -0 |
| half_gap | close_page | half_pair_gap2 | 33 / 37 | - | 33 / 37 | -0 / -0 |
| half_gap | close_page | half_pair_gap3 | 33 / 37 | - | 33 / 37 | -0 / -0 |
| half_gap | close_page | half_pair_gap4 | 33 / 37 | - | 33 / 37 | -0 / -0 |
| half_gap | close_page | half_pair_gap5 | 33 / 37 | - | 33 / 37 | -0 / -0 |
| half_gap | close_page | half_pair_gap6 | 33 / 37 | - | 33 / 37 | -0 / -0 |
| half_gap | close_page | half_pair_gap7 | 33 / 37 | - | 33 / 37 | -0 / -0 |
| half_gap | defaults | half_pair_gap0 | 283 / 282 | - | 283 / 282 | -0 / +0 |
| half_gap | defaults | half_pair_gap1 | 99 / 148 | - | 99 / 148 | +0 / +0 |
| half_gap | defaults | half_pair_gap2 | 75 / 99 | - | 75 / 99 | +0 / +0 |
| half_gap | defaults | half_pair_gap3 | 60 / 75 | - | 60 / 75 | +0 / +0 |
| half_gap | defaults | half_pair_gap4 | 50 / 60 | - | 50 / 60 | +0 / +0 |
| half_gap | defaults | half_pair_gap5 | 43 / 50 | - | 43 / 50 | +0 / +0 |
| half_gap | defaults | half_pair_gap6 | 37 / 43 | - | 37 / 43 | +0 / +0 |
| half_gap | defaults | half_pair_gap7 | 33 / 37 | - | 33 / 37 | +0 / +0 |
| half_gap | open_page | half_pair_gap0 | 288 / 285 | - | 283 / 282 | -5 / -3 |
| half_gap | open_page | half_pair_gap1 | 99 / 148 | - | 99 / 148 | -0 / -0 |
| half_gap | open_page | half_pair_gap2 | 75 / 99 | - | 75 / 99 | +0 / +0 |
| half_gap | open_page | half_pair_gap3 | 60 / 75 | - | 60 / 75 | -0 / +0 |
| half_gap | open_page | half_pair_gap4 | 50 / 60 | - | 50 / 60 | +0 / +0 |
| half_gap | open_page | half_pair_gap5 | 43 / 50 | - | 43 / 50 | +0 / +0 |
| half_gap | open_page | half_pair_gap6 | 37 / 43 | - | 37 / 43 | +0 / +0 |
| half_gap | open_page | half_pair_gap7 | 33 / 37 | - | 33 / 37 | +0 / +0 |
| half_threads | close_page | half_oct_thr1 | 34 / 38 | - | 33 / 37 | -1 / -1 |
| half_threads | close_page | half_oct_thr2 | 66 / 74 | - | 65 / 74 | -1 / -1 |
| half_threads | close_page | half_oct_thr3 | 98 / 111 | - | 98 / 110 | -1 / -1 |
| half_threads | close_page | half_oct_thr4 | 130 / 147 | - | 130 / 146 | -1 / -1 |
| half_threads | close_page | half_oct_thr5 | 130 / 147 | - | 130 / 146 | -1 / -1 |
| half_threads | close_page | half_oct_thr6 | 130 / 147 | - | 129 / 146 | -1 / -1 |
| half_threads | close_page | half_oct_thr7 | 130 / 147 | - | 129 / 146 | -1 / -1 |
| half_threads | close_page | half_oct_thr8 | 130 / 147 | - | 129 / 146 | -1 / -1 |
| half_threads | close_page | half_pair_thr1 | 34 / 38 | - | 33 / 37 | -1 / -1 |
| half_threads | close_page | half_pair_thr2 | 66 / 74 | - | 65 / 74 | -1 / -1 |
| half_threads | close_page | half_pair_thr3 | 98 / 111 | - | 98 / 110 | -1 / -1 |
| half_threads | close_page | half_pair_thr4 | 130 / 147 | - | 129 / 146 | -1 / -1 |
| half_threads | close_page | half_pair_thr5 | 130 / 147 | - | 129 / 146 | -1 / -1 |
| half_threads | close_page | half_pair_thr6 | 130 / 147 | - | 129 / 146 | -1 / -1 |
| half_threads | close_page | half_pair_thr7 | 130 / 147 | - | 129 / 146 | -1 / -1 |
| half_threads | close_page | half_pair_thr8 | 130 / 147 | - | 129 / 146 | -1 / -1 |
| half_threads | defaults | half_oct_thr1 | 290 / 290 | - | 289 / 290 | -1 / +0 |
| half_threads | defaults | half_oct_thr2 | 289 / 289 | - | 289 / 289 | +0 / -0 |
| half_threads | defaults | half_oct_thr3 | 288 / 288 | - | 288 / 288 | +0 / +0 |
| half_threads | defaults | half_oct_thr4 | 287 / 287 | - | 287 / 287 | -0 / +0 |
| half_threads | defaults | half_oct_thr5 | 287 / 287 | - | 287 / 287 | -0 / +0 |
| half_threads | defaults | half_oct_thr6 | 287 / 287 | - | 287 / 287 | -0 / -0 |
| half_threads | defaults | half_oct_thr7 | 287 / 287 | - | 287 / 287 | -0 / +0 |
| half_threads | defaults | half_oct_thr8 | 287 / 287 | - | 287 / 287 | -0 / +0 |
| half_threads | defaults | half_pair_thr1 | 290 / 290 | - | 290 / 290 | -0 / +0 |
| half_threads | defaults | half_pair_thr2 | 289 / 289 | - | 289 / 289 | +0 / -0 |
| half_threads | defaults | half_pair_thr3 | 288 / 288 | - | 288 / 288 | +0 / +0 |
| half_threads | defaults | half_pair_thr4 | 287 / 287 | - | 287 / 287 | -0 / +0 |
| half_threads | defaults | half_pair_thr5 | 287 / 287 | - | 286 / 287 | -0 / +0 |
| half_threads | defaults | half_pair_thr6 | 287 / 287 | - | 287 / 287 | -0 / +0 |
| half_threads | defaults | half_pair_thr7 | 287 / 287 | - | 287 / 287 | -0 / +0 |
| half_threads | defaults | half_pair_thr8 | 287 / 287 | - | 287 / 287 | -0 / +0 |
| half_threads | open_page | half_oct_thr1 | 290 / 291 | - | 289 / 291 | -1 / +0 |
| half_threads | open_page | half_oct_thr2 | 290 / 290 | - | 278 / 290 | -12 / +0 |
| half_threads | open_page | half_oct_thr3 | 289 / 289 | - | 288 / 289 | -1 / +0 |
| half_threads | open_page | half_oct_thr4 | 288 / 288 | - | 241 / 288 | -47 / +0 |
| half_threads | open_page | half_oct_thr5 | 288 / 288 | - | 241 / 288 | -47 / +0 |
| half_threads | open_page | half_oct_thr6 | 288 / 288 | - | 241 / 288 | -47 / +0 |
| half_threads | open_page | half_oct_thr7 | 288 / 288 | - | 241 / 288 | -47 / +0 |
| half_threads | open_page | half_oct_thr8 | 288 / 288 | - | 241 / 288 | -47 / +0 |
| half_threads | open_page | half_pair_thr1 | 290 / 291 | - | 289 / 291 | -1 / +0 |
| half_threads | open_page | half_pair_thr2 | 289 / 290 | - | 279 / 290 | -10 / +0 |
| half_threads | open_page | half_pair_thr3 | 289 / 289 | - | 288 / 289 | -0 / +0 |
| half_threads | open_page | half_pair_thr4 | 288 / 288 | - | 241 / 288 | -47 / +0 |
| half_threads | open_page | half_pair_thr5 | 288 / 288 | - | 241 / 288 | -47 / +0 |
| half_threads | open_page | half_pair_thr6 | 288 / 288 | - | 241 / 288 | -47 / +0 |
| half_threads | open_page | half_pair_thr7 | 288 / 288 | - | 241 / 288 | -47 / +0 |
| half_threads | open_page | half_pair_thr8 | 288 / 288 | - | 241 / 288 | -47 / +0 |
| concurrent | defaults | col_major_bl8 | 176 / 176 | 176 / 176 | 176 / 176 | +0 / +0 |
| concurrent | defaults | col_major_interleaved_bl8 | 206 / 206 | 204 / 204 | 206 / 206 | -0 / -0 |
| concurrent | defaults | incremental_bl8 | 276 / 276 | 277 / 277 | 277 / 277 | +1 / +1 |
| concurrent | defaults | row_major_bl8 | 278 / 278 | 278 / 278 | 278 / 278 | +0 / +0 |
| concurrent | open_page | col_major_bl8 | 176 / 176 | 176 / 176 | 176 / 176 | +0 / +0 |
| concurrent | open_page | col_major_interleaved_bl8 | 206 / 206 | 206 / 206 | 204 / 204 | -2 / -2 |
| concurrent | open_page | incremental_bl8 | 277 / 277 | 277 / 277 | 277 / 277 | +0 / +0 |
| concurrent | open_page | row_major_bl8 | 278 / 278 | 278 / 278 | 278 / 278 | +0 / +0 |
| multigen | defaults | col_major_bl8 | 121 / 243 | - | 121 / 243 | +0 / +0 |
| multigen | defaults | col_major_interleaved_bl8 | 143 / 286 | - | 135 / 269 | -8 / -16 |
| multigen | defaults | incremental_bl8 | 140 / 280 | - | 140 / 280 | -0 / -1 |
| multigen | defaults | row_major_bl8 | 187 / 375 | - | 187 / 375 | +0 / +0 |
| multigen | open_page | col_major_bl8 | 121 / 243 | - | 121 / 243 | -0 / -0 |
| multigen | open_page | col_major_interleaved_bl8 | 143 / 286 | - | 135 / 270 | -8 / -16 |
| multigen | open_page | incremental_bl8 | 140 / 281 | - | 140 / 280 | -1 / -1 |
| multigen | open_page | row_major_bl8 | 181 / 362 | - | 181 / 362 | +0 / +0 |
| windows | close_page | mixed_bl8 | 53 / 53 | - | 53 / 53 | +0 / -0 |
| windows | close_page | random_bl8 | 202 / 236 | - | 141 / 166 | -61 / -70 |
| windows | close_page | row_thrash_bl8 | 258 / 295 | - | 167 / 200 | -92 / -95 |
| windows | defaults | mixed_bl8 | 201 / 201 | - | 201 / 201 | +1 / +1 |
| windows | defaults | random_bl8 | 545 / 563 | - | 478 / 543 | -67 / -20 |
| windows | defaults | row_thrash_bl8 | 574 / 574 | - | 517 / 580 | -57 / +5 |
| windows | open_page | mixed_bl8 | 201 / 201 | - | 202 / 202 | +1 / +1 |
| windows | open_page | random_bl8 | 549 / 568 | - | 483 / 547 | -66 / -21 |
| windows | open_page | row_thrash_bl8 | 578 / 578 | - | 517 / 583 | -61 / +5 |
