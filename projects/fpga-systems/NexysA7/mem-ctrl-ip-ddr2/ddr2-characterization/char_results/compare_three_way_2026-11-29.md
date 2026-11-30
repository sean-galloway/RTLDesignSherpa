# LiteDRAM vs granite vs pumice on the Nexys A7: performance and area (2026-11-29)

The owner's question, 2026-11-29: is there a perf comparison for
LiteDRAM / granite / pumice that also compares area? There was not a current
one -- the only three-way record (the Phase 3 report, section 5, 2026-10-22 /
23) was a simulation proxy, and both DDR2 controllers have changed a great
deal since. This page is the replacement: all three controllers measured on the
board, at one clock, through one harness and one host program, with
controller-only area from the routed checkpoints.

## Summary

- **Performance, 75 MHz, every profile, 0 mismatched beats on all three.**
  Against LiteDRAM, granite's shipped defaults are ahead by a geometric mean of
  1.20x on `every`, 1.87x on the random / row-thrash `windows`, 1.80x on
  concurrent reads and writes, 1.57x on multigen and 3.40x on the four-thread
  `half_threads` sweep; pumice is close behind on single-stream work (1.17x,
  1.92x, 1.78x) and further behind on threads (2.33x). Neither loses to
  LiteDRAM on any profile's mean; the ties are the streaming cells, where all
  three sit at 92-97 % of the 600 MB/s peak, and the gap sweep.
- **Area, controller only.** LiteDRAM about 2,260 LUT / 1,580 FF; granite
  7,206 / 5,561 (3.2x LiteDRAM by LUT); pumice 9,508 / 5,593 (4.2x). Granite and
  pumice each use 2 RAMB36. Granite is the smaller of the two DDR2
  controllers by 2,300 LUT and the faster on the thread, concurrent and
  multigen profiles; pumice edges it on the windows.
- **Per LUT, LiteDRAM wins where it is not losing outright.** Streaming read
  per 1,000 controller LUT: LiteDRAM 250, granite 80, pumice 61. On the
  random window: 132 / 78 / 56. On four interleaved threads LiteDRAM's
  in-order bank machines collapse (71 MB/s) and granite leads per LUT too:
  31 / 40 / 19.
- **100 MHz** (granite and LiteDRAM; pumice's board point is 75 MHz): the same
  picture at the higher clock -- granite 1.20x on `every`, 2.41x `windows`,
  3.39x `half_threads`, 1.78x `concurrent`, against 7,399 LUT.
- **One defect found and fixed on the way:** memory-controllers BUG-006, a
  hang of pumice's row lane through a refresh at four threads (below).

## What was run

| controller | clock | bitstream | built from | setup WNS (0.2 ns budgeted) |
|---|---|---|---|---|
| LiteDRAM | 75 MHz | the 75 MHz build of the 2026-10-29 sweep | LiteX, unchanged since | met |
| LiteDRAM | 100 MHz | `litedram_char_100mhz_2026-10-31.bit` (hx100) | LiteX, unchanged since | +0.182 ns |
| granite FPGA SKU | 75 MHz | `ddr2_char_granite_sku75_head_2026-11-29.bit` | HEAD fad5017cd | +0.672 ns, 0 failing |
| granite FPGA SKU | 100 MHz | `ddr2_char_granite_sku100_bug005_2026-11-29.bit` | 9fd6fe3e7 (RTL equal to HEAD) | +0.261 ns, 0 failing |
| pumice FPGA SKU | 75 MHz | `ddr2_char_pumice_sku75_bug006_2026-11-29.bit` | HEAD + the BUG-006 fix | +0.170 ns, 0 failing |

: Builds measured

- One harness (`char_engine_block`, 4 writers + 4 readers), one host program
  (`pumice_char` profiles), DDR2-300 x16, BL4, DFI 1:2. The controller clock is
  read from the bitstream (`BUILD_CLK_HZ`). Granite and pumice run their
  `defaults` (the shipped SKU configuration) and their other presets; LiteDRAM
  has one configuration.
- LiteDRAM's CSVs are its 10-29 (75 MHz) and 10-31 (100 MHz) sweeps: the
  controller and its bitstreams have not changed, and the scenario set of every
  profile is identical to today's (checked per profile).
- Granite at both clocks and pumice were run 2026-11-29: eight profiles each,
  `windows` three times. Granite uses `--txn-scale 4000`, as in every granite
  pass since 11-09.
- Score: max(write, read) MB/s per cell, the figure the 10-29 sweep and
  `compare_100mhz.py` use; the summary ratio is the geometric mean of
  defaults / LiteDRAM over a profile's scenarios
  (`compare_three_way.py`, beside this file).

## Area

Vivado `report_utilization -hierarchical` on the routed checkpoints
(xc7a100t). The controller only: without the shared DDR2 PHY, the
characterization engines, the UART bridge or the debug RAMs.

| | LiteDRAM | granite 75 MHz | granite 100 MHz | pumice 75 MHz |
|---|---|---|---|---|
| instance | `litedram_core` minus `VexRiscv` and the `a7ddrphy` cells | `granite_top_geared` | `granite_top_geared` | `pumice_top_geared` |
| LUT | about 2,260 | 7,206 | 7,399 | 9,508 |
| of which LUTRAM | 235 | 414 | 414 | 544 |
| FF | about 1,580 | 5,561 | 5,561 | 5,593 |
| RAMB36 / RAMB18 | 3 at most / 1 | 2 / 0 | 2 / 0 | 2 / 0 |
| DSP | 0 | 0 | 0 | 0 |
| LUT vs LiteDRAM | 1.0x | 3.2x | 3.3x | 4.2x |
| core / CSR LUT | one flat module | 6,895 / 322 | 7,085 / 324 | 9,137 / 379 |

: Controller-only area from the routed checkpoints

- **LiteDRAM** is an upper bound, measured the same way as on 11-09:
  `litedram_core` 4,400 LUT / 3,356 FF minus the `VexRiscv` subtree
  (1,933 / 1,278) and the `a7ddrphy` cells (208 / 496). What remains still
  holds the SoC glue (Wishbone, CSR bus, UART). Of its 13 RAMB36 / 9 RAMB18,
  the CPU, the BIOS ROM and its SRAM take all but 3 / 1. Its checkpoint is the
  100 MHz build; LiteDRAM's controller is the same netlist at 75.
- **granite, 75 MHz** (100 MHz in brackets): scheduler plane 2,393 (2,527) --
  the bank pick 983 (1,086) with the row lane 342 (368) inside it, the eight
  bank timers 718 (736), the page policy 378, the global timers 155 (167);
  the per-bank queue store 2,953 (3,001), 16 queues of 112-238 LUT and one
  RAMB36; the AXI plane 996 (1,001), the return ring 473 of it with the
  second RAMB36; the DFI plane 411; the init plane 138. The 100 MHz build is
  193 LUT larger, most of it in the bank pick (+103) and the store (+48),
  where the tighter clock changes what synthesis builds; the FF count is
  identical.
- **pumice, 75 MHz:** scheduler plane 5,801 -- the FR-FCFS arbiter 3,851 with
  its row lane 895 inside it, the bank timers 1,238, the page policy 326, the
  refresh controller 119, the global timers 170; the storage plane 1,465 (the
  read CAM 562, the write CAM 903 with one RAMB36); the AXI plane 1,259 (the
  return ring 411 with the second RAMB36); the DFI plane 482; the init plane
  139. The BUG-006 fix cost 2 LUT.
- **Since the last area record (11-09, granite SKU 5,869 LUT):** granite grew
  by 1,337 LUT. The 16-entry write and read pools (MC-015, +913 LUT, +667 FF)
  account for most of it; the row lane (MC-014, finished in MC-028) is
  342-368 of the rest.

## Performance, 75 MHz

Shipped defaults, write / read MB/s (peak 600 each way), read latency in
controller cycles in brackets:

| workload | LiteDRAM | granite | pumice |
|---|---|---|---|
| incremental, 8-beat | 554 / 564 (48) | 580 / 580 (51) | 574 / 576 (50) |
| row-major, 8-beat | 569 / 580 (48) | 580 / 583 (51) | 576 / 576 (50) |
| col-major, 8-beat | 304 / 386 (53) | 333 / 390 (96) | 328 / 353 (54) |
| col-major interleaved, 4-beat | 180 / 184 (52) | 572 / 569 (51) | 513 / 576 (48) |
| col-major interleaved, 8-beat | 277 / 280 (86) | 574 / 574 (55) | 513 / 576 (50) |
| random window, 8-beat | 286 / 298 (64) | 545 / 563 (95) | 474 / 529 (50) |
| row-thrash window, 8-beat | 271 / 278 (92) | 574 / 574 (54) | 513 / 576 (50) |
| mixed window, 8-beat (three runs) | 119 / 119 | 201 / 201, all three | 188 / 230, all three |
| half_pair, 4 threads | 70 / 71 (25) | 287 / 287 (50) | 147 / 185 (50) |
| concurrent, incremental | 124 / 124 | 276 / 276 | 285 / 285 |
| concurrent, col-major | 124 / 124 | 176 / 176 | 124 / 124 |
| multigen, row-major (1 writer, 2 readers) | 106 / 211 | 187 / 375 | 192 / 384 |

: Headline cells at 75 MHz, defaults

| profile | scenarios | granite / LiteDRAM | pumice / LiteDRAM |
|---|---|---|---|
| every | 17 | 1.20x | 1.17x |
| windows | 3 | 1.87x | 1.92x |
| half_threads | 16 | 3.40x | 2.33x |
| half_burst | 4 | 1.01x | 1.00x |
| half_burst8 | 4 | 3.88x | 2.62x |
| half_gap | 8 | 1.00x | 1.00x |
| concurrent | 4 | 1.80x | 1.78x |
| multigen | 4 | 1.57x | 1.43x |

: Geometric mean of defaults / LiteDRAM per profile, 75 MHz

How to read it:

- **Streaming is a three-way tie at the bus.** All three move 92-97 % of
  peak on page-friendly walks; LiteDRAM's latency is the lowest (48 cycles
  against 50-51). Nothing a scheduler does can beat the bus there.
- **Bank-interleaved and random traffic is where the DDR2 controllers earn
  their area.** LiteDRAM's per-bank machines serve the interleaved col-major
  walk at 31-47 % of peak; granite and pumice at 95-96 %. The random window is
  1.9x (granite) and 1.8x (pumice) LiteDRAM.
- **Threads.** On four interleaved threads LiteDRAM falls to 71 MB/s; granite
  holds 287 (both directions equal), pumice 147 / 185. Pumice's FR-FCFS core
  sees eight entries per direction and cannot keep four streams' rows open the
  way granite's per-bank queues do.
- **Concurrent col-major is pumice's weak cell** (124 MB/s, LiteDRAM's
  figure); granite holds 176.
- **LiteDRAM wins nothing outright, and wins per LUT** on every single-stream
  workload. Its two weaknesses are interleaved / random traffic and many
  threads -- the workloads granite and pumice were built for.

## Performance, 100 MHz (granite and LiteDRAM)

| workload | LiteDRAM | granite |
|---|---|---|
| incremental, 8-beat | 746 / 756 | 776 / 777 |
| col-major interleaved, 8-beat | 368 / 372 | 771 / 771 |
| random window, 8-beat | 383 / 397 | 729 / 754 |
| mixed window, 8-beat (three runs) | 159 / 159 | 301 / 562, 278 / 279, 301 / 563 |
| half_pair, 4 threads | 94 / 95 | 385 / 385 |

: Headline cells at 100 MHz, defaults (peak 800 each way)

| profile | every | windows | half_threads | half_burst | half_burst8 | half_gap | concurrent | multigen |
|---|---|---|---|---|---|---|---|---|
| granite / LiteDRAM | 1.20x | 2.41x | 3.39x | 1.01x | 3.85x | 1.00x | 1.78x | 1.56x |

: Geometric mean of defaults / LiteDRAM per profile, 100 MHz

The mixed window at 100 MHz shows granite's two modes (memory-controllers
ISSUE-005: which direction holds the first batch decides the cell); at 75 MHz
both DDR2 controllers landed in one mode on all three runs.

## What changed against the earlier records

- **pumice `half_threads` at four or more threads:** reads unchanged
  (185 MB/s), writes 147 against 154 on 2026-11-27 (TASK-047, before MC-028),
  -4.5 %. The perf proxy with the BUG-006 fix gives the same 148. The board
  cannot split this between MC-028 and the fix: MC-028 without the fix hangs on
  that cell.
- **granite:** every gain since the 11-09 comparison -- the row lane
  (MC-014 / MC-028), the 16-entry pools (MC-015), BUG-004's bank-interleave
  fix -- is in these numbers.

## memory-controllers BUG-006, found by this comparison

Pumice built at HEAD stopped for good at `half_threads` / `defaults` /
`half_pair_thr4`: both engines never finished, and every later cell failed
until the next program and init. Bisected on the board (one cell, fresh init):
the 11-27 bitstream passes, the 11-28 MC-028 and 11-29 HEAD bitstreams hang.
The mechanism: since MC-028 the row lane fires only beside a main-lane column,
and pumice's FR-FCFS core kept a lane command held through a pending refresh,
which issues no columns -- while the held command kept the refresh from ever
becoming safe. The fix drops the hold on a pending refresh or ZQCS (one term
in `mc_cmd_arb_frfcfs`'s `w2_core_ok`, as granite's core already did). With it,
every pumice profile above passed with 0 mismatched. The record:
`vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/bug/closed/BUG-006.md`.

## Reproduce

```bash
cd ddr2-characterization/char_results
python3 compare_three_way.py sweep75 2026-10-29 sku75head 2026-11-29 sku75bug006 2026-11-29
python3 compare_three_way.py hx100 2026-10-31 sku100head 2026-11-29 - -
```

Area: `report_utilization -hierarchical -hierarchical_depth 10` on each
build's routed checkpoint (`fpga/build/vivado_project/ddr2_char.runs/impl_1/
*_routed.dcp` after `make bitstream`; the checkpoints are not committed; rebuild
from the commit in the builds table to regenerate one). The figures above
are the record.

## Per-profile tables, 75 MHz

Each cell is max(write, read) MB/s; "best (preset)" is the controller's best
preset for that scenario.

### 75 MHz, every  (17 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM | granite defaults | granite best (preset) | granite defaults / LiteDRAM | pumice defaults | pumice best (preset) | pumice defaults / LiteDRAM |
|---|---|---|---|---|---|---|---|
| incremental_bl4 | 564 | 580 | 582 (open_page) | 1.03x | 576 | 577 (bank_interleave) | 1.02x |
| incremental_bl8 | 564 | 580 | 582 (open_page) | 1.03x | 576 | 577 (bank_interleave) | 1.02x |
| incremental_bl16 | 564 | 580 | 582 (open_page) | 1.03x | 576 | 577 (bank_interleave) | 1.02x |
| row_major_bl4 | 579 | 582 | 582 (defaults) | 1.01x | 576 | 577 (bank_interleave) | 0.99x |
| row_major_bl8 | 580 | 583 | 583 (defaults) | 1.01x | 576 | 577 (bank_interleave) | 0.99x |
| row_major_bl16 | 580 | 583 | 583 (defaults) | 1.01x | 576 | 577 (bank_interleave) | 0.99x |
| col_major_bl4 | 290 | 291 | 394 (bank_interleave) | 1.01x | 254 | 386 (bank_interleave) | 0.88x |
| col_major_bl8 | 386 | 390 | 437 (bank_interleave) | 1.01x | 353 | 577 (bank_interleave) | 0.91x |
| col_major_bl16 | 464 | 468 | 468 (defaults) | 1.01x | 438 | 577 (bank_interleave) | 0.94x |
| col_major_interleaved_bl4 | 184 | 572 | 574 (open_page) | 3.10x | 576 | 576 (defaults) | 3.13x |
| col_major_interleaved_bl8 | 280 | 574 | 578 (open_page) | 2.05x | 576 | 577 (bank_interleave) | 2.06x |
| col_major_interleaved_bl16 | 380 | 579 | 580 (open_page) | 1.52x | 576 | 577 (bank_interleave) | 1.51x |
| col_major_bl8_multiid | 386 | 390 | 448 (bank_interleave) | 1.01x | 353 | 577 (bank_interleave) | 0.91x |
| col_major_bl8_gap | 300 | 300 | 300 (defaults) | 1.00x | 300 | 300 (defaults) | 1.00x |
| incremental_bl8_multiid | 564 | 580 | 582 (open_page) | 1.03x | 576 | 577 (bank_interleave) | 1.02x |
| row_major_bl8_multiid | 579 | 583 | 583 (defaults) | 1.01x | 576 | 577 (bank_interleave) | 0.99x |
| col_major_interleaved_bl8_multiid | 280 | 574 | 578 (open_page) | 2.05x | 576 | 577 (bank_interleave) | 2.06x |

geometric mean, defaults / LiteDRAM: granite 1.20x, pumice 1.17x

### 75 MHz, windows  (3 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM | granite defaults | granite best (preset) | granite defaults / LiteDRAM | pumice defaults | pumice best (preset) | pumice defaults / LiteDRAM |
|---|---|---|---|---|---|---|---|
| mixed_bl8 | 119 | 201 | 201 (defaults) | 1.69x | 230 | 481 (open_page) | 1.93x |
| row_thrash_bl8 | 278 | 574 | 578 (open_page) | 2.06x | 576 | 576 (defaults) | 2.07x |
| random_bl8 | 298 | 563 | 568 (open_page) | 1.89x | 529 | 529 (defaults) | 1.78x |

geometric mean, defaults / LiteDRAM: granite 1.87x, pumice 1.92x

### 75 MHz, half_threads  (16 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM | granite defaults | granite best (preset) | granite defaults / LiteDRAM | pumice defaults | pumice best (preset) | pumice defaults / LiteDRAM |
|---|---|---|---|---|---|---|---|
| half_pair_thr1 | 286 | 290 | 291 (open_page) | 1.01x | 287 | 287 (defaults) | 1.01x |
| half_pair_thr2 | 72 | 289 | 290 (open_page) | 4.01x | 200 | 200 (defaults) | 2.77x |
| half_pair_thr3 | 71 | 288 | 289 (open_page) | 4.03x | 185 | 185 (defaults) | 2.59x |
| half_pair_thr4 | 71 | 287 | 288 (open_page) | 4.04x | 185 | 185 (defaults) | 2.60x |
| half_pair_thr5 | 71 | 287 | 288 (open_page) | 4.04x | 185 | 185 (defaults) | 2.61x |
| half_pair_thr6 | 71 | 287 | 288 (open_page) | 4.04x | 185 | 185 (defaults) | 2.61x |
| half_pair_thr7 | 71 | 287 | 288 (open_page) | 4.04x | 185 | 185 (defaults) | 2.61x |
| half_pair_thr8 | 71 | 287 | 288 (open_page) | 4.04x | 185 | 185 (defaults) | 2.61x |
| half_oct_thr1 | 286 | 290 | 291 (open_page) | 1.01x | 287 | 287 (defaults) | 1.01x |
| half_oct_thr2 | 72 | 289 | 290 (open_page) | 4.01x | 199 | 199 (defaults) | 2.76x |
| half_oct_thr3 | 71 | 288 | 289 (open_page) | 4.03x | 185 | 185 (defaults) | 2.59x |
| half_oct_thr4 | 71 | 287 | 288 (open_page) | 4.04x | 184 | 184 (defaults) | 2.60x |
| half_oct_thr5 | 71 | 287 | 288 (open_page) | 4.04x | 185 | 185 (defaults) | 2.61x |
| half_oct_thr6 | 71 | 287 | 288 (open_page) | 4.04x | 185 | 185 (defaults) | 2.61x |
| half_oct_thr7 | 71 | 287 | 288 (open_page) | 4.04x | 185 | 185 (defaults) | 2.60x |
| half_oct_thr8 | 71 | 287 | 288 (open_page) | 4.04x | 185 | 185 (defaults) | 2.61x |

geometric mean, defaults / LiteDRAM: granite 3.40x, pumice 2.33x

### 75 MHz, half_burst  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM | granite defaults | granite best (preset) | granite defaults / LiteDRAM | pumice defaults | pumice best (preset) | pumice defaults / LiteDRAM |
|---|---|---|---|---|---|---|---|
| half_pair | 286 | 290 | 291 (open_page) | 1.02x | 287 | 287 (defaults) | 1.01x |
| half_oct | 286 | 290 | 291 (open_page) | 1.01x | 287 | 287 (defaults) | 1.01x |
| half_pair_sweep | 67 | 67 | 67 (defaults) | 1.00x | 67 | 67 (defaults) | 1.00x |
| half_oct_sweep | 67 | 67 | 67 (defaults) | 1.00x | 67 | 67 (defaults) | 1.00x |

geometric mean, defaults / LiteDRAM: granite 1.01x, pumice 1.00x

### 75 MHz, half_burst8  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM | granite defaults | granite best (preset) | granite defaults / LiteDRAM | pumice defaults | pumice best (preset) | pumice defaults / LiteDRAM |
|---|---|---|---|---|---|---|---|
| half_pair | 71 | 287 | 288 (open_page) | 4.04x | 185 | 185 (defaults) | 2.60x |
| half_oct | 71 | 287 | 288 (open_page) | 4.04x | 186 | 186 (defaults) | 2.61x |
| half_pair_sweep | 71 | 264 | 264 (defaults) | 3.72x | 185 | 185 (defaults) | 2.61x |
| half_oct_sweep | 71 | 264 | 264 (open_page) | 3.72x | 187 | 187 (defaults) | 2.63x |

geometric mean, defaults / LiteDRAM: granite 3.88x, pumice 2.62x

### 75 MHz, half_gap  (8 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM | granite defaults | granite best (preset) | granite defaults / LiteDRAM | pumice defaults | pumice best (preset) | pumice defaults / LiteDRAM |
|---|---|---|---|---|---|---|---|
| half_pair_gap0 | 280 | 283 | 288 (open_page) | 1.01x | 281 | 287 (open_page) | 1.01x |
| half_pair_gap1 | 148 | 148 | 148 (defaults) | 1.00x | 147 | 147 (defaults) | 1.00x |
| half_pair_gap2 | 99 | 99 | 99 (open_page) | 1.00x | 99 | 99 (defaults) | 1.00x |
| half_pair_gap3 | 75 | 75 | 75 (defaults) | 1.00x | 74 | 74 (defaults) | 1.00x |
| half_pair_gap4 | 60 | 60 | 60 (defaults) | 1.00x | 60 | 60 (defaults) | 1.00x |
| half_pair_gap5 | 50 | 50 | 50 (defaults) | 1.00x | 50 | 50 (defaults) | 1.00x |
| half_pair_gap6 | 43 | 43 | 43 (defaults) | 1.00x | 43 | 43 (defaults) | 1.00x |
| half_pair_gap7 | 37 | 37 | 37 (defaults) | 1.00x | 37 | 37 (defaults) | 1.00x |

geometric mean, defaults / LiteDRAM: granite 1.00x, pumice 1.00x

### 75 MHz, concurrent  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM | granite defaults | granite best (preset) | granite defaults / LiteDRAM | pumice defaults | pumice best (preset) | pumice defaults / LiteDRAM |
|---|---|---|---|---|---|---|---|
| incremental_bl8 | 124 | 276 | 277 (open_page) | 2.23x | 285 | 286 (open_page) | 2.31x |
| row_major_bl8 | 143 | 278 | 278 (defaults) | 1.95x | 288 | 288 (defaults) | 2.01x |
| col_major_bl8 | 124 | 176 | 176 (defaults) | 1.42x | 124 | 124 (defaults) | 1.00x |
| col_major_interleaved_bl8 | 123 | 206 | 206 (defaults) | 1.68x | 266 | 266 (defaults) | 2.17x |

geometric mean, defaults / LiteDRAM: granite 1.80x, pumice 1.78x

### 75 MHz, multigen  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM | granite defaults | granite best (preset) | granite defaults / LiteDRAM | pumice defaults | pumice best (preset) | pumice defaults / LiteDRAM |
|---|---|---|---|---|---|---|---|
| incremental_bl8 | 186 | 280 | 281 (open_page) | 1.50x | 256 | 256 (defaults) | 1.37x |
| row_major_bl8 | 211 | 375 | 375 (defaults) | 1.78x | 384 | 384 (defaults) | 1.82x |
| col_major_bl8 | 187 | 243 | 243 (open_page) | 1.29x | 185 | 185 (defaults) | 0.99x |
| col_major_interleaved_bl8 | 164 | 286 | 286 (open_page) | 1.74x | 278 | 278 (defaults) | 1.69x |

geometric mean, defaults / LiteDRAM: granite 1.57x, pumice 1.43x


## Per-profile tables, 100 MHz

### 100 MHz, every  (17 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM | granite defaults | granite best (preset) | granite defaults / LiteDRAM |
|---|---|---|---|---|
| incremental_bl4 | 756 | 777 | 779 (open_page) | 1.03x |
| incremental_bl8 | 756 | 777 | 779 (open_page) | 1.03x |
| incremental_bl16 | 756 | 777 | 779 (open_page) | 1.03x |
| row_major_bl4 | 776 | 779 | 779 (defaults) | 1.00x |
| row_major_bl8 | 776 | 779 | 779 (defaults) | 1.00x |
| row_major_bl16 | 776 | 779 | 779 (defaults) | 1.00x |
| col_major_bl4 | 388 | 390 | 517 (bank_interleave) | 1.00x |
| col_major_bl8 | 518 | 521 | 581 (bank_interleave) | 1.01x |
| col_major_bl16 | 621 | 624 | 624 (defaults) | 1.00x |
| col_major_interleaved_bl4 | 246 | 769 | 771 (open_page) | 3.13x |
| col_major_interleaved_bl8 | 372 | 771 | 775 (open_page) | 2.07x |
| col_major_interleaved_bl16 | 507 | 776 | 777 (open_page) | 1.53x |
| col_major_bl8_multiid | 518 | 521 | 582 (bank_interleave) | 1.01x |
| col_major_bl8_gap | 400 | 400 | 400 (defaults) | 1.00x |
| incremental_bl8_multiid | 756 | 777 | 779 (open_page) | 1.03x |
| row_major_bl8_multiid | 776 | 779 | 779 (defaults) | 1.00x |
| col_major_interleaved_bl8_multiid | 372 | 771 | 775 (open_page) | 2.07x |

geometric mean, defaults / LiteDRAM: granite 1.20x

### 100 MHz, windows  (3 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM | granite defaults | granite best (preset) | granite defaults / LiteDRAM |
|---|---|---|---|---|
| mixed_bl8 | 159 | 562 | 583 (open_page) | 3.53x |
| row_thrash_bl8 | 368 | 771 | 775 (open_page) | 2.09x |
| random_bl8 | 397 | 754 | 761 (open_page) | 1.90x |

geometric mean, defaults / LiteDRAM: granite 2.41x

### 100 MHz, half_threads  (16 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM | granite defaults | granite best (preset) | granite defaults / LiteDRAM |
|---|---|---|---|---|
| half_pair_thr1 | 383 | 388 | 389 (open_page) | 1.01x |
| half_pair_thr2 | 96 | 387 | 388 (open_page) | 4.01x |
| half_pair_thr3 | 96 | 386 | 388 (open_page) | 4.02x |
| half_pair_thr4 | 95 | 385 | 386 (open_page) | 4.03x |
| half_pair_thr5 | 95 | 385 | 386 (open_page) | 4.03x |
| half_pair_thr6 | 95 | 385 | 387 (open_page) | 4.03x |
| half_pair_thr7 | 95 | 385 | 387 (open_page) | 4.03x |
| half_pair_thr8 | 95 | 385 | 387 (open_page) | 4.03x |
| half_oct_thr1 | 383 | 388 | 389 (open_page) | 1.01x |
| half_oct_thr2 | 96 | 387 | 388 (open_page) | 4.01x |
| half_oct_thr3 | 96 | 386 | 388 (open_page) | 4.02x |
| half_oct_thr4 | 95 | 385 | 387 (open_page) | 4.03x |
| half_oct_thr5 | 95 | 385 | 387 (open_page) | 4.03x |
| half_oct_thr6 | 95 | 385 | 386 (open_page) | 4.03x |
| half_oct_thr7 | 95 | 385 | 386 (open_page) | 4.03x |
| half_oct_thr8 | 95 | 385 | 386 (open_page) | 4.03x |

geometric mean, defaults / LiteDRAM: granite 3.39x

### 100 MHz, half_burst  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM | granite defaults | granite best (preset) | granite defaults / LiteDRAM |
|---|---|---|---|---|
| half_pair | 383 | 388 | 389 (open_page) | 1.01x |
| half_oct | 383 | 388 | 389 (open_page) | 1.01x |
| half_pair_sweep | 89 | 89 | 89 (defaults) | 1.00x |
| half_oct_sweep | 89 | 89 | 89 (defaults) | 1.00x |

geometric mean, defaults / LiteDRAM: granite 1.01x

### 100 MHz, half_burst8  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM | granite defaults | granite best (preset) | granite defaults / LiteDRAM |
|---|---|---|---|---|
| half_pair | 95 | 385 | 387 (open_page) | 4.03x |
| half_oct | 95 | 385 | 387 (open_page) | 4.03x |
| half_pair_sweep | 95 | 351 | 351 (defaults) | 3.68x |
| half_oct_sweep | 95 | 352 | 352 (defaults) | 3.68x |

geometric mean, defaults / LiteDRAM: granite 3.85x

### 100 MHz, half_gap  (8 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM | granite defaults | granite best (preset) | granite defaults / LiteDRAM |
|---|---|---|---|---|
| half_pair_gap0 | 378 | 381 | 381 (defaults) | 1.01x |
| half_pair_gap1 | 197 | 197 | 197 (defaults) | 1.00x |
| half_pair_gap2 | 132 | 132 | 132 (defaults) | 1.00x |
| half_pair_gap3 | 99 | 99 | 99 (defaults) | 1.00x |
| half_pair_gap4 | 80 | 80 | 80 (defaults) | 1.00x |
| half_pair_gap5 | 66 | 66 | 66 (defaults) | 1.00x |
| half_pair_gap6 | 57 | 57 | 57 (defaults) | 1.00x |
| half_pair_gap7 | 50 | 50 | 50 (defaults) | 1.00x |

geometric mean, defaults / LiteDRAM: granite 1.00x

### 100 MHz, concurrent  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM | granite defaults | granite best (preset) | granite defaults / LiteDRAM |
|---|---|---|---|---|
| incremental_bl8 | 167 | 366 | 366 (defaults) | 2.19x |
| row_major_bl8 | 192 | 372 | 372 (defaults) | 1.94x |
| col_major_bl8 | 167 | 236 | 236 (defaults) | 1.42x |
| col_major_interleaved_bl8 | 164 | 272 | 274 (open_page) | 1.66x |

geometric mean, defaults / LiteDRAM: granite 1.78x

### 100 MHz, multigen  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM | granite defaults | granite best (preset) | granite defaults / LiteDRAM |
|---|---|---|---|---|
| incremental_bl8 | 252 | 374 | 374 (open_page) | 1.49x |
| row_major_bl8 | 284 | 503 | 503 (defaults) | 1.77x |
| col_major_bl8 | 252 | 325 | 325 (open_page) | 1.29x |
| col_major_interleaved_bl8 | 220 | 382 | 382 (open_page) | 1.74x |

geometric mean, defaults / LiteDRAM: granite 1.56x

