# LiteDRAM vs granite vs pumice on the Nexys A7: performance and area (2026-11-29)

The owner asked, on 2026-11-29, for a current performance comparison of
LiteDRAM, granite and pumice that also compares area. There was none. The only
three-way record was section 5 of the Phase 3 report (2026-10-22 / 23). It was
a simulation proxy, and both DDR2 controllers have changed a great deal since.

This page replaces it:

- all three controllers measured on the board;
- at one clock;
- through one harness and one host program;
- with controller-only area from the routed checkpoints.

## Summary

- **Integrity.** Every profile was run at 75 MHz. All three controllers
  returned 0 mismatched beats.
- **Area, controller only:**

  | controller | LUT | FF | LUT vs LiteDRAM |
  |---|---|---|---|
  | LiteDRAM | about 2,260 | about 1,580 | 1x |
  | granite | 7,206 | 5,561 | 3.2x |
  | pumice | 9,508 | 5,593 | 4.2x |

  Granite and pumice each use 2 block RAMs (RAMB36).
- **Streaming is a tie.** On sequential and one-row-at-a-time traffic all
  three move 92-97 % of the 600 MB/s bus peak in each direction.
- **Where the DDR2 controllers lead:**
  - Traffic that opens a new row on every burst across the banks: granite
    574 / 574 MB/s (write / read), pumice 513 / 576, LiteDRAM 277 / 280.
  - Random traffic on four threads: granite 545 / 563, pumice 474 / 529,
    LiteDRAM 286 / 298.
  - Four threads at once: granite 287 / 287, pumice 147 / 185, LiteDRAM
    70 / 71.
- **Granite against pumice.** Granite is the smaller DDR2 controller by
  2,300 LUT. It is faster on everything multi-threaded, and its reads and
  writes are balanced. Pumice reads as fast as granite on the window
  workloads, but writes slower.
- **Per LUT, LiteDRAM wins every single-stream workload** (Figure 2). It
  loses per LUT only at four threads.
- **At 100 MHz** (granite and LiteDRAM only) the picture is the same.
- **One defect found and fixed on the way:** memory-controllers BUG-006. A
  hang of pumice's row lane through a refresh at four threads, described
  below.

## How to read this comparison

Every performance number in this page is one of three things.

- **MB/s.** Bytes moved divided by the time the transfer took, at the
  controller clock. Writes and reads are timed separately: a write figure
  covers the write transfers, a read figure the read transfers.
  - In most profiles the host writes a region and then reads it back, so the
    two are measured one after the other.
  - In `concurrent`, `multigen` and the mixed window they run at the same
    time.
  - The bus peak is 600 MB/s each way at 75 MHz and 800 at 100 MHz.
- **Defaults.** Granite and pumice each run their shipped FPGA-SKU
  configuration (`defaults`), the one a user gets without touching a
  register. LiteDRAM has one configuration. The other presets were also run;
  they are in the CSVs, not in these tables.
- **A multiple of LiteDRAM.** A controller's MB/s divided by LiteDRAM's MB/s,
  for the same scenario and the same direction. 1.00 is LiteDRAM's figure,
  2.00 is twice it, and below 1.00 is slower.

A **profile** is a set of scenarios run as one batch. Each scenario is one
address pattern at one burst length or thread count. A profile's summary
figure is the geometric mean of its scenarios' multiples. The geometric mean
is the right average for ratios: a scenario at 2x and one at 0.5x average to
1x, as they should, where an ordinary average would give 1.25x. It weights
every scenario of the profile equally.

| profile | scenarios | what each scenario does |
|---------------------|------------|------------------------------------------------------|
| `every` | 17 | One thread writes a region, then reads it back. Four address patterns, each at burst lengths 4, 8 and 16, plus out-of-order-ID and idle-gap variants. The patterns: sequential (`incremental`); one row at a time (`row_major`); a new row on every burst in the same bank (`col_major`); and a new row on every burst, the banks in turn (`col_major_interleaved`). |
| `windows` | 3 | Four threads in three shapes. `mixed`: writers and readers on paired banks, one row apart, at the same time. `row_thrash`: one bank, alternating between two rows. `random`: a pseudo-random walk inside a two-row region. |
| `half_threads` | 16 | 1 to 8 threads, each writing and then reading its own region in 4-byte transfers (half a DRAM burst each). `half_pair` sends a burst's two halves back to back; `half_oct` sends eight first halves, then their eight second halves. The build has 4 injectors, so 5-8 threads run as 4. |
| `half_burst` | 4 | The `half_pair` and `half_oct` patterns on one thread, plain and with a 0-7 clock idle gap looping between transfers. |
| `half_burst8` | 4 | `half_burst` with eight threads (four injectors). |
| `half_gap` | 8 | `half_pair` on one thread with a fixed idle gap of 0, 1, ... 7 clocks between transfers. One scenario per gap. |
| `concurrent` | 4 | One writer and one reader at the same time, on separate regions, in the four address patterns. |
| `multigen` | 4 | One writer and two readers at the same time, in the four address patterns. The read figure is both readers together. |

: The eight profiles (`pumice_char.py` `RUN_PROFILES`, run unchanged on all three controllers)

The half-burst profiles move 4 bytes per transfer into an 8-byte DRAM burst.
A controller that does not merge the two halves therefore tops out near half
the bus peak, about 300 MB/s at 75 MHz. That is why the one-thread
half-burst cells sit near 290 MB/s (LiteDRAM's write: 243).

## What was run

| controller | clock | bitstream | built from | setup slack (0.2 ns uncertainty budgeted) |
|--------------|--------|--------------------------|----------------|----------------|
| LiteDRAM | 75 MHz | the 75 MHz build of the 2026-10-29 sweep | LiteX, unchanged since | met |
| LiteDRAM | 100 MHz | `litedram_char_100mhz_2026-10-31.bit` (hx100) | LiteX, unchanged since | +0.182 ns |
| granite FPGA SKU | 75 MHz | `ddr2_char_granite_sku75_head_2026-11-29.bit` | HEAD fad5017cd | +0.672 ns, 0 failing |
| granite FPGA SKU | 100 MHz | `ddr2_char_granite_sku100_bug005_2026-11-29.bit` | 9fd6fe3e7 (RTL equal to HEAD) | +0.261 ns, 0 failing |
| pumice FPGA SKU | 75 MHz | `ddr2_char_pumice_sku75_bug006_2026-11-29.bit` | HEAD + the BUG-006 fix | +0.170 ns, 0 failing |

: The builds measured. Setup slack is the worst setup path's margin after
  routing; positive means timing is met.

- **Harness and host.** One harness, `char_engine_block` (4 writers + 4
  readers), and one host program (`pumice_char` profiles). DDR2-300 x16, BL4,
  DFI 1:2. The controller clock is read from the bitstream (`BUILD_CLK_HZ`).
- **LiteDRAM's CSVs** are its 10-29 (75 MHz) and 10-31 (100 MHz) sweeps.
  - The controller and its bitstreams have not changed since.
  - The scenario set of every profile is identical to today's, checked
    profile by profile.
- **Granite and pumice** were both run on 2026-11-29, granite at both
  clocks: eight profiles each, with `windows` run three times. Granite uses
  `--txn-scale 4000`, as in every granite pass since 11-09.
- **The tables and charts** come from `compare_three_way.py` and
  `plot_three_way.py`, beside this file. Both read the CSVs in `csv/` through
  the same loader.

## Area

Vivado `report_utilization -hierarchical` on the routed checkpoints
(xc7a100t). This counts the controller only: the shared DDR2 PHY, the
characterization engines, the UART bridge and the debug RAMs are left out.
LUT and FF are the FPGA's logic lookup tables and flip-flops. LUTRAM is the
part of the LUT count used as small memories. RAMB36 / RAMB18 are block RAMs.

| | LiteDRAM | granite 75 MHz | granite 100 MHz | pumice 75 MHz |
|----------------------|------------------|--------------|--------------|--------------|
| instance measured | `litedram_core` minus `VexRiscv` and the `a7ddrphy` cells | `granite_top_geared` | `granite_top_geared` | `pumice_top_geared` |
| LUT | about 2,260 | 7,206 | 7,399 | 9,508 |
| of which LUTRAM | 235 | 414 | 414 | 544 |
| FF | about 1,580 | 5,561 | 5,561 | 5,593 |
| RAMB36 / RAMB18 | 3 at most / 1 | 2 / 0 | 2 / 0 | 2 / 0 |
| DSP | 0 | 0 | 0 | 0 |
| LUT as a multiple of LiteDRAM's | 1.0x | 3.2x | 3.3x | 4.2x |
| LUT in the controller core / in its CSR block | one flat module | 6,895 / 322 | 7,085 / 324 | 9,137 / 379 |

: Controller-only area: one column per build, one resource per row

### Figure 1: Controller area at 75 MHz

![Controller area at 75 MHz: whole-controller LUT and FF (left), and granite's and pumice's LUT by block (right)](plots/three_way_2026-11-29/fig1_area.png)

- **LiteDRAM is an upper bound**, measured the same way as on 11-09.
  - `litedram_core` is 4,400 LUT / 3,356 FF. Subtract the `VexRiscv` CPU
    subtree (1,933 / 1,278) and the `a7ddrphy` cells (208 / 496).
  - What remains still holds the SoC glue: Wishbone, the CSR bus and the
    UART.
  - Of its 13 RAMB36 / 9 RAMB18, the CPU, the BIOS ROM and its SRAM take all
    but 3 / 1.
  - Its checkpoint is the 100 MHz build. LiteDRAM's controller is the same
    netlist at 75.
- **granite, 75 MHz**, with 100 MHz in brackets:
  - Scheduler plane 2,393 (2,527) LUT. Of that, the bank pick is 983 (1,086)
    with the row lane 342 (368) inside it. Then the eight bank timers 718
    (736), the page policy 378 and the global timers 155 (167).
  - Per-bank queue store 2,953 (3,001): 16 queues of 112-238 LUT and one
    RAMB36.
  - AXI plane 996 (1,001), of which the return ring is 473, holding the
    second RAMB36.
  - DFI plane 411; init plane 138.
  - The 100 MHz build is 193 LUT larger, mostly in the bank pick (+103) and
    the store (+48): the tighter clock changes what synthesis builds. The FF
    count is identical.
- **pumice, 75 MHz:**
  - Scheduler plane 5,801 LUT. Of that, the FR-FCFS arbiter is 3,851 with its
    row lane 895 inside it. Then the bank timers 1,238, the page policy 326,
    the refresh controller 119 and the global timers 170.
  - Storage plane 1,465: the read CAM 562 and the write CAM 903, which holds
    one RAMB36.
  - AXI plane 1,259, of which the return ring is 411, holding the second
    RAMB36.
  - DFI plane 482; init plane 139.
  - The BUG-006 fix cost 2 LUT.
- **Since the last area record** (11-09, granite SKU 5,869 LUT), granite has
  grown by 1,337 LUT:
  - Most of it is the 16-entry write and read pools (MC-015: +913 LUT,
    +667 FF).
  - The row lane (MC-014, finished in MC-028) is 342-368 of the rest.

### Figure 2: Read bandwidth per 1,000 controller LUT, 75 MHz

![Read bandwidth per 1,000 controller LUT at 75 MHz, on four workloads](plots/three_way_2026-11-29/fig2_read_per_lut_75mhz.png)

Figure 2 divides a read figure from the performance section by the
controller's LUT count in thousands: the bandwidth each LUT buys.

- On every single-stream workload LiteDRAM's small controller buys the most
  per LUT.
- Only at four threads does granite's bandwidth outgrow its area: 40 MB/s
  per 1,000 LUT, against LiteDRAM's 31.

## Performance, 75 MHz

### Figure 3: Write and read bandwidth on eight workloads, 75 MHz

![Write and read MB/s on eight workloads at 75 MHz, shipped defaults](plots/three_way_2026-11-29/fig3_headline_75mhz.png)

| workload (profile / scenario) | LiteDRAM | granite | pumice |
|------------------------------------|-------------|-------------|-------------|
| sequential, 8-beat bursts (`every` / `incremental_bl8`) | 554 / 564 (48) | 580 / 580 (51) | 574 / 576 (50) |
| one row at a time, 8-beat (`every` / `row_major_bl8`) | 569 / 580 (48) | 580 / 583 (51) | 576 / 576 (50) |
| new row every burst, one bank, 8-beat (`every` / `col_major_bl8`) | 304 / 386 (53) | 333 / 390 (96) | 328 / 353 (54) |
| new row every burst, banks in turn, 4-beat (`every` / `col_major_interleaved_bl4`) | 180 / 184 (52) | 572 / 569 (51) | 513 / 576 (48) |
| new row every burst, banks in turn, 8-beat (`every` / `col_major_interleaved_bl8`) | 277 / 280 (86) | 574 / 574 (55) | 513 / 576 (50) |
| random, 4 threads (`windows` / `random_bl8`) | 286 / 298 (64) | 545 / 563 (95) | 474 / 529 (50) |
| two rows of one bank in turn, 4 threads (`windows` / `row_thrash_bl8`) | 271 / 278 (92) | 574 / 574 (54) | 513 / 576 (50) |
| reads and writes mixed, 4 threads (`windows` / `mixed_bl8`), all three runs | 119 / 119 | 201 / 201 | 188 / 230 |
| 4 threads, half-burst transfers (`half_threads` / `half_pair_thr4`) | 70 / 71 (25) | 287 / 287 (50) | 147 / 185 (50) |
| 1 writer + 1 reader at once, sequential (`concurrent` / `incremental_bl8`) | 124 / 124 | 276 / 276 | 285 / 285 |
| 1 writer + 1 reader at once, new row every burst (`concurrent` / `col_major_bl8`) | 124 / 124 | 176 / 176 | 124 / 124 |
| 1 writer + 2 readers at once, one row at a time (`multigen` / `row_major_bl8`) | 106 / 211 | 187 / 375 | 192 / 384 |

: Headline cells at 75 MHz, shipped defaults. Each cell is write MB/s /
  read MB/s (peak 600 each way). The number in brackets is the average read
  latency: controller cycles from a read request to its first data beat.

### Figure 4: Granite and pumice as a multiple of LiteDRAM, per profile, 75 MHz

![Granite's and pumice's write and read as a multiple of LiteDRAM, per profile, 75 MHz](plots/three_way_2026-11-29/fig4_profiles_75mhz.png)

| profile | scenarios | granite write | granite read | pumice write | pumice read |
|------------------|-----------|-------------|-------------|-------------|-------------|
| every | 17 | 1.24x | 1.20x | 1.20x | 1.17x |
| windows | 3 | 1.90x | 1.87x | 1.70x | 1.92x |
| half_threads | 16 | 3.52x | 3.40x | 2.01x | 2.33x |
| half_burst | 4 | 1.09x | 1.01x | 1.09x | 1.00x |
| half_burst8 | 4 | 3.59x | 3.88x | 2.12x | 2.62x |
| half_gap | 8 | 1.02x | 1.00x | 1.02x | 1.00x |
| concurrent | 4 | 1.80x | 1.80x | 1.78x | 1.78x |
| multigen | 4 | 1.57x | 1.57x | 1.43x | 1.43x |

: Each profile summarised as one multiple of LiteDRAM per direction, 75 MHz.
  For every scenario of the profile, granite's (or pumice's) MB/s is divided
  by LiteDRAM's in the same direction. The cell is the geometric mean of
  those multiples, so 1.24x means 24 % more than LiteDRAM, typically, over
  the profile. The per-scenario figures behind each cell are in the
  per-profile tables at the end.

### Figure 5: The thread sweep, 75 MHz

![The thread sweep: half_pair write and read MB/s on 1 to 8 threads, 75 MHz](plots/three_way_2026-11-29/fig5_threads_75mhz.png)

How to read it:

- **Streaming is a tie at the bus.** All three move 92-97 % of peak on
  sequential and one-row-at-a-time walks. LiteDRAM's read latency is the
  lowest: 48 cycles, against 50-51. No scheduler can beat the bus there.
- **Bank-interleaved and random traffic is where the DDR2 controllers earn
  their area.**
  - With 4- and 8-beat bursts, LiteDRAM serves the banks-in-turn walk at
    31-47 % of peak. Granite serves it at 95-96 % both ways; pumice reads at
    96 % and writes at 86 %.
  - On the random window, granite reads 1.9x LiteDRAM and pumice 1.8x.
- **Threads (Figure 5).** With one thread, granite and pumice reach the
  half-burst ceiling of about 290 MB/s; LiteDRAM writes 243 and reads 286.
  From two threads on:
  - LiteDRAM's in-order per-bank machines fall to 71 MB/s.
  - Granite holds 287 in both directions.
  - Pumice holds 185 read and 147 write. Its FR-FCFS core sees eight entries
    per direction, and that is not enough to keep four streams' rows open
    the way granite's per-bank queues do.
- **Pumice writes slower than it reads** on the window and thread profiles:
  2.01x vs 2.33x of LiteDRAM on `half_threads`, and 1.70x vs 1.92x on
  `windows`. Granite's two directions stay within a few percent of each
  other.
- **Pumice's weak cell is concurrent col-major:** 124 MB/s, the same as
  LiteDRAM. Granite holds 176.
- **The mixed window** is the one cell that has varied between runs before
  (memory-controllers ISSUE-005: which direction holds the first batch
  decides it). At 75 MHz all three runs landed the same on both controllers.

## Performance, 100 MHz (granite and LiteDRAM)

Pumice's board point is 75 MHz, so at 100 MHz only granite and LiteDRAM run.
The bus peak is 800 MB/s each way.

| workload (profile / scenario) | LiteDRAM | granite |
|----------------------------------------|----------------|--------------------|
| sequential, 8-beat (`every` / `incremental_bl8`) | 746 / 756 | 776 / 777 |
| new row every burst, banks in turn, 8-beat (`every` / `col_major_interleaved_bl8`) | 368 / 372 | 771 / 771 |
| random, 4 threads (`windows` / `random_bl8`) | 383 / 397 | 729 / 754 |
| reads and writes mixed, 4 threads (`windows` / `mixed_bl8`), three runs | 159 / 159 | 301 / 562, 278 / 279, 301 / 563 |
| 4 threads, half-burst transfers (`half_threads` / `half_pair_thr4`) | 94 / 95 | 385 / 385 |

: Headline cells at 100 MHz, shipped defaults: write MB/s / read MB/s (peak 800 each way)

### Figure 6: Granite as a multiple of LiteDRAM, per profile, 100 MHz

![Granite's write and read as a multiple of LiteDRAM, per profile, 100 MHz](plots/three_way_2026-11-29/fig6_profiles_100mhz.png)

| profile | scenarios | granite write | granite read |
|----------------------|--------------|------------------|------------------|
| every | 17 | 1.24x | 1.20x |
| windows | 3 | 1.97x | 2.41x |
| half_threads | 16 | 3.50x | 3.39x |
| half_burst | 4 | 1.09x | 1.01x |
| half_burst8 | 4 | 3.55x | 3.85x |
| half_gap | 8 | 1.02x | 1.00x |
| concurrent | 4 | 1.78x | 1.78x |
| multigen | 4 | 1.56x | 1.56x |

: Each profile summarised as one multiple of LiteDRAM per direction, 100 MHz
  (geometric mean of the per-scenario multiples, as at 75 MHz)

At 100 MHz the mixed window shows granite's two modes. Two runs of three
read 562-563 MB/s; the third ran at 278 / 279. That is memory-controllers
ISSUE-005: which direction holds the first batch decides the cell, and it is
recorded there. The windows row of the summary uses the first run, like every
summary in this page.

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
python3 plot_three_way.py      # the six figures, into plots/three_way_2026-11-29/
```

Area: `report_utilization -hierarchical -hierarchical_depth 10` on each
build's routed checkpoint (`fpga/build/vivado_project/ddr2_char.runs/impl_1/
*_routed.dcp` after `make bitstream`; the checkpoints are not committed; rebuild
from the commit in the builds table to regenerate one). The figures above
are the record.

PDF: `docs/LiteDRAM_granite_pumice_Comparison_2026-11-29.pdf`, built by
`docs/generate_compare_pdf.sh` (the house pipeline, the guide's fonts and title
header; its index and style file are in `docs/compare_three_way/`). The CSVs
are in `csv/` beside this file.

## Per-profile tables, 75 MHz

How to read these tables. Each row is one scenario (one address pattern) of the profile. The first columns are write / read MB/s with each controller's shipped configuration (granite and pumice `defaults`; LiteDRAM has one configuration). The last columns are granite's and pumice's write / read divided by LiteDRAM's for the same scenario: 2.00 / 1.50 means twice LiteDRAM's write bandwidth and 1.5 times its read bandwidth; below 1.00 means slower than LiteDRAM. The integrity counts in each heading cover every cell of every preset run, not only the defaults shown.

### 75 MHz, every  (17 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| incremental_bl4 | 554 / 564 | 580 / 580 | 574 / 576 | 1.05 / 1.03 | 1.04 / 1.02 |
| incremental_bl8 | 554 / 564 | 580 / 580 | 574 / 576 | 1.05 / 1.03 | 1.04 / 1.02 |
| incremental_bl16 | 554 / 564 | 580 / 580 | 574 / 576 | 1.05 / 1.03 | 1.04 / 1.02 |
| row_major_bl4 | 569 / 579 | 580 / 582 | 576 / 576 | 1.02 / 1.01 | 1.01 / 0.99 |
| row_major_bl8 | 569 / 580 | 580 / 583 | 576 / 576 | 1.02 / 1.01 | 1.01 / 0.99 |
| row_major_bl16 | 569 / 580 | 580 / 583 | 576 / 576 | 1.02 / 1.01 | 1.01 / 0.99 |
| col_major_bl4 | 208 / 290 | 234 / 291 | 234 / 254 | 1.13 / 1.01 | 1.13 / 0.88 |
| col_major_bl8 | 304 / 386 | 333 / 390 | 328 / 353 | 1.10 / 1.01 | 1.08 / 0.91 |
| col_major_bl16 | 396 / 464 | 427 / 468 | 419 / 438 | 1.08 / 1.01 | 1.06 / 0.94 |
| col_major_interleaved_bl4 | 180 / 184 | 572 / 569 | 513 / 576 | 3.17 / 3.09 | 2.85 / 3.13 |
| col_major_interleaved_bl8 | 277 / 280 | 574 / 574 | 513 / 576 | 2.07 / 2.05 | 1.85 / 2.06 |
| col_major_interleaved_bl16 | 377 / 380 | 579 / 578 | 542 / 576 | 1.54 / 1.52 | 1.44 / 1.51 |
| col_major_bl8_multiid | 304 / 386 | 333 / 390 | 328 / 353 | 1.10 / 1.01 | 1.08 / 0.91 |
| col_major_bl8_gap | 282 / 300 | 282 / 300 | 282 / 300 | 1.00 / 1.00 | 1.00 / 1.00 |
| incremental_bl8_multiid | 554 / 564 | 580 / 580 | 574 / 576 | 1.05 / 1.03 | 1.04 / 1.02 |
| row_major_bl8_multiid | 569 / 579 | 580 / 583 | 576 / 576 | 1.02 / 1.01 | 1.01 / 0.99 |
| col_major_interleaved_bl8_multiid | 277 / 280 | 574 / 574 | 513 / 576 | 2.07 / 2.05 | 1.85 / 2.06 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.24x, read 1.20x; pumice write 1.20x, read 1.17x

### 75 MHz, windows  (3 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| mixed_bl8 | 119 / 119 | 201 / 201 | 188 / 230 | 1.69 / 1.69 | 1.58 / 1.93 |
| row_thrash_bl8 | 271 / 278 | 574 / 574 | 513 / 576 | 2.12 / 2.06 | 1.89 / 2.07 |
| random_bl8 | 286 / 298 | 545 / 563 | 474 / 529 | 1.90 / 1.89 | 1.66 / 1.78 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.90x, read 1.87x; pumice write 1.70x, read 1.92x

### 75 MHz, half_threads  (16 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair_thr1 | 243 / 286 | 290 / 290 | 287 / 287 | 1.19 / 1.01 | 1.18 / 1.01 |
| half_pair_thr2 | 71 / 72 | 289 / 289 | 171 / 200 | 4.08 / 4.01 | 2.42 / 2.77 |
| half_pair_thr3 | 70 / 71 | 288 / 288 | 154 / 185 | 4.10 / 4.03 | 2.20 / 2.59 |
| half_pair_thr4 | 70 / 71 | 287 / 287 | 147 / 185 | 4.12 / 4.04 | 2.12 / 2.60 |
| half_pair_thr5 | 70 / 71 | 287 / 287 | 148 / 185 | 4.12 / 4.04 | 2.12 / 2.61 |
| half_pair_thr6 | 70 / 71 | 287 / 287 | 148 / 185 | 4.12 / 4.04 | 2.12 / 2.61 |
| half_pair_thr7 | 70 / 71 | 287 / 287 | 147 / 185 | 4.12 / 4.04 | 2.11 / 2.61 |
| half_pair_thr8 | 70 / 71 | 287 / 287 | 147 / 185 | 4.12 / 4.04 | 2.11 / 2.61 |
| half_oct_thr1 | 243 / 286 | 290 / 290 | 287 / 287 | 1.19 / 1.01 | 1.18 / 1.01 |
| half_oct_thr2 | 71 / 72 | 289 / 289 | 170 / 199 | 4.08 / 4.01 | 2.40 / 2.76 |
| half_oct_thr3 | 70 / 71 | 288 / 288 | 155 / 185 | 4.10 / 4.03 | 2.21 / 2.59 |
| half_oct_thr4 | 70 / 71 | 287 / 287 | 147 / 184 | 4.12 / 4.04 | 2.12 / 2.60 |
| half_oct_thr5 | 70 / 71 | 287 / 287 | 148 / 185 | 4.12 / 4.04 | 2.12 / 2.61 |
| half_oct_thr6 | 70 / 71 | 287 / 287 | 148 / 185 | 4.12 / 4.04 | 2.12 / 2.61 |
| half_oct_thr7 | 70 / 71 | 287 / 287 | 147 / 185 | 4.12 / 4.04 | 2.12 / 2.60 |
| half_oct_thr8 | 70 / 71 | 287 / 287 | 147 / 185 | 4.12 / 4.04 | 2.11 / 2.61 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 3.52x, read 3.40x; pumice write 2.01x, read 2.33x

### 75 MHz, half_burst  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair | 243 / 286 | 290 / 290 | 287 / 287 | 1.19 / 1.02 | 1.18 / 1.01 |
| half_oct | 243 / 286 | 290 / 290 | 287 / 287 | 1.19 / 1.01 | 1.18 / 1.01 |
| half_pair_sweep | 55 / 67 | 55 / 67 | 55 / 67 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_oct_sweep | 55 / 67 | 55 / 67 | 55 / 67 | 1.00 / 1.00 | 1.00 / 1.00 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.09x, read 1.01x; pumice write 1.09x, read 1.00x

### 75 MHz, half_burst8  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair | 70 / 71 | 287 / 287 | 147 / 185 | 4.12 / 4.04 | 2.12 / 2.60 |
| half_oct | 70 / 71 | 287 / 287 | 147 / 186 | 4.12 / 4.04 | 2.12 / 2.61 |
| half_pair_sweep | 70 / 71 | 218 / 264 | 148 / 185 | 3.13 / 3.72 | 2.12 / 2.61 |
| half_oct_sweep | 70 / 71 | 218 / 264 | 147 / 187 | 3.13 / 3.72 | 2.12 / 2.63 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 3.59x, read 3.88x; pumice write 2.12x, read 2.62x

### 75 MHz, half_gap  (8 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair_gap0 | 242 / 280 | 283 / 282 | 281 / 278 | 1.17 / 1.01 | 1.16 / 0.99 |
| half_pair_gap1 | 99 / 148 | 99 / 148 | 99 / 147 | 1.01 / 1.00 | 1.01 / 1.00 |
| half_pair_gap2 | 75 / 99 | 75 / 99 | 75 / 99 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_pair_gap3 | 60 / 75 | 60 / 75 | 60 / 74 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_pair_gap4 | 50 / 60 | 50 / 60 | 50 / 60 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_pair_gap5 | 43 / 50 | 43 / 50 | 43 / 50 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_pair_gap6 | 37 / 43 | 37 / 43 | 37 / 43 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_pair_gap7 | 33 / 37 | 33 / 37 | 33 / 37 | 1.00 / 1.00 | 1.00 / 1.00 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.02x, read 1.00x; pumice write 1.02x, read 1.00x

### 75 MHz, concurrent  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| incremental_bl8 | 124 / 124 | 276 / 276 | 285 / 285 | 2.23 / 2.23 | 2.31 / 2.31 |
| row_major_bl8 | 143 / 143 | 278 / 278 | 288 / 288 | 1.95 / 1.95 | 2.01 / 2.01 |
| col_major_bl8 | 124 / 124 | 176 / 176 | 124 / 124 | 1.42 / 1.42 | 1.00 / 1.00 |
| col_major_interleaved_bl8 | 123 / 123 | 206 / 206 | 266 / 266 | 1.68 / 1.68 | 2.17 / 2.17 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.80x, read 1.80x; pumice write 1.78x, read 1.78x

### 75 MHz, multigen  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| incremental_bl8 | 93 / 186 | 140 / 280 | 128 / 256 | 1.50 / 1.50 | 1.37 / 1.37 |
| row_major_bl8 | 106 / 211 | 187 / 375 | 192 / 384 | 1.78 / 1.78 | 1.82 / 1.82 |
| col_major_bl8 | 94 / 187 | 121 / 243 | 92 / 185 | 1.29 / 1.29 | 0.99 / 0.99 |
| col_major_interleaved_bl8 | 82 / 164 | 143 / 286 | 139 / 278 | 1.74 / 1.74 | 1.69 / 1.69 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.57x, read 1.57x; pumice write 1.43x, read 1.43x

## Per-profile tables, 100 MHz

Same layout, granite and LiteDRAM only.

### 100 MHz, every  (17 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| incremental_bl4 | 746 / 756 | 776 / 777 | 1.04 / 1.03 |
| incremental_bl8 | 746 / 756 | 776 / 777 | 1.04 / 1.03 |
| incremental_bl16 | 746 / 756 | 776 / 777 | 1.04 / 1.03 |
| row_major_bl4 | 766 / 776 | 777 / 779 | 1.01 / 1.00 |
| row_major_bl8 | 766 / 776 | 777 / 779 | 1.01 / 1.00 |
| row_major_bl16 | 766 / 776 | 777 / 779 | 1.01 / 1.00 |
| col_major_bl4 | 279 / 388 | 312 / 390 | 1.12 / 1.00 |
| col_major_bl8 | 409 / 518 | 445 / 521 | 1.09 / 1.01 |
| col_major_bl16 | 534 / 621 | 566 / 624 | 1.06 / 1.00 |
| col_major_interleaved_bl4 | 241 / 246 | 769 / 767 | 3.18 / 3.12 |
| col_major_interleaved_bl8 | 368 / 372 | 771 / 771 | 2.09 / 2.07 |
| col_major_interleaved_bl16 | 500 / 507 | 776 / 775 | 1.55 / 1.53 |
| col_major_bl8_multiid | 409 / 518 | 445 / 521 | 1.09 / 1.01 |
| col_major_bl8_gap | 376 / 400 | 376 / 400 | 1.00 / 1.00 |
| incremental_bl8_multiid | 746 / 756 | 776 / 777 | 1.04 / 1.03 |
| row_major_bl8_multiid | 766 / 776 | 777 / 779 | 1.01 / 1.00 |
| col_major_interleaved_bl8_multiid | 368 / 372 | 771 / 771 | 2.09 / 2.07 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.24x, read 1.20x

### 100 MHz, windows  (3 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| mixed_bl8 | 159 / 159 | 301 / 562 | 1.89 / 3.53 |
| row_thrash_bl8 | 364 / 368 | 771 / 771 | 2.12 / 2.09 |
| random_bl8 | 383 / 397 | 729 / 754 | 1.90 / 1.90 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.97x, read 2.41x

### 100 MHz, half_threads  (16 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| half_pair_thr1 | 324 / 383 | 388 / 388 | 1.20 / 1.01 |
| half_pair_thr2 | 95 / 96 | 387 / 387 | 4.06 / 4.01 |
| half_pair_thr3 | 95 / 96 | 386 / 386 | 4.07 / 4.02 |
| half_pair_thr4 | 94 / 95 | 385 / 385 | 4.08 / 4.03 |
| half_pair_thr5 | 94 / 95 | 385 / 385 | 4.09 / 4.03 |
| half_pair_thr6 | 94 / 95 | 385 / 385 | 4.09 / 4.03 |
| half_pair_thr7 | 94 / 95 | 385 / 385 | 4.09 / 4.03 |
| half_pair_thr8 | 94 / 95 | 385 / 385 | 4.08 / 4.03 |
| half_oct_thr1 | 324 / 383 | 388 / 388 | 1.20 / 1.01 |
| half_oct_thr2 | 95 / 96 | 387 / 387 | 4.06 / 4.01 |
| half_oct_thr3 | 95 / 96 | 386 / 386 | 4.07 / 4.02 |
| half_oct_thr4 | 94 / 95 | 385 / 385 | 4.08 / 4.03 |
| half_oct_thr5 | 94 / 95 | 385 / 385 | 4.09 / 4.03 |
| half_oct_thr6 | 94 / 95 | 385 / 385 | 4.09 / 4.03 |
| half_oct_thr7 | 94 / 95 | 385 / 385 | 4.09 / 4.03 |
| half_oct_thr8 | 94 / 95 | 385 / 385 | 4.08 / 4.03 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 3.50x, read 3.39x

### 100 MHz, half_burst  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| half_pair | 324 / 383 | 388 / 388 | 1.20 / 1.01 |
| half_oct | 324 / 383 | 388 / 388 | 1.20 / 1.01 |
| half_pair_sweep | 73 / 89 | 73 / 89 | 1.00 / 1.00 |
| half_oct_sweep | 73 / 89 | 73 / 89 | 1.00 / 1.00 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.09x, read 1.01x

### 100 MHz, half_burst8  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| half_pair | 94 / 95 | 385 / 385 | 4.08 / 4.03 |
| half_oct | 94 / 95 | 385 / 385 | 4.08 / 4.03 |
| half_pair_sweep | 94 / 95 | 290 / 351 | 3.08 / 3.68 |
| half_oct_sweep | 94 / 95 | 290 / 352 | 3.08 / 3.68 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 3.55x, read 3.85x

### 100 MHz, half_gap  (8 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| half_pair_gap0 | 323 / 378 | 381 / 379 | 1.18 / 1.00 |
| half_pair_gap1 | 133 / 197 | 133 / 197 | 1.00 / 1.00 |
| half_pair_gap2 | 100 / 132 | 100 / 132 | 1.00 / 1.00 |
| half_pair_gap3 | 80 / 99 | 80 / 99 | 1.00 / 1.00 |
| half_pair_gap4 | 67 / 80 | 66 / 80 | 1.00 / 1.00 |
| half_pair_gap5 | 57 / 66 | 57 / 66 | 1.00 / 1.00 |
| half_pair_gap6 | 50 / 57 | 50 / 57 | 1.00 / 1.00 |
| half_pair_gap7 | 44 / 50 | 44 / 50 | 1.00 / 1.00 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.02x, read 1.00x

### 100 MHz, concurrent  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| incremental_bl8 | 167 / 167 | 366 / 366 | 2.19 / 2.19 |
| row_major_bl8 | 192 / 192 | 372 / 372 | 1.94 / 1.94 |
| col_major_bl8 | 167 / 167 | 236 / 236 | 1.42 / 1.42 |
| col_major_interleaved_bl8 | 164 / 164 | 272 / 272 | 1.66 / 1.66 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.78x, read 1.78x

### 100 MHz, multigen  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| incremental_bl8 | 126 / 252 | 187 / 374 | 1.49 / 1.49 |
| row_major_bl8 | 142 / 284 | 251 / 503 | 1.77 / 1.77 |
| col_major_bl8 | 126 / 252 | 163 / 325 | 1.29 / 1.29 |
| col_major_interleaved_bl8 | 110 / 220 | 191 / 382 | 1.74 / 1.74 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.56x, read 1.56x
