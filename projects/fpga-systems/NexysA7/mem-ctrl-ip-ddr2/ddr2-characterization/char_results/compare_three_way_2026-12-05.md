# LiteDRAM vs granite vs pumice on the Nexys A7: performance and area (2026-12-05)

The Micro Architect asked, on 2026-11-29, for a current performance comparison of
LiteDRAM, granite and pumice that also compares area. This page is that
comparison:

- all three controllers measured on the board;
- at one clock;
- through one harness and one host program;
- with controller-only area from the routed checkpoints.

This is the third edition.

- **2026-11-29:** first published.
- **2026-11-30:** pumice re-measured after memory-controllers MC-031.
- **2026-12-05 (this edition):**
  - Pumice is re-measured as fr38, the build of 2026-12-05 (below).
  - Every multi-reader cell is now integrity-checked on every reader (memory-controllers ISSUE-013).
  - All three controllers now run at the same transaction count.

LiteDRAM's and granite's figures are their earlier runs, apart from the
`multigen` re-runs described below.

## Abbreviations

| Abbreviation | Meaning |
|------------------|------------------------------------------------------------|
| ACT | DRAM Activate command: opens a row in a bank |
| AXI | ARM AMBA Advanced eXtensible Interface, the bus the harness drives |
| BIOS | The LiteX boot firmware ROM in LiteDRAM's reference SoC |
| BL4 | DRAM burst length 4 (four data words per column command) |
| BUG / ISSUE / MC | Tracker item prefixes: a defect, an open question, a memory-controllers task |
| CAM | Content-addressable memory: a store searched by key in one clock |
| CPU | Central processing unit (LiteX's soft core in LiteDRAM's SoC) |
| CSR | Control and status register |
| CSV | Comma-separated values: the raw per-cell board results |
| DDR2 | Double data rate, second generation, SDRAM |
| DFI | DDR PHY Interface: the controller-to-PHY protocol |
| DRAM | Dynamic random-access memory |
| DSP | Xilinx DSP48 arithmetic slice |
| FF | Flip-flop (register bit) |
| FPGA | Field-programmable gate array |
| FR-FCFS | First-ready, first-come first-served: row hits first, then oldest first |
| ID | AXI transaction identifier (responses with one ID return in order) |
| LUT | Lookup table: the FPGA logic cell, the area unit here |
| LUTRAM | LUTs used as distributed memory |
| MB/s | Megabytes per second (10^6 bytes) |
| MHz | Megahertz: the controller clock |
| PDF | Portable Document Format |
| PHY | Physical layer: the I/O block that drives the DRAM pins |
| PRE | DRAM Precharge command: closes the open row in a bank |
| RAMB18 / RAMB36 | Xilinx 18 Kb / 36 Kb block RAM |
| ROM / SRAM | Read-only memory / static random-access memory |
| RTL | Register-transfer level: the synthesizable SystemVerilog |
| SKU | A named, shipped build configuration of a controller |
| SoC | System on chip |
| tRP | DRAM precharge-to-activate time |
| UART | Universal asynchronous receiver-transmitter: the host link |
| ZQCS | Short ZQ calibration: periodic output-driver impedance recalibration (LPDDR2, DDR3) |

: Abbreviations

**Build tags.** A run tag names the bitstream and the run.

- `sku75` and `sku100` are the 75 MHz and 100 MHz SKU builds.
- `head` marks a build from the branch head of its day.
- `fr36`, `fr37` and `fr38` number pumice's FR-FCFS board builds; fr38 is the build of 2026-12-05.
- `s4k` means a run at `--txn-scale 4000`.
- `r13` marks a re-run with the memory-controllers ISSUE-013 host.

## Summary

- **Integrity.** Every profile was run at 75 MHz. All three controllers
  returned 0 mismatched beats.
  - Pumice's cells, and every controller's `multigen` cells, were checked on
    every reader.
  - LiteDRAM's and granite's other multi-reader profiles predate that check
    and were checked on reader 0 only (memory-controllers ISSUE-013, below).
- **Area, controller only:**

  | controller | LUT | FF | LUT vs LiteDRAM |
  |---|---|---|---|
  | LiteDRAM | about 2,260 | about 1,580 | 1x |
  | granite | 7,206 | 5,561 | 3.2x |
  | pumice | 13,300 | 6,989 | 5.9x |

  Granite and pumice each use 2 block RAMs (RAMB36).
- **Streaming is a tie.** On sequential and one-row-at-a-time traffic all
  three move 92-97 % of the 600 MB/s bus peak in each direction.
- **Where the DDR2 controllers lead:**
  - Traffic that opens a new row on every burst across the banks: granite
    574 / 574 MB/s (write / read), pumice 580 / 581, LiteDRAM 277 / 280.
  - Random traffic on four threads: granite 545 / 563, pumice 552 / 574,
    LiteDRAM 286 / 298.
  - Four threads at once, half-burst transfers: granite 287 / 287, pumice
    289 / 289, LiteDRAM 70 / 71.
- **Granite against pumice.**
  - Granite is about half pumice's size: 7,206 LUT against 13,300.
  - The two are within a few percent on almost every cell, including the
    thread profiles and the one-bank new-row walks, where the 11-30 edition
    had them apart.
  - Pumice leads on the mixed read / write window (282 / 440 against 201 /
    201), and with one writer and one or two readers on the banks-in-turn
    walk (272 / 272 against 206 / 206; 173 / 347 against 143 / 286) and the
    sequential walk with two readers (162 / 323 against 140 / 281).
  - Granite leads nowhere by more than 2 %.
- **Per LUT, LiteDRAM wins every single-stream workload** (Figure 2). It
  loses per LUT only at four threads, and there only to granite.
- **At 100 MHz** (granite and LiteDRAM only) the picture is the same.

## What changed in this edition (2026-12-05)

**Pumice is fr38.** Five pieces of memory-controllers work have landed in
pumice since the 11-30 build:

- **MC-032:** the extra cycle FR-FCFS spent between an auto-precharge and the
  next row's ACT, flagged on 11-30 as open, is gone.
- **MC-033:** row-hit tracking.
- **BUG-007:** FR-FCFS brought level with granite's BANK_PICK scheduler.
- **MC-035:** page mode 0 closes the row on a drain.
- **ISSUE-012:** a demand PRE no longer closes a row that still has a
  same-row command waiting.

MC-034's per-bank CAM store was built but is off. The controller is 13,300
LUT, 167 fewer than the 11-30 build.

| workload (write / read MB/s) | pumice 11-30 | pumice fr38 | granite |
|------------------------------------------|-------------|-------------|-------------|
| new row every burst, one bank, 8-beat | 328 / 353 | 334 / 389 | 333 / 390 |
| new row every burst, one bank, 16-beat, banks interleaved by address (`bank_interleave` preset) | 476 / 571 (fr37) | 577 / 576 | 436 / 436 |
| 1 writer + 1 reader, new row every burst, one bank | 124 / 124 | 176 / 176 | 176 / 176 |
| 1 writer + 2 readers, new row every burst, one bank | 92 / 184 | 120 / 239 | 121 / 243 |
| random, 4 threads | 535 / 555 | 552 / 574 | 545 / 563 |
| reads and writes mixed, 4 threads | 530 / 280 | 282 / 440 | 201 / 201 |

: Pumice at 75 MHz, shipped defaults, 11-30 against fr38 (the `bank_interleave` row is that preset, not `defaults`)

**The mixed window turned around.** 11-30 pumice ran long write batches and
starved its reads (530 / 280). fr38 favours reads (282 / 440). The change
came with fr36 (BUG-007's FR-FCFS knobs) and has held since. All three fr38
runs landed within 1 MB/s.

**One run size for all three.** The 11-30 pumice tables came from a run at
`--txn-scale 1000`, while granite and LiteDRAM ran at 4000. Run size moves the
thread cells: the same 11-30 bitstream at 4000 held 287 / 287 on four threads,
not the 212 / 237 published. That gap between granite and pumice was
the run size, not the controllers. This edition runs every pumice profile at
4000.

**Every reader checked (memory-controllers ISSUE-013).**

- Before 2026-12-05 the host judged a multi-reader cell on reader 0 alone.
  This covers `windows`, `half_threads`, `half_burst8`, `concurrent` and
  `multigen`.
- In `multigen`'s two column-major cells it also placed the second reader over
  the writer's region.
- The host now checks every reader and keeps every region inside the device.
  Pumice's eight profiles were run with it.
- For LiteDRAM and granite, `multigen` was re-run on their original bitstreams
  at both clocks, with every reader clean.
  - Every re-run cell came within 0.1 % of the original, apart from one granite
    100 MHz `open_page` cell, within 0.7 %.
  - So the misplaced region never moved a published bandwidth.
- LiteDRAM's and granite's other multi-reader profiles were not re-run. Their
  data was checked on reader 0 only.

## The 11-30 edition: memory-controllers MC-031

The section below is the 11-30 edition's account of MC-031, kept as the
record. Its pumice numbers come from a `--txn-scale 1000` run (see above).

Granite had two measured improvements that pumice did not.

1. **A 16-entry request pool per direction** (MC-015; granite's default since
   2026-11-16). Pumice had 8. With 8, a write slot turns around in nine
   cycles, so writes top out at 8/9 of reads on bank-parallel traffic, and four
   threads cannot keep their rows open.
2. **Its own precharge time after an auto-precharge** (`TIMINGS_RP_AP`,
   MC-020). Pumice reused the shared tRP.

Pumice was at 8 for a reason: its FR-FCFS scheduler compares the whole pool
in one cycle, and at 16 entries the first 75 MHz build missed timing by
1.49 ns. The scheduler was restructured:

- the pre-pick's close-on-drain hint was removed (the fire stage makes the
  same decision on live state);
- the winner's fields are taken straight off the one-hot select instead of
  through an encoded slot and a mux.

The 16-entry build then met timing at +0.092 ns with the 0.2 ns uncertainty
budgeted. On the board, against the 8-entry pumice of 11-29:

| workload | 8 entries | 16 entries |
|------------------------------------------|-------------|-------------|
| new row every burst, banks in turn, 8-beat | 513 / 576 | 576 / 576 |
| 4 threads, half-burst transfers | 147 / 185 | 212 / 237 |
| reads and writes mixed, 4 threads | 188 / 230 | 530 / 280 |
| random, 4 threads | 474 / 529 | 535 / 555 |
| 1 writer + 2 readers, banks in turn | 139 / 278 | 171 / 341 |
| 1 writer + 1 reader, banks in turn | 266 / 266 | 250 / 250 |

: Pumice at 75 MHz, shipped defaults, 8 against 16 entries: write MB/s / read MB/s

The cost is area: the controller goes from 9,508 to 13,467 LUT, almost all
of it in the scheduler. One cell lost 6 %, the last row above.

`TIMINGS_RP_AP` is in pumice now, but it does not move pumice's own
numbers: the FR-FCFS core still spends one cycle more than the floor between
an auto-precharge and the next row's ACT. The same RTL with granite's
scheduler reaches the floor, so the cycle is in the FR-FCFS pick pipeline.
That is why pumice's one-bank new-row reads (353 MB/s) trailed granite's (390).
It was open in MC-031; MC-032 closed it, and fr38 reads 389.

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
| LiteDRAM | 75 MHz | `litedram_char.bit` (the 75 MHz build of the 2026-10-29 sweep; it reports `clk_hz=75000000`) | LiteX, unchanged since | met |
| LiteDRAM | 100 MHz | `litedram_char_100mhz_2026-10-31.bit` (hx100) | LiteX, unchanged since | +0.182 ns |
| granite FPGA SKU | 75 MHz | `ddr2_char_granite_sku75_head_2026-11-29.bit` | HEAD fad5017cd | +0.672 ns, 0 failing |
| granite FPGA SKU | 100 MHz | `ddr2_char_granite_sku100_bug005_2026-11-29.bit` | 9fd6fe3e7 (RTL equal to HEAD) | +0.261 ns, 0 failing |
| pumice FPGA SKU | 75 MHz | `ddr2_char_pumice_sku75_fr38_2026-12-05.bit` (fr38) | 4d72b3cf0 (memory-controllers ISSUE-010..013) | +0.037 ns, 0 failing |

: The builds measured. Setup slack is the worst setup path's margin after
  routing; positive means timing is met.

- **Harness and host.** One harness, `char_engine_block` (4 writers + 4
  readers), and one host program (`pumice_char` profiles). DDR2-300 x16, BL4,
  DFI 1:2. The controller clock is read from the bitstream (`BUILD_CLK_HZ`).
- **LiteDRAM's CSVs** are its 10-29 (75 MHz) and 10-31 (100 MHz) sweeps,
  with `multigen` re-run on 2026-12-05 on the same bitstreams.
  - The controller and its bitstreams have not changed since.
  - The scenario set of every profile is identical to today's, checked
    profile by profile.
- **Granite** was run on 2026-11-29 at both clocks, with `multigen` re-run
  on 2026-12-05 on the same bitstreams. **Pumice** (fr38) was run on
  2026-12-05: eight profiles, with `windows` run three times.
- **One run size.** All three run at `--txn-scale 4000` (32,000 transactions
  per cell), as every granite pass since 11-09.
- **One host.** The host is the ISSUE-013 one: a cell is ok only if every
  reader it launched is clean. It also keeps every region inside the device.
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
| LUT | about 2,260 | 7,206 | 7,399 | 13,300 |
| of which LUTRAM | 235 | 414 | 414 | 532 |
| FF | about 1,580 | 5,561 | 5,561 | 6,989 |
| RAMB36 / RAMB18 | 3 at most / 1 | 2 / 0 | 2 / 0 | 2 / 0 |
| DSP | 0 | 0 | 0 | 0 |
| LUT as a multiple of LiteDRAM's | 1.0x | 3.2x | 3.3x | 5.9x |
| LUT in the controller core / in its CSR block | one flat module | 6,895 / 322 | 7,085 / 324 | 12,956 / 348 |

: Controller-only area: one column per build, one resource per row

### Figure 1: Controller area at 75 MHz

![Controller area at 75 MHz: whole-controller LUT and FF (left), and granite's and pumice's LUT by block (right)](plots/three_way_2026-12-05/fig1_area.png)

- **LiteDRAM is an upper bound**, measured the same way as on 11-09.
  - `litedram_core` is 4,400 LUT / 3,356 FF. Subtract the `VexRiscv` CPU
    subtree (1,933 / 1,278) and the `a7ddrphy` cells (208 / 496).
  - What remains still holds the SoC glue: Wishbone, the CSR bus and the
    UART.
  - Of its 13 RAMB36 / 9 RAMB18, the CPU, the BIOS ROM and its SRAM take all
    but 3 / 1.
  - Its checkpoint is the 100 MHz build. LiteDRAM's controller is the same
    netlist at 75.
- **granite** is measured as built on 11-29. The memory-controllers ISSUE-010
  timer guard (2026-12-05, +279 LUT out of context) is not in the bitstreams
  measured here.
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
- **pumice, 75 MHz** (fr38), with the 11-30 build in brackets:
  - Scheduler plane 8,193 (9,152) LUT.
    - The FR-FCFS arbiter is 5,979 (6,705), with its row lane 1,291 (1,246)
      inside it.
    - Then the bank timers 1,317 (1,771), the page policy 338 (311), the
      refresh controller 210 (94), the global timers 171 (174) and the
      row-hit tracker 82 (new, MC-033).
  - Storage plane 2,906 (2,027): the read CAM 1,244 and the write CAM 1,662,
    which holds one RAMB36.
  - AXI plane 1,268, of which the return ring is 412, holding the second
    RAMB36.
  - DFI plane 480; init plane 128; CSR block 348 (429).
  - Against 11-30 the scheduler is 959 LUT smaller and the storage plane 879
    larger. The CSR block lost 81 LUT.
- **Granite's two pumice-relevant costs** since the 11-09 area record:
  the 16-entry pools (MC-015: +913 LUT, +667 FF) and the row lane (MC-014,
  finished in MC-028), 342-368 LUT. The same 16 entries cost pumice about
  4,000 LUT (11-30), because its scheduler selects across the whole pool where
  granite's picks among eight per-bank heads.

### Figure 2: Read bandwidth per 1,000 controller LUT, 75 MHz

![Read bandwidth per 1,000 controller LUT at 75 MHz, on four workloads](plots/three_way_2026-12-05/fig2_read_per_lut_75mhz.png)

Figure 2 divides a read figure from the performance section by the
controller's LUT count in thousands: the bandwidth each LUT buys.

- On every single-stream workload LiteDRAM's small controller buys the most
  per LUT.
- Only at four threads does a DDR2 controller's bandwidth outgrow its area:
  granite 40 MB/s per 1,000 LUT, against LiteDRAM's 31 and pumice's 22.

## Performance, 75 MHz

### Figure 3: Write and read bandwidth on eight workloads, 75 MHz

![Write and read MB/s on eight workloads at 75 MHz, shipped defaults](plots/three_way_2026-12-05/fig3_headline_75mhz.png)

| workload (profile / scenario) | LiteDRAM | granite | pumice |
|------------------------------------|-------------|-------------|-------------|
| sequential, 8-beat bursts (`every` / `incremental_bl8`) | 554 / 564 (48) | 580 / 580 (51) | 580 / 581 (51) |
| one row at a time, 8-beat (`every` / `row_major_bl8`) | 569 / 580 (48) | 580 / 583 (51) | 580 / 583 (51) |
| new row every burst, one bank, 8-beat (`every` / `col_major_bl8`) | 304 / 386 (53) | 333 / 390 (96) | 334 / 389 (96) |
| new row every burst, banks in turn, 4-beat (`every` / `col_major_interleaved_bl4`) | 180 / 184 (52) | 572 / 569 (51) | 580 / 580 (48) |
| new row every burst, banks in turn, 8-beat (`every` / `col_major_interleaved_bl8`) | 277 / 280 (86) | 574 / 574 (55) | 580 / 581 (51) |
| random, 4 threads (`windows` / `random_bl8`) | 286 / 298 (64) | 545 / 563 (95) | 552 / 574 (51) |
| two rows of one bank in turn, 4 threads (`windows` / `row_thrash_bl8`) | 271 / 278 (92) | 574 / 574 (54) | 580 / 581 (51) |
| reads and writes mixed, 4 threads (`windows` / `mixed_bl8`), all three runs | 119 / 119 | 201 / 201 | 282 / 440 |
| 4 threads, half-burst transfers (`half_threads` / `half_pair_thr4`) | 70 / 71 (25) | 287 / 287 (50) | 289 / 289 (48) |
| 1 writer + 1 reader at once, sequential (`concurrent` / `incremental_bl8`) | 124 / 124 | 276 / 276 | 282 / 282 |
| 1 writer + 1 reader at once, new row every burst (`concurrent` / `col_major_bl8`) | 124 / 124 | 176 / 176 | 176 / 176 |
| 1 writer + 2 readers at once, one row at a time (`multigen` / `row_major_bl8`) | 106 / 211 | 187 / 375 | 187 / 373 |

: Headline cells at 75 MHz, shipped defaults. Each cell is write MB/s /
  read MB/s (peak 600 each way). The number in brackets is the average read
  latency: controller cycles from a read request to its first data beat.

### Figure 4: Granite and pumice as a multiple of LiteDRAM, per profile, 75 MHz

![Granite's and pumice's write and read as a multiple of LiteDRAM, per profile, 75 MHz](plots/three_way_2026-12-05/fig4_profiles_75mhz.png)

| profile | scenarios | granite write | granite read | pumice write | pumice read |
|------------------|-----------|-------------|-------------|-------------|-------------|
| every | 17 | 1.24x | 1.20x | 1.24x | 1.21x |
| windows | 3 | 1.90x | 1.87x | 2.14x | 2.46x |
| half_threads | 16 | 3.52x | 3.40x | 3.54x | 3.42x |
| half_burst | 4 | 1.09x | 1.01x | 1.09x | 1.01x |
| half_burst8 | 4 | 3.59x | 3.88x | 3.61x | 3.86x |
| half_gap | 8 | 1.02x | 1.00x | 1.02x | 1.00x |
| concurrent | 4 | 1.80x | 1.80x | 1.94x | 1.94x |
| multigen | 4 | 1.57x | 1.57x | 1.70x | 1.70x |

: Each profile summarised as one multiple of LiteDRAM per direction, 75 MHz.
  For every scenario of the profile, granite's (or pumice's) MB/s is divided
  by LiteDRAM's in the same direction. The cell is the geometric mean of
  those multiples, so 1.24x means 24 % more than LiteDRAM, typically, over
  the profile. The per-scenario figures behind each cell are in the
  per-profile tables at the end.

### Figure 5: The thread sweep, 75 MHz

![The thread sweep: half_pair write and read MB/s on 1 to 8 threads, 75 MHz](plots/three_way_2026-12-05/fig5_threads_75mhz.png)

How to read it:

- **Streaming is a tie at the bus.** All three move 92-97 % of peak on
  sequential and one-row-at-a-time walks. LiteDRAM's read latency is the
  lowest: 48 cycles, against 50-51. No scheduler can beat the bus there.
- **Bank-interleaved and random traffic is where the DDR2 controllers earn
  their area.**
  - With 4- and 8-beat bursts, LiteDRAM serves the banks-in-turn walk at
    31-47 % of peak. Granite serves it at 95-96 % both ways and pumice at
    97 %.
  - On the random window, granite reads 1.9x LiteDRAM and pumice 1.9x.
- **Threads (Figure 5).** With one thread, granite and pumice reach the
  half-burst ceiling of about 290 MB/s; LiteDRAM writes 243 and reads 286.
  From two threads on:
  - LiteDRAM's in-order per-bank machines fall to 71 MB/s.
  - Granite holds 287 in both directions and pumice 289.
  - The 11-30 edition had pumice at 212 / 237. That was its smaller run
    (`--txn-scale 1000`), not the controller; see "What changed in this
    edition".
- **The mixed window is pumice's best cell against granite:** 282 / 440
  against 201 / 201. Pumice's 16-entry window holds both directions and now
  favours the readers. All three runs landed within 1 MB/s on pumice and
  identically on granite.
- **The one-bank new-row walks are now level:**
  - Single stream: pumice 334 / 389, granite 333 / 390.
  - Concurrent: 176 / 176 each.
  - Pumice's extra cycle per row is gone (MC-032).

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

![Granite's write and read as a multiple of LiteDRAM, per profile, 100 MHz](plots/three_way_2026-12-05/fig6_profiles_100mhz.png)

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

## memory-controllers BUG-006, found by this comparison

Pumice built at HEAD on 11-29 stopped for good at `half_threads` / `defaults` /
`half_pair_thr4`: both engines never finished, and every later cell failed
until the next program and init. Bisected on the board (one cell, fresh init):
the 11-27 bitstream passes, the 11-28 MC-028 and 11-29 HEAD bitstreams hang.
The mechanism: since MC-028 the row lane fires only beside a main-lane column,
and pumice's FR-FCFS core kept a lane command held through a pending refresh,
which issues no columns -- while the held command kept the refresh from ever
becoming safe. The fix drops the hold on a pending refresh or ZQCS (one term
in `mc_cmd_arb_frfcfs`'s `w2_core_ok`, as granite's core already did). The
record: `vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/bug/closed/BUG-006.md`.

## Reproduce

```bash
cd ddr2-characterization/char_results
python3 compare_three_way.py sweep75 2026-10-29 sku75head 2026-11-29 sku75fr38s4k 2026-12-05
python3 compare_three_way.py hx100 2026-10-31 sku100head 2026-11-29 - -
python3 plot_three_way.py      # the six figures, into plots/three_way_2026-12-05/
```

The 8-entry pumice run of 11-29 stays in `csv/` as `char_pumice_sku75bug006_*`;
`compare_three_way.py sweep75 2026-10-29 sku75head 2026-11-29 sku75bug006
2026-11-29` reproduces the first edition of this page, and `sku75mc031
2026-11-30` in place of the fr38 pair the second. Both take this edition's
`multigen` re-runs: `RETAKES` in `compare_three_way.py` substitutes them
(`char_litedram_sweep75r13_*`, `char_litedram_hx100r13_*`,
`char_granite_sku75headr13_*`, `char_granite_sku100headr13_*`).

Area: `report_utilization -hierarchical -hierarchical_depth 10` on each
build's routed checkpoint (`fpga/build/vivado_project/ddr2_char.runs/impl_1/
*_routed.dcp` after `make bitstream`; the checkpoints are not committed; rebuild
from the commit in the builds table to regenerate one). The figures above
are the record.

PDF: `docs/LiteDRAM_granite_pumice_Comparison_2026-12-05.pdf`, built by
`docs/generate_compare_pdf.sh` (the house pipeline, the guide's fonts and title
header; its index and style file are in `docs/compare_three_way/`). The CSVs
are in `csv/` beside this file.

## Per-profile tables, 75 MHz

How to read these tables. Each row is one scenario (one address pattern) of the profile. The first columns are write / read MB/s with each controller's shipped configuration (granite and pumice `defaults`; LiteDRAM has one configuration). The last columns are granite's and pumice's write / read divided by LiteDRAM's for the same scenario: 2.00 / 1.50 means twice LiteDRAM's write bandwidth and 1.5 times its read bandwidth; below 1.00 means slower than LiteDRAM.

### 75 MHz, every  (17 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| incremental_bl4 | 554 / 564 | 580 / 580 | 580 / 581 | 1.05 / 1.03 | 1.05 / 1.03 |
| incremental_bl8 | 554 / 564 | 580 / 580 | 580 / 581 | 1.05 / 1.03 | 1.05 / 1.03 |
| incremental_bl16 | 554 / 564 | 580 / 580 | 580 / 581 | 1.05 / 1.03 | 1.05 / 1.03 |
| row_major_bl4 | 569 / 579 | 580 / 582 | 580 / 582 | 1.02 / 1.01 | 1.02 / 1.01 |
| row_major_bl8 | 569 / 580 | 580 / 583 | 580 / 583 | 1.02 / 1.01 | 1.02 / 1.01 |
| row_major_bl16 | 569 / 580 | 580 / 583 | 580 / 583 | 1.02 / 1.01 | 1.02 / 1.01 |
| col_major_bl4 | 208 / 290 | 234 / 291 | 234 / 291 | 1.13 / 1.01 | 1.13 / 1.01 |
| col_major_bl8 | 304 / 386 | 333 / 390 | 334 / 389 | 1.10 / 1.01 | 1.10 / 1.01 |
| col_major_bl16 | 396 / 464 | 427 / 468 | 424 / 467 | 1.08 / 1.01 | 1.07 / 1.01 |
| col_major_interleaved_bl4 | 180 / 184 | 572 / 569 | 580 / 580 | 3.17 / 3.09 | 3.22 / 3.15 |
| col_major_interleaved_bl8 | 277 / 280 | 574 / 574 | 580 / 581 | 2.07 / 2.05 | 2.09 / 2.08 |
| col_major_interleaved_bl16 | 377 / 380 | 579 / 578 | 580 / 582 | 1.54 / 1.52 | 1.54 / 1.53 |
| col_major_bl8_multiid | 304 / 386 | 333 / 390 | 334 / 389 | 1.10 / 1.01 | 1.10 / 1.01 |
| col_major_bl8_gap | 282 / 300 | 282 / 300 | 282 / 300 | 1.00 / 1.00 | 1.00 / 1.00 |
| incremental_bl8_multiid | 554 / 564 | 580 / 580 | 580 / 581 | 1.05 / 1.03 | 1.05 / 1.03 |
| row_major_bl8_multiid | 569 / 579 | 580 / 583 | 580 / 583 | 1.02 / 1.01 | 1.02 / 1.01 |
| col_major_interleaved_bl8_multiid | 277 / 280 | 574 / 574 | 580 / 581 | 2.07 / 2.05 | 2.09 / 2.08 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.24x, read 1.20x; pumice write 1.24x, read 1.21x

### 75 MHz, windows  (3 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| mixed_bl8 | 119 / 119 | 201 / 201 | 282 / 440 | 1.69 / 1.69 | 2.38 / 3.70 |
| row_thrash_bl8 | 271 / 278 | 574 / 574 | 580 / 581 | 2.12 / 2.06 | 2.14 / 2.09 |
| random_bl8 | 286 / 298 | 545 / 563 | 552 / 574 | 1.90 / 1.89 | 1.93 / 1.93 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.90x, read 1.87x; pumice write 2.14x, read 2.46x

### 75 MHz, half_threads  (16 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair_thr1 | 243 / 286 | 290 / 290 | 290 / 290 | 1.19 / 1.01 | 1.19 / 1.02 |
| half_pair_thr2 | 71 / 72 | 289 / 289 | 289 / 290 | 4.08 / 4.01 | 4.10 / 4.03 |
| half_pair_thr3 | 70 / 71 | 288 / 288 | 289 / 290 | 4.10 / 4.03 | 4.12 / 4.05 |
| half_pair_thr4 | 70 / 71 | 287 / 287 | 289 / 289 | 4.12 / 4.04 | 4.15 / 4.07 |
| half_pair_thr5 | 70 / 71 | 287 / 287 | 289 / 289 | 4.12 / 4.04 | 4.15 / 4.07 |
| half_pair_thr6 | 70 / 71 | 287 / 287 | 289 / 289 | 4.12 / 4.04 | 4.15 / 4.07 |
| half_pair_thr7 | 70 / 71 | 287 / 287 | 289 / 289 | 4.12 / 4.04 | 4.15 / 4.07 |
| half_pair_thr8 | 70 / 71 | 287 / 287 | 289 / 289 | 4.12 / 4.04 | 4.15 / 4.07 |
| half_oct_thr1 | 243 / 286 | 290 / 290 | 290 / 291 | 1.19 / 1.01 | 1.19 / 1.02 |
| half_oct_thr2 | 71 / 72 | 289 / 289 | 290 / 290 | 4.08 / 4.01 | 4.10 / 4.03 |
| half_oct_thr3 | 70 / 71 | 288 / 288 | 289 / 290 | 4.10 / 4.03 | 4.12 / 4.05 |
| half_oct_thr4 | 70 / 71 | 287 / 287 | 289 / 289 | 4.12 / 4.04 | 4.15 / 4.07 |
| half_oct_thr5 | 70 / 71 | 287 / 287 | 289 / 289 | 4.12 / 4.04 | 4.15 / 4.07 |
| half_oct_thr6 | 70 / 71 | 287 / 287 | 289 / 289 | 4.12 / 4.04 | 4.15 / 4.07 |
| half_oct_thr7 | 70 / 71 | 287 / 287 | 289 / 289 | 4.12 / 4.04 | 4.15 / 4.07 |
| half_oct_thr8 | 70 / 71 | 287 / 287 | 289 / 289 | 4.12 / 4.04 | 4.15 / 4.07 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 3.52x, read 3.40x; pumice write 3.54x, read 3.42x

### 75 MHz, half_burst  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair | 243 / 286 | 290 / 290 | 290 / 291 | 1.19 / 1.02 | 1.19 / 1.02 |
| half_oct | 243 / 286 | 290 / 290 | 290 / 290 | 1.19 / 1.01 | 1.19 / 1.02 |
| half_pair_sweep | 55 / 67 | 55 / 67 | 55 / 67 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_oct_sweep | 55 / 67 | 55 / 67 | 55 / 67 | 1.00 / 1.00 | 1.00 / 1.00 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.09x, read 1.01x; pumice write 1.09x, read 1.01x

### 75 MHz, half_burst8  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair | 70 / 71 | 287 / 287 | 289 / 289 | 4.12 / 4.04 | 4.15 / 4.07 |
| half_oct | 70 / 71 | 287 / 287 | 289 / 289 | 4.12 / 4.04 | 4.15 / 4.07 |
| half_pair_sweep | 70 / 71 | 218 / 264 | 218 / 259 | 3.13 / 3.72 | 3.13 / 3.65 |
| half_oct_sweep | 70 / 71 | 218 / 264 | 218 / 260 | 3.13 / 3.72 | 3.13 / 3.66 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 3.59x, read 3.88x; pumice write 3.61x, read 3.86x

### 75 MHz, half_gap  (8 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair_gap0 | 242 / 280 | 283 / 282 | 283 / 281 | 1.17 / 1.01 | 1.17 / 1.00 |
| half_pair_gap1 | 99 / 148 | 99 / 148 | 99 / 148 | 1.01 / 1.00 | 1.01 / 1.00 |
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
| incremental_bl8 | 124 / 124 | 276 / 276 | 282 / 282 | 2.23 / 2.23 | 2.28 / 2.28 |
| row_major_bl8 | 143 / 143 | 278 / 278 | 283 / 283 | 1.95 / 1.95 | 1.98 / 1.98 |
| col_major_bl8 | 124 / 124 | 176 / 176 | 176 / 176 | 1.42 / 1.42 | 1.42 / 1.42 |
| col_major_interleaved_bl8 | 123 / 123 | 206 / 206 | 272 / 272 | 1.68 / 1.68 | 2.22 / 2.22 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.80x, read 1.80x; pumice write 1.94x, read 1.94x

### 75 MHz, multigen  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| incremental_bl8 | 93 / 186 | 140 / 281 | 162 / 323 | 1.51 / 1.51 | 1.74 / 1.74 |
| row_major_bl8 | 106 / 211 | 187 / 375 | 187 / 373 | 1.78 / 1.78 | 1.77 / 1.77 |
| col_major_bl8 | 94 / 187 | 121 / 243 | 120 / 239 | 1.29 / 1.29 | 1.28 / 1.28 |
| col_major_interleaved_bl8 | 82 / 164 | 143 / 286 | 173 / 347 | 1.74 / 1.74 | 2.11 / 2.11 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.57x, read 1.57x; pumice write 1.70x, read 1.70x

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
| incremental_bl8 | 126 / 252 | 187 / 375 | 1.49 / 1.49 |
| row_major_bl8 | 142 / 284 | 251 / 503 | 1.77 / 1.77 |
| col_major_bl8 | 126 / 252 | 163 / 325 | 1.29 / 1.29 |
| col_major_interleaved_bl8 | 110 / 220 | 191 / 382 | 1.73 / 1.73 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.56x, read 1.56x
