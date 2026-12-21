# LiteDRAM vs granite vs pumice on the Nexys A7: performance and area (2026-12-20)

The Micro Architect asked, on 2026-11-29, for a current performance comparison of
LiteDRAM, granite and pumice that also compares area. This page is that
comparison:

- all three controllers measured on the board;
- at one clock;
- through one harness and one host program;
- with controller-only area from the routed checkpoints.

This is the sixth edition.

- **2026-11-29:** first published.
- **2026-11-30:** pumice re-measured after memory-controllers MC-031.
- **2026-12-05:** pumice re-measured as fr38; every reader of a multi-reader
  cell checked (memory-controllers ISSUE-013); one run size for all three.
- **2026-12-17:** granite and pumice both re-measured on the record store and
  the BANK_PICK scheduler (c0d1128fd), area re-measured.
- **2026-12-18:**
  - Granite and pumice are re-measured, built from one commit (b1a0f1b84),
    with the two write-starvation changes of memory-controllers ISSUE-025:
    `SCHED_DIR_STARVE` resets to 128, and BUG-020 lets a starved direction
    whose next command is a precharge or activate take the bus.
  - The area is re-measured from the two new routed checkpoints.
  - The 100 MHz section is carried over unchanged from 2026-12-05 and is
    **not re-measured**: its granite is the FIFO-store granite of 11-29.
  - **Later the same day, granite was rebuilt on the per-bank FIFO store and
    measured again** (959490acf, `sku75gfifo`). The Micro Architect reverted
    memory-controllers MC-045 on granite: on the record store granite had
    grown to pumice's size for no gain. In this page granite means that
    FIFO-store build. The exception is the ISSUE-025 section, which describes
    the record-store granite (`sku75b20`) measured earlier in the day.
    Pumice is unchanged: it still runs the record store.
- **2026-12-20 (this edition):** granite re-measured at 75 and 100 MHz with two changes, both
  priced in the Ramulator2 model and the simulation proxy before the board:
  - the close-page sibling hold (e6eec497f): an auto-precharge is withheld
    while the next entry in the bank queue, or the other direction's front
    entry, wants the same row;
  - the read-priority direction register set per cell by the host
    (`cell_tuning.py`, d553caf7a and 11db54463), on the 14 cells where it
    measured faster; the register still resets to the symmetric one.

  Pumice is not re-measured. Its RTL has not changed since b1a0f1b84, and
  the shared fix of 959490acf (BUG-010) leaves it identical: the simulation
  proxy returns the same 285 cells, in every column, at b1a0f1b84 and at
  this edition's commit.

LiteDRAM's figures are its earlier runs (with the 2026-12-05 `multigen`
re-runs). LiteDRAM has not changed.

## Abbreviations

| Abbreviation | Meaning |
|------------------|------------------------------------------------------------|
| ACT | DRAM Activate command: opens a row in a bank |
| ASAP7 | The 7 nm predictive process design kit (Arizona State University and ARM); RVT TT = regular threshold voltage cells, typical corner |
| AR / R | The AXI read-address and read-data channels |
| AXI | ARM AMBA Advanced eXtensible Interface, the bus the harness drives |
| BANK_PICK | The shared scheduler: picks among the banks' head requests each cycle |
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
| GE | Gate equivalent: cell area divided by the area of the ASAP7 two-input NAND (NAND2xp33, 0.0583 um^2) |
| ID | AXI transaction identifier (responses with one ID return in order) |
| LPDDR2 | Low-power DDR2 SDRAM (compiled out of both board builds) |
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
| um^2 | Square micrometres (cell area) |
| UART | Universal asynchronous receiver-transmitter: the host link |
| ZQCS | Short ZQ calibration: periodic output-driver impedance recalibration (LPDDR2, DDR3) |

: Abbreviations

**Build tags.** A run tag names the bitstream and the run.

- `sku75` and `sku100` are the 75 MHz and 100 MHz SKU builds.
- `gfifo` is this edition's granite: back on the per-bank FIFO store,
  from 959490acf, 2026-12-18.
- `b20` is this edition's pumice and the record-store granite of the
  ISSUE-025 section: both from b1a0f1b84, 2026-12-18 (memory-controllers
  BUG-020).
- `fin` is the 12-17 edition's build (c0d1128fd); `fin2` is the same
  bitstreams on a second programming.
- `iss018` is the build of 2026-12-16 (memory-controllers ISSUE-018).
- `head` marks a build from the branch head of its day; `fr38` is the pumice
  FR-FCFS build of 2026-12-05; `s4k` means a run at `--txn-scale 4000`.
- `r13` marks a re-run with the memory-controllers ISSUE-013 host.

## Summary

- **Integrity.** Every profile was run at 75 MHz. All three controllers
  returned 0 mismatched beats. Granite's and pumice's cells were checked on
  every reader; LiteDRAM's `multigen` cells too, its other multi-reader
  profiles on reader 0 only (memory-controllers ISSUE-013).
- **Area, controller only:**

  | controller | LUT | FF | LUT vs LiteDRAM |
  |---|---|---|---|
  | LiteDRAM | about 2,260 | about 1,580 | 1x |
  | granite (per-bank FIFO store) | 7,982 | 5,715 | 3.5x |
  | pumice (record store) | 26,836 | 10,155 | 11.9x |

  Granite and pumice each use 2 block RAMs (RAMB36). The record store is
  about three quarters of pumice (19,085 LUT). Granite on the record store
  was 26,126 LUT: the FIFO store takes it to 30 % of that.
- **Area in ASAP7** (standard cells, the core without the AXI width
  converters): granite 249k GE, 16,029 FF, 16,069 um^2; pumice 620k GE,
  38,371 FF, 37,811 um^2. Granite is 0.42x pumice. Most of the gap is not
  the scheduler: pumice's DFI clock-crossing FIFOs alone are 291k GE (see
  "Area").
- **Streaming is a tie.** On sequential and one-row-at-a-time traffic all
  three move 92-97 % of the 600 MB/s bus peak in each direction.
- **Where the DDR2 controllers lead:**
  - A new row on every burst across the banks: granite and pumice 574 / 574
    MB/s (write / read), LiteDRAM 277 / 280.
  - Random traffic on four threads: granite 545 / 563, pumice 540 / 573,
    LiteDRAM 286 / 298.
  - Four threads at once, half-burst transfers: granite 287 / 287, pumice
    288 / 288, LiteDRAM 70 / 71.
- **Writes are no longer starved under mixed load** (memory-controllers
  ISSUE-025, BUG-020). Before this edition a read stream could hold the bus
  for thousands of cycles while a write waited for a row; in simulation the
  worst write wait at a 2:1 read / write mix was 6,509 cycles and at 8:1
  25,620. It is now 528-629 cycles at every mix. The cost on the board:
  - the mixed window, where granite read 579 MB/s by running its reads in one
    block, now reads 427 (writes 265), the same as pumice (424 / 276);
  - `concurrent` and `multigen` lose 4-6 % on both controllers (more
    precharges and activates as the bus turns to the waiting writes);
  - every other cell is within 1 % of the 12-17 edition.
- **Granite against pumice** (granite on the FIFO store, pumice on the
  record store):
  - **One controller over the whole matrix.** Over all 285 cells (every
    preset) the geometric mean of granite / pumice is 0.995, against 0.711
    in the 12-18 edition: `defaults` 0.996, `open_page` 0.998,
    `bank_interleave` 0.958, `close_page` 1.000. With the shipped defaults,
    83 of 92 cells are within 1 %.
  - **Close page is fixed.** The sibling hold keeps a row open while the next
    burst in the bank queue wants it, so `close_page` went from 0.340 to
    1.000 and `bank_interleave` from 0.774 to 0.958.
  - **Granite still loses four cells**, all where several streams compete:
    - 1 writer + 2 readers, sequential and banks in turn: 140 / 281 and
      149 / 299, against pumice's 174 / 349 and 189 / 378 (0.80x, 0.79x);
    - 1 writer + 1 reader, banks in turn: 262 against 284 (0.92x);
    - the mixed window: 232 / 416 against 276 / 424 (0.93x).
  - **Granite leads by 3-8 %** on four other `concurrent` / `multigen`
    cells: 1 writer + 1 reader sequential, one row at a time and new row
    every burst, and 1 writer + 2 readers one row at a time.
  - **Granite is 0.30x pumice in LUT** and 0.42x in ASAP7 area.
- **Per LUT** (Figure 2), LiteDRAM wins on streaming, banks-in-turn and
  random traffic (124-250 read MB/s per 1,000 LUT, granite 70-73, pumice
  21-22). At four threads granite leads: 36 against LiteDRAM's 31 and
  pumice's 11.
- **Read latency is back to the FIFO store's on granite.** Sequential
  reads average 58 cycles from AR to first data (record-store granite: 182).
  Pumice keeps the record store's latency (memory-controllers ISSUE-024).
  On the cells the host runs with read priority, granite's reads get faster
  still (1 writer + 1 reader, sequential: 47 cycles, from 79). Writes pay:
  in simulation the worst write wait on those cells rises from about 340-480
  cycles to 600-2,100.
- **At 100 MHz** granite was re-measured too (285 cells, 0 mismatched):
  `close_page` 3.40x and `bank_interleave` 1.31x its 11-29 figures, every
  other preset within 1 %. Pumice does not run at 100 MHz, so the two cannot
  be compared there; granite's presets relate to each other exactly as at
  75 MHz, where it matches pumice. Timing closed with only +0.023 ns.

## What changed in this edition: the sibling hold and the per-cell direction register

**The sibling hold** (e6eec497f, `GRANITE_AP_SIBLING_HOLD`). Under a
close-page policy granite put an auto-precharge on every column. The FIFO
store exposes the front two entries of each bank queue (the Micro
Architect's option A, 2026-12-18), and the pick core already had the rule
pumice uses: withhold the auto-precharge while the entry behind the front
wants the same row, or the other direction's front entry hits it. Granite
had never turned it on. The Ramulator2 model priced it first (`close_page`
x5.06, `bank_interleave` x1.31) and the simulation proxy confirmed it (x4.99,
x1.25). It turns on logic the pick core already has: one parameter on the scheduler plane.

**The per-cell direction register** (d553caf7a, 11db54463). Granite's
read-priority register (memory-controllers MC-024) helps some cells and costs
others. In simulation it raised the mixed and concurrent cells x1.07-1.15,
lowered six `multigen` cells 2-4 %, and raised the worst write wait three- to
six-fold. The Micro Architect ruled (2026-12-20): power-up stays the most
generic setting, and each cell runs at its best. So the register still resets
to the symmetric one, and the host (`build-perf/host/cell_tuning.py`) turns on
read priority (write bursts capped at 32, a write turn forced after 512 or
1,024 starved cycles) for the cells where it measured faster.
- The simulation chose 16 cells. On the board 14 of them gained, as
  predicted. `multigen` / `col_major_bl8` (`defaults` and `open_page`) lost
  1 % on the board (120 / 240 against 121 / 243 for the 12-18 FIFO-store run,
  symmetric) and is out of the
  table. The `multigen` profile was then re-run on the same bitstream with
  the pruned table (2026-12-20, 0 mismatched): those two cells measure
  121 / 243 at the power-on setting, the other six within 0.2 % of the first
  run. This page's `multigen` figures are the re-run; the first run is kept
  as `char_granite_sku75celltune16_multigen_2026-12-20.csv`. The 100 MHz
  run (`sku100celltune`) already ran the pruned table.
- In this page's `defaults` columns that touches seven cells: the mixed
  window, the four `concurrent` cells, and `multigen` one row at a time and
  banks in turn. Every other cell is the power-on setting.
- `TEST_CELL_TUNE=0` runs every cell at the power-on register.

**Performance, all 285 cells** (every preset, 0 mismatched), granite against
pumice (`sku75b20`):

| preset | cells | granite 12-18 (`sku75gfifo`) / pumice | granite 12-20 (`sku75celltune`) / pumice | granite 12-20 mean MB/s | pumice mean MB/s |
|---|---|---|---|---|---|
| `defaults` | 92 | 0.987 | 0.996 | 570.0 | 572.0 |
| `open_page` | 92 | 0.989 | 0.998 | 571.2 | 572.0 |
| `bank_interleave` | 17 | 0.774 | 0.958 | 1,048.9 | 1,092.0 |
| `close_page` | 84 | 0.340 | 1.000 | 580.1 | 579.9 |
| all | 285 | 0.711 | 0.995 | | |

: Geometric mean, per cell, of (write + read MB/s) against pumice's same
  cell, 75 MHz. MB/s here is write plus read.

**Defaults cells that moved more than 1 %** against the 12-18 edition:

| workload (write / read MB/s) | granite 12-18 | granite 12-20 | pumice | 12-20 setting |
|------------------------------------------|-------------|-------------|-------------|------|
| reads and writes mixed, 4 threads (`windows` / `mixed_bl8`) | 201 / 201 | 232 / 416 | 276 / 424 | read priority |
| 1 writer + 1 reader, sequential (`concurrent` / `incremental_bl8`) | 277 / 277 | 286 / 286 | 269 / 269 | read priority |
| 1 writer + 1 reader, one row at a time (`concurrent` / `row_major_bl8`) | 278 / 278 | 287 / 287 | 267 / 267 | read priority |
| 1 writer + 1 reader, banks in turn (`concurrent` / `col_major_interleaved_bl8`) | 204 / 204 | 262 / 262 | 284 / 284 | read priority |
| 1 writer + 2 readers, one row at a time (`multigen` / `row_major_bl8`) | 187 / 375 | 190 / 380 | 181 / 362 | read priority |
| 1 writer + 2 readers, banks in turn (`multigen` / `col_major_interleaved_bl8`) | 143 / 286 | 149 / 299 | 189 / 378 | read priority |
| 1 thread, half-burst, no gap (`half_gap` / `half_pair_gap0`) | 288 / 286 | 283 / 281 | 283 / 279 | power-on |

: 75 MHz, shipped defaults; the last column is the direction register the
  host ran the cell with.

`half_pair_gap0` is the one defaults cell that fell, by 1.7 %. It ran the
power-on settings and does not move in simulation; it now reads as pumice
and the record-store granite did (283 / 279, 283 / 280). Why it moved is
not yet known; a second board programming would show whether the 12-18 or
the 12-20 figure is the cell's usual one.

**What did not move.** On the other presets' half-burst and streaming cells,
granite is within 0.1 % of the 12-18 edition. The sibling hold changes
nothing outside a closing page, and the direction register nothing outside
the cells named.

## What changed in the 12-18 edition: granite back on the per-bank FIFO store

**Why.** The 12-17 and morning 12-18 editions measured granite on the record
store (memory-controllers MC-045, 2026-12-15). Its controller had grown from
7,206 to 26,126 LUT, within 3 % of pumice, and every profile matched
pumice's to 0.03x. A budget product the size of the performance product
gains nothing from being separate. The Micro Architect reverted MC-045 on
granite. Granite now runs the per-bank FIFO store again: one queue per bank
per direction, the scheduler picking among the queue fronts (BANK_PICK on
the head records). The shared fixes made since 12-15 are kept.

**What else changed.** Undoing MC-045 exposed memory-controllers BUG-010 in the old
path again: an AXI transfer that starts partway into a DRAM burst issued a
column that was not burst-aligned. It is now fixed there:
- the burst chopper realigns after the first sub-command;
- the intakes carry the beat offset;
- the write splitter pads the start of the burst.

The board geometry, one AXI beat per DRAM burst, never shows the bug, and
the fix leaves its framing unchanged.

**Area.**

| | granite, record store (`sku75b20`) | granite, FIFO store (`sku75gfifo`) | pumice (`sku75b20`) |
|---|---|---|---|
| Vivado, controller LUT / FF | 26,126 / 9,079 | 7,947 / 5,715 | 26,836 / 10,155 |
| Vivado, the whole board design, LUT | 58,435 (92.2 %) | 40,229 (63.5 %) | 53,342 (84.1 %) |
| ASAP7, core GE / FF | 347k / 17,379 | 249k / 16,029 | 620k / 38,371 |
| ASAP7, core area | 21,902 um^2 | 16,069 um^2 | 37,811 um^2 |
| setup slack at 75 MHz (0.2 ns uncertainty) | +0.141 ns | +0.611 ns | +0.068 ns |

: Granite before and after the revert, against pumice. The ASAP7 method is
  under "Area".

**Performance, all 285 cells** (every preset, 0 mismatched), granite against
pumice:

| preset | cells | granite, FIFO store / pumice | granite, record store / pumice | granite FIFO mean MB/s | pumice mean MB/s |
|---|---|---|---|---|---|
| `defaults` | 92 | 0.987 | 1.000 | 565.5 | 572.0 |
| `open_page` | 92 | 0.989 | 1.000 | 566.8 | 572.0 |
| `bank_interleave` | 17 | 0.774 | 1.000 | 842.9 | 1,092.0 |
| `close_page` | 84 | 0.340 | 1.000 | 196.4 | 579.9 |
| all | 285 | 0.711 | 1.000 | | |

: Geometric mean, per cell, of (write + read MB/s) against pumice's same
  cell, 75 MHz. MB/s here is write plus read.

The simulation proxy (285 cells) predicted the same multiples to the third
decimal: 0.988, 0.989, 0.772, 0.339. Against the 12-15 FIFO-store build the
proxy is identical (geomean 1.0000).

The worst cells are the `close_page` one-row-at-a-time streams: 138 against
1,158 MB/s, 0.12x. Under close-page every burst ends with an auto-precharge.
The record store finds the next burst for the same row and holds the row
open; the FIFO store sees only the front of each bank queue and cannot.
The Micro Architect's next step is to expose the rows of the front two
entries of each queue and allow only those two to issue.

**Defaults cells that moved more than 1 %**, against the record-store
granite of the morning:

| workload (write / read MB/s) | granite, record store | granite, FIFO store | pumice |
|------------------------------------------|-------------|-------------|-------------|
| reads and writes mixed, 4 threads (`windows` / `mixed_bl8`) | 265 / 427 | 201 / 201 | 276 / 424 |
| random, 4 threads (`windows` / `random_bl8`) | 540 / 573 | 545 / 563 | 540 / 573 |
| 1 writer + 1 reader, sequential (`concurrent` / `incremental_bl8`) | 269 / 269 | 277 / 277 | 269 / 269 |
| 1 writer + 1 reader, one row at a time (`concurrent` / `row_major_bl8`) | 267 / 267 | 278 / 278 | 267 / 267 |
| 1 writer + 1 reader, new row every burst (`concurrent` / `col_major_bl8`) | 170 / 170 | 176 / 176 | 170 / 170 |
| 1 writer + 1 reader, banks in turn (`concurrent` / `col_major_interleaved_bl8`) | 284 / 284 | 204 / 204 | 284 / 284 |
| 1 writer + 2 readers, sequential (`multigen` / `incremental_bl8`) | 175 / 350 | 140 / 280 | 174 / 349 |
| 1 writer + 2 readers, one row at a time (`multigen` / `row_major_bl8`) | 181 / 362 | 187 / 375 | 181 / 362 |
| 1 writer + 2 readers, new row every burst (`multigen` / `col_major_bl8`) | 117 / 233 | 121 / 243 | 117 / 233 |
| 1 writer + 2 readers, banks in turn (`multigen` / `col_major_interleaved_bl8`) | 189 / 377 | 143 / 286 | 189 / 378 |
| 1 thread, half-burst, no gap (`half_gap` / `half_pair_gap0`) | 283 / 280 | 288 / 286 | 283 / 279 |

: 75 MHz, shipped defaults. Smaller moves (1-2 %) on `every` /
  `col_major_bl8` reads, `col_major_interleaved_bl4` writes and the three
  `half_burst8` reads are in the per-profile tables.

The mixed window, and the two banks-in-turn and sequential `multigen` cells,
are where the FIFO-store granite lacks the record store's direction switch.
It runs write batches of up to 255 with no adaptive turn-around.

**Read latency.** Exact mean, AR handshake to first data, granite,
sequential reads (`every` / `incremental_bl8`): 57.6 cycles, against 182 on
the record store. Where reads and writes share the bus: `concurrent` /
`incremental_bl8` 79, `concurrent` / `col_major_bl8` 121, `multigen` /
`row_major_bl8` 77 (record store: 354, 526, 288).

## ISSUE-025 and BUG-020 (earlier the same day, record-store granite)

Granite's figures in this section are the record-store build (`sku75b20`)
that was measured before the revert above. The two changes apply to pumice
as it ships. In the restored FIFO-store granite the CSRs involved
(`SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`) no longer exist.

**Two changes, both from memory-controllers ISSUE-025.** That issue asked why
granite read 579 MB/s on the mixed window and pumice 418. The answer was
that granite's reads ran as one block while its writes waited, and the
sweep built to measure the wait found it unbounded:

- **`SCHED_DIR_STARVE` resets to 128** on both controllers (4c7edbe19): the
  number of cycles the waiting direction holds live work with no column
  before the adaptive direction switch hands it the bus. A sweep from 8 to
  512 in steps of 8 put the knee between 64 and 128.
- **BUG-020** (b1a0f1b84): the starvation bound could only turn the bus for
  a direction that already had a column command ready. A write whose bank
  had a read's row open needs a precharge and an activate first, and nothing
  let those win, so the bound never acted on that case. Now a starved
  direction with only row commands takes the row preference and the
  short-hop hint, the same way the write batch cap does. Granite's batch
  cap is off and pumice's is not read in read-priority mode, so before the
  fix neither had a way out.

In the proxy (simulation) sweep, the worst write wait (AXI write address to
write response) at the 128 setting:

| read / write mix, one bank, new row every burst | before | after |
|---|---|---|
| 1:1 | 3,318 | 628 |
| 2:1 | 6,509 | 629 |
| 4:1 | 12,890 | 528 |
| 8:1 | 25,620 | 628 |

: Worst write wait in controller cycles, granite, proxy, `SCHED_DIR_STARVE`
  128. Before the fix the figure was the same at every setting from 8 to 512.

**Against the 12-17 board pass** (`sku75fin`), the same eight profiles,
285 cells each, at the same run size:

- granite: 0 mismatched, mean -0.42 %, 17 cells beyond 1 %;
- pumice: 0 mismatched, mean -0.12 %, 19 cells beyond 1 %, the range
  -5.97 % to +2.61 %.

| workload (write / read MB/s) | granite 12-17 | granite 12-18 | pumice 12-17 | pumice 12-18 |
|------------------------------------------|-------------|-------------|-------------|-------------|
| reads and writes mixed, 4 threads (`windows` / `mixed_bl8`) | 271 / 579 | 265 / 427 | 272 / 418 | 276 / 424 |
| 1 writer + 1 reader, sequential (`concurrent` / `incremental_bl8`) | 283 / 283 | 269 / 269 | 283 / 283 | 269 / 269 |
| 1 writer + 1 reader, one row at a time (`concurrent` / `row_major_bl8`) | 283 / 283 | 267 / 267 | 284 / 284 | 267 / 267 |
| 1 writer + 1 reader, new row every burst (`concurrent` / `col_major_bl8`) | 179 / 179 | 170 / 170 | 176 / 176 | 170 / 170 |
| 1 writer + 1 reader, banks in turn (`concurrent` / `col_major_interleaved_bl8`) | 287 / 287 | 284 / 284 | 280 / 280 | 284 / 284 |
| 1 writer + 2 readers, one row at a time (`multigen` / `row_major_bl8`) | 190 / 380 | 181 / 362 | 188 / 376 | 181 / 362 |
| 1 writer + 2 readers, sequential (`multigen` / `incremental_bl8`) | 182 / 364 | 175 / 350 | 179 / 358 | 174 / 349 |
| 1 writer + 2 readers, new row every burst (`multigen` / `col_major_bl8`) | 122 / 244 | 117 / 233 | 120 / 239 | 117 / 233 |
| 1 writer + 2 readers, banks in turn (`multigen` / `col_major_interleaved_bl8`) | 191 / 383 | 189 / 377 | 185 / 369 | 189 / 378 |

: The shipped-defaults cells that moved more than 1 % since the 12-17
  edition, 75 MHz. Every other cell moved less than 1 %.

**Why the mixed window's read figure fell.** A read figure is the bytes read
divided by the time from the first read to the last. On 12-17 granite ran
the window's reads as one block while the writes waited: the read span was
short and the read figure high, and the writes paid for it. Now the two
interleave, each in bounded turns, so each direction's span covers most of
the window. In the proxy the window as a whole takes 3.8 % longer (18,913
cycles against 18,224), not the 26 % the read figure suggests; the extra
time is the precharges and activates of the extra turns. The same cost is the
4-6 % on `concurrent` and `multigen`.

**Read latency where reads and writes share the bus.** The exact mean and
worst read wait (AR handshake to first data, controller cycles), granite,
shipped defaults:

| cell | 12-17 mean / max | 12-18 mean / max |
|---|---|---|
| `concurrent` / `incremental_bl8` | 362 / 774 | 354 / 700 |
| `concurrent` / `row_major_bl8` | 356 / 741 | 360 / 469 |
| `concurrent` / `col_major_bl8` | 269 / 282 | 526 / 573 |
| `concurrent` / `col_major_interleaved_bl8` | 189 / 719 | 245 / 358 |
| `multigen` / `row_major_bl8` | 275 / 748 | 288 / 497 |

: Read latency in controller cycles, granite, 75 MHz, shipped defaults

The worst case fell on four of the five, by up to half, because a read no
longer waits behind a write that has itself been starved. The one-bank
new-row walk (`col_major_bl8`) is the exception: reads and writes now take
turns on one bank, and each turn costs a precharge and an activate.
Pumice's 12-18 figures are within 2 % of granite's on every cell above.

**Timing.** Both builds meet 75 MHz with the 0.2 ns uncertainty, with more
setup margin than 12-17: granite +0.141 ns (was +0.027), pumice +0.068 ns
(was +0.039).

## What changed in the 12-17 edition

**Both controllers are on the record store.** Pumice moved to it on
2026-12-10 and granite with memory-controllers MC-045 (2026-12-15). A record
is one AXI transaction, held in a CAM with its head stages; the scheduler is
BANK_PICK on both. Since the 12-05 edition the work that landed in both is:

- **MC-045 / MC-049:** the record store and its head-record stages.
- **ISSUE-018:** a turn to the reads under the adaptive direction switch now
  stands. This is granite's mixed-window gain.
- **BUG-015 / BUG-016 / BUG-017** (c0d1128fd): LPDDR2 DQ calibration is
  granted on the maintenance slot, no demand command issues before
  initialisation is done, and the calibration start / abort CSR bits are
  single pulses. Both board builds compile LPDDR2 out, so none of the three
  moves a board number; the runs confirm it (below).
- **The CSR reset ruling** (2026-12-17): `dual_issue` resets on, and
  `gear_ratio` is read-only and set by the build. Neither moved a board
  cell (below).

**Against the 12-16 board pass** (`sku75iss018`), the same eight profiles,
285 cells each:

- granite: 0 mismatched, mean 0.00 %, every cell within -0.82 .. +0.70 %;
- pumice: 0 mismatched, mean 0.00 %, every cell within -1.06 .. +0.99 %;
  the -1.06 % is `half_gap` / `open_page` / `half_pair_gap0_fid`, a short
  refresh-phase cell (memory-controllers ISSUE-009 class).

**Against the builds of the 12-05 edition**, shipped defaults:

| workload (write / read MB/s) | granite 12-05 | granite 12-17 | pumice 12-05 (fr38) | pumice 12-17 |
|------------------------------------------|-------------|-------------|-------------|-------------|
| reads and writes mixed, 4 threads (`windows` / `mixed_bl8`) | 201 / 201 | 271 / 579 | 282 / 440 | 272 / 418 |
| 1 writer + 1 reader, banks in turn (`concurrent` / `col_major_interleaved_bl8`) | 206 / 206 | 287 / 287 | 272 / 272 | 280 / 280 |
| 1 writer + 2 readers, sequential (`multigen` / `incremental_bl8`) | 140 / 280 | 182 / 364 | 162 / 323 | 179 / 358 |
| 1 writer + 2 readers, banks in turn (`multigen` / `col_major_interleaved_bl8`) | 143 / 286 | 191 / 383 | 173 / 347 | 185 / 369 |
| random, 4 threads (`windows` / `random_bl8`) | 545 / 563 | 540 / 573 | 552 / 574 | 540 / 573 |
| new row every burst, banks in turn, 8-beat (`every` / `col_major_interleaved_bl8`) | 574 / 574 | 574 / 574 | 580 / 581 | 574 / 574 |

: The cells that moved more than 1 % since the 12-05 edition, 75 MHz, shipped defaults

- Granite gained on every multi-stream cell: +112 % on the mixed window,
  +39 % on the concurrent banks-in-turn walk, +30-34 % on `multigen`. No
  granite defaults cell lost more than 1 %.
- Pumice gained 6-11 % on `multigen` and 3 % on `concurrent`, and lost 4.4 %
  on the mixed window, 1.2 % on the random window and 1.1 % on the
  banks-in-turn walk. The record store's 574 is where granite already sat.

**The area grew** (next section): the record store's two CAMs are about
8,500 LUT each. Granite went from 7,206 to 26,131 LUT, pumice from 13,300 to
27,025.

**Read latency rose under load** (memory-controllers ISSUE-024). The exact
mean from AR handshake to first read beat, granite, FIFO store (12-15)
against record store (12-17):

| cell | read MB/s | mean cycles | min | max |
|---|---|---|---|---|
| `every` / `incremental_bl8` | 580 -> 578 | 57.5 -> 182 | 23 -> 27 | 83 -> 198 |
| `every` / `col_major_bl8` | 390 -> 386 | 69.6 -> 269 | 23 -> 27 | 85 -> 281 |
| `half_gap` / `half_pair_gap0` (one thread) | 281 -> 280 | 27.3 -> 29.5 | 23 -> 27 | 42 -> 49 |

: Read latency in controller cycles, granite, 75 MHz, shipped defaults

The step is the record store and nothing else: every pumice build to
2026-12-09 reads 50-52 on the log2 estimate, every build from the first
record store on 2026-12-10 reads 192. The working explanation, not yet
measured, is a moved boundary: the histogram times from the AR handshake, and
a record is one AXI transaction where a FIFO-store entry was one DRAM burst,
so the record store accepts several times as many reads and the wait moves
from before the handshake to after it. ISSUE-024 records how to check it.

**A second programming** (12-17). Each 12-17 bitstream was programmed and
run twice (`fin`, `fin2`); the two agreed. This edition ran once.

## Previous editions

The five earlier editions are in git history; the 12-05, 12-17 and 12-18 PDFs are
in `NexysA7/mem-ctrl-ip-ddr2/docs/Archived/`. The 12-17 edition's account of the mixed window
(granite 579 MB/s read, pumice 418, ISSUE-025 open) is superseded by this
one's. Their account of pumice's 16-entry pool (MC-031), the
FR-FCFS work (MC-032, MC-033, BUG-007, MC-035, ISSUE-012) and the run-size
correction is superseded: pumice no longer runs the FR-FCFS core and has the
record store in place of the pooled CAM store those editions measured.
Granite is back on the per-bank FIFO store those editions measured, with
the fixes made since.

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
  register. One exception since the 12-20 edition: on seven granite cells
  the host sets the read-priority direction register (see "What changed in
  this edition"). LiteDRAM has one configuration. The other presets were also run;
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
| granite FPGA SKU, per-bank FIFO store | 75 MHz | `sku75celltune` (`targets/granite`, ExtraTimingOpt placement) | d553caf7a | +0.536 ns, 0 failing |
| granite FPGA SKU, per-bank FIFO store (12-18 edition, for the deltas) | 75 MHz | `sku75gfifo` (`targets/granite`, ExtraTimingOpt placement) | 959490acf | +0.611 ns, 0 failing |
| granite FPGA SKU, record store (ISSUE-025 section only) | 75 MHz | `sku75b20` (`targets/granite`, ExtraTimingOpt placement) | b1a0f1b84 | +0.141 ns, 0 failing |
| pumice FPGA SKU | 75 MHz | `sku75b20` (`build-perf`, ExtraTimingOpt placement) | b1a0f1b84 | +0.068 ns, 0 failing |
| granite FPGA SKU | 100 MHz | `sku100celltune` (`targets/granite`, `GRANITE_SYS_100`, ExtraTimingOpt placement) | 11db54463 | +0.023 ns, 0 failing |
| granite FPGA SKU (12-05 edition, for the deltas) | 100 MHz | `ddr2_char_granite_sku100_bug005_2026-11-29.bit` | 9fd6fe3e7 | +0.261 ns, 0 failing |

: The builds measured. Setup slack is the worst setup path's margin after
  routing, with the 0.2 ns clock uncertainty in the XDC; positive means timing
  is met.

- **Harness and host.** One harness, `char_engine_block` (4 writers + 4
  readers), and one host program (`pumice_char` profiles). DDR2-300 x16, BL4,
  DFI 1:2. The controller clock is read from the bitstream (`BUILD_CLK_HZ`).
- **LiteDRAM's CSVs** are its 10-29 (75 MHz) and 10-31 (100 MHz) sweeps,
  with `multigen` re-run on 2026-12-05 on the same bitstreams. The scenario
  set of every profile is identical to today's.
- **Granite and pumice** were each run on 2026-12-18, eight profiles, one
  programming each; granite twice (`sku75b20` on the record store, then
  `sku75gfifo` on the FIFO store). Granite was run again on 2026-12-20
  (`sku75celltune`), one programming.
- **One run size.** All three run at `--txn-scale 4000` (32,000 transactions
  per cell).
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

| | LiteDRAM | granite 75 MHz (FIFO store, sibling hold) | pumice 75 MHz | granite 100 MHz (FIFO store, sibling hold) |
|----------------------|------------------|--------------|--------------|--------------|
| instance measured | `litedram_core` minus `VexRiscv` and the `a7ddrphy` cells | `granite_top_geared` | `pumice_top_geared` | `granite_top_geared` |
| LUT | about 2,260 | 7,982 | 26,836 | 8,275 |
| of which LUTRAM | 235 | 430 | 360 | 430 |
| FF | about 1,580 | 5,715 | 10,155 | 5,716 |
| RAMB36 / RAMB18 | 3 at most / 1 | 2 / 0 | 2 / 0 | 2 / 0 |
| DSP | 0 | 0 | 0 | 0 |
| LUT as a multiple of LiteDRAM's | 1.0x | 3.5x | 11.9x | 3.7x |
| LUT in the controller core / in its CSR block | one flat module | 7,284 / 712 | 26,186 / 668 | 7,576 / 713 |

: Controller-only area: one column per build, one resource per row. The
  100 MHz column is the 12-20 build of the same RTL at 100 MHz.

### Figure 1: Controller area at 75 MHz

![Controller area at 75 MHz: whole-controller LUT and FF (left), and granite's and pumice's LUT by block (right)](plots/three_way_2026-12-20/fig1_area.png)

- **LiteDRAM is an upper bound**, measured the same way as on 11-09.
  - `litedram_core` is 4,400 LUT / 3,356 FF. Subtract the `VexRiscv` CPU
    subtree (1,933 / 1,278) and the `a7ddrphy` cells (208 / 496).
  - What remains still holds the SoC glue: Wishbone, the CSR bus and the
    UART.
  - Of its 13 RAMB36 / 9 RAMB18, the CPU, the BIOS ROM and its SRAM take all
    but 3 / 1.
  - Its checkpoint is the 100 MHz build. LiteDRAM's controller is the same
    netlist at 75.
- **granite, 75 MHz, FIFO store with the sibling hold** (d553caf7a):
  - The per-bank FIFO store (`mc_bank_fifo_store`, its 16 queues and their
    head records) is 3,033 LUT.
  - Scheduler plane 2,635: bank timers 853, BANK_PICK 641 with the row lane
    292, page policy 378, command release 262, global timers 156.
  - AXI plane 1,032 (read intake 252, read return ring 471, write intake
    187, write splitter 74); DFI plane 421; init plane 167; CSR block 712.
  - The sibling hold costs 35 LUT and no flip-flops (7,947 / 5,715 on 12-18).
  - Granite on the record store (b1a0f1b84, the ISSUE-025 section) was
    26,126 LUT / 9,079 FF, its record store 18,942 LUT.
- **pumice, 75 MHz** (b1a0f1b84):
  - Record store 19,085 LUT: the read CAM 8,402, the write CAM 8,400 (fill
    queue 1,655, control about 1,550), the read heads 946 and the write
    heads 1,337.
  - Scheduler plane 5,566 (BANK_PICK 1,578); AXI intakes and read return
    960; DFI plane 458; init plane 122; CSR block 668.
  - Against 12-17 the totals moved 5 LUT (granite) and 189 (pumice). Within
    pumice's record store about 800 LUT moved from the write heads to the
    write CAM: placement and synthesis boundary noise, not the design.
- **BUG-020 itself** costs nothing measurable: BANK_PICK went from 1,601 to
  1,578 LUT on pumice.
- **Against the 12-05 edition:** granite 7,206 -> 7,982 LUT (the BUG-010
  fix, the fixes kept from the record-store days and the sibling hold) and pumice 13,300 ->
  26,836. The record store replaced pumice's 2,906-LUT pooled CAM store, and
  pumice's scheduler fell from 8,193 to 5,680 with the FR-FCFS core gone.
  The granite board design is 40,269 LUT (63.5 %); pumice's is 53,342 LUT
  (84.1 %) in 98.2 % of the slices.
- **The write-fill queue's control logic** (1.3-1.5k LUT for a FIFO
  controller) is out of proportion to its job and is the first place to look
  for area.

### Figure 2: Read bandwidth per 1,000 controller LUT, 75 MHz

![Read bandwidth per 1,000 controller LUT at 75 MHz, on four workloads](plots/three_way_2026-12-20/fig2_read_per_lut_75mhz.png)

Figure 2 divides a read figure from the performance section by the
controller's LUT count in thousands: the bandwidth each LUT buys.

- LiteDRAM's small controller buys the most per LUT on every workload.
- At four threads granite buys the most: 36 read MB/s per 1,000 LUT,
  against LiteDRAM's 31 and pumice's 11. On streaming, banks-in-turn and
  random traffic granite buys 70-73, pumice 21-22, LiteDRAM 124-250.

### ASAP7 standard-cell area

The Vivado figures are FPGA LUT, which reward and punish different
structures than a chip does. To price the two DDR2 controllers as silicon,
each `*_top_geared` was synthesized with yosys (slang front end) to the ASAP7
7 nm library, RVT cells at the TT corner, at a 1 ns target. Figures are cell
area only: no placement, routing or clock tree. Memories with a registered
read are priced as SRAM macros (fakeram), not flops. GE is cell area divided
by the two-input NAND's. LiteDRAM is not included (it is Migen, not
SystemVerilog). The ASAP7 runs are the 12-18 edition's and were not repeated: granite's
figures are without the sibling hold, which costs 35 FPGA LUT and no flops.

| block | granite, FIFO store | granite, record store 16 | granite, record store 8 | pumice, 16 |
|---|---|---|---|---|
| Intakes (AR / AW / W) | 41.9k GE, 3,030 FF | 27.0k GE, 1,560 FF | 27.0k GE, 1,560 FF | 27.2k GE, 1,560 FF |
| Read return | 22.0k GE, 1,353 FF | 16.8k GE, 1,290 FF | 16.8k GE, 1,290 FF | 16.8k GE, 1,290 FF |
| Store | 71.5k GE, 4,838 FF (per-bank queues) | 90.2k GE, 5,002 FF (two CAMs) | 43.1k GE, 2,478 FF | 90.3k GE, 5,002 FF |
| Head records (read + write) | -- (inside the queues) | 83.8k GE, 1,968 FF | 40.9k GE, 1,112 FF | 83.9k GE, 1,968 FF |
| Pick core (BANK_PICK) | 13.2k GE, 232 FF | 17.7k GE, 454 FF | 15.8k GE, 438 FF | 23.7k GE, 678 FF |
| Bank and global timers | 14.1k GE, 633 FF | 14.1k GE, 633 FF | 14.1k GE, 633 FF | 17.6k GE, 767 FF |
| Page policy and refresh | 6.2k GE, 375 FF | 6.1k GE, 378 FF | 6.1k GE, 378 FF | 15.9k GE, 904 FF |
| Command release FIFO | 17.4k GE, 1,083 FF | 17.4k GE, 1,083 FF | 17.4k GE, 1,083 FF | 17.4k GE, 1,083 FF |
| DFI plane and clock crossing | 41.8k GE, 3,388 FF | 41.8k GE, 3,388 FF | 41.8k GE, 3,388 FF | 291.1k GE, 23,428 FF |
| CSR block | 14.1k GE, 826 FF | 14.8k GE, 873 FF | 14.8k GE, 873 FF | 18.7k GE, 941 FF |
| Glue (plane, scheduler, init, top) | 6.8k GE, 271 FF | 17.4k GE, 750 FF | 12.2k GE, 573 FF | 17.4k GE, 750 FF |
| **core, GE / FF** | **249.1k / 16,029** | **347.1k / 17,379** | **250.0k / 13,806** | **619.9k / 38,371** |
| **core area** | **16,069 um^2** | **21,902 um^2** | **16,174 um^2** | **37,811 um^2** |
| AXI width converters (not in the core) | 185.5k GE, 9,983 FF | 185.8k GE, 9,983 FF | 185.8k GE, 9,983 FF | 183.5k GE, 9,843 FF |
| **whole top area** | **26,884 um^2** | **32,740 um^2** | **27,010 um^2** | **48,513 um^2** |

: ASAP7 area by block. Area includes the SRAM macros (1,542-1,658 um^2 per
  build). The record store at 8 entries is a simulation probe, not a
  shipped build.

- **Most of pumice's extra area is its DFI clock crossing.** Its FIFOs (128 and 32 deep) are
  291k GE and 23,428 FF, against granite's 42k. These runs, like the board
  builds, have the clock crossing off (`DFI_CDC_EN=0`), so the depth buys
  nothing there.
- **Head records cost more than queues.** The record store's two head-record
  blocks (84k GE) are larger than granite's whole queue store (72k GE).
- **A record store at 8 entries is the FIFO store's size in silicon**
  (250k against 249k GE, fewer flops). In the simulation proxy it keeps
  `close_page` and loses 1.4 % against 16 entries over the 285 cells; 4
  entries lose 28 %. It has not been built for the board.
- **In FPGA LUT the picture differs:** the FIFO store is about 3,030 LUT
  against the record store's 18,942. LUT pay for CAM compares and wide
  multiplexers far more than standard cells do.

## Performance, 75 MHz

### Figure 3: Write and read bandwidth on eight workloads, 75 MHz

![Write and read MB/s on eight workloads at 75 MHz, shipped defaults](plots/three_way_2026-12-20/fig3_headline_75mhz.png)

| workload (profile / scenario) | LiteDRAM | granite | pumice |
|------------------------------------|-------------|-------------|-------------|
| sequential, 8-beat bursts (`every` / `incremental_bl8`) | 554 / 564 (48) | 580 / 580 (51) | 579 / 578 (192) |
| one row at a time, 8-beat (`every` / `row_major_bl8`) | 569 / 580 (48) | 580 / 583 (51) | 578 / 580 (192) |
| new row every burst, one bank, 8-beat (`every` / `col_major_bl8`) | 304 / 386 (53) | 334 / 390 (96) | 333 / 386 (384) |
| new row every burst, banks in turn, 4-beat (`every` / `col_major_interleaved_bl4`) | 180 / 184 (52) | 572 / 569 (51) | 578 / 570 (96) |
| new row every burst, banks in turn, 8-beat (`every` / `col_major_interleaved_bl8`) | 277 / 280 (86) | 574 / 574 (55) | 574 / 574 (192) |
| random, 4 threads (`windows` / `random_bl8`) | 286 / 298 (64) | 545 / 563 (95) | 540 / 573 (192) |
| two rows of one bank in turn, 4 threads (`windows` / `row_thrash_bl8`) | 271 / 278 (92) | 574 / 574 (53) | 574 / 578 (192) |
| reads and writes mixed, 4 threads (`windows` / `mixed_bl8`) | 119 / 119 | 232 / 416 | 276 / 424 |
| 4 threads, half-burst transfers (`half_threads` / `half_pair_thr4`) | 70 / 71 (25) | 287 / 287 (50) | 288 / 288 (48) |
| 1 writer + 1 reader at once, sequential (`concurrent` / `incremental_bl8`) | 124 / 124 (190) | 286 / 286 (50) | 269 / 269 (373) |
| 1 writer + 1 reader at once, new row every burst (`concurrent` / `col_major_bl8`) | 124 / 124 (192) | 177 / 177 (64) | 170 / 170 (672) |
| 1 writer + 2 readers at once, one row at a time (`multigen` / `row_major_bl8`) | 106 / 211 (82) | 190 / 380 (53) | 181 / 362 (303) |

: Headline cells at 75 MHz, shipped defaults. Each cell is write MB/s /
  read MB/s (peak 600 each way). The number in brackets is the average read
  latency in controller cycles from a read request to its first data beat,
  the log2-histogram estimate every edition has used (coarse: its bins sit at
  48, 96, 192 and 384). The exact means are under "What changed".
  Granite is the FIFO-store build with the sibling hold (`sku75celltune`);
  the three `concurrent` / `multigen` rows' bracketed latencies are new in
  this edition (the 12-18 table left them out).

### Figure 4: Granite and pumice as a multiple of LiteDRAM, per profile, 75 MHz

![Granite's and pumice's write and read as a multiple of LiteDRAM, per profile, 75 MHz](plots/three_way_2026-12-20/fig4_profiles_75mhz.png)

| profile | scenarios | granite write | granite read | pumice write | pumice read |
|------------------|-----------|-------------|-------------|-------------|-------------|
| every | 17 | 1.24x | 1.20x | 1.24x | 1.20x |
| windows | 3 | 1.99x | 2.39x | 2.10x | 2.42x |
| half_threads | 16 | 3.52x | 3.40x | 3.53x | 3.40x |
| half_burst | 4 | 1.09x | 1.01x | 1.09x | 1.01x |
| half_burst8 | 4 | 3.59x | 3.87x | 3.60x | 3.87x |
| half_gap | 8 | 1.02x | 1.00x | 1.02x | 1.00x |
| concurrent | 4 | 1.94x | 1.94x | 1.90x | 1.90x |
| multigen | 4 | 1.59x | 1.59x | 1.74x | 1.74x |

: Each profile summarised as one multiple of LiteDRAM per direction, 75 MHz.
  For every scenario of the profile, granite's (or pumice's) MB/s is divided
  by LiteDRAM's in the same direction. The cell is the geometric mean of
  those multiples, so 1.24x means 24 % more than LiteDRAM, typically, over
  the profile. The per-scenario figures behind each cell are in the
  per-profile tables at the end.

### Figure 5: The thread sweep, 75 MHz

![The thread sweep: half_pair write and read MB/s on 1 to 8 threads, 75 MHz](plots/three_way_2026-12-20/fig5_threads_75mhz.png)

How to read it:

- **Streaming is a tie at the bus.** All three move 92-97 % of peak on
  sequential and one-row-at-a-time walks. No scheduler can beat the bus there.
- **Bank-interleaved and random traffic is where the DDR2 controllers earn
  their area.**
  - With 4- and 8-beat bursts, LiteDRAM serves the banks-in-turn walk at
    31-47 % of peak; granite and pumice serve it at 95-96 % both ways.
  - On the random window granite reads 1.89x LiteDRAM, pumice 1.92x.
- **Threads (Figure 5).** With one thread, granite and pumice reach the
  half-burst ceiling of about 290 MB/s; LiteDRAM writes 243 and reads 286.
  From two threads on LiteDRAM's in-order per-bank machines fall to 71 MB/s,
  while granite holds 287 and pumice 288 in both directions.
- **Several streams at once** (`concurrent`, `multigen`): pumice 1.90x and
  1.74x LiteDRAM; granite 1.94x and 1.59x (12-18: 1.79x and 1.57x). Granite
  now leads on `concurrent`; on `multigen` its sequential and banks-in-turn
  cells are still about 0.8x pumice's.
- **The mixed window** reads 416 MB/s on granite (writes 232) and 424 on
  pumice (writes 276). Granite's 12-18 figure was 201 / 201: the read-priority
  register lets reads run while the write batches are capped at 32.
- **Latency is the record store's cost.** Pumice's bracketed figures (and
  the record-store granite's) are about 4x the FIFO-store granite's on most
  streaming cells, at the same bandwidth; see
  "ISSUE-025 and BUG-020" and memory-controllers ISSUE-024.

## Performance, 100 MHz (granite and LiteDRAM)

**Re-measured for this edition** (`sku100celltune`, built from 11db54463,
the same RTL as the 75 MHz build: the sibling hold and the host's per-cell
direction register). Pumice's board point is 75 MHz (its 100 MHz build is a
timing build with no calibration tuple), so at 100 MHz only granite and
LiteDRAM run. The bus peak is 800 MB/s each way. Granite met timing with
+0.023 ns of setup slack, against +0.261 ns for the 11-29 build: positive,
but inside the placement spread, so it is not a reliable closure.

| workload (profile / scenario) | LiteDRAM | granite 11-29 | granite 12-20 |
|----------------------------------------|----------------|----------------|----------------|
| sequential, 8-beat (`every` / `incremental_bl8`) | 746 / 756 | 776 / 777 | 776 / 777 |
| new row every burst, banks in turn, 8-beat (`every` / `col_major_interleaved_bl8`) | 368 / 372 | 771 / 771 | 771 / 771 |
| random, 4 threads (`windows` / `random_bl8`) | 383 / 397 | 729 / 754 | 729 / 754 |
| reads and writes mixed, 4 threads (`windows` / `mixed_bl8`) | 159 / 159 | 301 / 562 (one of three runs) | 306 / 609 |
| 4 threads, half-burst transfers (`half_threads` / `half_pair_thr4`) | 94 / 95 | 385 / 385 | 385 / 385 |
| 1 writer + 1 reader, banks in turn (`concurrent` / `col_major_interleaved_bl8`) | 164 / 164 | 272 / 272 | 350 / 350 |

: Headline cells at 100 MHz, shipped defaults: write MB/s / read MB/s (peak
  800 each way). The 12-20 mixed and `concurrent` cells ran with the host's
  read-priority setting.

**Against the 11-29 granite**, over the cells both runs have (189; the 11-29
set had fewer half-burst and close-page cells), the geometric mean of
(write + read) is `defaults` 1.007, `open_page` 1.007, `bank_interleave`
1.31 and `close_page` 3.40 (8.9x on the worst 11-29 cell). No cell lost more
than 0.3 %.

**Does granite converge with pumice at 100 MHz?** It cannot be measured on
the board, since pumice does not run there. What can be measured is the
shape: at 75 MHz, where granite and pumice now agree to 0.995, granite's
`close_page` is 1.002x its own `defaults` and `bank_interleave` 1.044x. At
100 MHz the same ratios are 1.002 and 1.042. The presets that separated the
two controllers at 75 MHz behave the same way at 100.

**Area at 100 MHz:** `granite_top_geared` 8,275 LUT (430 LUTRAM) / 5,716 FF,
2 RAMB36; the core 7,576, the CSR block 713. The board design is 40,799 LUT.
The 11-29 build was 7,399 LUT: the difference is the BUG-010 fix and the
fixes kept since, the sibling hold, and synthesis at the tighter clock (the
75 MHz build of the same RTL is 7,982).

### Figure 6: Granite as a multiple of LiteDRAM, per profile, 100 MHz

![Granite's write and read as a multiple of LiteDRAM, per profile, 100 MHz](plots/three_way_2026-12-20/fig6_profiles_100mhz.png)

| profile | scenarios | granite write | granite read |
|----------------------|--------------|------------------|------------------|
| every | 17 | 1.24x | 1.20x |
| windows | 3 | 1.98x | 2.48x |
| half_threads | 16 | 3.50x | 3.39x |
| half_burst | 4 | 1.09x | 1.01x |
| half_burst8 | 4 | 3.55x | 3.85x |
| half_gap | 8 | 1.02x | 1.00x |
| concurrent | 4 | 1.93x | 1.93x |
| multigen | 4 | 1.58x | 1.58x |

: Each profile summarised as one multiple of LiteDRAM per direction, 100 MHz
  (geometric mean of the per-scenario multiples, as at 75 MHz)

In the 12-05 edition the mixed window at 100 MHz had two modes (562-563
MB/s read on two runs of three, 278 / 279 on the third; memory-controllers
ISSUE-005). This edition ran the cell once, with read priority (306 / 609). The
Ramulator2 model has read priority as one mode on this cell
(memory-controllers MC-024); one board run does not show that.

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
python3 compare_three_way.py sweep75 2026-10-29 sku75celltune 2026-12-20 sku75b20 2026-12-18
python3 compare_three_way.py hx100 2026-10-31 sku100celltune 2026-12-20 - -
python3 plot_three_way.py      # the six figures, into plots/three_way_2026-12-20/
```

`compare_three_way.py sweep75 2026-10-29 sku75gfifo 2026-12-18 sku75b20
2026-12-18` gives the 12-18 edition's FIFO-store granite, `compare_three_way.py sweep75 2026-10-29 sku75b20 2026-12-18 sku75b20
2026-12-18` the record-store granite of the morning, `compare_three_way.py
sweep75 2026-10-29 sku75fin 2026-12-17 sku75fin 2026-12-17` the 12-17 edition's tables, and `compare_three_way.py
sweep75 2026-10-29 sku75head 2026-11-29 sku75fr38s4k 2026-12-05` the 12-05
edition's. `RETAKES` in
`compare_three_way.py` substitutes the ISSUE-013 `multigen` re-runs for the
older sets (`char_litedram_sweep75r13_*`, `char_litedram_hx100r13_*`,
`char_granite_sku75headr13_*`, `char_granite_sku100headr13_*`); this
edition's granite and pumice sets need none.

Area: `report_utilization -hierarchical -hierarchical_depth 10` on each
build's routed checkpoint (`fpga/build/vivado_project/ddr2_char.runs/impl_1/
*_routed.dcp` after `make bitstream`; the checkpoints are not committed; rebuild
from the commit in the builds table to regenerate one). The figures above
are the record. The ASAP7 figures come from a yosys + slang run of each
`*_top_geared` against ASAP7 RVT TT at 1 ns (`read_slang`, `synth -flatten`
with the major blocks kept as hierarchy, `dfflibmap` and `abc` against the
liberty, `stat -liberty`), built as the board builds are (64-bit host, DFI
1:2, BL4, `HAS_LPDDR2=0`, `DFI_CDC_EN=0`). The run scripts are not
committed; the table above is the record.

PDF: `NexysA7/mem-ctrl-ip-ddr2/docs/LiteDRAM_granite_pumice_Comparison_2026-12-20.pdf`
(the IP group's docs folder, beside the other mem-ctrl board books), built by
`docs/generate_compare_pdf.sh` (the house pipeline, the guide's fonts and title
header; its index and style file are in `docs/compare_three_way/`). The CSVs
are in `csv/` beside this file.

## Per-profile tables, 75 MHz

How to read these tables. Each row is one scenario (one address pattern) of the profile. The first columns are write / read MB/s with each controller's shipped configuration (granite and pumice `defaults`; LiteDRAM has one configuration). The last columns are granite's and pumice's write / read divided by LiteDRAM's for the same scenario: 2.00 / 1.50 means twice LiteDRAM's write bandwidth and 1.5 times its read bandwidth; below 1.00 means slower than LiteDRAM.

### 75 MHz, every  (17 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| incremental_bl4 | 554 / 564 | 580 / 580 | 579 / 579 | 1.05 / 1.03 | 1.04 / 1.03 |
| incremental_bl8 | 554 / 564 | 580 / 580 | 579 / 578 | 1.05 / 1.03 | 1.05 / 1.03 |
| incremental_bl16 | 554 / 564 | 580 / 580 | 579 / 578 | 1.05 / 1.03 | 1.05 / 1.02 |
| row_major_bl4 | 569 / 579 | 580 / 582 | 578 / 580 | 1.02 / 1.01 | 1.02 / 1.00 |
| row_major_bl8 | 569 / 580 | 580 / 583 | 578 / 580 | 1.02 / 1.01 | 1.02 / 1.00 |
| row_major_bl16 | 569 / 580 | 581 / 583 | 578 / 580 | 1.02 / 1.01 | 1.02 / 1.00 |
| col_major_bl4 | 208 / 290 | 234 / 291 | 234 / 290 | 1.13 / 1.01 | 1.13 / 1.00 |
| col_major_bl8 | 304 / 386 | 334 / 390 | 333 / 386 | 1.10 / 1.01 | 1.10 / 1.00 |
| col_major_bl16 | 396 / 464 | 427 / 468 | 423 / 465 | 1.08 / 1.01 | 1.07 / 1.00 |
| col_major_interleaved_bl4 | 180 / 184 | 572 / 569 | 578 / 570 | 3.17 / 3.09 | 3.21 / 3.09 |
| col_major_interleaved_bl8 | 277 / 280 | 574 / 574 | 574 / 574 | 2.07 / 2.05 | 2.07 / 2.05 |
| col_major_interleaved_bl16 | 377 / 380 | 579 / 578 | 574 / 574 | 1.54 / 1.52 | 1.52 / 1.51 |
| col_major_bl8_multiid | 304 / 386 | 333 / 390 | 333 / 386 | 1.10 / 1.01 | 1.10 / 1.00 |
| col_major_bl8_gap | 282 / 300 | 282 / 300 | 282 / 300 | 1.00 / 1.00 | 1.00 / 1.00 |
| incremental_bl8_multiid | 554 / 564 | 580 / 580 | 579 / 578 | 1.05 / 1.03 | 1.04 / 1.02 |
| row_major_bl8_multiid | 569 / 579 | 580 / 583 | 578 / 580 | 1.02 / 1.01 | 1.02 / 1.00 |
| col_major_interleaved_bl8_multiid | 277 / 280 | 574 / 574 | 574 / 574 | 2.07 / 2.05 | 2.07 / 2.05 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.24x, read 1.20x; pumice write 1.24x, read 1.20x

### 75 MHz, windows  (3 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| mixed_bl8 | 119 / 119 | 232 / 416 | 276 / 424 | 1.96 / 3.50 | 2.32 / 3.57 |
| row_thrash_bl8 | 271 / 278 | 574 / 574 | 574 / 578 | 2.12 / 2.06 | 2.12 / 2.07 |
| random_bl8 | 286 / 298 | 545 / 563 | 540 / 573 | 1.90 / 1.89 | 1.89 / 1.92 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.99x, read 2.39x; pumice write 2.10x, read 2.42x

### 75 MHz, half_threads  (16 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair_thr1 | 243 / 286 | 290 / 290 | 289 / 289 | 1.19 / 1.01 | 1.19 / 1.01 |
| half_pair_thr2 | 71 / 72 | 289 / 289 | 289 / 289 | 4.08 / 4.01 | 4.09 / 4.01 |
| half_pair_thr3 | 70 / 71 | 288 / 288 | 288 / 289 | 4.10 / 4.03 | 4.11 / 4.04 |
| half_pair_thr4 | 70 / 71 | 287 / 287 | 288 / 288 | 4.12 / 4.04 | 4.14 / 4.06 |
| half_pair_thr5 | 70 / 71 | 287 / 287 | 288 / 288 | 4.12 / 4.04 | 4.14 / 4.06 |
| half_pair_thr6 | 70 / 71 | 287 / 287 | 288 / 288 | 4.12 / 4.04 | 4.14 / 4.06 |
| half_pair_thr7 | 70 / 71 | 287 / 287 | 288 / 288 | 4.12 / 4.04 | 4.14 / 4.06 |
| half_pair_thr8 | 70 / 71 | 287 / 287 | 288 / 288 | 4.12 / 4.04 | 4.14 / 4.06 |
| half_oct_thr1 | 243 / 286 | 290 / 290 | 289 / 289 | 1.19 / 1.01 | 1.19 / 1.01 |
| half_oct_thr2 | 71 / 72 | 289 / 289 | 289 / 289 | 4.08 / 4.01 | 4.09 / 4.01 |
| half_oct_thr3 | 70 / 71 | 288 / 288 | 288 / 289 | 4.10 / 4.03 | 4.11 / 4.04 |
| half_oct_thr4 | 70 / 71 | 287 / 287 | 288 / 288 | 4.12 / 4.04 | 4.14 / 4.06 |
| half_oct_thr5 | 70 / 71 | 287 / 287 | 288 / 288 | 4.12 / 4.04 | 4.14 / 4.06 |
| half_oct_thr6 | 70 / 71 | 287 / 287 | 288 / 288 | 4.12 / 4.04 | 4.14 / 4.06 |
| half_oct_thr7 | 70 / 71 | 287 / 287 | 288 / 288 | 4.12 / 4.04 | 4.14 / 4.06 |
| half_oct_thr8 | 70 / 71 | 287 / 287 | 288 / 288 | 4.12 / 4.04 | 4.14 / 4.06 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 3.52x, read 3.40x; pumice write 3.53x, read 3.40x

### 75 MHz, half_burst  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair | 243 / 286 | 290 / 290 | 290 / 289 | 1.19 / 1.01 | 1.19 / 1.01 |
| half_oct | 243 / 286 | 290 / 290 | 289 / 289 | 1.19 / 1.01 | 1.19 / 1.01 |
| half_pair_sweep | 55 / 67 | 55 / 67 | 55 / 67 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_oct_sweep | 55 / 67 | 55 / 67 | 55 / 67 | 1.00 / 1.00 | 1.00 / 1.00 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.09x, read 1.01x; pumice write 1.09x, read 1.01x

### 75 MHz, half_burst8  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair | 70 / 71 | 287 / 287 | 288 / 288 | 4.12 / 4.04 | 4.14 / 4.06 |
| half_oct | 70 / 71 | 287 / 287 | 288 / 288 | 4.12 / 4.04 | 4.14 / 4.06 |
| half_pair_sweep | 70 / 71 | 218 / 264 | 218 / 263 | 3.13 / 3.72 | 3.13 / 3.70 |
| half_oct_sweep | 70 / 71 | 218 / 263 | 218 / 262 | 3.13 / 3.71 | 3.13 / 3.68 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 3.59x, read 3.87x; pumice write 3.60x, read 3.87x

### 75 MHz, half_gap  (8 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair_gap0 | 242 / 280 | 283 / 281 | 283 / 279 | 1.17 / 1.01 | 1.17 / 1.00 |
| half_pair_gap1 | 99 / 148 | 99 / 148 | 99 / 147 | 1.01 / 1.00 | 1.01 / 1.00 |
| half_pair_gap2 | 75 / 99 | 75 / 99 | 74 / 99 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_pair_gap3 | 60 / 75 | 60 / 74 | 60 / 74 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_pair_gap4 | 50 / 60 | 50 / 60 | 50 / 60 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_pair_gap5 | 43 / 50 | 43 / 50 | 43 / 50 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_pair_gap6 | 37 / 43 | 37 / 43 | 37 / 43 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_pair_gap7 | 33 / 37 | 33 / 37 | 33 / 37 | 1.00 / 1.00 | 1.00 / 1.00 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.02x, read 1.00x; pumice write 1.02x, read 1.00x

### 75 MHz, concurrent  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| incremental_bl8 | 124 / 124 | 286 / 286 | 269 / 269 | 2.31 / 2.31 | 2.18 / 2.18 |
| row_major_bl8 | 143 / 143 | 287 / 287 | 267 / 267 | 2.01 / 2.01 | 1.87 / 1.87 |
| col_major_bl8 | 124 / 124 | 177 / 177 | 170 / 170 | 1.43 / 1.43 | 1.37 / 1.37 |
| col_major_interleaved_bl8 | 123 / 123 | 262 / 262 | 284 / 284 | 2.13 / 2.13 | 2.31 / 2.31 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.94x, read 1.94x; pumice write 1.90x, read 1.90x

### 75 MHz, multigen  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| incremental_bl8 | 93 / 186 | 140 / 281 | 174 / 349 | 1.51 / 1.51 | 1.87 / 1.87 |
| row_major_bl8 | 106 / 211 | 190 / 380 | 181 / 362 | 1.80 / 1.80 | 1.72 / 1.72 |
| col_major_bl8 | 94 / 187 | 121 / 243 | 117 / 233 | 1.29 / 1.29 | 1.24 / 1.24 |
| col_major_interleaved_bl8 | 82 / 164 | 149 / 299 | 189 / 378 | 1.82 / 1.82 | 2.30 / 2.30 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.59x, read 1.59x; pumice write 1.74x, read 1.74x

### Summary: geometric mean of the per-scenario multiples of LiteDRAM

| profile | scenarios | granite write | granite read | pumice write | pumice read |
|---|---|---|---|---|---|
| every | 17 | 1.24x | 1.20x | 1.24x | 1.20x |
| windows | 3 | 1.99x | 2.39x | 2.10x | 2.42x |
| half_threads | 16 | 3.52x | 3.40x | 3.53x | 3.40x |
| half_burst | 4 | 1.09x | 1.01x | 1.09x | 1.01x |
| half_burst8 | 4 | 3.59x | 3.87x | 3.60x | 3.87x |
| half_gap | 8 | 1.02x | 1.00x | 1.02x | 1.00x |
| concurrent | 4 | 1.94x | 1.94x | 1.90x | 1.90x |
| multigen | 4 | 1.59x | 1.59x | 1.74x | 1.74x |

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
| mixed_bl8 | 159 / 159 | 306 / 609 | 1.92 / 3.82 |
| row_thrash_bl8 | 364 / 368 | 771 / 771 | 2.12 / 2.09 |
| random_bl8 | 383 / 397 | 729 / 754 | 1.90 / 1.90 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.98x, read 2.48x

### 100 MHz, half_threads  (16 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| half_pair_thr1 | 324 / 383 | 388 / 388 | 1.20 / 1.01 |
| half_pair_thr2 | 95 / 96 | 387 / 387 | 4.06 / 4.01 |
| half_pair_thr3 | 95 / 96 | 386 / 386 | 4.07 / 4.02 |
| half_pair_thr4 | 94 / 95 | 385 / 385 | 4.09 / 4.03 |
| half_pair_thr5 | 94 / 95 | 385 / 385 | 4.08 / 4.03 |
| half_pair_thr6 | 94 / 95 | 385 / 385 | 4.08 / 4.03 |
| half_pair_thr7 | 94 / 95 | 385 / 385 | 4.08 / 4.03 |
| half_pair_thr8 | 94 / 95 | 385 / 385 | 4.09 / 4.03 |
| half_oct_thr1 | 324 / 383 | 388 / 388 | 1.20 / 1.01 |
| half_oct_thr2 | 95 / 96 | 387 / 387 | 4.06 / 4.01 |
| half_oct_thr3 | 95 / 96 | 386 / 386 | 4.07 / 4.02 |
| half_oct_thr4 | 94 / 95 | 385 / 385 | 4.09 / 4.03 |
| half_oct_thr5 | 94 / 95 | 385 / 385 | 4.09 / 4.03 |
| half_oct_thr6 | 94 / 95 | 385 / 385 | 4.08 / 4.03 |
| half_oct_thr7 | 94 / 95 | 385 / 385 | 4.08 / 4.03 |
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
| half_pair_sweep | 94 / 95 | 291 / 351 | 3.08 / 3.68 |
| half_oct_sweep | 94 / 95 | 290 / 352 | 3.08 / 3.69 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 3.55x, read 3.85x

### 100 MHz, half_gap  (8 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| half_pair_gap0 | 323 / 378 | 383 / 379 | 1.19 / 1.00 |
| half_pair_gap1 | 133 / 197 | 133 / 197 | 1.00 / 1.00 |
| half_pair_gap2 | 100 / 132 | 99 / 132 | 0.99 / 1.00 |
| half_pair_gap3 | 80 / 99 | 80 / 99 | 1.00 / 1.00 |
| half_pair_gap4 | 67 / 80 | 66 / 80 | 1.00 / 1.00 |
| half_pair_gap5 | 57 / 66 | 57 / 66 | 1.00 / 1.00 |
| half_pair_gap6 | 50 / 57 | 50 / 57 | 1.00 / 1.00 |
| half_pair_gap7 | 44 / 50 | 44 / 50 | 1.00 / 1.00 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.02x, read 1.00x

### 100 MHz, concurrent  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| incremental_bl8 | 167 / 167 | 383 / 383 | 2.29 / 2.29 |
| row_major_bl8 | 192 / 192 | 385 / 385 | 2.00 / 2.00 |
| col_major_bl8 | 167 / 167 | 236 / 236 | 1.41 / 1.41 |
| col_major_interleaved_bl8 | 164 / 164 | 350 / 350 | 2.14 / 2.14 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.93x, read 1.93x

### 100 MHz, multigen  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| incremental_bl8 | 126 / 252 | 187 / 374 | 1.49 / 1.49 |
| row_major_bl8 | 142 / 284 | 255 / 510 | 1.79 / 1.79 |
| col_major_bl8 | 126 / 252 | 163 / 325 | 1.29 / 1.29 |
| col_major_interleaved_bl8 | 110 / 220 | 200 / 401 | 1.82 / 1.82 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.58x, read 1.58x

### Summary: geometric mean of the per-scenario multiples of LiteDRAM

| profile | scenarios | granite write | granite read |
|---|---|---|---|
| every | 17 | 1.24x | 1.20x |
| windows | 3 | 1.98x | 2.48x |
| half_threads | 16 | 3.50x | 3.39x |
| half_burst | 4 | 1.09x | 1.01x |
| half_burst8 | 4 | 3.55x | 3.85x |
| half_gap | 8 | 1.02x | 1.00x |
| concurrent | 4 | 1.93x | 1.93x |
| multigen | 4 | 1.58x | 1.58x |
