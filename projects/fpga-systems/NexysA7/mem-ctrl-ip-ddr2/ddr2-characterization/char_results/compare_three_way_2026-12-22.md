# LiteDRAM, granite and pumice on the Nexys A7: performance and area (2026-12-22)

This page compares three DDR2 memory controllers on one board (the Nexys A7):

- LiteDRAM, the open-source LiteX controller;
- granite, the DDR2 product controller (per-bank FIFO store);
- pumice, the DDR2 research controller (record store).

All three run at one clock, behind one characterization harness, driven by
one host program. The page compares bandwidth on every workload the harness
generates, and controller-only area in FPGA LUT and in ASAP7 standard cells.

**This is the seventh edition. It changes how the page tells the story, not
what was measured.**

- Every board figure is the sixth (2026-12-20) edition's.
- The page is reorganised around the workload knobs: a headline, one
  section per knob with a chart and the reason it behaves as it does, then
  the two-axis result, the area and what was learned
  (memory-controllers ISSUE-027).
- The ASAP7 area is now split into flip-flops, combinational cells and SRAM
  macros (memory-controllers ISSUE-026). That needed a new synthesis run,
  so the ASAP7 figures are new: see 5.3.
- What each earlier edition changed, and the tables that went with it, are
  in Appendix C.

## Abbreviations

| Abbreviation | Meaning |
|------------------|------------------------------------------------------------|
| ACT | DRAM Activate command: opens a row in a bank |
| ASAP7 | The 7 nm predictive process design kit (Arizona State University and ARM); RVT TT = regular threshold voltage cells, typical corner |
| AR / R | The AXI read-address and read-data channels |
| AXI | ARM AMBA Advanced eXtensible Interface, the bus the harness drives |
| AxLEN | The AXI burst-length field: beats per burst, minus one |
| BANK_PICK | The shared scheduler: picks among the banks' head requests each cycle |
| beat | One AXI data transfer: 8 bytes on this 64-bit host bus |
| BIOS | The LiteX boot firmware ROM in LiteDRAM's reference SoC |
| BUG / ISSUE / MC | Tracker item prefixes: a defect, an open question, a memory-controllers task |
| CAM | Content-addressable memory: a store searched by key in one clock |
| CDC | Clock-domain crossing |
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
| tRC | DRAM row cycle time: activate to activate in one bank |
| tRCD | DRAM activate-to-column time |
| tRP | DRAM precharge-to-activate time |
| um^2 | Square micrometres (cell area) |
| UART | Universal asynchronous receiver-transmitter: the host link |
| ZQCS | Short ZQ calibration: periodic output-driver impedance recalibration (LPDDR2, DDR3) |

: Abbreviations

## Characterization knobs

The harness varies seven knobs. Six describe the traffic. The seventh, the
controller clock, describes the environment.

| # | Knob | What it is | Set by | Values |
|---|------|------------|--------|--------|
| 1 | Address pattern | How consecutive bursts land on DRAM rows and banks | the scenario's family | sequential (`incremental`), one row at a time (`row_major`), new row every burst in one bank (`col_major`), new row every burst with the banks in turn (`col_major_interleaved`), and the four-thread windows `random`, `row_thrash` and `mixed` |
| 2 | Burst length | AXI beats per burst, 8 bytes each | AxLEN; the scenario suffix `_bl4` / `_bl8` / `_bl16` | 4, 8, 16 beats |
| 3 | Threads | Independent injectors, each walking its own region | `half_threads` | 1 to 8; the build has 4 injectors, so 5 to 8 run as 4 |
| 4 | Transfer size and idle gap | 4-byte transfers (half a DRAM burst), with idle clocks between them | `half_burst`, `half_gap` | gap 0 to 7 clocks |
| 5 | Streams at once | Writers and readers running at the same time | `concurrent`, `multigen` | 1 writer + 1 reader, 1 writer + 2 readers |
| 6 | Page preset | The controller's page policy | CSR preset | `defaults`, `open_page`, `close_page`, `bank_interleave` |
| 7 | Controller clock | The DFI 1:2 controller clock | the bitstream | 75 MHz (all three), 100 MHz (LiteDRAM and granite) |

: Characterization knobs

**Read every knob through one question: does the next burst need a row its
bank does not have open?**

- A row change costs a precharge and an activate before the next column can
  issue (tRP + tRCD), and a bank cannot reopen faster than its row cycle
  (tRC).
- On the data bus that cost is dead time, unless the controller has another
  bank's column to put in it.
- Each knob moves one of two things: how often a row changes, or how much
  other work is available to hide the change behind.

A controller that can only serve requests in the order they arrived pays
every row change in full. A controller that looks across the banks can hide
most of it. That difference is the whole of the gap between LiteDRAM and the
two DDR2 controllers.

## 1. Headline

![Bandwidth on eight workloads at 75 MHz, shipped defaults: write and read MB/s for LiteDRAM, granite and pumice](plots/three_way_2026-12-22/fig01_headline.png)

**When rows rarely change, all three controllers are at the bus limit.**
Sequential and one-row-at-a-time traffic moves 92-97 % of the 600 MB/s peak
in each direction on all three, whatever the burst length.

**When rows change all the time, the DDR2 controllers lead by up to 4x.**

- A new row on every burst, with the banks in turn: granite and pumice hold
  95-97 % of the peak at every burst length; LiteDRAM moves 30 % at 4-beat
  bursts and 63 % at 16.
- Random traffic on four threads: granite and pumice about 1.9x LiteDRAM.
- Four threads of half-burst transfers: granite and pumice about 4x
  LiteDRAM, which falls to 70 MB/s once a second thread runs.

**Granite does what pumice does in 0.30x the LUT.** Over all 285 board
cells (every preset) granite reads 0.995x pumice, geometric mean, in 7,982
LUT against 26,836. In ASAP7 the core is 0.43x pumice's.

| knob | sweep | what moves |
|---|---|---|
| 2 burst length | 4 -> 16 beats (3.1) | banks in turn: granite and pumice flat at 95-97 %; LiteDRAM 30 -> 63 %. One bank: all three climb together |
| 3 threads | 1 -> 8 (3.2) | LiteDRAM 243 / 286 -> 70 / 71 MB/s from two threads on; granite and pumice hold 287-290 |
| 4 idle gap | 0 -> 7 clocks (3.3) | all three on one line from a gap of 1: the injector, not the controller, sets the rate |
| 5 streams at once | 1w + 1r, 1w + 2r (3.4) | granite and pumice 1.4-2.3x LiteDRAM per cell (1.6-1.9x per profile); between them, the direction policy decides each cell |
| 6 page preset | four presets (3.5) | granite matches pumice on every preset since the close-page sibling hold |
| 7 clock | 75 -> 100 MHz (3.6) | bandwidth scales 1.34x with the clock; every profile's multiple of LiteDRAM within 0.04, except the `windows` read (2.39x -> 2.48x) |
| 1 x 2 pattern x burst length | 4 x 3 surface (4.1) | the whole lead sits on the banks-in-turn row: 3.1-3.2x at 4 beats, 2.1x at 8, 1.5x at 16 |

: Headline: what each knob moves, 75 MHz, shipped defaults

**Integrity.** All three controllers returned 0 mismatched beats on every
cell at 75 MHz (granite also at 100 MHz). Granite's and pumice's cells were
checked on every reader. LiteDRAM's `multigen` cells were too; its other
multi-reader profiles were checked on reader 0 only (memory-controllers
ISSUE-013).

**Architectural takeaway.** The two DDR2 controllers differ from LiteDRAM in
one way that matters: their scheduler (BANK_PICK) looks at every bank's
next request each cycle, and a row lane opens and closes rows beside the
column stream. So a row change in one bank is hidden behind another bank's
data. Where traffic offers no other bank (one bank, or a stream that never
leaves its row), no scheduler can help, and all three tie. The store behind
the scheduler (granite's per-bank FIFOs, pumice's record CAM) decides how
far ahead the scheduler can see. On these workloads the front two entries
of each bank queue are enough, so granite's far smaller store gives the same
bandwidth (section 6).

## 2. How it is measured

- **One harness, one host.** `char_engine_block` (4 writers + 4 readers)
  drives each controller over AXI; the `pumice_char` host program runs the
  same eight profiles on all three. DDR2-300 x16, DFI 1:2, DRAM burst length
  4. The controller clock is read from the bitstream (`BUILD_CLK_HZ`).
- **MB/s.** Bytes moved divided by the time the transfer took, at the
  controller clock. Writes and reads are timed separately.
  - In most profiles the host writes a region, then reads it back, so the
    two are measured one after the other.
  - In `concurrent`, `multigen` and the `mixed` window they run at the same
    time, and each direction's figure covers its own span.
  - The bus peak is 600 MB/s each way at 75 MHz, 800 at 100 MHz.
- **Defaults.** Granite and pumice each run their shipped FPGA-SKU
  configuration (`defaults`). One exception: on seven granite cells the host
  sets the read-priority direction register, the cell's best setting; the
  register still resets to the symmetric one (Appendix C.1). LiteDRAM has one
  configuration. The other presets are in the CSVs and in 3.5.
- **A multiple of LiteDRAM.** A controller's MB/s divided by LiteDRAM's for
  the same scenario and direction: 1.00 is LiteDRAM, 2.00 twice it.
- **A profile's figure** is the geometric mean of its scenarios' multiples.
  The geometric mean is the right average for ratios: 2x and 0.5x average to
  1x, where an ordinary mean would give 1.25x.
- **Read latency** is the controller cycles from a read request to its first
  data beat. The bracketed figures in the tables are the log2-histogram
  estimate every edition has used (coarse: its bins sit at 48, 96, 192 and
  384); exact means are quoted where they exist.

| profile | scenarios | what each scenario does |
|---------------------|------------|------------------------------------------------------|
| `every` | 17 | One thread writes a region, then reads it back. Four address patterns, each at 4, 8 and 16 beats per burst, plus out-of-order-ID and idle-gap variants. |
| `windows` | 3 | Four threads in three shapes. `mixed`: writers and readers on paired banks, one row apart, at the same time. `row_thrash`: one bank, alternating between two rows. `random`: a pseudo-random walk inside a two-row region. |
| `half_threads` | 16 | 1 to 8 threads, each writing and then reading its own region in 4-byte transfers (half a DRAM burst each). `half_pair` sends a burst's two halves back to back; `half_oct` sends eight first halves, then their eight second halves. |
| `half_burst` | 4 | The `half_pair` and `half_oct` patterns on one thread, plain and with a 0-7 clock idle gap looping between transfers. |
| `half_burst8` | 4 | `half_burst` with eight threads (four injectors). |
| `half_gap` | 8 | `half_pair` on one thread with a fixed idle gap of 0, 1, ... 7 clocks between transfers. |
| `concurrent` | 4 | One writer and one reader at the same time, on separate regions, in the four address patterns. |
| `multigen` | 4 | One writer and two readers at the same time, in the four address patterns. The read figure is both readers together. |

: The eight profiles (`pumice_char.py` `RUN_PROFILES`, run unchanged on all three controllers)

**The half-burst ceiling.** A half-burst profile moves 4 bytes per transfer
into an 8-byte DRAM burst. A controller that does not merge the two halves
tops out near half the bus peak, about 300 MB/s at 75 MHz. Granite and
pumice ship with merging off (`STORE_MERGE_EN`, `WR_MERGE_EN` = 0), so the
one-thread half-burst cells sit near 290 MB/s.

The builds, the run tags and the reproduce commands are in Appendix A.

## 3. Single-axis sweeps

### 3.1 Burst length (knob 2), one thread

![Write and read MB/s against beats per burst, for each of the four address patterns, 75 MHz](plots/three_way_2026-12-22/fig02_burst_length.png)

| pattern | LiteDRAM 4 / 8 / 16 beats | granite 4 / 8 / 16 | pumice 4 / 8 / 16 |
|---|---|---|---|
| sequential, write | 554 / 554 / 554 | 580 / 580 / 580 | 579 / 579 / 579 |
| one row at a time, write | 569 / 569 / 569 | 580 / 580 / 581 | 578 / 578 / 578 |
| new row every burst, one bank, write | 208 / 304 / 396 | 234 / 334 / 427 | 234 / 333 / 423 |
| new row every burst, one bank, read | 290 / 386 / 464 | 291 / 390 / 468 | 290 / 386 / 465 |
| new row every burst, banks in turn, write | 180 / 277 / 377 | 572 / 574 / 579 | 578 / 574 / 574 |
| new row every burst, banks in turn, read | 184 / 280 / 380 | 569 / 574 / 578 | 570 / 574 / 574 |

: MB/s against beats per burst, 75 MHz, shipped defaults (the sequential and
  one-row reads sit within 1 % of the writes)

**Why.** Every new-row burst pays the same fixed cost: a precharge and an
activate. A longer burst moves more data per row change, so the cost is a
smaller share of the time.

- **In one bank nothing can hide it.** The next row cannot open until the
  bank's row cycle allows, so all three controllers climb together with the
  burst length. The DDR2 controllers write 8-13 % faster; the reads tie.
- **With the banks in turn, granite and pumice hide it entirely.** While one
  bank streams its columns, the row lane precharges and activates the next
  bank's row, so the bus never waits: 95-97 % at every length.
- **LiteDRAM still pays it.** Its banks-in-turn figures track its one-bank
  figures, so it does not overlap one bank's row change with another bank's
  data. At 4 beats they are lower still
  (180 against 208), and it reaches 63 % only at 16 beats.

### 3.2 Threads (knob 3), half-burst transfers

![Write and read MB/s of the half_pair pattern on 1 to 8 threads, 75 MHz](plots/three_way_2026-12-22/fig03_threads.png)

| threads | LiteDRAM | granite | pumice |
|---|---|---|---|
| 1 | 243 / 286 | 290 / 290 | 289 / 289 |
| 2 | 71 / 72 | 289 / 289 | 289 / 289 |
| 4 | 70 / 71 | 287 / 287 | 288 / 288 |
| 8 (runs as 4) | 70 / 71 | 287 / 287 | 288 / 288 |

: `half_threads` / `half_pair`, write / read MB/s, 75 MHz (`half_oct` is
  within 1 MB/s of these on every row)

**Why.**

- **One thread** is held by the half-burst ceiling on all three, near
  290 MB/s; LiteDRAM's write is 243.
- **From two threads on, LiteDRAM falls to a quarter of that**, and stays
  there. Each thread walks its own region, so consecutive requests come from
  different rows. LiteDRAM's in-order per-bank machines serve them as they
  arrive, most likely losing the row locality each thread had.
- **Granite and pumice do not fall.** BANK_PICK picks a row hit from any
  thread first (FR-FCFS order), so the threads' streams interleave at the
  row level and the bus stays at the half-burst ceiling.
- 5 to 8 threads run on the build's four injectors, so the curve is flat
  past 4.

### 3.3 Idle gap between transfers (knob 4), one thread

![Write and read MB/s against a fixed idle gap of 0 to 7 clocks between half-burst transfers, one thread, 75 MHz](plots/three_way_2026-12-22/fig04_idle_gap.png)

| gap (clocks) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| LiteDRAM | 242 / 280 | 99 / 148 | 75 / 99 | 60 / 75 | 50 / 60 | 43 / 50 | 37 / 43 | 33 / 37 |
| granite | 283 / 281 | 99 / 148 | 75 / 99 | 60 / 74 | 50 / 60 | 43 / 50 | 37 / 43 | 33 / 37 |
| pumice | 283 / 279 | 99 / 147 | 74 / 99 | 60 / 74 | 50 / 60 | 43 / 50 | 37 / 43 | 33 / 37 |

: `half_gap` / `half_pair_gap0..7`, write / read MB/s, 75 MHz

**Why.** With one thread and a gap after every 4-byte transfer, the
injector, not the controller, sets the rate. Every gap of a clock or more
gives all three the same figure to the MB/s. The random-gap variants
(`half_burst` `*_sweep`) read 55 / 67 on all three for the same reason.
Only at gap 0, where the controller is the limit, does LiteDRAM's write fall
behind: 242 against 283. This knob shows the harness's limit; it does not
separate the controllers.

### 3.4 Several streams at once (knob 5)

![Write and read MB/s with 1 writer + 1 reader and 1 writer + 2 readers running together, four address patterns, 75 MHz](plots/three_way_2026-12-22/fig05_streams.png)

| workload (write / read MB/s) | LiteDRAM | granite | pumice |
|---|---|---|---|
| 1w + 1r, sequential | 124 / 124 | 286 / 286 | 269 / 269 |
| 1w + 1r, one row at a time | 143 / 143 | 287 / 287 | 267 / 267 |
| 1w + 1r, new row every burst, one bank | 124 / 124 | 177 / 177 | 170 / 170 |
| 1w + 1r, new row every burst, banks in turn | 123 / 123 | 262 / 262 | 284 / 284 |
| 1w + 2r, sequential | 93 / 186 | 140 / 281 | 174 / 349 |
| 1w + 2r, one row at a time | 106 / 211 | 190 / 380 | 181 / 362 |
| 1w + 2r, new row every burst, one bank | 94 / 187 | 121 / 243 | 117 / 233 |
| 1w + 2r, new row every burst, banks in turn | 82 / 164 | 149 / 299 | 189 / 378 |
| 4 threads, reads and writes mixed (`windows` / `mixed_bl8`) | 119 / 119 | 232 / 416 | 276 / 424 |

: Several streams at once, 75 MHz, shipped defaults

**Why.** Reads and writes share one data bus. Every turn from writes to
reads, or back, costs bus time (write recovery and the read-to-write
turnaround). When the two streams land in the same bank, a turn also costs
a row change.

- **LiteDRAM** moves 123-143 MB/s per direction with one reader, and
  82-106 for the writer with two.
- **Granite and pumice batch columns by direction** and turn when a batch
  ends or the waiting direction starves: 1.4-2.3x LiteDRAM per cell, 1.94x
  and 1.90x over `concurrent`, 1.59x and 1.74x over `multigen`.
- **Between granite and pumice, the direction policy decides each cell.**
  - Granite leads by 3-8 % on 1w + 1r sequential, one row at a time and one
    bank, and on 1w + 2r one row at a time and one bank. The host runs
    granite's read-priority register on the four 1w + 1r cells, on 1w + 2r
    one row at a time and banks in turn, and on the mixed window
    (Appendix C.1).
  - Pumice leads on 1w + 1r banks in turn (284 against 262), 1w + 2r
    sequential and banks in turn (0.80x and 0.79x for granite), and the
    mixed window (0.93x). Pumice's record store has the adaptive direction
    switch. Granite's FIFO store runs write batches of up to 255 with no
    adaptive turn-around (Appendix C.2).

### 3.5 Page preset (knob 6): granite against pumice

![Granite's write plus read as a multiple of pumice's, per page preset, before and after the close-page sibling hold, 75 MHz](plots/three_way_2026-12-22/fig06_presets.png)

| preset | cells | granite 12-18 / pumice | granite 12-20 / pumice | granite mean MB/s | pumice mean MB/s |
|---|---|---|---|---|---|
| `defaults` | 92 | 0.987 | 0.996 | 570.0 | 572.0 |
| `open_page` | 92 | 0.989 | 0.998 | 571.2 | 572.0 |
| `bank_interleave` | 17 | 0.774 | 0.958 | 1,048.9 | 1,092.0 |
| `close_page` | 84 | 0.340 | 1.000 | 580.1 | 579.9 |
| all | 285 | 0.711 | 0.995 | | |

: Geometric mean, per cell, of granite's (write + read MB/s) against
  pumice's same cell, 75 MHz. Mean MB/s here is write plus read; granite's is
  the 12-20 build's.

**Why.** Under a close-page policy, every column carries an auto-precharge
unless the controller knows another burst wants the same row.

- Pumice's record store finds that burst and holds the row open.
- Granite's FIFO store exposes the front two entries of each bank queue
  (the Micro Architect's option A, 2026-12-18). Until 12-20 the pick core's
  rule for using them, withholding the auto-precharge while the entry behind
  the front, or the other direction's front entry, wants the same row, was
  built but off. Turning it on (the sibling hold, e6eec497f) took
  `close_page` from 0.340 to 1.000 and `bank_interleave` from 0.774 to
  0.958.
- The Ramulator2 model priced it first (x5.06 and x1.31) and the simulation
  proxy confirmed it (x4.99 and x1.25) before the board run.

### 3.6 Controller clock (knob 7): 75 against 100 MHz

![Granite's write and read as a multiple of LiteDRAM, per profile, at 75 and 100 MHz](plots/three_way_2026-12-22/fig07_clock.png)

| workload (write / read MB/s) | LiteDRAM 100 MHz | granite 100 MHz | granite 75 MHz | granite 100 / 75 |
|---|---|---|---|---|
| sequential, 8 beats (`every` / `incremental_bl8`) | 746 / 756 | 776 / 777 | 580 / 580 | 1.34 / 1.34 |
| new row every burst, banks in turn, 8 beats | 368 / 372 | 771 / 771 | 574 / 574 | 1.34 / 1.34 |
| random, 4 threads (`windows` / `random_bl8`) | 383 / 397 | 729 / 754 | 545 / 563 | 1.34 / 1.34 |
| reads and writes mixed, 4 threads | 159 / 159 | 306 / 609 | 232 / 416 | 1.32 / 1.46 |
| 4 threads, half-burst (`half_threads` / `half_pair_thr4`) | 94 / 95 | 385 / 385 | 287 / 287 | 1.34 / 1.34 |
| 1w + 1r, banks in turn (`concurrent` / `col_major_interleaved_bl8`) | 164 / 164 | 350 / 350 | 262 / 262 | 1.34 / 1.34 |

: Granite at 100 MHz (`sku100celltune`, the same RTL as the 75 MHz build),
  shipped defaults; peak 800 MB/s each way. The 100 MHz mixed and
  `concurrent` cells ran with the host's read-priority setting.

**Why.** Both controllers' timings are set in controller cycles from the
build's clock, so bandwidth scales with the clock: 1.34x for 1.33x more
clock on every cell but one. The profile multiples of LiteDRAM move by 0.04
at most, except the `windows` read (2.39x to 2.48x). The exception is the mixed window's
read, 1.46x: one run of a cell that had two modes at 100 MHz in the 12-05
edition (memory-controllers ISSUE-005).

- **Pumice does not run at 100 MHz** (its 100 MHz build is a timing build
  with no calibration tuple), so the two cannot be compared there. At
  75 MHz, where they agree to 0.995, granite's `close_page` is 1.002x its
  own `defaults` and `bank_interleave` 1.044x; at 100 MHz the same ratios
  are 1.002 and 1.042. The presets behave the same way at both clocks.
- **Against the 11-29 granite at 100 MHz**, over the 189 cells both runs
  have: `defaults` 1.007, `open_page` 1.007, `bank_interleave` 1.31,
  `close_page` 3.40 (geometric mean of write + read). No cell lost more than
  0.3 %.
- **Timing at 100 MHz** closed with +0.023 ns of setup slack (0.2 ns
  uncertainty budgeted): positive, but inside the placement spread, so it is
  not a reliable closure. The 11-29 build had +0.261 ns.

## 4. Two-axis surfaces

### 4.1 Address pattern x burst length: the key result

![Granite's and pumice's write and read as a multiple of LiteDRAM over four address patterns and three burst lengths, 75 MHz](plots/three_way_2026-12-22/fig08_pattern_x_burst.png)

**The DDR2 controllers' whole lead over LiteDRAM sits in one row of this
surface.**

- **Banks in turn, every burst a new row:** 3.1-3.2x at 4 beats, 2.1x at 8,
  1.5x at 16. That is LiteDRAM's serial row-change cost shrinking against
  the data as the burst grows (3.1). Granite and pumice are flat at the bus
  limit throughout.
- **Everywhere else:** 1.00-1.13x. Sequential and one-row traffic is at the
  bus limit for all three; the one-bank walk is held by the bank's row cycle
  for all three.
- **Granite and pumice agree to 0.04 on every one of the 24 cells.** The
  scheduler, not the store, earns the lead.

This is the clean complement to 3.2: threads expose the same weakness
another way, as many streams whose consecutive requests change row.

### 4.2 Every profile against LiteDRAM

![Granite's and pumice's write and read as a multiple of LiteDRAM, per profile, 75 MHz](plots/three_way_2026-12-22/fig09_profiles.png)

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

: Each profile as one multiple of LiteDRAM per direction, 75 MHz (geometric
  mean of the per-scenario multiples; the per-scenario figures are in
  Appendix B)

The profiles fall into the three groups the sweeps found:

- **near 1x**, where the bus or the injector is the limit: `half_burst`,
  `half_gap`, and most of `every`;
- **about 2x**, where several streams or random rows need reordering:
  `windows`, `concurrent`, `multigen`;
- **3.4-3.9x**, where many threads each change row: `half_threads` and
  `half_burst8`.

## 5. Area

### 5.1 FPGA area (Vivado)

Vivado `report_utilization -hierarchical` on the routed checkpoints
(xc7a100t). This counts the controller only: the shared DDR2 PHY, the
characterization engines, the UART bridge and the debug RAMs are left out.

| | LiteDRAM | granite 75 MHz | pumice 75 MHz | granite 100 MHz |
|----------------------|------------------|--------------|--------------|--------------|
| instance measured | `litedram_core` minus `VexRiscv` and the `a7ddrphy` cells | `granite_top_geared` | `pumice_top_geared` | `granite_top_geared` |
| LUT | about 2,260 | 7,982 | 26,836 | 8,275 |
| of which LUTRAM | 235 | 430 | 360 | 430 |
| FF | about 1,580 | 5,715 | 10,155 | 5,716 |
| RAMB36 / RAMB18 | 3 at most / 1 | 2 / 0 | 2 / 0 | 2 / 0 |
| DSP | 0 | 0 | 0 | 0 |
| LUT as a multiple of LiteDRAM's | 1.0x | 3.5x | 11.9x | 3.7x |
| LUT in the controller core / in its CSR block | one flat module | 7,284 / 712 | 26,186 / 668 | 7,576 / 713 |

: Controller-only FPGA area. Granite is the FIFO-store build with the
  sibling hold (d553caf7a at 75 MHz, 11db54463 at 100 MHz); pumice is
  b1a0f1b84.

![Controller area at 75 MHz: whole-controller LUT and FF, and granite's and pumice's LUT by block](plots/three_way_2026-12-22/fig10_area_fpga.png)

**Where the LUT go.**

- **Pumice's record store is three quarters of it**: 19,085 LUT, the read
  CAM 8,402, the write CAM 8,400 (fill queue 1,655, control about 1,550), the
  read heads 946 and the write heads 1,337. Its scheduler plane is 5,566
  (BANK_PICK 1,578); AXI intakes and read return 960; DFI plane 458; init
  plane 122; CSR block 668.
- **Granite's per-bank FIFO store** (16 queues and their head records) is
  3,033 LUT. Scheduler plane 2,635: bank timers 853, BANK_PICK 641 with the
  row lane 292, page policy 378, command release 262, global timers 156. AXI
  plane 1,032 (read intake 252, read return ring 471, write intake 187, write
  splitter 74); DFI plane 421; init plane 167; CSR block 712. The sibling
  hold costs 35 LUT and no flip-flops.
- **Granite on the record store** (b1a0f1b84, Appendix C.3) was 26,126 LUT /
  9,079 FF, its record store 18,942 LUT: the FIFO store takes granite to 30 %
  of that for the same bandwidth (3.5).
- **LiteDRAM is an upper bound.** `litedram_core` is 4,400 LUT / 3,356 FF;
  subtracting the `VexRiscv` CPU subtree (1,933 / 1,278) and the `a7ddrphy`
  cells (208 / 496) leaves SoC glue in it still (Wishbone, the CSR bus, the
  UART). Of its 13 RAMB36 / 9 RAMB18, the CPU, the BIOS ROM and its SRAM take
  all but 3 / 1. Its checkpoint is the 100 MHz build; the controller is the
  same netlist at 75.
- **The write-fill queue's control logic** (1.3-1.5k LUT for a FIFO
  controller) is out of proportion to its job and is the first place to look
  for area in pumice.
- **The board designs:** granite 40,269 LUT (63.5 %); pumice 53,342 LUT
  (84.1 %) in 98.2 % of the slices.

### 5.2 Bandwidth per LUT

![Read bandwidth per 1,000 controller LUT at 75 MHz, on four workloads](plots/three_way_2026-12-22/fig12_read_per_lut.png)

Read MB/s divided by the controller's LUT in thousands:

- **LiteDRAM's small controller buys the most per LUT** wherever it keeps up:
  124-250 read MB/s per 1,000 LUT on streaming, banks-in-turn and random
  traffic, against granite's 70-73 and pumice's 21-22.
- **Granite buys the most at four threads**: 36 against LiteDRAM's 31 and
  pumice's 11. That is where LiteDRAM's bandwidth collapses (3.2).

### 5.3 ASAP7 standard-cell area

The Vivado figures are FPGA LUT, which reward and punish different
structures than a chip does: a LUT pays heavily for CAM compares and wide
multiplexers, a standard cell much less. To price the two DDR2 controllers
as silicon, each `*_top_geared` was synthesized to the ASAP7 7 nm library.

- **Flow.** yosys 0.62 with the yosys-slang front end (`--best-effort-hierarchy`),
  `async2sync`, `synth -flatten` with the `mc_*` blocks, the top and the AXI
  width converters kept as hierarchy, `dfflibmap` and `abc` against the
  merged ASAP7 RVT TT library at a 1 ns target, `stat` per block. The method
  is the handbook's `vault/handbook/asic/rtl-to-asap7-oss-flow.md`; the
  scripts are `asap7_area.py` and `asap7_tables.py`, beside this page.
- **Builds** as the board builds are: 64-bit host, DFI 1:2, DRAM burst
  length 4, 13-bit rows, 64 reads in flight, `HAS_LPDDR2=0`,
  `DFI_CDC_EN=0`. Granite at d553caf7a (this page's 75 MHz build); pumice
  and the two record-store granite probes at b1a0f1b84.
- **SRAM.** A memory becomes an SRAM macro when it has one read and one
  write port, holds at least 1 kbit and its read is registered. It is priced
  by a fit to the nine `fakeram7_*` macro sizes that ORFS ships for ASAP7
  (area = 0.02242 x bits + 0.7612 x depth + 5.0516 x width - 166 um^2,
  floored at 61.7 um^2). Every other memory stays as flip-flops and read
  multiplexers.
- **The figures are cell area only**: no placement, routing, clock tree or
  power. Flip-flop area is every sequential cell; combinational area is
  every other standard cell.

| build | scope | flip-flops | flip-flop area | combinational area | SRAM area | total |
|---|---|---|---|---|---|---|
| granite, FIFO store | core | 16,453 | 5,997 (36 %) | 8,940 (54 %) | 1,542 (9 %) | **16,479** |
| granite, record store 16 | core | 17,795 | 6,486 (29 %) | 14,099 (63 %) | 1,658 (7 %) | **22,244** |
| granite, record store 8 | core | 14,222 | 5,184 (31 %) | 9,707 (59 %) | 1,594 (10 %) | **16,485** |
| pumice, record store 16 | core | 38,790 | 14,139 (37 %) | 22,382 (59 %) | 1,658 (4 %) | **38,179** |
| granite, FIFO store | whole top | 26,436 | 9,636 (35 %) | 16,111 (59 %) | 1,542 (6 %) | **27,289** |
| granite, record store 16 | whole top | 27,778 | 10,125 (31 %) | 21,291 (64 %) | 1,658 (5 %) | **33,074** |
| granite, record store 8 | whole top | 24,205 | 8,823 (32 %) | 16,892 (62 %) | 1,594 (6 %) | **27,309** |
| pumice, record store 16 | whole top | 48,633 | 17,727 (36 %) | 29,502 (60 %) | 1,658 (3 %) | **48,887** |

: ASAP7 area in um^2 by cell class, with each class's share of the total.
  The core is the controller without the AXI width converters; the whole
  top adds them. The record store at 8 entries is a simulation probe, not a
  shipped build.

![ASAP7 core area of the four builds, split into flip-flops, combinational cells and SRAM macros](plots/three_way_2026-12-22/fig11_area_asap7.png)

**What the split shows.**

- **Granite's core is 0.43x pumice's** (16,479 against 38,179
  um^2; 256k against 626k gate equivalents of logic).
- **Combinational logic is the larger share everywhere**, 54-63 % of the
  core. The record store is where it grows: granite on the record store
  carries 14,099 um^2 of combinational cells against the FIFO store's 8,940,
  with only 489 um^2 more flip-flop area.
- **SRAM is small in all four**: two macros per build, 1,542-1,658 um^2,
  4-10 % of the core. Granite's are the read-return ring (128 x 128) and the
  write data (32 x 128); the record store's are the read-return data
  (128 x 131) and the write-CAM data (32 x 144, 16 x 144 at 8 entries).
- **Pumice's flip-flops are its DFI clock crossing.** Its DFI plane, almost
  all of it the crossing FIFOs (128 and 32 deep), is 23,432 flip-flops and
  17,034 um^2, 45 % of the core, against granite's 3,392 and 2,446-2,596
  um^2. These builds, like the board builds, have the crossing off
  (`DFI_CDC_EN=0`), so the depth buys nothing there. With granite's DFI
  plane in its place pumice's core would be about 23,600 um^2, still 1.4x
  granite's.
- **A record store at 8 entries is the FIFO store's size in silicon**
  (16,485 against 16,479 um^2, with fewer flip-flops). In the simulation
  proxy it keeps `close_page` and loses 1.4 % against 16 entries over the
  285 cells; 4 entries lose 28 %. It has not been built for the board.

| block | granite, FIFO store | granite, record store 16 | granite, record store 8 | pumice, record store 16 |
|---|---|---|---|---|
| Intakes (AR / AW / W) | 2,619 (3,149) | 1,654 (1,568) | 1,654 (1,568) | 1,656 (1,568) |
| Read return | 2,228 (1,353) | 1,947 (1,290) | 1,948 (1,290) | 1,947 (1,290) |
| Store | 4,787 (4,854) | 5,963 (5,002) | 3,148 (2,478) | 5,954 (5,002) |
| Head records (read + write) | -- | 4,897 (1,968) | 2,372 (1,112) | 4,900 (1,968) |
| Pick core (BANK_PICK) | 770 (232) | 1,032 (454) | 921 (438) | 1,383 (678) |
| Bank timers | 735 (567) | 735 (567) | 735 (567) | 937 (704) |
| Page policy | 297 (302) | 293 (305) | 293 (305) | 825 (802) |
| Command release FIFO | 1,017 (1,083) | 1,017 (1,083) | 1,017 (1,083) | 1,017 (1,083) |
| DFI plane and clock crossing | 2,596 (3,392) | 2,446 (3,392) | 2,446 (3,392) | 17,034 (23,432) |
| CSR block | 824 (826) | 866 (873) | 866 (873) | 1,096 (941) |
| Glue (planes, scheduler, init, training, top) | 606 (695) | 1,395 (1,293) | 1,087 (1,116) | 1,431 (1,322) |
| **core** | 16,479 (16,453) | 22,244 (17,795) | 16,485 (14,222) | 38,179 (38,790) |
| AXI width converters (not in the core) | 10,810 (9,983) | 10,831 (9,983) | 10,824 (9,983) | 10,708 (9,843) |
| **whole top** | 27,289 (26,436) | 33,074 (27,778) | 27,309 (24,205) | 48,887 (48,633) |

: ASAP7 area by block: um^2, with the flip-flop count in brackets. Area
  includes the block's SRAM macros. The global timers and the refresh
  engine sit in the glue row.

**Against the 12-18 edition's ASAP7 figures.** The 12-18 run's scripts were
not committed and are gone, so `asap7_area.py` rebuilds the flow from its
record. On the same commits it reads 1.0-1.9 % more core area than the 12-18
figures (pumice 38,179 against 37,811 um^2, the record-store granite 22,244
against 21,902). The difference sits in the glue: block by block the store,
the head records, the pick and the DFI plane agree within four flip-flops. Granite
at d553caf7a reads 16,479 against 16,069 (+2.6 %), of which the sibling hold
is a few cells. The ratios between the builds are unchanged.

## 6. Why it behaves this way

**The bus is the limit, and a row change is the cost.** At 75 MHz with DFI
1:2 the bus moves 600 MB/s each way, and a column command keeps it busy. A
row change (precharge, then activate, then the column) leaves it idle for
tRP + tRCD unless another bank has a column ready. Everything in section 3
follows from where that idle time can be filled.

**LiteDRAM** has a machine per bank, and its figures show it does not
overlap one bank's row change with another's data: banks-in-turn traffic
runs no faster than one-bank traffic (3.1), and from two threads on its
bandwidth falls to a quarter (3.2). It is the smallest controller by far,
so wherever it keeps up it buys the most bandwidth per LUT (5.2).

**Granite and pumice share the scheduler and differ in the store.**

- The scheduler, BANK_PICK, sees one head request per bank per direction
  each cycle and picks first-ready (row hits first, then the oldest). A row
  lane issues activates and precharges for other banks beside the column
  stream, so the next bank's row is open when its turn comes. That is the
  whole lead over LiteDRAM, and it is identical in both (4.1: within 0.04 on
  all 24 cells).
- The store decides how far ahead the scheduler sees. Granite keeps one FIFO
  per bank per direction and shows the scheduler the front two entries of
  each (option A). Pumice keeps one CAM record per AXI transaction and
  searches every record each cycle.
- On the board's workloads the front two entries are enough: one AXI beat
  is one DRAM burst, and what the store must find is the next burst to the
  same row, which is either the entry behind the front or the other
  direction's front. Once granite used that (the sibling hold, 3.5), the two
  matched on 285 cells to 0.995.
- Where they still differ is the direction policy on several-stream cells
  (3.4), not the store's depth.
- The Ramulator2 model (memory-controllers MC-053) agrees on the cells the
  board runs, pumice 1.001x granite against 1.010x on the board. It also
  says pumice leads by 8-19 % on read / write mixes and refill / write-back
  traffic, families these eight profiles under-sample. That is the one place
  the record store may still earn its area.

**Latency is the record store's other cost.** At the same bandwidth,
pumice's read latency is about 4x granite's on most streaming cells
(log2 estimate 192 against 51; exact means for the record-store granite
182 against 58 on the FIFO store). The bus is the bottleneck in both, so
by Little's law the bandwidth is the same and the extra reads in flight
simply wait longer. The working explanation, not yet measured
(memory-controllers ISSUE-024): a record is one AXI transaction where a
FIFO-store entry is one DRAM burst, so the record store accepts several
times as many reads, and the wait moves from before the AR handshake (not
timed) to after it (timed).

**Area follows the store.** A CAM search over every record costs LUT in
proportion to records x compare width; a FIFO's front-two view costs a
fixed mux per bank. In FPGA LUT that is 3,033 against 19,085. In ASAP7 the
gap is smaller (CAM compares are cheap in standard cells), and pumice's
largest cost turns out to be a DFI crossing its board build does not use
(5.3).

## 7. What we learned

1. **On sequential and one-row traffic the bus is the limit for every
   controller.** All three sit at 92-97 % of the peak, at every burst length.
   No scheduler improves on that.
2. **The DDR2 controllers' lead over LiteDRAM is hiding row changes behind
   other banks' data.** It is up to 3.2x on banks-in-turn traffic at 4-beat
   bursts, shrinks as bursts grow (2.1x at 8, 1.5x at 16), and is about 4x
   with several threads, where LiteDRAM falls to 70 MB/s.
3. **The scheduler earns that lead, not the store.** Granite and pumice share
   BANK_PICK and agree to 0.04 on every pattern x burst-length cell.
4. **Granite does pumice's job in 0.30x the LUT and 0.43x the ASAP7 core.**
   The front two entries of a per-bank FIFO are enough for these workloads
   once the sibling hold uses them: 0.995 over 285 cells.
5. **What is left between them is the direction policy**, on cells where
   reads and writes run together (granite ahead by 3-8 % on five, pumice
   ahead by 8-27 % on four), plus, in the model only, read / write mixes
   and refill / write-back traffic the board suite under-samples.
6. **The record store costs latency** (about 4x on streaming reads at equal
   bandwidth) and LUT (a 19k-LUT store against a 3k one).
7. **Pumice's biggest ASAP7 cost is a DFI clock crossing its board build
   does not use**: 45 % of its core. Granite's core is 54 % combinational
   logic, 36 % flip-flops and 9 % SRAM.
8. **Idle gaps and one-thread half-burst traffic measure the harness**, not
   the controllers: all three tie wherever the injector sets the rate.

## Appendix A: builds, data and reproduce

| controller | clock | bitstream | built from | setup slack (0.2 ns uncertainty budgeted) |
|--------------|--------|--------------------------|----------------|----------------|
| LiteDRAM | 75 MHz | `litedram_char.bit` (the 75 MHz build of the 2026-10-29 sweep; it reports `clk_hz=75000000`) | LiteX, unchanged since | met |
| LiteDRAM | 100 MHz | `litedram_char_100mhz_2026-10-31.bit` (hx100) | LiteX, unchanged since | +0.182 ns |
| granite FPGA SKU, per-bank FIFO store | 75 MHz | `sku75celltune` (`targets/granite`, ExtraTimingOpt placement) | d553caf7a | +0.536 ns, 0 failing |
| granite FPGA SKU, per-bank FIFO store (12-18 edition, for the deltas) | 75 MHz | `sku75gfifo` | 959490acf | +0.611 ns, 0 failing |
| granite FPGA SKU, record store (Appendix C.3 only) | 75 MHz | `sku75b20` | b1a0f1b84 | +0.141 ns, 0 failing |
| pumice FPGA SKU | 75 MHz | `sku75b20` (`build-perf`, ExtraTimingOpt placement) | b1a0f1b84 | +0.068 ns, 0 failing |
| granite FPGA SKU | 100 MHz | `sku100celltune` (`targets/granite`, `GRANITE_SYS_100`, ExtraTimingOpt placement) | 11db54463 | +0.023 ns, 0 failing |
| granite FPGA SKU (12-05 edition, for the deltas) | 100 MHz | `ddr2_char_granite_sku100_bug005_2026-11-29.bit` | 9fd6fe3e7 | +0.261 ns, 0 failing |

: The builds measured. Setup slack is the worst setup path's margin after
  routing, with the 0.2 ns clock uncertainty in the XDC; positive means timing
  is met.

**Runs.**

- **LiteDRAM's CSVs** are its 10-29 (75 MHz) and 10-31 (100 MHz) sweeps,
  with `multigen` re-run on 2026-12-05 on the same bitstreams. LiteDRAM has
  not changed. The scenario set of every profile is identical to today's.
- **Pumice** was run on 2026-12-18 (`sku75b20`), eight profiles, one
  programming. Its RTL has not changed since b1a0f1b84, and the shared fix of
  959490acf (BUG-010) leaves it identical: the simulation proxy returns the
  same 285 cells, in every column, at b1a0f1b84 and at d553caf7a.
- **Granite** was run on 2026-12-20 (`sku75celltune`, `sku100celltune`), one
  programming each. Its `multigen` figures are the re-run with the pruned
  cell-tuning table (Appendix C.1); the first run is kept as
  `char_granite_sku75celltune16_multigen_2026-12-20.csv`.
- **One run size**: all three at `--txn-scale 4000` (32,000 transactions per
  cell).
- **One host**, the ISSUE-013 one: a cell is ok only if every reader it
  launched is clean, and every region stays inside the device.

**Build tags.** A run tag names the bitstream and the run.

- `sku75` and `sku100` are the 75 MHz and 100 MHz SKU builds.
- `celltune` is the 12-20 granite: the sibling hold, and the host's per-cell
  direction register (d553caf7a; 11db54463 at 100 MHz).
- `gfifo` is the 12-18 granite: back on the per-bank FIFO store, 959490acf.
- `b20` is pumice and the record-store granite of Appendix C.3: both from
  b1a0f1b84, 2026-12-18 (memory-controllers BUG-020).
- `fin` is the 12-17 edition's build (c0d1128fd); `fin2` is the same
  bitstreams on a second programming.
- `iss018` is the build of 2026-12-16 (memory-controllers ISSUE-018).
- `head` marks a build from the branch head of its day; `fr38` is the pumice
  FR-FCFS build of 2026-12-05; `s4k` means a run at `--txn-scale 4000`.
- `r13` marks a re-run with the memory-controllers ISSUE-013 host.

**Reproduce.**

```bash
cd ddr2-characterization/char_results
python3 compare_three_way.py sweep75 2026-10-29 sku75celltune 2026-12-20 sku75b20 2026-12-18
python3 compare_three_way.py hx100 2026-10-31 sku100celltune 2026-12-20 - -
python3 plot_three_way.py      # the twelve figures, into plots/three_way_2026-12-22/
```

- Earlier editions' tables: `compare_three_way.py sweep75 2026-10-29
  sku75gfifo 2026-12-18 sku75b20 2026-12-18` (12-18, FIFO-store granite),
  `... sku75b20 2026-12-18 sku75b20 2026-12-18` (the record-store granite),
  `... sku75fin 2026-12-17 sku75fin 2026-12-17` (12-17) and
  `... sku75head 2026-11-29 sku75fr38s4k 2026-12-05` (12-05). `RETAKES` in
  `compare_three_way.py` substitutes the ISSUE-013 `multigen` re-runs for
  the older sets.
- **FPGA area**: `report_utilization -hierarchical -hierarchical_depth 10`
  on each build's routed checkpoint (`fpga/build/vivado_project/ddr2_char.runs/impl_1/
  *_routed.dcp` after `make bitstream`). The checkpoints are not committed;
  rebuild from the commit in the builds table to regenerate one. The figures
  above are the record.
- **ASAP7 area**: `asap7_area.py --root <tree> --top <top> --filelist <.f>
  --out <dir> -G ...` on a `git archive` of each commit, with that tree's
  `env_python` sourced; the parameters are those of 5.3. `asap7_tables.py
  <runs dir> <csv>` rolls the four runs into the two tables of 5.3 and
  `csv/asap7_area_2026-12-22.csv`.

PDF: `NexysA7/mem-ctrl-ip-ddr2/docs/LiteDRAM_granite_pumice_Comparison_2026-12-22.pdf`
(the IP group's docs folder, beside the other mem-ctrl board books), built by
`docs/generate_compare_pdf.sh` (the house pipeline, the guide's fonts and
title header; its index and style file are in `docs/compare_three_way/`). The
CSVs are in `csv/` beside this file.

## Appendix B: per-profile tables

### B.1 75 MHz

How to read these tables. Each row is one scenario (one address pattern) of the profile. The first columns are write / read MB/s with each controller's shipped configuration (granite and pumice `defaults`; LiteDRAM has one configuration). The last columns are granite's and pumice's write / read divided by LiteDRAM's for the same scenario: 2.00 / 1.50 means twice LiteDRAM's write bandwidth and 1.5 times its read bandwidth; below 1.00 means slower than LiteDRAM.

#### every  (17 scenarios; mismatched beats 0; cells not ok 0)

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

#### windows  (3 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| mixed_bl8 | 119 / 119 | 232 / 416 | 276 / 424 | 1.96 / 3.50 | 2.32 / 3.57 |
| row_thrash_bl8 | 271 / 278 | 574 / 574 | 574 / 578 | 2.12 / 2.06 | 2.12 / 2.07 |
| random_bl8 | 286 / 298 | 545 / 563 | 540 / 573 | 1.90 / 1.89 | 1.89 / 1.92 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.99x, read 2.39x; pumice write 2.10x, read 2.42x

#### half_threads  (16 scenarios; mismatched beats 0; cells not ok 0)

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

#### half_burst  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair | 243 / 286 | 290 / 290 | 290 / 289 | 1.19 / 1.01 | 1.19 / 1.01 |
| half_oct | 243 / 286 | 290 / 290 | 289 / 289 | 1.19 / 1.01 | 1.19 / 1.01 |
| half_pair_sweep | 55 / 67 | 55 / 67 | 55 / 67 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_oct_sweep | 55 / 67 | 55 / 67 | 55 / 67 | 1.00 / 1.00 | 1.00 / 1.00 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.09x, read 1.01x; pumice write 1.09x, read 1.01x

#### half_burst8  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair | 70 / 71 | 287 / 287 | 288 / 288 | 4.12 / 4.04 | 4.14 / 4.06 |
| half_oct | 70 / 71 | 287 / 287 | 288 / 288 | 4.12 / 4.04 | 4.14 / 4.06 |
| half_pair_sweep | 70 / 71 | 218 / 264 | 218 / 263 | 3.13 / 3.72 | 3.13 / 3.70 |
| half_oct_sweep | 70 / 71 | 218 / 263 | 218 / 262 | 3.13 / 3.71 | 3.13 / 3.68 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 3.59x, read 3.87x; pumice write 3.60x, read 3.87x

#### half_gap  (8 scenarios; mismatched beats 0; cells not ok 0)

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

#### concurrent  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| incremental_bl8 | 124 / 124 | 286 / 286 | 269 / 269 | 2.31 / 2.31 | 2.18 / 2.18 |
| row_major_bl8 | 143 / 143 | 287 / 287 | 267 / 267 | 2.01 / 2.01 | 1.87 / 1.87 |
| col_major_bl8 | 124 / 124 | 177 / 177 | 170 / 170 | 1.43 / 1.43 | 1.37 / 1.37 |
| col_major_interleaved_bl8 | 123 / 123 | 262 / 262 | 284 / 284 | 2.13 / 2.13 | 2.31 / 2.31 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.94x, read 1.94x; pumice write 1.90x, read 1.90x

#### multigen  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| incremental_bl8 | 93 / 186 | 140 / 281 | 174 / 349 | 1.51 / 1.51 | 1.87 / 1.87 |
| row_major_bl8 | 106 / 211 | 190 / 380 | 181 / 362 | 1.80 / 1.80 | 1.72 / 1.72 |
| col_major_bl8 | 94 / 187 | 121 / 243 | 117 / 233 | 1.29 / 1.29 | 1.24 / 1.24 |
| col_major_interleaved_bl8 | 82 / 164 | 149 / 299 | 189 / 378 | 1.82 / 1.82 | 2.30 / 2.30 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.59x, read 1.59x; pumice write 1.74x, read 1.74x

#### Summary: geometric mean of the per-scenario multiples of LiteDRAM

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

### B.2 100 MHz

How to read these tables. Each row is one scenario (one address pattern) of the profile. The first columns are write / read MB/s with each controller's shipped configuration (granite and pumice `defaults`; LiteDRAM has one configuration). The last columns are granite's and pumice's write / read divided by LiteDRAM's for the same scenario: 2.00 / 1.50 means twice LiteDRAM's write bandwidth and 1.5 times its read bandwidth; below 1.00 means slower than LiteDRAM.

#### every  (17 scenarios; mismatched beats 0; cells not ok 0)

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

#### windows  (3 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| mixed_bl8 | 159 / 159 | 306 / 609 | 1.92 / 3.82 |
| row_thrash_bl8 | 364 / 368 | 771 / 771 | 2.12 / 2.09 |
| random_bl8 | 383 / 397 | 729 / 754 | 1.90 / 1.90 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.98x, read 2.48x

#### half_threads  (16 scenarios; mismatched beats 0; cells not ok 0)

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

#### half_burst  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| half_pair | 324 / 383 | 388 / 388 | 1.20 / 1.01 |
| half_oct | 324 / 383 | 388 / 388 | 1.20 / 1.01 |
| half_pair_sweep | 73 / 89 | 73 / 89 | 1.00 / 1.00 |
| half_oct_sweep | 73 / 89 | 73 / 89 | 1.00 / 1.00 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.09x, read 1.01x

#### half_burst8  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| half_pair | 94 / 95 | 385 / 385 | 4.08 / 4.03 |
| half_oct | 94 / 95 | 385 / 385 | 4.08 / 4.03 |
| half_pair_sweep | 94 / 95 | 291 / 351 | 3.08 / 3.68 |
| half_oct_sweep | 94 / 95 | 290 / 352 | 3.08 / 3.69 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 3.55x, read 3.85x

#### half_gap  (8 scenarios; mismatched beats 0; cells not ok 0)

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

#### concurrent  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| incremental_bl8 | 167 / 167 | 383 / 383 | 2.29 / 2.29 |
| row_major_bl8 | 192 / 192 | 385 / 385 | 2.00 / 2.00 |
| col_major_bl8 | 167 / 167 | 236 / 236 | 1.41 / 1.41 |
| col_major_interleaved_bl8 | 164 / 164 | 350 / 350 | 2.14 / 2.14 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.93x, read 1.93x

#### multigen  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | granite vs LiteDRAM, W / R |
|----------------------|------------|------------|--------------|
| incremental_bl8 | 126 / 252 | 187 / 374 | 1.49 / 1.49 |
| row_major_bl8 | 142 / 284 | 255 / 510 | 1.79 / 1.79 |
| col_major_bl8 | 126 / 252 | 163 / 325 | 1.29 / 1.29 |
| col_major_interleaved_bl8 | 110 / 220 | 200 / 401 | 1.82 / 1.82 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.58x, read 1.58x

#### Summary: geometric mean of the per-scenario multiples of LiteDRAM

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

## Appendix C: what each earlier edition changed

The page was first published on 2026-11-29, at the Micro Architect's request
for a current comparison of LiteDRAM, granite and pumice that also compares
area.

- **2026-11-29:** first published.
- **2026-11-30:** pumice re-measured after memory-controllers MC-031.
- **2026-12-05:** pumice re-measured as fr38; every reader of a multi-reader
  cell checked (memory-controllers ISSUE-013); one run size for all three.
- **2026-12-17:** granite and pumice both re-measured on the record store and
  the BANK_PICK scheduler (c0d1128fd), area re-measured (C.4).
- **2026-12-18:** granite and pumice re-measured from b1a0f1b84 with the
  write-starvation changes of ISSUE-025 (C.3); later the same day granite
  rebuilt on the per-bank FIFO store (959490acf, C.2).
- **2026-12-20:** granite re-measured at 75 and 100 MHz with the close-page
  sibling hold and the per-cell direction register (C.1).
- **2026-12-22 (this edition):** reorganised around the knobs
  (ISSUE-027); ASAP7 split by cell class from a new synthesis run
  (ISSUE-026). No board figure changed.

The subsections below are each edition's account as published, with "this
edition" read as that edition.

### C.1 The 2026-12-20 edition: the sibling hold and the per-cell direction register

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
  run. The `multigen` figures are the re-run; the first run is kept
  as `char_granite_sku75celltune16_multigen_2026-12-20.csv`. The 100 MHz
  run (`sku100celltune`) already ran the pruned table.
- In the `defaults` columns that touches seven cells: the mixed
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

### C.2 The 2026-12-18 edition: granite back on the per-bank FIFO store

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

### C.3 ISSUE-025 and BUG-020 (2026-12-18, earlier the same day, record-store granite)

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

### C.4 The 2026-12-17 edition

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

### C.5 memory-controllers BUG-006, found by this comparison (2026-11-29)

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

### C.6 The editions before 12-17

Every earlier edition is in git history; the 12-05, 12-17, 12-18 and 12-20 PDFs
are in `NexysA7/mem-ctrl-ip-ddr2/docs/Archived/`. The 12-17 edition's account of the mixed window
(granite 579 MB/s read, pumice 418, ISSUE-025 open) is superseded by C.3.
The earlier editions' account of pumice's 16-entry pool (MC-031), the
FR-FCFS work (MC-032, MC-033, BUG-007, MC-035, ISSUE-012) and the run-size
correction is superseded: pumice no longer runs the FR-FCFS core and has the
record store in place of the pooled CAM store those editions measured.
Granite is back on the per-bank FIFO store those editions measured, with
the fixes made since.
