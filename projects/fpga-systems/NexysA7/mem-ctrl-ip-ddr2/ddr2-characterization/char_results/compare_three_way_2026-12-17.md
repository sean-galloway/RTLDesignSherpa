# LiteDRAM vs granite vs pumice on the Nexys A7: performance and area (2026-12-17)

The Micro Architect asked, on 2026-11-29, for a current performance comparison of
LiteDRAM, granite and pumice that also compares area. This page is that
comparison:

- all three controllers measured on the board;
- at one clock;
- through one harness and one host program;
- with controller-only area from the routed checkpoints.

This is the fourth edition.

- **2026-11-29:** first published.
- **2026-11-30:** pumice re-measured after memory-controllers MC-031.
- **2026-12-05:** pumice re-measured as fr38; every reader of a multi-reader
  cell checked (memory-controllers ISSUE-013); one run size for all three.
- **2026-12-17 (this edition):**
  - Granite and pumice are both re-measured, built from one commit
    (c0d1128fd). Both now hold their requests in the record store, and both
    schedule with the BANK_PICK scheduler.
  - The area is re-measured from the two new routed checkpoints.
  - The 100 MHz section is carried over unchanged from 2026-12-05 and is
    **not re-measured**: its granite is the FIFO-store granite of 11-29.

LiteDRAM's figures are its earlier runs (with the 2026-12-05 `multigen`
re-runs). LiteDRAM has not changed.

## Abbreviations

| Abbreviation | Meaning |
|------------------|------------------------------------------------------------|
| ACT | DRAM Activate command: opens a row in a bank |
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
| UART | Universal asynchronous receiver-transmitter: the host link |
| ZQCS | Short ZQ calibration: periodic output-driver impedance recalibration (LPDDR2, DDR3) |

: Abbreviations

**Build tags.** A run tag names the bitstream and the run.

- `sku75` and `sku100` are the 75 MHz and 100 MHz SKU builds.
- `fin` is this edition's build: granite and pumice from c0d1128fd,
  2026-12-17. `fin2` is the same bitstreams on a second programming.
- `iss018` is the build of 2026-12-16 (memory-controllers ISSUE-018), the
  last board pass before this one.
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
  | granite | 26,131 | 9,075 | 11.6x |
  | pumice | 27,025 | 10,163 | 12.0x |

  Granite and pumice each use 2 block RAMs (RAMB36). The record store is
  about three quarters of each: 18,860 LUT in granite, 19,220 in pumice.
- **Streaming is a tie.** On sequential and one-row-at-a-time traffic all
  three move 92-97 % of the 600 MB/s bus peak in each direction.
- **Where the DDR2 controllers lead:**
  - A new row on every burst across the banks: granite and pumice 574 / 574
    MB/s (write / read), LiteDRAM 277 / 280.
  - Random traffic on four threads: granite and pumice 540 / 573, LiteDRAM
    286 / 298.
  - Four threads at once, half-burst transfers: granite and pumice 288 / 288,
    LiteDRAM 70 / 71.
- **Granite against pumice.** On the record store the two are one
  controller in all but a few defaults:
  - within 1 % of each other on every cell of the eight profiles but one;
  - the exception is the mixed read / write window, where granite reads
    579 MB/s and pumice 418 (writes 271 / 272). That is deterministic and is
    filed as memory-controllers ISSUE-025;
  - granite is 894 LUT smaller.
- **Per LUT, LiteDRAM wins every workload** (Figure 2), four threads
  included: 31 read MB/s per 1,000 LUT against 11 for each DDR2 controller.
- **Read latency under load is about 3x the 12-05 edition's** at the same
  bandwidth: granite's sequential reads average 182 cycles from AR to first
  data, against 57.5 on the FIFO store. The unloaded floor moved 4 cycles.
  Filed as memory-controllers ISSUE-024 (below).
- **At 100 MHz** this edition re-measured nothing (see that section).

## What changed in this edition (2026-12-17)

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

**A second programming.** Each bitstream was programmed and run twice
(`fin`, `fin2`). The tables use the first run.

## Previous editions

The three earlier editions are in git history; the 12-05 PDF is in
`docs/Archived/`. Their account of pumice's 16-entry pool (MC-031), the
FR-FCFS work (MC-032, MC-033, BUG-007, MC-035, ISSUE-012) and the run-size
correction is superseded: pumice no longer runs the FR-FCFS core, and both
controllers have the record store in place of the per-bank FIFO and pooled
CAM stores those editions measured.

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
| granite FPGA SKU | 75 MHz | `sku75fin` (`targets/granite`, ExtraTimingOpt placement) | c0d1128fd | +0.027 ns, 0 failing |
| pumice FPGA SKU | 75 MHz | `sku75fin` (`build-perf`, ExtraTimingOpt placement) | c0d1128fd | +0.039 ns, 0 failing |
| granite FPGA SKU | 100 MHz | `ddr2_char_granite_sku100_bug005_2026-11-29.bit` (12-05 edition, FIFO store, not rebuilt) | 9fd6fe3e7 | +0.261 ns, 0 failing |

: The builds measured. Setup slack is the worst setup path's margin after
  routing, with the 0.2 ns clock uncertainty in the XDC; positive means timing
  is met.

- **Harness and host.** One harness, `char_engine_block` (4 writers + 4
  readers), and one host program (`pumice_char` profiles). DDR2-300 x16, BL4,
  DFI 1:2. The controller clock is read from the bitstream (`BUILD_CLK_HZ`).
- **LiteDRAM's CSVs** are its 10-29 (75 MHz) and 10-31 (100 MHz) sweeps,
  with `multigen` re-run on 2026-12-05 on the same bitstreams. The scenario
  set of every profile is identical to today's.
- **Granite and pumice** were each run on 2026-12-17, eight profiles, then
  programmed and run a second time (`sku75fin2`).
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

| | LiteDRAM | granite 75 MHz | pumice 75 MHz | granite 100 MHz (12-05 edition, FIFO store) |
|----------------------|------------------|--------------|--------------|--------------|
| instance measured | `litedram_core` minus `VexRiscv` and the `a7ddrphy` cells | `granite_top_geared` | `pumice_top_geared` | `granite_top_geared` |
| LUT | about 2,260 | 26,131 | 27,025 | 7,399 |
| of which LUTRAM | 235 | 316 | 360 | 414 |
| FF | about 1,580 | 9,075 | 10,163 | 5,561 |
| RAMB36 / RAMB18 | 3 at most / 1 | 2 / 0 | 2 / 0 | 2 / 0 |
| DSP | 0 | 0 | 0 | 0 |
| LUT as a multiple of LiteDRAM's | 1.0x | 11.6x | 12.0x | 3.3x |
| LUT in the controller core / in its CSR block | one flat module | 25,369 / 852 | 26,373 / 668 | 7,085 / 324 |

: Controller-only area: one column per build, one resource per row. The
  100 MHz column is the 11-29 FIFO-store build, not rebuilt for this edition.

### Figure 1: Controller area at 75 MHz

![Controller area at 75 MHz: whole-controller LUT and FF (left), and granite's and pumice's LUT by block (right)](plots/three_way_2026-12-17/fig1_area.png)

- **LiteDRAM is an upper bound**, measured the same way as on 11-09.
  - `litedram_core` is 4,400 LUT / 3,356 FF. Subtract the `VexRiscv` CPU
    subtree (1,933 / 1,278) and the `a7ddrphy` cells (208 / 496).
  - What remains still holds the SoC glue: Wishbone, the CSR bus and the
    UART.
  - Of its 13 RAMB36 / 9 RAMB18, the CPU, the BIOS ROM and its SRAM take all
    but 3 / 1.
  - Its checkpoint is the 100 MHz build. LiteDRAM's controller is the same
    netlist at 75.
- **granite, 75 MHz** (c0d1128fd):
  - Record store 18,860 LUT: the read CAM 8,601, the write CAM 8,260 (its
    fill queue 1,433, of which 1,321 is the FIFO's control), the read heads
    880 and the write heads 1,130.
  - Scheduler plane 5,054 (BANK_PICK, bank timers, page policy, refresh).
  - AXI intakes and read return 951; DFI plane 417; init plane 110; CSR
    block 852.
- **pumice, 75 MHz** (c0d1128fd):
  - Record store 19,220 LUT: the read CAM 8,530, the write CAM 7,568 (fill
    queue 1,628, control 1,515), the read heads 941 and the write heads 2,152.
  - Scheduler plane 5,680; AXI intakes and read return 911; DFI plane 457;
    init plane 119; CSR block 668.
- **Against the 12-05 edition:** granite 7,206 -> 26,131 LUT and pumice
  13,300 -> 27,025. The record store replaced granite's 2,953-LUT per-bank
  FIFO store and pumice's 2,906-LUT pooled CAM store, and pumice's scheduler
  fell from 8,193 to 5,680 with the FR-FCFS core gone. The board designs are
  close to full: the granite board design is 58,440 LUT (92.2 %) in 99.1 % of
  the slices, pumice's 53,537 LUT (84.4 %) in 97.8 %.
- **The write-fill queue's control logic** (1.3-1.5k LUT for a FIFO
  controller) is out of proportion to its job and is the first place to look
  for area.

### Figure 2: Read bandwidth per 1,000 controller LUT, 75 MHz

![Read bandwidth per 1,000 controller LUT at 75 MHz, on four workloads](plots/three_way_2026-12-17/fig2_read_per_lut_75mhz.png)

Figure 2 divides a read figure from the performance section by the
controller's LUT count in thousands: the bandwidth each LUT buys.

- LiteDRAM's small controller buys the most per LUT on every workload.
- At four threads, where the 12-05 edition had granite ahead (40 against
  LiteDRAM's 31), granite and pumice now buy 11 each: the bandwidth held and
  the area grew 3.6x.

## Performance, 75 MHz

### Figure 3: Write and read bandwidth on eight workloads, 75 MHz

![Write and read MB/s on eight workloads at 75 MHz, shipped defaults](plots/three_way_2026-12-17/fig3_headline_75mhz.png)

| workload (profile / scenario) | LiteDRAM | granite | pumice |
|------------------------------------|-------------|-------------|-------------|
| sequential, 8-beat bursts (`every` / `incremental_bl8`) | 554 / 564 (48) | 579 / 578 (192) | 579 / 578 (192) |
| one row at a time, 8-beat (`every` / `row_major_bl8`) | 569 / 580 (48) | 578 / 580 (192) | 578 / 580 (192) |
| new row every burst, one bank, 8-beat (`every` / `col_major_bl8`) | 304 / 386 (53) | 333 / 386 (384) | 333 / 386 (384) |
| new row every burst, banks in turn, 4-beat (`every` / `col_major_interleaved_bl4`) | 180 / 184 (52) | 578 / 570 (96) | 578 / 570 (96) |
| new row every burst, banks in turn, 8-beat (`every` / `col_major_interleaved_bl8`) | 277 / 280 (86) | 574 / 574 (192) | 574 / 574 (192) |
| random, 4 threads (`windows` / `random_bl8`) | 286 / 298 (64) | 540 / 573 (192) | 540 / 573 (192) |
| two rows of one bank in turn, 4 threads (`windows` / `row_thrash_bl8`) | 271 / 278 (92) | 574 / 578 (192) | 574 / 578 (192) |
| reads and writes mixed, 4 threads (`windows` / `mixed_bl8`) | 119 / 119 | 271 / 579 | 272 / 418 |
| 4 threads, half-burst transfers (`half_threads` / `half_pair_thr4`) | 70 / 71 (25) | 288 / 288 (48) | 288 / 288 (48) |
| 1 writer + 1 reader at once, sequential (`concurrent` / `incremental_bl8`) | 124 / 124 | 283 / 283 | 283 / 283 |
| 1 writer + 1 reader at once, new row every burst (`concurrent` / `col_major_bl8`) | 124 / 124 | 179 / 179 | 176 / 176 |
| 1 writer + 2 readers at once, one row at a time (`multigen` / `row_major_bl8`) | 106 / 211 | 190 / 380 | 188 / 376 |

: Headline cells at 75 MHz, shipped defaults. Each cell is write MB/s /
  read MB/s (peak 600 each way). The number in brackets is the average read
  latency in controller cycles from a read request to its first data beat,
  the log2-histogram estimate every edition has used (coarse: its bins sit at
  48, 96, 192 and 384). The exact means are under "What changed".

### Figure 4: Granite and pumice as a multiple of LiteDRAM, per profile, 75 MHz

![Granite's and pumice's write and read as a multiple of LiteDRAM, per profile, 75 MHz](plots/three_way_2026-12-17/fig4_profiles_75mhz.png)

| profile | scenarios | granite write | granite read | pumice write | pumice read |
|------------------|-----------|-------------|-------------|-------------|-------------|
| every | 17 | 1.24x | 1.20x | 1.24x | 1.20x |
| windows | 3 | 2.09x | 2.69x | 2.09x | 2.41x |
| half_threads | 16 | 3.53x | 3.41x | 3.53x | 3.41x |
| half_burst | 4 | 1.09x | 1.01x | 1.09x | 1.01x |
| half_burst8 | 4 | 3.60x | 3.86x | 3.60x | 3.87x |
| half_gap | 8 | 1.02x | 1.00x | 1.02x | 1.00x |
| concurrent | 4 | 1.98x | 1.98x | 1.96x | 1.96x |
| multigen | 4 | 1.81x | 1.81x | 1.77x | 1.77x |

: Each profile summarised as one multiple of LiteDRAM per direction, 75 MHz.
  For every scenario of the profile, granite's (or pumice's) MB/s is divided
  by LiteDRAM's in the same direction. The cell is the geometric mean of
  those multiples, so 1.24x means 24 % more than LiteDRAM, typically, over
  the profile. The per-scenario figures behind each cell are in the
  per-profile tables at the end.

### Figure 5: The thread sweep, 75 MHz

![The thread sweep: half_pair write and read MB/s on 1 to 8 threads, 75 MHz](plots/three_way_2026-12-17/fig5_threads_75mhz.png)

How to read it:

- **Streaming is a tie at the bus.** All three move 92-97 % of peak on
  sequential and one-row-at-a-time walks. No scheduler can beat the bus there.
- **Bank-interleaved and random traffic is where the DDR2 controllers earn
  their area.**
  - With 4- and 8-beat bursts, LiteDRAM serves the banks-in-turn walk at
    31-47 % of peak; granite and pumice serve it at 95-96 % both ways.
  - On the random window both read 1.9x LiteDRAM.
- **Threads (Figure 5).** With one thread, granite and pumice reach the
  half-burst ceiling of about 290 MB/s; LiteDRAM writes 243 and reads 286.
  From two threads on LiteDRAM's in-order per-bank machines fall to 71 MB/s,
  while granite and pumice hold 288 in both directions.
- **Several streams at once** (`concurrent`, `multigen`) are where the record
  store moved granite most: 1.98x and 1.81x LiteDRAM, from 1.80x and 1.57x.
  Pumice is within 2 % of granite on each.
- **The mixed window** is the one cell where the two differ: granite reads
  579 MB/s, pumice 418, both writing 271-272. Both repeat to 0.3 MB/s across
  the 12-16 and 12-17 builds, so this is a difference in the controllers, not
  run-to-run spread. memory-controllers ISSUE-025 asks which default it is.
- **Latency is the record store's cost.** The bracketed figures above are
  4x the 12-05 edition's on most streaming cells, at the same bandwidth; see
  "What changed in this edition" and memory-controllers ISSUE-024.

## Performance, 100 MHz (granite and LiteDRAM)

**Not re-measured for this edition.** This section is the 12-05 edition's,
unchanged: its granite is the FIFO-store build of 11-29, before the record
store. It stays as the last 100 MHz record until granite is rebuilt and run at
100 MHz on the record store. Pumice's board point is 75 MHz, so at 100 MHz
only granite and LiteDRAM run. The bus peak is 800 MB/s each way.

| workload (profile / scenario) | LiteDRAM | granite |
|----------------------------------------|----------------|--------------------|
| sequential, 8-beat (`every` / `incremental_bl8`) | 746 / 756 | 776 / 777 |
| new row every burst, banks in turn, 8-beat (`every` / `col_major_interleaved_bl8`) | 368 / 372 | 771 / 771 |
| random, 4 threads (`windows` / `random_bl8`) | 383 / 397 | 729 / 754 |
| reads and writes mixed, 4 threads (`windows` / `mixed_bl8`), three runs | 159 / 159 | 301 / 562, 278 / 279, 301 / 563 |
| 4 threads, half-burst transfers (`half_threads` / `half_pair_thr4`) | 94 / 95 | 385 / 385 |

: Headline cells at 100 MHz, shipped defaults: write MB/s / read MB/s (peak 800 each way)

### Figure 6: Granite as a multiple of LiteDRAM, per profile, 100 MHz

![Granite's write and read as a multiple of LiteDRAM, per profile, 100 MHz](plots/three_way_2026-12-17/fig6_profiles_100mhz.png)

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
python3 compare_three_way.py sweep75 2026-10-29 sku75fin 2026-12-17 sku75fin 2026-12-17
python3 compare_three_way.py hx100 2026-10-31 sku100head 2026-11-29 - -
python3 plot_three_way.py      # the six figures, into plots/three_way_2026-12-17/
```

`compare_three_way.py sweep75 2026-10-29 sku75head 2026-11-29 sku75fr38s4k
2026-12-05` reproduces the 12-05 edition's tables. `RETAKES` in
`compare_three_way.py` substitutes the ISSUE-013 `multigen` re-runs for the
older sets (`char_litedram_sweep75r13_*`, `char_litedram_hx100r13_*`,
`char_granite_sku75headr13_*`, `char_granite_sku100headr13_*`); this
edition's granite and pumice sets need none.

Area: `report_utilization -hierarchical -hierarchical_depth 10` on each
build's routed checkpoint (`fpga/build/vivado_project/ddr2_char.runs/impl_1/
*_routed.dcp` after `make bitstream`; the checkpoints are not committed; rebuild
from the commit in the builds table to regenerate one). The figures above
are the record.

PDF: `docs/LiteDRAM_granite_pumice_Comparison_2026-12-17.pdf`, built by
`docs/generate_compare_pdf.sh` (the house pipeline, the guide's fonts and title
header; its index and style file are in `docs/compare_three_way/`). The CSVs
are in `csv/` beside this file.

## Per-profile tables, 75 MHz

How to read these tables. Each row is one scenario (one address pattern) of the profile. The first columns are write / read MB/s with each controller's shipped configuration (granite and pumice `defaults`; LiteDRAM has one configuration). The last columns are granite's and pumice's write / read divided by LiteDRAM's for the same scenario: 2.00 / 1.50 means twice LiteDRAM's write bandwidth and 1.5 times its read bandwidth; below 1.00 means slower than LiteDRAM.

### 75 MHz, every  (17 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| incremental_bl4 | 554 / 564 | 579 / 579 | 579 / 579 | 1.04 / 1.03 | 1.04 / 1.03 |
| incremental_bl8 | 554 / 564 | 579 / 578 | 579 / 578 | 1.05 / 1.03 | 1.05 / 1.03 |
| incremental_bl16 | 554 / 564 | 579 / 578 | 579 / 578 | 1.05 / 1.02 | 1.05 / 1.02 |
| row_major_bl4 | 569 / 579 | 578 / 580 | 578 / 580 | 1.02 / 1.00 | 1.02 / 1.00 |
| row_major_bl8 | 569 / 580 | 578 / 580 | 578 / 580 | 1.02 / 1.00 | 1.02 / 1.00 |
| row_major_bl16 | 569 / 580 | 578 / 580 | 578 / 580 | 1.02 / 1.00 | 1.02 / 1.00 |
| col_major_bl4 | 208 / 290 | 234 / 290 | 234 / 290 | 1.13 / 1.00 | 1.13 / 1.00 |
| col_major_bl8 | 304 / 386 | 333 / 386 | 333 / 386 | 1.10 / 1.00 | 1.10 / 1.00 |
| col_major_bl16 | 396 / 464 | 423 / 465 | 423 / 465 | 1.07 / 1.00 | 1.07 / 1.00 |
| col_major_interleaved_bl4 | 180 / 184 | 578 / 570 | 578 / 570 | 3.21 / 3.09 | 3.21 / 3.09 |
| col_major_interleaved_bl8 | 277 / 280 | 574 / 574 | 574 / 574 | 2.07 / 2.05 | 2.07 / 2.05 |
| col_major_interleaved_bl16 | 377 / 380 | 574 / 574 | 574 / 574 | 1.52 / 1.51 | 1.52 / 1.51 |
| col_major_bl8_multiid | 304 / 386 | 333 / 386 | 333 / 386 | 1.10 / 1.00 | 1.10 / 1.00 |
| col_major_bl8_gap | 282 / 300 | 282 / 300 | 282 / 300 | 1.00 / 1.00 | 1.00 / 1.00 |
| incremental_bl8_multiid | 554 / 564 | 579 / 578 | 579 / 578 | 1.04 / 1.02 | 1.04 / 1.02 |
| row_major_bl8_multiid | 569 / 579 | 578 / 580 | 578 / 580 | 1.02 / 1.00 | 1.02 / 1.00 |
| col_major_interleaved_bl8_multiid | 277 / 280 | 574 / 574 | 574 / 574 | 2.07 / 2.05 | 2.07 / 2.05 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.24x, read 1.20x; pumice write 1.24x, read 1.20x

### 75 MHz, windows  (3 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| mixed_bl8 | 119 / 119 | 271 / 579 | 272 / 418 | 2.28 / 4.88 | 2.29 / 3.52 |
| row_thrash_bl8 | 271 / 278 | 574 / 578 | 574 / 578 | 2.12 / 2.07 | 2.12 / 2.07 |
| random_bl8 | 286 / 298 | 540 / 573 | 540 / 573 | 1.89 / 1.92 | 1.89 / 1.92 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 2.09x, read 2.69x; pumice write 2.09x, read 2.41x

### 75 MHz, half_threads  (16 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair_thr1 | 243 / 286 | 289 / 289 | 289 / 289 | 1.19 / 1.01 | 1.19 / 1.01 |
| half_pair_thr2 | 71 / 72 | 289 / 289 | 289 / 289 | 4.09 / 4.01 | 4.09 / 4.01 |
| half_pair_thr3 | 70 / 71 | 288 / 289 | 288 / 289 | 4.11 / 4.04 | 4.11 / 4.04 |
| half_pair_thr4 | 70 / 71 | 288 / 288 | 288 / 288 | 4.14 / 4.06 | 4.14 / 4.06 |
| half_pair_thr5 | 70 / 71 | 288 / 288 | 288 / 288 | 4.14 / 4.06 | 4.14 / 4.06 |
| half_pair_thr6 | 70 / 71 | 288 / 288 | 288 / 288 | 4.14 / 4.06 | 4.14 / 4.06 |
| half_pair_thr7 | 70 / 71 | 288 / 288 | 288 / 288 | 4.14 / 4.06 | 4.14 / 4.06 |
| half_pair_thr8 | 70 / 71 | 288 / 288 | 288 / 288 | 4.14 / 4.06 | 4.14 / 4.06 |
| half_oct_thr1 | 243 / 286 | 289 / 289 | 290 / 290 | 1.19 / 1.01 | 1.19 / 1.01 |
| half_oct_thr2 | 71 / 72 | 289 / 289 | 289 / 289 | 4.09 / 4.02 | 4.09 / 4.01 |
| half_oct_thr3 | 70 / 71 | 288 / 289 | 289 / 289 | 4.11 / 4.04 | 4.11 / 4.04 |
| half_oct_thr4 | 70 / 71 | 288 / 288 | 288 / 288 | 4.14 / 4.06 | 4.14 / 4.06 |
| half_oct_thr5 | 70 / 71 | 288 / 288 | 288 / 288 | 4.14 / 4.06 | 4.14 / 4.06 |
| half_oct_thr6 | 70 / 71 | 288 / 288 | 288 / 288 | 4.14 / 4.06 | 4.14 / 4.06 |
| half_oct_thr7 | 70 / 71 | 288 / 288 | 288 / 288 | 4.14 / 4.06 | 4.14 / 4.06 |
| half_oct_thr8 | 70 / 71 | 288 / 288 | 288 / 288 | 4.14 / 4.06 | 4.14 / 4.06 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 3.53x, read 3.41x; pumice write 3.53x, read 3.41x

### 75 MHz, half_burst  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair | 243 / 286 | 289 / 290 | 289 / 289 | 1.19 / 1.01 | 1.19 / 1.01 |
| half_oct | 243 / 286 | 289 / 290 | 290 / 289 | 1.19 / 1.01 | 1.19 / 1.01 |
| half_pair_sweep | 55 / 67 | 55 / 67 | 55 / 67 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_oct_sweep | 55 / 67 | 55 / 67 | 55 / 67 | 1.00 / 1.00 | 1.00 / 1.00 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.09x, read 1.01x; pumice write 1.09x, read 1.01x

### 75 MHz, half_burst8  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair | 70 / 71 | 288 / 288 | 288 / 288 | 4.14 / 4.06 | 4.14 / 4.06 |
| half_oct | 70 / 71 | 288 / 288 | 288 / 288 | 4.14 / 4.06 | 4.14 / 4.06 |
| half_pair_sweep | 70 / 71 | 218 / 261 | 218 / 262 | 3.13 / 3.67 | 3.13 / 3.69 |
| half_oct_sweep | 70 / 71 | 218 / 261 | 218 / 261 | 3.13 / 3.67 | 3.13 / 3.68 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 3.60x, read 3.86x; pumice write 3.60x, read 3.87x

### 75 MHz, half_gap  (8 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| half_pair_gap0 | 242 / 280 | 287 / 280 | 283 / 279 | 1.18 / 1.00 | 1.17 / 1.00 |
| half_pair_gap1 | 99 / 148 | 99 / 147 | 99 / 147 | 1.01 / 1.00 | 1.01 / 1.00 |
| half_pair_gap2 | 75 / 99 | 75 / 99 | 75 / 99 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_pair_gap3 | 60 / 75 | 60 / 74 | 60 / 74 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_pair_gap4 | 50 / 60 | 50 / 60 | 50 / 60 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_pair_gap5 | 43 / 50 | 43 / 50 | 43 / 50 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_pair_gap6 | 37 / 43 | 37 / 43 | 37 / 43 | 1.00 / 1.00 | 1.00 / 1.00 |
| half_pair_gap7 | 33 / 37 | 33 / 37 | 33 / 37 | 1.00 / 1.00 | 1.00 / 1.00 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.02x, read 1.00x; pumice write 1.02x, read 1.00x

### 75 MHz, concurrent  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| incremental_bl8 | 124 / 124 | 283 / 283 | 283 / 283 | 2.28 / 2.28 | 2.29 / 2.29 |
| row_major_bl8 | 143 / 143 | 283 / 283 | 284 / 284 | 1.98 / 1.98 | 1.99 / 1.99 |
| col_major_bl8 | 124 / 124 | 179 / 179 | 176 / 176 | 1.44 / 1.44 | 1.42 / 1.42 |
| col_major_interleaved_bl8 | 123 / 123 | 287 / 287 | 280 / 280 | 2.34 / 2.34 | 2.28 / 2.28 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.98x, read 1.98x; pumice write 1.96x, read 1.96x

### 75 MHz, multigen  (4 scenarios; mismatched beats 0; cells not ok 0)

| scenario | LiteDRAM W / R | granite W / R | pumice W / R | granite vs LiteDRAM, W / R | pumice vs LiteDRAM, W / R |
|----------------------|------------|------------|------------|--------------|--------------|
| incremental_bl8 | 93 / 186 | 182 / 364 | 179 / 358 | 1.95 / 1.95 | 1.92 / 1.92 |
| row_major_bl8 | 106 / 211 | 190 / 380 | 188 / 376 | 1.80 / 1.80 | 1.78 / 1.78 |
| col_major_bl8 | 94 / 187 | 122 / 244 | 120 / 239 | 1.30 / 1.30 | 1.28 / 1.28 |
| col_major_interleaved_bl8 | 82 / 164 | 191 / 383 | 185 / 369 | 2.33 / 2.33 | 2.25 / 2.25 |

Geometric mean over the profile's scenarios, vs LiteDRAM: granite write 1.81x, read 1.81x; pumice write 1.77x, read 1.77x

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
