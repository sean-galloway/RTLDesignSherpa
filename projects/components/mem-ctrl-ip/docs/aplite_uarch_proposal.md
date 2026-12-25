# aplite: the DDR2 budget controller (proposal)

memory-controllers MC-051, step 1. A proposal for the Micro Architect to rule
on before any RTL. Date: 2026-12-22. Inputs: MC-051 step 0 (granite sized
down, Vivado per block and the char perf suite) and MC-053 step 3 plus the
2026-12-22 register variants (the Ramulator2 model).

aplite is the smallest DDR2 controller granite's composition can build. It
keeps granite's AXI4, DFI, init and CSR planes, which the Micro Architect has
fixed, and replaces the storage and scheduler planes with one in-order queue
per direction, a read / write pick, the row lane and a bank-prepare register
per direction.

## Abbreviations

| Abbreviation | Meaning |
|---|---|
| ACT / PRE | DRAM activate (open a row) / precharge (close it) |
| AR / AW / W / B / R | AXI read-address / write-address / write-data / write-response / read-data channel |
| ARM_DIST | Beats before the head burst ends at which a bank-prepare register fires (proposed CSR) |
| AXI | ARM AMBA Advanced eXtensible Interface |
| BANK_PICK | Granite's command scheduler (`mc_cmd_arb_bank`): picks among per-bank head records |
| BL | DRAM burst length |
| CSR | Control / status register |
| DFI | DDR PHY Interface |
| FF / LUT / LUTRAM | FPGA flip-flop / lookup table / LUT used as memory |
| FIFO | First in, first out queue |
| HEAD2_EN | Granite parameter: expose the second entry of each bank queue (head2) |
| NUM_ENTRIES | Granite parameter: the per-direction pool of the per-bank FIFO store |
| tRCD, tRP, tRAS, tRRD, tWTR, tRTP, tREFI | JEDEC DDR2 timing parameters |

## 1. Why granite cannot just be sized down

Step 0 synthesized granite's board build (Vivado 2025.1, xc7a100t, the
`granite_char_top` design at HEAD 6fa59636d, synthesis only) at eight store
sizes and reported every block. Synthesis puts granite at 8,040 LUT /
5,918 FF; the routed board build is 7,982 / 5,715, so the synthesis figures
stand in for routed ones to within 1 %.

| block (LUT / FF) | 16 entries (shipped) | 8 | 4 | 2 | 16, head2 off | 16, queues capped at 4 |
|---|---|---|---|---|---|---|
| **controller** | **8,040 / 5,918** | 7,103 / 5,245 | 6,520 / 4,802 | 6,219 / 4,577 | 8,412 / 5,793 | 7,767 / 5,806 |
| per-bank FIFO store | 2,975 / 2,195 | 1,998 / 1,522 | 1,471 / 1,097 | 1,093 / 852 | 2,988 / 2,067 | 2,661 / 2,083 |
| scheduler plane | 2,696 / 1,339 | 2,734 / 1,339 | 2,737 / 1,339 | 2,743 / 1,339 | 3,035 / 1,340 | 2,731 / 1,339 |
| AXI plane | 1,103 / 1,128 | 1,106 / 1,128 | 1,068 / 1,110 | 1,107 / 1,130 | 1,120 / 1,130 | 1,103 / 1,128 |
| CSR block | 712 / 825 | 692 / 825 | 718 / 825 | 707 / 825 | 705 / 825 | 715 / 825 |
| DFI plane | 392 / 203 | 398 / 203 | 414 / 203 | 389 / 203 | 390 / 203 | 395 / 203 |
| init plane | 165 / 28 | 182 / 28 | 124 / 28 | 188 / 28 | 181 / 28 | 165 / 28 |

: Granite's board build by block at each store size (Vivado synthesis,
  LUT / FF). The full sweep, with every sub-block and two more sizes, is
  `char_results/csv/area_mc051_granite_store_sweep_2026-12-22.csv` under
  `NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/`.

- **Only the store scales.** It falls from 2,975 LUT at 16 entries to 1,093 at
  2. Everything else stays at about 5,100 LUT whatever the size: the scheduler
  plane 2,700, the AXI plane 1,100, the CSR block 700, DFI 400, init 165.
- **So sizing down floors at about 6,200 LUT**, 2.7x LiteDRAM's controller
  (about 2,260, an upper bound). A smaller controller has to replace
  scheduler-plane blocks, not shrink the store.
- **Inside the scheduler plane** (16 entries): bank timers 889, BANK_PICK 647,
  page policy 376, row lane 299, command release 271, global timers 156. The
  eight bank timers and the pick's eight-way search are the size of it.
- **Turning head2 off makes granite larger, not smaller** (+372 LUT at 16,
  -48 at 4), almost all of it in BANK_PICK (647 to 941). The head2 outputs go
  to constant 0 but the pick's logic is not simpler for it; the cause is not
  yet traced. It does not change the conclusion.

**What each size delivers.** Granite's char perf suite (`make perf`
machinery, the board's 8 profiles, 285 cells, the board elaboration) at each
size, write and read MB/s per cell, geometric mean against the shipped
16-entry build. Every run: 285 cells, 0 mismatches.

| granite store | controller LUT | all cells | defaults | open_page | close_page | bank_interleave |
|---|---|---|---|---|---|---|
| 16 entries (shipped) | 8,040 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 |
| 8 | 7,103 | 0.971 | 0.993 | 0.970 | 0.968 | 0.877 |
| 4 | 6,520 | 0.632 | 0.737 | 0.587 | 0.585 | 0.599 |
| 2 | 6,219 | 0.359 | 0.426 | 0.329 | 0.338 | 0.306 |
| 16, head2 off | 8,412 | 0.830 | 0.808 | 0.808 | 0.848 | 0.993 |
| 4, head2 off | 6,472 | 0.582 | 0.638 | 0.547 | 0.560 | 0.599 |
| 16, queues capped at 4 | 7,767 | 0.960 | 0.960 | 0.953 | 0.960 | 1.000 |
| 8, queues capped at 2 | 6,879 | 0.567 | 0.641 | 0.497 | 0.527 | 0.857 |

: Granite's char perf suite at each store size, against the shipped build.
  CSVs: `granite_char_perf_mc051_<size>.csv` in pumice `dv/tests/perf/csv/`.

- **8 entries is the only cheap step**: 3 % of bandwidth for 937 LUT (12 %).
  Below 8 the queues run empty: 4 entries lose 37 % to save 1,520 LUT.
- **Head2 earns its place**: off, granite loses 17 % and gains 372 LUT.
- **Capping the bank queues costs bandwidth everywhere except bank
  interleave**, and saves little (16 capped at 4: 4 % for 273 LUT).
- **Every way of shrinking granite trades bandwidth faster than LUT.** The
  best of them, 8 entries, is still 7,103 LUT. The model's aplite A
  (section 3) is 0.854x at 8 beats for an estimated 4,300-5,000 LUT
  (section 4); granite at 4 entries is 0.632x for 6,520. A different storage
  plane beats a smaller granite.
- The model had granite at 0.945 / 0.564 / 0.359 for 8 / 4 / 2 entries;
  the RTL measures 0.971 / 0.632 / 0.359. The model is pessimistic about
  granite's small pools. Its aplite figures have no RTL to check against
  until step 2, which is where they are confirmed or corrected.

## 2. The structure proposed

![aplite (proposal): one in-order queue and one bank-prepare register per direction, under granite's planes](assets/graphviz/aplite_whole_unit.png)

Unchanged from granite (fixed by the Micro Architect):
- the AXI plane: write intake and splitter, read intake, the read return ring;
- the DFI plane (`mc_dfi_2p1_plane`, DFI 1:2), the init plane, command
  release FIFO, global timers and the eight bank timers;
- the CSR map style, with the fields of removed blocks dropped.

New, replacing granite's 16 bank queues, head records and BANK_PICK:
- **One in-order queue per direction**, 4 to 8 beats, only its head visible
  to the pick. One entry is one DRAM burst (one AXI beat at BL4), as in
  granite. Write data in its own FIFO beside the write queue.
- **A read / write pick** between the two heads, gated by the bank timers
  exactly as BANK_PICK gates a head today, with granite's direction policy
  (batch cap, starvation bound).
- **The row lane**, kept: it issues ACT / PRE beside the column stream.
- **One bank-prepare register per direction.** It holds the bank and row of
  the next burst behind the head and asks the row lane to open it when the
  head burst has ARM_DIST beats left (a CSR, default 4).
- **A reduced page policy**: open / close page and the idle timeout; the
  modes granite carries for its eight heads that one queue cannot use go.

## 3. What the model says it delivers

Ramulator2, every cell of both suites on the four 75 MHz presets, write and
read MB/s, geometric mean against granite at 16 entries (MC-053 step 3 plus
the register variants of 2026-12-22):

| aplite variant | pool 16 | pool 8 | pool 4 | defaults / open / close (pool 16) | bank interleave (pool 16) |
|---|---|---|---|---|---|
| one queue per direction only | 0.679 | 0.664 | 0.619 | -- | -- |
| + row lane + **one register per direction (A)** | **0.880** | **0.854** | 0.739 | 1.017 / 1.032 / 1.032 | 0.553 |
| + row lane + a 4-beat window per direction (B) | 0.915 | 0.889 | 0.740 | 1.017 / 1.032 / 1.032 | 0.648 |
| granite at the same pool | 1.000 | 0.945 | 0.564 | 1.000 | 1.000 |

: aplite against granite at 16 entries in the model. A and B differ only on
  bank interleave.

- **A matches B on defaults, open and close page** and loses only on bank
  interleave (0.553 against 0.648). There consecutive beats change bank every
  few beats, and a 4-beat window can prepare up to four banks at once.
- **Two registers per direction do not close the gap** (0.548), nor does a
  register that skips beats whose row is already open (0.460: it reaches a
  bank further ahead, opens it early, and the idle timeout closes it before
  its column comes). What B buys is preparing several banks at the right
  moment, which only a window of the queue's next entries does.
- **At pool 8 aplite costs 3 % against pool 16** in either form.
- **Not modelled:** area (section 4), and ARM_DIST at burst lengths other
  than the board's.

## 4. LUT budget

Built from the step-0 block figures: granite's blocks where aplite keeps
them, estimates where it replaces them. To be checked by synthesis at
step 2.

| block | granite (16 entries) | aplite A | basis |
|---|---|---|---|
| AXI plane (fixed) | 1,103 | 1,103 | unchanged |
| storage: 2 queues + write data FIFO | 2,975 | 250-400 | granite's store at 2 entries is 1,093 for 16 queues; two LUTRAM queues and a data FIFO |
| bank-prepare registers (2) | -- | 60-100 | bank + row compare and an arm counter each |
| pick | 647 | 150-250 | two candidates against BANK_PICK's sixteen |
| row lane | 299 | 100-150 | two candidates against eight |
| bank timers (8) + global timers | 1,045 | 1,045 | unchanged |
| page policy | 376 | 250-376 | idle timeout per bank kept |
| command release | 271 | 271 | unchanged |
| DFI + init planes (fixed) | 557 | 557 | unchanged |
| CSR block | 712 | 550-712 | fields of removed blocks dropped |
| **controller** | **8,040** | **4,300-5,000** | |

: aplite A's LUT budget. B adds the queue's next four entries as registers
  and four compares per direction, an estimated 150-300 LUT more.

- **aplite A is about 0.55-0.60x granite's LUT for 0.85-0.88x its
  bandwidth**, at parity on row-major traffic.
- **It is still about 2x LiteDRAM's controller.** The fixed planes are most of
  it: the AXI plane, the bank timers, the DFI / init planes, command release
  and the CSR block come to about 3,700 LUT before any storage or scheduling.

## 5. Choices for the Micro Architect

1. **A or B.** A (one register per direction) is the budget choice: 0.880x
   granite at pool 16. B (a 4-beat window) is 0.915x, all of the gain on bank
   interleave, for an estimated 150-300 LUT more. **Recommended: A**, with B
   kept as the first thing to add if bank-interleaved traffic matters to the
   budget product.
2. **Queue depth.** 8 beats per direction (3 % below 16 in the model).
   **Recommended: 8**, a build parameter, with 4 measured at step 2.
3. **The read return ring.** One in-order read queue returns reads in AR
   order, so the ring's reorder (granite's 527 LUT) is not needed; a data
   FIFO of the same depth would do it for about 100. The AXI plane is fixed,
   so this needs a ruling. **Recommended: allow it for aplite only**, a saving
   of about 400 LUT.
4. **The bank timers.** At 1,045 LUT with the global timers they are the
   largest fixed block left. aplite still keeps rows open in all eight banks,
   so all eight are needed; narrowing their counters to the board's timing
   ranges is the only saving and is left to step 2's synthesis.

## 6. Plan

1. Ruling on section 5.
2. Step 2: RTL in `perf-efficient-ip/aplite-ddr2-lpddr2/` from granite's files,
   `make perf` at component level (285 cells, 0 mismatches), synthesis per
   block against this budget.
3. Step 3: the board (Nexys A7, 75 MHz, the eight profiles at
   `--txn-scale 4000`) beside LiteDRAM, granite and pumice.

## Ruled 2026-12-23

The Micro Architect: "follow all recommendations". So:
1. A: one bank-prepare register per direction (ARM_DIST CSR, default 4).
2. Queue depth 8 beats per direction (build parameter).
3. aplite only: a plain read data FIFO in place of the read return ring.
4. The eight bank timers stay; counter widths are settled at step 2.

Step 2 (RTL) starts on these.
