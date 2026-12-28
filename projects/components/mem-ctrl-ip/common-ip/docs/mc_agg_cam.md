# The aggregation CAM (MC-044): sub-burst AXI transactions gathered into full DRAM bursts

> Design pass for memory-controllers MC-044
> (`vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/task/deferred/MC-044.md`).
>
> - Revision 1, 2026-12-13: the evidence pass and a recommended ruling on
>   each of the task's six open points. **No RTL is written.** The Micro
>   Architect rules the points before anything is built.
> - Revision 2, 2026-12-14: the Micro Architect's rulings on Q0, Q6 and Q7
>   (section 10), the B > 1 geometry measurement (section 1.7), and the
>   go / park call against the 1.5x bar (section 11). Q1-Q5 and Q8 are open
>   until the build decision.
> - **Status 2026-12-20:** MC-044 was deferred by the Micro Architect on
>   2026-12-15; the RTL and formal are on main with AGG off by default (see
>   the task file). The aggregation CAM is record-plane only, so it applies
>   to pumice; granite went back to the per-bank FIFO store on 2026-12-18
>   and builds none of it. Granite numbers below are history.
> - **Status 2026-12-27:** the plane this document calls
>   `mc_axi4_rec_plane` was split (memory-controllers MC-062): the
>   aggregation blocks (`mc_agg_wr`, `mc_agg_rd`) now sit in the single
>   axi4-plane, `mc_axi4_plane`, behind `AGG_DEPTH`, and the record CAMs are
>   in `mc_store_cam`; `mc_axi4_rec_plane` is archived. Only pumice passes
>   `AGG_DEPTH` through (default 0); every other core builds the plane with 0.
> - Status at revision 2: design, not built. Rulings already made in the task are
>   marked *(ruled)*. Recommendations are marked **Recommended**. Every
>   number is labelled **measured** (board CSV, component sim or synthesis)
>   or **estimate**.
> - Line numbers are against `main` at 928abf643 (MC-043 c31). Paths are
>   under `projects/components/mem-ctrl-ip/` unless they start with
>   `projects/fpga-systems/`, `formal/` or `vault/`.

Abbreviations: AR / AW / W / R / B = AXI read address / write address /
write data / read data / write response; AxLEN / AxSIZE = AXI burst length /
beat size; burst = one DRAM column command (`DRAM_BL` device beats,
`DRAM_BURST_BYTES` bytes); sub-burst transaction = an AR / AW whose bytes
cover less than one burst-aligned DRAM burst; record = one record-store CAM
entry (`mc_record_store.md` section 1); agg entry = one aggregation CAM
entry; member = one AXI transaction absorbed into an agg entry; age = the
agg entry's countdown, in `aclk` cycles; fid = a fixed-id char cell (`_fid`,
one AXI id per injector); rotating = a char cell whose id steps per
transaction (the default); tREFI / tRFC = refresh interval / refresh cycle
time; CSR = control/status register; LUT = lookup table; FF = flip-flop;
BRAM = block RAM; OOC = out-of-context synthesis; WNS = worst negative
slack; SKU = the FPGA configuration.

## 0. Summary for the Micro Architect

1. **The gate cells cannot move.** Every half-burst cell in the board A/B
   (`board_c31_vs_i29_c30_2026-12-13.csv`, 96 of 193 cells) is a
   rotating-id cell. The injector steps the AXI id on every transaction
   (`rtl/amba/shared/axi4_master_wr_injector.sv:949`), so the two halves of
   a burst always carry different ids. Under the never-combine-across-ids
   ruling, those cells have **zero** aggregable pairs (measured, section 1.2).
2. **The fid cells have a small ceiling on this board.** At the board
   geometry one DRAM burst is one AXI beat. A half transaction is one 4-byte
   narrow beat, and the controller already takes one per cycle, which is the
   AXI address channel's limit. The only cycles aggregation could recover
   are the refresh stalls: **3.4 %** of the cycles on the one-thread gap-0
   fid pair cells and **4.0 %** with four threads (measured, sections 1.3
   and 1.4). Gapped cells are paced by the host: 0 %. The oct cells never
   have consecutive same-id partners: 0 %.
3. **The real opportunity is on other geometries, and it is measured now.**
   At `DRAM_BL` 8 on the same harness (B = 2 AXI beats per DRAM burst), a
   same-id stream of one-beat transactions against the same bytes sent as
   full bursts gives (section 1.7, **measured**):
   - **1.99x** for writes and reads with one thread at gap 0;
   - **1.99x / 1.95x** (writes / reads) with four threads at gaps 0, 2 and 8;
   - **1.0x** with one thread at gaps 2 and 8, where the host's pacing is
     the limit.

   No shipping board configuration has B > 1 today.
4. **Area.** A stripped 8-entry aggregation CAM is about 1.3 k LUT for both
   directions (OOC synthesis of a scale model), plus an estimated 0.15-0.4
   k LUT to integrate it. Reusing `mc_rec_*_cam` at depth 8 costs 3.2 k LUT
   standalone. The routed c31 board build has no room: 99.96 % of slices
   used, WNS +0.098 ns. Section 8 lists the options.
5. **Rulings (2026-12-14):** Q0 = (b), Q6 = option A then depth 4 behind
   its own build parameter, Q7 = a new small CAM on the record CAM's
   insert / age structure (section 10).
6. **Go / park (section 11): GO, conditional.** The B = 2 ceiling clears
   the 1.5x bar wherever the controller is the bottleneck (about 2x). It
   shows only on a B > 1 build, so the gate must be one. On the B = 1 board
   SKU the ceiling is 3.4-4.0 %, on fid cells only.

## 1. Evidence

### 1.1 Method

- **Board.** `char_pumice_sku75c31_{half_burst,half_burst8,half_threads,half_gap}_2026-12-13.csv`
  and `board_c31_vs_i29_c30_2026-12-13.csv` (Nexys A7, 75 MHz, txn-scale
  4000), under
  `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/csv/`.
- **Component sim.** The pumice char perf flow (`make perf`, board geometry:
  DFI rate 2, x16, BL4, 8-byte burst, 64-bit AXI, 4 injectors per
  direction). It ran in a detached scratch worktree at origin/main 928abf643,
  with clean-all first, on profiles half_burst, half_burst8 and half_gap in
  the defaults config.
  - A testbench-only trace logged every AW / AR / W / R / B handshake at
    `ddr2_char_macro` and every column / ACT command on the DFI pins, per
    cycle. It touched only the perf test and its `.vlt` visibility file and
    was reverted afterwards. No RTL was touched.
  - The sim cycle counts match the board to within 0.1 % (half_pair: 0.965
    transactions per cycle in sim, 32,000 / 33,171 on the board).
- **Synthesis.** Vivado 2025.1, xc7a100tcsg324-1, OOC, 13.333 ns with
  0.2 ns uncertainty, board-geometry parameters (section 8).

### 1.2 Which transactions are sub-burst, and which have a partner

At the board geometry `DRAM_BURST_BYTES` = 8 = one AXI beat. Every
full-width transaction (AxSIZE 3) is therefore whole bursts. Only narrow
transfers are sub-burst.

| profile | cells (board A/B) | sub-burst share | same-id partner exists |
|---|---|---|---|
| every, windows, concurrent, multigen | 97 | 0 % (all AxSIZE 3; `pumice_char.py:274`, `perf_mixed_family.py:81`) | n/a |
| half_burst, half_burst8, half_threads, half_gap (rotating) | 96 | 100 % (AxSIZE 2, AxLEN 0, `half_burst_family.py`) | **0 %** (id steps per transaction) |
| the same four, `_fid` twins (not in the board A/B) | 96 on the board, not compared | 100 % | pair: 100 %; oct: 100 %, but never consecutive (below) |

Partner distance, from the sim trace (**measured**: the next transaction
with the same id and the same 8-byte burst):

| cell (defaults) | partner, transactions | partner, cycles (median) | captured with the consecutive-only rule (section 2), N = 4 / 8 / 16 / 32 cycles |
|---|---|---|---|
| half_pair, half_oct (rotating) | none | none | 0 / 0 / 0 / 0 % |
| half_pair_fid | 1 | 1 | 50 / 50 / 50 / 50 % of bursts saved (every pair) |
| half_oct_fid | 8 | 8 | 0 % at any N: seven other same-id bursts arrive between the halves |
| half_pair_sweep_fid | 1 | 5 (wr), 3 (rd) | 25 / 50 / 50 / 50 % |
| half_oct_sweep_fid | 8 | 44 (wr), 36 (rd) | 0 % |

Section 1.4 covers the 4-thread and fixed-gap cells.

"Saved" is 1 - (agg entries / transactions). 50 % is the maximum for halves.

### 1.3 DRAM column-slot use today, and the ceiling on this board

| cell | transactions per cycle | column commands per cycle | bytes per column | AXI stall cycles |
|---|---|---|---|---|
| half_pair_fid, writes (sim) | 0.965 | 0.965 | 4 of 8 | 1,122 of 33,121 (3.39 %) |
| half_pair_fid, reads (sim) | 0.966 | 0.966 | 4 of 8 | 1,115 of 33,114 (3.37 %) |
| half_pair_sweep, writes (sim) | 0.182 | 0.182 | 4 of 8 | host-paced |
| incremental_bl4, full width (board) | n/a | 0.965 bursts per cycle | 8 of 8 | refresh |

All **measured**. On the board every half cell reports 1.0 column ops per
transaction (page stats, the CSV notes). So:

- **Column slots are 96.5 % busy and each one carries half its bytes.** The
  DRAM moves 48 % of its data capacity on the gap-0 half cells.
- **The AXI address channel binds first.** One AW or AR per cycle is the
  protocol limit for one port, and the controller already accepts 0.965 per
  cycle. Halving the column count cannot push more than one transaction per
  cycle through the port.
- **What aggregation could recover is the refresh shadow.** The AW stalls
  come as one 20-22-cycle gap per tREFI (54 of them across 33,121 cycles,
  tREFI 585). The read side stalls 5 + 17 cycles per tREFI. While the DRAM
  refreshes, the 16 records plus the intake fill in about 18 cycles and the
  port stalls. With half the records per transaction, the store would hold
  about 36 transactions, and the DRAM could catch up at two transactions per
  cycle after the refresh. **Ceiling: +3.4 % on the one-thread gap-0 fid pair cells (+4.0 % with four threads, section 1.4).**
  This is an upper bound, not a prediction.
- Gapped cells (sweeps, half_gap gap >= 1) run at the host's pace: the port
  is idle between transactions. **Ceiling 0 %.**
- i29 does not merge either (`WR_MERGE_EN` / `RD_MERGE_EN` are 0 in the SKU,
  `pumice_core.sv:166`, `:182`; every board cell reports "write merges 0").
  The rotating cells are therefore equal by construction, and "beat i29" is
  only open on fid cells.

### 1.4 Multi-thread and fixed-gap cells

half_burst8 (the board clamps it to 4 threads, one region and one id base
per thread), defaults, from the sim trace (**measured**):

| cell | transactions per cycle | partner, cycles (median) | saved at N = 4 / 8 / 16 / 32 | AXI stall cycles (gaps >= 5) |
|---|---|---|---|---|
| half_pair, half_oct (rotating, 256 ids) | 0.960 | none | 0 / 0 / 0 / 0 % | refresh |
| half_pair_fid (4 ids), writes | 0.960 | 4 | 50 / 50 / 50 / 50 % | 5,318 of 133,318 (3.99 %) |
| half_pair_fid, reads | 0.959 | 4 | 49 / 50 / 50 / 50 % | 5,261 of 133,496 (3.94 %) |
| half_oct_fid | 0.960 | 32 | 0 % (not consecutive) | n/a |
| half_pair_sweep_fid, writes | 0.727 | 4 | 30 / 49 / 50 / 50 % | host-paced |
| half_pair_sweep_fid, reads | 0.874 | 4 | 29 / 48 / 50 / 50 % | host-paced |
| half_oct_sweep_fid | 0.727 / 0.874 | 44 / 36 | 0 % | host-paced |

With 4 threads the port mux interleaves the threads, so a pair's partner
arrives 4 cycles later instead of 1. **Ceiling on the 4-thread gap-0 fid
pair cells: +4.0 %** (the refresh stalls, as in section 1.3). The sweeps run
at the same cycle count whatever the pattern, on the board too (176,0xx
write cycles in every sweep cell of `char_pumice_sku75c31_half_burst8`), so
they are host-paced: **ceiling 0 %**.

half_gap (one thread, 512 pairs, a fixed idle gap G between transactions),
defaults, from the sim trace (**measured**):

| cell | cycles per transaction, wr / rd | partner, cycles, wr / rd | saved, fid, wr: N = 4 / 8 / 16 | saved, fid, rd: N = 4 / 8 / 16 |
|---|---|---|---|---|
| gap 0 | 1.04 / 1.03 | 1 / 1 | 50 / 50 / 50 % | 50 / 50 / 50 % |
| gap 1-2 | G + 2 / G + 1 | G + 2 / G + 1 | 50 / 50 / 50 % | 50 / 50 / 50 % |
| gap 3-6 | G + 2 / G + 1 | G + 2 / G + 1 | 0 / 50 / 50 % | 50 (G=3), ~1 (G>=4) / 50 / 50 % |
| gap 7 | 9 / 8 | 9 / 8 | 0 / 0 / 50 % | 1 / 50 / 50 % |
| rotating twins, any G | as above | none | 0 % | 0 % |

- The write side spends G + 2 cycles per transaction because the writer
  puts W one cycle after AW (AW-to-W = 1 in the trace). That cost sits in
  the host, not the controller.
- Every gap >= 1 cell is host-paced, and the controller is idle between
  transactions. **Ceiling 0 %.** Merging would save DRAM columns and nothing
  else.
- The read `rd_lat_mean` growth on these cells (section 1.6) comes from the
  reader too: `axi4_master_rd_crc_check` pauses R together with AR during a
  gap (`rtl/amba/shared/axi4_master_rd_crc_check.sv:63-64`). In the trace,
  AR to column stays 9-11 cycles at gap 7, while column to R handshake
  climbs from 11 to 135.

### 1.5 Where aggregation does pay: burst wider than the AXI beat

The board SKUs size the host to the burst: pumice is 64-bit AXI on an
8-byte burst, and gabbro is 256-bit on a 32-byte burst. That makes
`AXI_BEATS_PER_BURST` = 1, so a sub-burst transaction can only be a narrow
transfer (sub-beat). On a geometry with `AXI_BEATS_PER_BURST` = B > 1, for
example pumice's default `DRAM_BL` 8 elaboration (`pumice_core.sv:59`,
`BURST_WORDS` `:333`), the picture changes. A one-beat transaction holds the
burst's B data cycles for one beat of data, and the intake pads the rest
with zero strobes (`mc_record_store.md` section 2.3). A same-id stream of
one-beat transactions then runs at 1/B of the data bus. Gathering B of them
into one burst brings it back to the port's rate. **Ceiling up to B times on
such a stream.** Revision 1 gave this as an estimate from the burst
arithmetic. Section 1.7 measures it at B = 2.

### 1.6 Latency on an idle bus

From the sim trace, at the controller port, defaults config (**measured**):

| path | idle or sparse | gap 0 |
|---|---|---|
| AR to its column command | 9-11 cycles | 11 |
| AR to the first R beat (lone read) | 22 cycles | 22-27 |
| AW to B (lone write) | 11-13 cycles | 15-27 |

- A lone sub-burst transaction that waits out an age of A cycles adds A
  cycles to these. At A = 8 that is a 22 to 30-cycle read (+36 %) and a 13 to
  21-cycle write (+62 %). The bypass in section 6 removes the wait whenever
  the store has no older work of that direction.
- The board's `rd_lat_mean` on the gap cells grows by about 25.5 cycles per
  gap step (29 at gap 0, 205 at gap 7). That is **not** controller latency.
  In the sim, the AR-to-column time stays at 9-11 cycles. The rest is the
  reader's R acceptance: the reader pauses R together with AR during a gap
  (`axi4_master_rd_crc_check.sv:63-64`). The first 12
  reads take 22 cycles, after which the latency settles at a steady 75-87
  cycles while the R backlog holds. This is noted here so that no-one reads
  it as an aggregation target.

### 1.7 Measured at B = 2: `DRAM_BL` 8 on the board harness

**Method.**
- The component char perf harness, elaborated with `DRAM_BL` 8 and the DFI
  model at BL8. Everything else is the board configuration: 64-bit AXI, DFI
  rate 2, 32-bit DRAM beat, x16, 75 MHz, 4 injectors per direction,
  defaults config, tREFI 585.
- One DRAM burst = 16 bytes = 2 AXI beats, and it holds the data bus for 2
  cycles.
- Run in the scratch worktree at 928abf643 with clean-all first. The cell
  list and the trace were a testbench-only scratch mode, reverted
  afterwards; no RTL was touched. Builds deleted. The CSV is in session
  scratch, outside the repo; every number is in the table below.
- 2,048 bursts per thread (32 KB), one region and one fixed id per thread;
  a write pass, then a read pass with the hash data check. Every cell: 0
  mismatches.
- The cells:
  - **(i)** today's traffic: one-beat transactions (AxLEN 0, AxSIZE 3), same
    id, sequential.
  - **(ii)** the same bytes as full-burst transactions (AxLEN 1), which is
    what perfect aggregation hands the store, at the same per-transaction
    gap.
  - **(ii-m)** (ii) with the host's byte arrival rate matched to (i): gap
    2(g + 1) - 1. The injector's gap field holds at most 15, so this exists
    for g = 2 only.

| threads | gap | (i) wr / rd MB/s | (ii) wr / rd MB/s | (ii)/(i) wr / rd | (ii-m) wr / rd MB/s | rate-matched ratio | what limits (i) |
|---|---|---|---|---|---|---|---|
| 1 | 0 | 289.5 / 289.2 | 576.8 / 576.0 | **1.99 / 1.99** | n/a | n/a | DRAM data bus: 0.483 transactions per cycle, one burst per 2 cycles |
| 1 | 2 | 149.8 / 199.5 | 239.5 / 298.8 | 1.60 / 1.50 | 149.8 / 171.1 | **1.00 / 0.86** | the host: g + 2 (wr) and g + 1 (rd) cycles per transaction |
| 1 | 8 | 60.0 / 66.6 | 109.0 / 119.8 | 1.82 / 1.80 | not possible (gap > 15) | **1.0 (host-paced)** | the host: 10 / 9 cycles per transaction |
| 4 | 0 | 207.7 / 174.9 | 413.2 / 340.4 | **1.99 / 1.95** | n/a | n/a | the controller: 0.346 transactions per cycle, the same count as (ii) |
| 4 | 2 | 207.7 / 174.9 | 413.2 / 340.4 | **1.99 / 1.95** | 413.2 / 340.4 | 1.99 / 1.95 | the controller |
| 4 | 8 | 204.8 / 174.9 | 413.4 / 340.4 | **2.02 / 1.95** | not possible | (controller-bound) | the controller: 4 x 0.1 offered against 0.34 served |

How to read this:
- **Where the controller binds, the ceiling is about B (2x).** With one
  thread at gap 0, (i) is data-bus bound: each one-beat transaction holds a
  2-cycle burst. With four threads, (i) and (ii) run the same number of
  transactions per cycle (0.346 against 0.344), so per-transaction cost
  binds, not bytes. In both cases halving the transaction count halves the
  time.
- **Where the host binds (one thread, gap >= 2), the ceiling is 1.0.** The
  same-gap (ii) number (1.5-1.8x) is not reachable by aggregation: it is
  the host sending twice the bytes per transaction. The rate-matched (ii-m)
  at gap 2 shows it, at 1.00 for writes and 0.86 for reads. The read side
  is lower because the reader pauses R along with AR during a gap (section
  1.6).
- **Caveat (measured):** the run logged 271 `tRP` soft violations in the
  DRAM model across all cells. The host derives the exact auto-precharge
  timings (`tRP_AP_RD` = 1, `tRP_AP_WR` = 2 at 75 MHz) for the board's BL4.
  At BL8 a read's auto-precharge starts 1 cycle later, so these timings are
  1 cycle short. That is a host-derivation gap at a geometry the board does
  not run, not a pumice finding.
  - Bound on the effect: at most 271 cycles over about 470 k simulated
    cycles (under 0.06 %), shared by (i) and (ii). It does not move any
    ratio above.
  - A B > 1 build would need the derivation made BL-aware before a gate
    runs on it.

**Capture at age 8** (consecutive-only rule, from the trace; distances
**measured at today's pacing**):

| cell | partner, cycles (median), wr / rd | pairs captured at age 8, wr / rd | at age 16, wr / rd |
|---|---|---|---|
| 1 thread, gap 0 | 2 / 2 | 100 / 100 % | 100 / 100 % |
| 1 thread, gap 2 | 4 / 3 | 100 / 100 % | 100 / 100 % |
| 1 thread, gap 8 | 10 / 9 | 0 / 0 % | 100 / 100 % (host-paced: nothing to win) |
| 4 threads, gaps 0 / 2 / 8 | 11 / 14 | **46 / 0 %** | 98 / 98 % |

- With four threads at B = 2, the port is back-pressured (0.35
  transactions per cycle), which spreads a thread's two halves 11-14 cycles
  apart. An age of 8 catches under half the write pairs and none of the
  read pairs. An age of 16 catches 98 %.
- With aggregation working, the port would run faster and the distance
  would shrink, so these capture rates are a floor at their age. How far
  the distance shrinks is not measured.
- **Realistic capture at age 8 on the controller-bound cells:** 100 % with
  one thread; about 46 % (writes) and 0 % (reads) of pairs with four
  threads. With 16, about 98 % everywhere it matters.

## 2. Open point 1: what counts as aggregable

**Options.**
- (a) Same id, same burst-aligned DRAM burst, members **consecutive** among
  that id's transactions. A same-id transaction to any other burst closes
  the open entry. Bytes may overlap.
- (b) As (a), but members may interleave with other same-id bursts (the
  half_oct pattern).
- (c) As (a), plus adjacent bursts gathered into one multi-burst record.

**Recommended: (a).**
- *(ruled)* One id per entry. Closing on a same-id arrival to another burst
  keeps the layer from reordering the id's transactions. Each member's B and
  R can then leave as a group at the merged record's completion, in AW / AR
  order, with no per-member ordering state.
- (b) captures half_oct_fid (section 1.2: 0 % under (a)). It needs:
  - for writes, a B release entry per member, marked at the merged record's
    drain and released in original AW order;
  - for reads, the data held for each member until every older same-id read
    has returned. That is the TASK-060 shadow-ticket return the FIFO ruling
    removed (`mc_record_store.md` section 6).
  On this board the gain is bounded by the same 3.4-4.0 % ceiling (sections 1.3, 1.4).
  Not recommended without evidence.
- (c) Gathering adjacent single-burst records into one multi-burst record
  saves record slots and lets the record lock stream them. No profile has
  same-id sequential single-burst full-width transactions, so there is no
  evidence for it. Not recommended (no speculation).

**What enters an entry.** An AR / AW enters only when it is sub-burst: it
covers less than `DRAM_BURST_BYTES` within one burst-aligned block (AxLEN,
AxSIZE and the start offset decide this at the intake). A transaction that
straddles two bursts (the burst-unaligned start, NQ1) or covers whole bursts
does not enter. If that transaction's id has an open entry, the entry is
closed and leaves first (the same rule as (a)).

**Cost.** One id compare and one burst-address compare per entry on insert
(in the scale model, section 8), and one "closed" bit per entry.

## 3. Open point 2: writes

**Options.**
- (a) The agg entry holds the burst's data and strobes. Members merge into
  it byte by byte as their W beats land: strobes are ORed, and the later
  member's bytes win. A complete entry leaves as **one** AW plus **one**
  burst of W to the existing intake. B fans out as one B per member.
- (b) Merge in the W pool (`mc_rec_wr_cam`): members take W stream
  positions, and the later member's fill writes into the earlier member's
  slot with byte enables. This is the old `WR_MERGE_EN` placed on records.
- (c) Merge at drain: two slots are read and merged by strobe on the way to
  the DFI.

**Recommended: (a).**
- `mc_rec_wr_cam` is untouched: W stream positions, the free list,
  out-of-order reclaim and the c30 reclaim proofs (`rec_wr_cam_props.svh`)
  all stand. (b) breaks the "one position per slot" accounting that reclaim
  rests on, and (c) doubles the drain reads.
- **Ordering of a later write to the same bytes.** Members share one id and
  are consecutive (open point 1), so their arrival order is the AXI order,
  and "later bytes win" is exactly what the host asked for. Writes of
  different ids never share an entry. AXI gives them no order, and the
  record store has no read-after-write hazard check today, so nothing
  changes there. A host that needs read-after-write order waits for the B,
  and the B still follows the drain.
- **B.** *(ruled)* One B per AW. The merged write takes one entry in the
  B release queue (`mc_rec_wr_cam.sv:73-92`), which gains a member count.
  When the entry reaches the head with its count at 0, it releases that
  many Bs of its id back to back, one per cycle. Members are consecutive
  same-id AWs, so the Bs leave in AW order (the BUG-034 rule) after the
  drain (Q11).
- **W timing.** An entry may leave only when every member's W beats have
  landed. AXI4 W follows AW order, so the agg layer sees each member's W
  right after its AW.

**Cost (estimate).** Data and strobe flops of `N x DRAM_BURST_BYTES x 9 / 8`
bytes: 576 FF at N = 8 on the board (8-byte burst), and 2,304 FF at a
32-byte burst. Per entry, a byte-lane merge mux. A member-count field in the
B queue of `B_Q_DEPTH` x 3 bits, plus the B repeat counter, about 20-40 LUT.
In the scale model the write side is 718 LUT / 1,111 FF at N = 8.

## 4. Open point 3: reads

**Options.**
- (a) The merged record carries `{nmem, member windows}` into
  `mc_rec_rd_cam`. At issue, the burst's return metadata entry carries them
  too. `mc_rec_rd_return` replays the burst once per member, each with that
  member's `skip` / `keep` window and its own RLAST, and frees the entry
  after the last member.
- (b) A replay table outside the return, keyed by id. Rejected. R leaves
  the FIFO in issue order, and across ids issue order is not AR order, so
  the table needs an id-indexed lookup over every outstanding merged read
  (up to `RD_RET_DEPTH` = 64).
- (c) The TASK-060 read combiner (shadow tickets in a per-id ring). Excluded
  by the plain-FIFO ruling (2026-12-10).

**Recommended: (a).**
- The return stays a plain FIFO in issue order. The same-id gate is
  unchanged, because the merged record is one record of its id. Members are
  consecutive same-id ARs, so replaying them back to back keeps the AXI
  same-id R order.
- **At the board geometry** (one beat per burst) every member receives the
  same full beat, and the host takes its own lanes (narrow reads with
  `NARROW_EN` = 0). The replay holds the R skid's beat for `nmem` handshakes
  and needs no new storage.
- **At `AXI_BEATS_PER_BURST` > 1** each member has its own window. The
  replay needs one burst of beats held while the members stream: a buffer of
  `AXI_BEATS_PER_BURST` beats, or a re-read of the same `u_data` entry with a
  held read pointer.
- R bandwidth is unchanged: each member still takes its own R beats, as
  today.

**Cost (estimate).** Read record: +3 bits (`nmem`) at the board geometry,
or +3 + 3 x 2 x log2(B) bits for windows at B beats per burst, times 16
records. Return metadata: the same bits times `RD_RET_DEPTH` 64, in LUTRAM
(about 10-40 LUT). Replay control: about 30-60 LUT. In the scale model the
read side is 561 LUT / 616 FF at N = 8.

## 5. Open point 4: age policy

**Options.**
- (a) **Fixed reload at allocate.** The entry leaves at age 0 whether or not
  it is full. The oldest member is the allocating one, so no member waits
  more than A cycles.
- (b) Reload on each new member. An entry fed a steady trickle (overlapping
  same-byte writes) never leaves unless a member cap stops it. No bound
  without a second limit.
- (c) Bounded by the oldest member. With members consecutive and the
  allocator the oldest, this is (a).

**Recommended: (a)**, with exact early exits:
- **full**: every byte or beat of the burst covered;
- **closed**: a same-id arrival to another burst, or a non-aggregable
  same-id transaction (open point 1);
- **member cap**: `nmem` at its maximum (3 bits: 7 members);
- **disabled**: `AGG.enable` = 0;
- **bypass**: section 6.

All exits come from flops. None is a prediction, so the policy is not
speculative *(ruled)*.

**Default age.** From section 1.2, a pair's partner arrives 1 cycle later
with one thread at gap 0 and 1-7 cycles later in the sweep.

The partner arrives 4 cycles later with four threads, and G + 2 (write) or
G + 1 (read) cycles later on half_gap (section 1.4).
**Recommended default `AGG.age` = 16** (revision 2; it was 8 in revision 1).
- At B = 1, 8 captures every measured consecutive pair at gap 0 (1 and 4
  threads), in the sweeps, and on half_gap through write gap 6 and read
  gap 7.
- At B = 2, where the gain is, the four-thread pairs arrive 11-14 cycles
  apart, and 8 catches 46 % of write pairs and 0 % of read pairs (section
  1.7). 16 catches 98 %. Under the
backlog-gated wait (section 6) the age is only spent when the store already
holds work, so a larger default costs latency only under load.

**CSRs** *(ruled: runtime, with a recommended default)*: `AGG.enable` (1 bit,
default 1 when built), `AGG.age` (6 bits, range 0-63, where 0 means the
layer passes everything through at once), and `AGG.bypass_thresh`
(section 6). The build parameter is only the depth (a PRD range, section 8).

**Interaction with the MC-037 streak cap and the age gate.** The agg layer
sits before the store, and a record's store age starts at its insert. Two
consequences:
- **Starvation bound.** The bound grows by at most A. For another id's
  record it becomes `A + ~3,071` cycles (MC-043: the age gate at
  `REC_FAIR_AGE` 2,048 plus the backstop). At A <= 63 that is under 2 %.
- **Age gate.** `REC_FAIR_AGE` (`pumice_core.sv:69`) counts store
  residency. It does not see the agg wait, and it does not need to. The
  bound above is the sum of the two waits.

Formal property 6 (section 9) states the agg half.

## 6. Open point 5: latency on an idle bus, and the bypass

A lone sub-burst transaction on an idle bus waits its full age without a
bypass. At A = 8 that is +8 cycles on a 22-cycle read or a 13-cycle write
(section 1.6).

**Options.**
- (a) No bypass: every sub-burst transaction waits up to A.
- (b) Bypass when the store is empty: the transaction goes straight
  through if the direction's records and intake are empty.
- (c) **Backlog-gated wait.** An entry may wait only while its direction
  already has more than `AGG.bypass_thresh` records queued (default 0, so
  any queued record). Otherwise it leaves at once.

**Recommended: (c).**
- Waiting only pays when DRAM column slots are the bottleneck, and then the
  store already holds work. If nothing is queued, a merged burst would issue
  no earlier than the lone one would have, so the wait costs latency and
  saves nothing.
- On the gap-0 fid pair stream this regulates itself. Merging halves the
  DRAM demand and the store drains. Once the store is empty, halves pass
  alone, demand doubles and a backlog returns. Merging resumes exactly when
  there is a backlog to win.
- On sparse traffic (the sweeps, half_gap) the store is empty, so nothing
  waits and the latency is today's.
- With `bypass_thresh` = 0, (c) behaves like (b) in idle periods and like
  (a) under load.
- The occupancy compare uses the registered per-direction counts the plane
  already exports (`BANK_CNT`, `mc_axi4_rec_plane.sv` then, `mc_store_cam.sv` today), so it adds no
  scheduler-side path.

**Zero-cycle pass-through for everything else.** A full-burst transaction,
or a sub-burst one that bypasses, must reach the intake in the same cycle as
today. Every non-half cell and every rotating half cell has to stay
cycle-identical to c31. The agg CAM therefore sits beside the intake's
existing register slice, not in series with it.

**Cost.** The bypass compare is about 10 LUT. Latency cost: 0 cycles idle;
under backlog at most A, and only while older work is queued ahead.

## 7. Where the layer sits

```
host AW/W --> [agg CAM wr] --+--> mc_rec_wr_intake --> mc_rec_wr_cam --> B queue (+nmem) --> B x nmem
host AR   --> [agg CAM rd] --+--> mc_rec_rd_intake --> mc_rec_rd_cam (+nmem, windows)
R  <-- mc_rec_rd_return (replay nmem, per-member window, RLAST each) <-- DFI
```

- Writes: the agg CAM hands the intake a normal AW plus one burst of W, so
  the intake, page split and wr CAM see a plain one-burst write.
- Reads: the merged AR carries `nmem` and the windows as record fields. The
  only read-side changes downstream are the record field, the metadata
  width and the replay.

**Reusing the record-CAM RTL** *(ruled: "the CAM reuses the record-CAM RTL
(parameterized depth)")*. The agg function needs:
- an id + burst-address match port on insert;
- byte-lane merge (writes);
- a member list;
- the close and bypass rules.

`mc_rec_*_cam` has none of these. What it has is scheduler coupling the agg
layer does not use: the same-id gate, gate-soon hints, head-record facts and
the W pool. The two reuse options:
- **(i) the whole module at depth 8:** 3.2 k LUT standalone for both
  directions (measured, section 8), with the agg functions still to add;
- **(ii) the shared pieces:** free-slot select, the age matrix's insert
  rule and the age counter, in a new small CAM. About 1.3 k LUT for both
  directions in the scale model.

**Recommended: (ii).** It keeps the ruling's intent: the same insert / age
structure and the same "flops only" eviction. It does not carry the
scheduler coupling. This changes the ruling, so it is a question (Q7).

## 8. Open point 6: area

### 8.1 Where the board build is

| build | LUT | FF | slices | WNS | source |
|---|---|---|---|---|---|
| c31 routed sys75 | 59,939 (94.5 %) | 40,999 | 99.96 % | +0.098 | MC-043 tracker; `reports_rt31/utilization_impl.txt` |
| c24 at `RD_RET_DEPTH` 128 | n/a | n/a | did not place, 18 slices short | n/a | MC-043 tracker |

The task's "~92 %" predates MC-043. The part is full, the WNS is placement
noise (the 11-08 rule), and any added logic needs area found elsewhere first.

Where the LUTs are (routed c10, 59,339 LUT, the latest routed checkpoint
with a hierarchy report; **measured**, `report_utilization -hierarchical`):

| block | LUT | of which LUTRAM | FF |
|---|---|---|---|
| pumice (`u_ctrl`, pumice_top_geared) | 26,693 | 356 | 9,967 |
| char engines (`u_engines`) | 23,862 | 346 | 23,257 |
| - 4 + 4 injectors (`u_gen_unit`) | 13,495 | 112 | 13,528 |
| - chargen CSR shim (`apb4_to_peakrdl`) | 4,281 | 58 | 419 |
| - chargen regs | 3,275 | 0 | 5,881 |
| - latency histograms (rd + wr) | 2,116 | 176 | 2,407 |
| pumice CSR shim (`u_csr_shim`) | 1,836 | 58 | 358 |
| bridge (AXIL xbar + 2 APB adapters + host) | 2,443 | 162 | 2,758 |
| debug SRAM (`u_debug_sram`) | 1,335 | 706 | 610 |
| DFI monitor RAM (`u_dfi_mon_ram`) | 1,125 | 728 | 393 |
| harness CSR, UART, PHY, rddata delay | 1,890 | 0 | 2,584 |

Block RAM in use: 2 of 135.

### 8.2 What an aggregation CAM costs

All numbers are Vivado OOC synthesis (not placed), board geometry: 8 banks,
ROW 13, COL 10, 8-bit id, 8-byte burst, 64-bit data.

| design | entries | LUT | FF | BRAM | basis |
|---|---|---|---|---|---|
| `mc_rec_rd_cam` as built | 16 | 3,492 | 2,049 | 0 | measured, standalone |
| `mc_rec_rd_cam` | 8 | 1,492 | 884 | 0 | measured, standalone |
| `mc_rec_wr_cam` as built | 16 | 3,347 | 2,142 | 1 | measured, standalone |
| `mc_rec_wr_cam` | 8 | 1,720 | 1,061 | 1 | measured, standalone |
| record CAMs in context (c28 pumice_core, hierarchy rebuilt) | 16 + 16 | 8,251 + 8,231 | 1,909 + 1,689 | 1 | measured; 2.4x standalone, because head-record and scheduler logic is attributed to them |
| agg scale model, write | 8 | 718 | 1,111 | 0 | measured (scratch model, below) |
| agg scale model, read | 8 | 561 | 616 | 0 | measured |
| agg scale model, write | 4 | 356 | 595 | 0 | measured |
| agg scale model, read | 4 | 285 | 320 | 0 | measured |
| agg scale model, write | 16 | 1,722 | 2,239 | 0 | measured |
| agg scale model, write, 16-byte burst | 8 | 1,058 | 1,759 | 0 | measured |
| integration (B repeat, R replay, record and metadata fields, CSRs, bypass compare, insert mux) | n/a | +150..+400 | +60..+150 | 0 | estimate |
| granite store merge (reference) | n/a | ~1,650 | n/a | n/a | memory note "granite merge area cost" |

- **The scale model** is a scratch SystemVerilog model of one direction:
  - N entries of `{valid, closed, id, burst address, strobe or window,
    data, age, nmem}` with an age matrix;
  - insert-with-match (id and burst-address compare across all entries),
    byte merge, the close rule;
  - oldest-eligible eviction (full, age 0, closed, disabled) into a
    registered output.

  It has no AXI handshake shell, no B / R fan-out and no CSR block; those
  are the integration row. Synthesis WNS +6.3 ns (write, 8 entries), so
  timing is not the risk. It is not design RTL and is not in the repo.
- **Estimate for the recommended design** (4 entries per direction, both
  directions): 641 LUT / 915 FF core plus 150-400 LUT integration, so
  **about 0.8-1.05 k LUT, 1.0-1.1 k FF**. At 8 entries: about 1.45-1.7 k LUT,
  1.8-1.9 k FF.
- The depth that matters: under the consecutive-only rule each id has at
  most **one** open entry, so the useful depth is the number of ids sending
  sub-burst traffic at once. The board has 4 injectors per direction, and
  every 4-thread fid cell uses 4 ids. **PRD range 2-8, starting point 4**
  (the task's 8 is above what any profile can fill).

### 8.3 Options for the Micro Architect

| option | LUT effect (estimate) | what it costs |
|---|---|---|
| A. Move the debug SRAM and the DFI monitor RAM from LUTRAM to block RAM | recovers about 1.9-2.1 k LUT (the 1,434 LUTRAM plus part of the read mux), freeing SLICEM slices | harness-only change; no pumice change; 2 of 135 BRAM used today; read latency of the debug window +1 cycle (host side only) |
| B. Depth 4 instead of 8 | about -0.65 k LUT against depth 8 | captures every measured case (one open entry per id, 4 ids) |
| C. One direction only (writes) | about -0.4..-0.5 k LUT against both | reads keep one column per half; the read ceiling is the same 3.4-4.0 % |
| D. Another part or board | n/a | the Nexys A7 is the only DDR2 rig (Genesys2 is DDR3, gabbro / scoria); a larger part means no board run for pumice, so done-when #4 cannot be met |
| E. 3 injectors per direction | about -3.4 k LUT | changes every multi-thread profile; not recommended |
| F. Leave the board build without the agg CAM | 0 | the agg CAM proven in component perf and OOC timing only; board run deferred until A lands |

**Recommended:** A first, as a harness item on its own, measured for
bit-identical perf. Then B (depth 4, both directions, under its own build
parameter `AGG_DEPTH`, 0 = not built). The SKU builds it only once Q0's
gate shows a win. If A recovers less than 1 k LUT routed, fall back to C or
F.

## 9. Verification plan

### 9.1 Formal (`formal/mc_common/mc_agg_cam/`)

Each property gets a mutant that must fail it (the handbook's mutation rule):

1. **Id isolation.** Every member of an entry has the entry's id; an insert
   never joins an entry of another id. (Mutant: drop the id compare.)
2. **Burst isolation.** Every member lies in the entry's burst-aligned
   block. (Mutant: compare one address bit fewer.)
3. **Conservation: no lost or duplicated member.** Over any trace,
   transactions accepted = sum of `nmem` over entries emitted + members
   held. Each accepted transaction is emitted exactly once. (Mutants: free
   the slot without emitting; allocate on a hit.)
4. **Write data.** For each byte lane, the emitted byte is the last member's
   byte with that strobe set, and the emitted strobe is the OR. (Mutant: the
   first writer wins.)
5. **Same-id order.** Emitted same-id members appear in arrival order, and
   no same-id transaction passes an open entry. (Mutant: drop the close
   rule.)
6. **Age eviction bound.** An entry is emitted within `A + D` cycles of its
   allocation, where D counts the cycles with `out_valid && !out_ready`.
   (Mutants: reload on merge; skip the age-0 term.)
7. **One B per AW.** For a merged write with `nmem` = k, exactly k Bs of its
   id leave, consecutively, after its drain. (Mutant: k - 1.)
8. **R per AR.** Each member AR receives exactly its window's beats and one
   RLAST, in AR order. (Mutant: replay `nmem` - 1 times.)
9. **Bypass exactness.** With `AGG.enable` = 0 or `AGG.age` = 0, the output
   stream equals the input stream cycle for cycle (equivalence with a wire).
   (Mutant: hold one cycle.)
10. **Liveness.** With `out_ready` infinitely often, every entry is
    eventually emitted. Time-boxed per the formal rule. (Mutant: age counter
    stuck.)
11. **Idle evict bound.** With `AGG.idle` = K > 0, once the host channel
    has carried no request for K cycles, every open entry is eligible, and
    each is emitted within the downstream backpressure cycles plus its older
    same-id entries. (Mutant: the idle counter not reset by a request; the
    idle term dropped.)

### 9.2 Simulation

- **fub** (`common-ip/dv/tests/fub/test_mc_agg_cam.py`, RDS-DV BFMs, three
  levels):
  - random ids and sub-burst offsets, overlapping strobes;
  - age 0 / 1 / max; enable off; bypass threshold sweep;
  - close on a same-id other burst; member cap;
  - a scoreboard on bytes, B count and R beats.
- **pumice top**:
  - half pair / oct, both id modes;
  - B-order (`test_pumice_core_b_order.py` with merged writes);
  - same-id R order;
  - the NQ1 burst-unaligned test with agg on (straddlers must bypass);
  - AxLEN 0 narrow reads and writes;
  - both geometries in the default regression (the BUG-036 rule).
- **Perf** (`make perf`, all 8 profiles, clean-all first):
  - every rotating and full-width cell **cycle-identical** to c31 (the
    zero-cycle pass-through requirement);
  - fid gap-0 pair cells up by no more than the 3.4-4.0 % ceiling;
  - no cell worse than c31.
- **Geometry check:** done at B = 2 (section 1.7). The B > 1 gate repeats
  (i) against agg on, after the BL-aware auto-precharge timing fix.
  B = 4 is not measured.
- **Board**: only after option A lands and the sys75 build closes under the
  0.2 ns budget. The 8 profiles at txn-scale 4000, the fid cells included
  in the A/B.

## 10. Questions the Micro Architect rules on

Rulings (Micro Architect, 2026-12-14):
- **Q0 (ruled): (b).** Re-gate on the same-id cells and measure the B > 1
  geometry first. If that shows less than about 1.5x, park MC-044.
- **Q6 (ruled): option A first** (the harness LUTRAM-to-BRAM move). Then
  depth 4 per direction behind its own build parameter, off in the SKU
  until a gate shows a win.
- **Q7 (ruled): a new small CAM** reusing the record CAM's insert / age
  structure.
- **Gate (ruled, 2026-12-14): a BL8 pumice board build on the Nexys A7,**
  proven in component perf first. The BL4 SKU stays and must not lose.
- **Q1 (ruled, as recommended):** consecutive same-id members of one
  burst-aligned burst only; a same-id arrival to another burst, a
  straddler or a full-burst transaction closes the open entry.
- **Q2 (ruled):** the write data is held in the agg entry (later bytes win,
  strobes ORed); the merged write enters the intake as one AW plus one burst
  of W; the B release entry carries a member count and repeats the B.
- **Q3 (ruled):** `{nmem, windows}` ride the read record and the return
  metadata; `mc_rec_rd_return` replays the burst once per member, each with
  its own RLAST.
- **Q4 (ruled):** fixed reload at allocate with exact early exits;
  `AGG.age` range 0-63, **default 16**.
- **Q5 (ruled):** backlog-gated wait, `AGG.bypass_thresh` default 0;
  zero-cycle pass-through for everything that does not wait.
- **Q8 (ruled):** depth is a PRD range of 2-8, starting point 4.
- **Depth for the BL8 gate build (ruled 2026-12-14): 8**, inside the 2-8
  range. Measured reason: at 4, the 4-thread fid cells ran out of slots
  (half_oct reads -0.38 %, pair writes 1.35x); at 8, every 4-thread cell is
  within 0.02 % of the baseline and pair writes reach 2x. If the build does
  not close at 75 MHz with the 0.2 ns uncertainty, fall back to 4 and report.
- **Idle evict (ruled 2026-12-14).** An entry also leaves once its
  direction's host channel has carried no request for `AGG.idle` = K cycles.
  - Exact: it counts cycles that have happened and predicts nothing.
  - K is a runtime field of AGG, default chosen by measurement; 0 = off.
  - The age bound stays as it is.
  - Target: no cell below the BL8 baseline, loss B (the age-long tail on the
    rotating half_gap writes) and loss A at depth 8 included.
  - New formal property: an entry leaves within K cycles of idle.
  - With the build parameter off, the design stays bit-identical to c31 at
    BL4.
  - Measured default K = 2 (section 12, P4b).

The revision-1 questions, as asked:

- **Q0. Gate.** The gate as filed ("`make perf` half profiles at or above
  i29") is met trivially on the rotating cells and cannot be exceeded
  there: the id ruling forbids every merge. Choose one:
  - (a) park MC-044;
  - (b) re-gate on the fid cells (ceiling +3.4-4.0 % at gap 0, 0 % elsewhere)
    plus the `AXI_BEATS_PER_BURST` > 1 geometry check (section 1.5), and
    decide after that measurement;
  - (c) proceed as filed.

  **Recommended (b)**, with (a) if the geometry check shows less than about
  1.5x on the one-beat stream.
- **Q1. Aggregable.** Consecutive same-id members of one burst-aligned
  burst only (recommended), or also interleaved members (half_oct)?
- **Q2. Writes.** Data held in the agg entry with B repeated per member
  (recommended), or merge in the W pool?
- **Q3. Reads.** `{nmem, windows}` on the record, replayed by
  `mc_rec_rd_return` (recommended)?
- **Q4. Age.** Fixed reload at allocate with exact early exits
  (recommended); `AGG.age` default (below) and range 0-63?
- **Q5. Bypass.** Backlog-gated wait with `AGG.bypass_thresh` default 0
  (recommended)?
- **Q6. Area.** Option A (harness LUTRAM to BRAM) as its own item first,
  then depth 4 both directions (recommended); or C / F?
- **Q7. Reuse.** Reuse the record CAM's insert / age structure in a new
  small CAM (recommended), instead of `mc_rec_*_cam` at depth 8 (+1.9 k LUT
  more)?
- **Q8. Depth.** PRD range 2-8, starting point 4 (one open entry per id,
  4 ids on the board)?

## 11. Go / park against the 1.5x bar

**Recommendation: GO, conditional.** The B > 1 measurement (section 1.7)
clears the bar wherever the controller is the bottleneck:
- 1.99x with one thread at gap 0;
- 1.95-2.02x with four threads at gaps 0, 2 and 8.

It is 1.0x where the host's pacing binds (one thread, gap >= 2). No
aggregator can change that case.

Conditions the Micro Architect should rule on before a build starts:
1. **The gate runs at B > 1.** On the B = 1 board SKU the ceiling is 3.4-4.0
   %, on fid cells only (sections 1.3-1.4). A B = 1 gate would park MC-044
   under the same bar.
   - The B = 2 cells above ran on the board harness with only `DRAM_BL`
     changed, and the data checks were clean.
   - A BL8 pumice board build is a candidate gate. Whether the Nexys A7
     rig should run BL8 is the Micro Architect's call.
2. **The host's exact auto-precharge timings become BL-aware** before any
   B > 1 gate (the 271 `tRP` model violations, section 1.7).
3. **Age default 16, not 8** (section 5), or the four-thread read pairs are
   not captured at B = 2.
4. **Option A lands first** (ruled Q6). The aggregation CAM (depth 4 per
   direction, about 0.8-1.05 k LUT estimated) builds behind its own
   parameter, off in the SKU, until the B > 1 gate shows the win.

If the Micro Architect does not want a B > 1 build or board point, the
call is **park**: on B = 1 nothing in the suite can reach 1.5x.

## 12. Build record

Phases ruled 2026-12-14 (P1 option A, P2 the BL-aware host timings, P3 the BL8
baseline, P4 the aggregation CAM, P5 verification, P6 the board, P7 formal).

**P1, option A (harness only, no pumice change).**
- `sdpram_core` gains `BYTE_WE_BRAM`: the byte-write-enable block-RAM
  template, with the clear folded into one byte-enabled write port. Same
  behaviour; the default 0 keeps every other user's RTL as it was.
  `sdpram_slave_axil_axil` forwards it, and the ddr2_char harness sets it on
  `u_debug_sram` and `u_dfi_mon_ram`.
- OOC synthesis, per instance (measured):
  - 64 x 256: 1,248 LUT / 712 LUTRAM to 425 / 24 + 1 BRAM;
  - 32 x 512: 1,189 / 728 to 343 / 24 + 0.5 BRAM.
- Routed c31 + option A, sys75 0.2 ns (measured):
  - 58,258 LUT, against c31's 59,939: **-1,681 LUT**, LUTRAM 2,360 to 968;
  - 40,870 FF; 3.5 BRAM;
  - slices 99.68 % (c31 99.96 %): Vivado still packs the part, so the slice
    figure is not the margin. LUTs are.
  - WNS +0.022 / WHS +0.017. The c31 WNS was +0.098; both are placement
    noise at this fill (the 11-08 rule).
- Behaviour:
  - the 16 half_gap defaults cells are cycle-identical to the c31 run;
  - the 8 half_burst cells pass their data checks;
  - the sdpram family regression (full) is 14 passed, including the new
    `BYTE_WE_BRAM` cells (partial strobes at 32 and 64 bits).

**P2, the host's timings at the build's burst length** (812b20f92).
`jedec_timings_for()` now takes `dram_bl` from `BUILD_CONFIG`. A BL8 build
was previously derived as BL4: tRTP, tWR and tWTR were one MC cycle short,
and the read auto-precharge closed a cycle early. At BL4 the derivation is
unchanged (host unit test).

**P3, the BL8 build without aggregation (the gate's baseline).**
- `PUMICE_DRAM_BL=8 make bitstream` builds BL8 (a define read by
  `ddr2_char_top`). The host takes the DRAM burst size from the bitstream
  (`DDR2CharDriver.dram_burst_bytes`). The half-burst walk issues one 8-byte
  beat per half at BL8 and a 4-byte narrow beat at BL4, unchanged.
- `make perf DRAM_BL=8` runs the suite at that geometry.
- Result (measured): **285 cells, 0 mismatches, 0 DRAM-model violations**,
  which is also P2's proof.
- Union MB/s per profile, mean (min-max):

  | profile | union MB/s, mean (min-max) |
  |---|---|
  | every | 1,042.7 (565.6-1,159.4) |
  | windows | 979.0 |
  | concurrent | 511.0 |
  | multigen | 506.4 |
  | half_burst | 411.0 (242.4-579.8) |
  | half_burst8 | 577.5 |
  | half_threads | 578.0 |
  | half_gap | 297.9 (141.3-575.8) |

- The gap-0 half cells sit at 290 MB/s per direction. That is one 8-byte
  half per 2-cycle DRAM burst: the data-bus bound that aggregation lifts
  (section 1.7).

**P4, the aggregation CAM (as built).**
- **Files.** All in common-ip, new unless marked:
  - `rtl/fub/mc_agg_cam.sv`, the slot core. Q7: the record CAMs' registered
    lowest free slot and age matrix, with eviction decided from flops only.
  - `rtl/fub/mc_agg_wr.sv` (AW / W / B) and `rtl/fub/mc_agg_rd.sv` (AR), one
    per direction, each instantiating the core.
  - `mc_axi4_rec_plane` (changed) puts both between the host port and the
    intakes when `AGG_DEPTH > 0`. Otherwise it is the MC-043 plane, wire
    for wire. (Since 2026-12-27 that place is `mc_axi4_plane`, the single
    axi4-plane; `mc_axi4_rec_plane` is archived.)
- **The read member mask** travels `HAS_MLAST` (built only with the CAM):
  - `mc_rec_rd_intake` carries it beside AxUSER through the AR skid and
    counts one RLAST per member;
  - `mc_rec_rd_cam` keeps it per record;
  - `mc_rec_rd_return` stores it in the burst entry and puts RLAST on every
    marked beat.
- **pumice.**
  - `AGG_DEPTH` (0 by default and in the BL4 SKU) passes through `pumice_top`
    / `pumice_top_geared` / the ddr2_char harness (`PUMICE_AGG_DEPTH` on the
    board).
  - The AGG CSR at 0x07C holds `enable` (reset 1), `age` (reset 16) and
    `bypass_thresh` (reset 0). It was regenerated through
    `peakrdl_generate.py`, both regmaps included.
  - With the CAM built, `STORE_STATS_MERGE` / `STORE_STATS_RD_MERGE` count the
    AWs / ARs that joined an entry.
- **Backlog** (Q5): a registered count of the direction's live records
  against `bypass_thresh`.
- **Rules carried from the rulings.**
  - One open entry per id.
  - A same-id transaction that cannot join closes the entry and waits for
    it.
  - Eligible when closed, at age 0, when full, at the member cap, when
    disabled, or when there is no backlog.
  - The downstream AR / AW offer is held until it is taken, so the AXI
    payload stays stable.
  - Writes are eligible only once every member's W has landed.
  - Upstream and downstream W order are kept by two small FIFOs.
  - B repeats once per member, from a FIFO in downstream AW order.
- **One narrowing of Q1, for the Micro Architect to confirm.** A read
  member must start at the entry's next beat (ascending, contiguous). Two
  reads of the same beat do not merge; the second closes the entry. The
  return then splits beats between members and never replays a beat, so it
  needs no new storage. Consequence: at one AXI beat per burst (the BL4
  SKU), reads never merge. Writes merge by byte at any beat order, as ruled.
- **Tests.**
  - `dv/tests/fub/test_mc_agg_cam.py`: 8 cells (2 and 4 beats per burst,
    depth 2 and 4, back-to-back and `gaxi_realistic`), three levels. Phases:
    gather, mixed and enable off. Checks: bytes, one B per AW and one RLAST
    per AR (the BFMs), member + downstream = host counts.
  - pumice `test_pumice_top_agg.py`: 3 cells, `bl4x32_agg` (2 beats per
    burst), `bl8_agg` (4) and `bl4x32_off`. Checks: data, the exact R beat
    count, and the CSR join counts (above 0 with the CAM on, 0 with it off).
- **Parameter off is bit-identical in behaviour** (measured): `make perf` at
  BL4, all 285 cells, this tree against c31 (`--rtl-root` A/B):
  **285 / 285 cycle-identical**. granite, gabbro and scoria build none of
  these files (`mc_rec_*` and `mc_agg_*` are record-plane only).

**P4b, after the first P5 run** (all measured, `make perf` at BL8 against
the P3 baseline):
- **First P4 build, depth 4.** Pair cells: reads 2x, writes only
  1.35-1.66x. half_oct_fid writes lost 15.5 % (290 to 200 MB/s): a same-id
  arrival that could not join waited for the older entry to leave, and a
  write entry leaves only after its W lands.
- **Ordering refinement.** A same-id arrival allocates a new entry behind
  the ones it closes (parked closed when it cannot wait), and same-id
  entries leave oldest first. A pass-through still waits until no entry of
  its id is open. A pass-through goes first unless the offered entry's age
  has run out, which bounds an entry's wait at age + 1.
- **Idle evict** (ruled): `AGG.idle` = K, bits [15:12], 0 = off. An entry
  leaves once its direction's host channel has carried no request for K
  cycles.
- **K, measured at depth 8 on the half profiles (192 cells):**

  | K | worst cell | effect on the pair gains |
  |---|---|---|
  | 1 | -0.06 % | half_burst best +93.8 % instead of +99.7 % |
  | **2 (default)** | **-0.07 %** | every gain kept |
  | 4 | -0.19 % | |

  The worst cells are the rotating half_gap gap 6-7 writes: about K + 1
  cycles of tail latency on the last write of a 9 k-cycle cell.

**P5, verification.**
- **BL8 at depth 8, K = 2, all 285 cells:**
  - every / windows / concurrent / multigen are identical to the baseline;
  - 0 cells below -0.1 %; the worst is -0.07 % (half_gap gap 6-7 writes,
    the tail above);
  - 39 cells better, up to +99.9 %: the pair fid cells at 2x on both
    directions (for example 290 / 290 to 578 / 580 MB/s), and
    half_pair_gap0_fid 288 / 287 to 570 / 567.
- **The depth-8 board build does not place** (P6), so the shipped gate
  build is depth 4.
- **BL8 at depth 4, K = 2, all 285 cells:**
  - 7 cells below -0.1 %: the 4-thread close_page half_oct_fid reads, at
    -0.38 % (loss A: with 4 ids at depth 4 the slots run out and a
    pass-through waits behind its own parked id);
  - the half_gap tail at worst -0.07 %;
  - the pair cells reach 2x as at depth 8.
- **BL4, parameter off:** 285 / 285 cycle-identical to c31 (A/B against a
  c31 tree).
- **Clean-all regressions, final RTL** (func level):
  - common-ip fub: 205 passed;
  - common-ip macro: 55 passed + 6 xfail;
  - granite top: 28 passed, 5 skipped, 1 xfail;
  - gabbro top: 21 passed;
  - pumice: 297 passed + 4 skipped at the default geometry, and 296 passed
    + 4 skipped + 1 xfail at the board geometry;
  - 0 failed.
  - `test_mc_agg_cam`: gate / func / full and 5 extra seeds at full. It
    gained an idle-evict phase: a lone write leaves K + 1 cycles after its
    AW, for K = 1, 2, 4.

**P7, formal** (`formal/mc_common/mc_agg_rd`, `formal/mc_common/mc_agg_wr`).
- **How it is run.** The properties are spliced into each block's flat
  (`agg_*_props.svh`); the RTL carries no assertions. The harnesses drive
  the AXI channels with legal, holding hosts and a free memory side; AGG
  enable / age / idle are free constants.
- **Geometry and depths.** 2 entries, 2-bit id, 2 beats per burst. Time-box
  20 minutes per task.
- **Read side.**
  - **prove (abc pdr): PASS, unbounded.** bmc 20, live 24 and cover (a
    two-member read reached at step 4) also pass.
  - Properties: `a_id`, `a_ba`, `a_join_young`, `a_cons`, `a_order` /
    `a_pt_order`, `a_age`, `a_mask_n` / `a_mask_top` / `a_mask_lo`,
    `a_off`, `a_idle_exact`, `a_idle`, `a_live`, plus `a_hold` in the
    harness.
- **Write side.**
  - The same families, plus `a_wdata` / `a_wstrb` (a drained byte is the
    last member's byte with that strobe; the strobe is the OR) and `a_b` /
    `a_b_rpt` (one B per member).
  - bmc depth 14, live 16 and cover PASS. Step 16 of bmc closes in about 14
    minutes; step 17 and the unbounded prove ran past the time-box, so the
    write side is **bounded**.
- **Mutants, each killed by the property it targets** (scratch runs; the
  RTL is never edited):

  | mutant | property that fails |
  |---|---|
  | id compare dropped | `a_id` |
  | burst compare dropped | `a_ba` |
  | `nmem` not counted | `a_cons` |
  | close on a same-id arrival dropped | `a_join_young` |
  | youngest-first pick + the older-same-id term dropped | `a_order` |
  | mask written instead of ORed | `a_mask` |
  | alloc with enable off | `a_off` |
  | age term dropped | `a_age` |
  | idle counter not reset by a request | `a_idle_exact` |
  | idle term dropped | `a_idle` |
  | held offer dropped | `a_hold` |
  | pass-through always first | `a_live` |
  | first writer wins (write side) | `a_wdata` |
  | B released without its repeats (write side) | `a_b` |

- **One equivalent mutant, recorded.** Dropping only the older-same-id
  eligibility term cannot be reached: W lands in AW order and an older
  same-id entry is always closed, so it is eligible no later than the
  younger one. The term stays as defence in depth; `a_order` is killed by
  the combined mutant above.

**P6, board (in progress).**
- **BL8 baseline (no CAM): routed WNS 0.000 / WHS +0.015, 58,670 LUT, 99.77 %
  slices.** On the board, all 8 profiles at txn-scale 4000 pass, 289 rows
  with 0 mismatches (2ee67ce3c). That run found and fixed the host's
  bank_interleave burst-length gap.
- **Depth 8: does not place.** Synthesis gives 62,568 LUT; Place 30-487 is
  315 slices short.
- **Depth 4: routes but fails timing.** WNS -3.372 ns, 8,076 failing
  endpoints, 60,294 LUT, 100 % slices.
  - The failing paths are the existing scheduler, CAM and injector paths
    (88 % route delay); the full part makes routing explode.
  - Not run on the board: a build that misses timing is not evidence.
- **Depth 2: not the target (Micro Architect, 2026-12-14).** The route was
  stopped in placement. The half-profile sim had under 30 minutes left and
  finished: 192 cells, 0 below -0.1 % (worst -0.07 %, the `half_pair_gap6/7`
  cells), pair cells +69 % union against the 2x of depth 8.
- **Harness area, then depth 4 again.** The ruling: free harness area until
  BL8 + depth 4 closes 75 MHz under the 0.2 ns uncertainty with real margin,
  changing how the harness is built and never what it does.
  - H1, four-slot `chargen_regs`. The board and its sim harness build four
    injectors, but the regblock carried eight slots per direction; slots
    4..7 are software-readable, so Vivado could not trim them. The same RDL
    now generates a four-slot block (same module, same addresses for slots
    0..3), and the pumice macro filelist takes it. The host gates every
    generator index on `GEN_CONFIG`, so it never addresses a missing slot.
    Out of context: -3,438 LUT, -2,975 FF. BL4 perf: 285/285 cells
    cycle-identical to c31.
  - H2, area-optimized synthesis of harness blocks: a synthesis-only XDC
    for the pumice target. Out of context on the engine block it saves
    -1,641 LUT. The first cut also listed the UART and the bridge, and on
    the board every read came back as `0X...` instead of `0x...`.
    AREA_OPTIMIZED dropped two bits of `uart_axil_bridge`'s response
    buffer, a register Vivado flags as Synth 8-7137 (a set/reset of equal
    priority that may not match simulation) in every build. The UART and
    the bridge are now off the list, and so is every `dataint_crc` under
    the engines (same warning). Filed as converters BUG-017 and rtl/common
    BUG-014; the RTL fix is the Micro Architect's call. Every number from
    that first cut is void: depth 4 at +0.026 ns, and the BL4 SKU at
    +0.007 ns.
  - BL4 SKU with H1 + the corrected H2: routed WNS +0.056 / WHS +0.013,
    53,840 LUT, 98.10 % slices. On the board at txn-scale 4000: all 8
    profiles, 285 rows, 0 mismatches, against the c31 board CSVs. Mean
    within +0.05 % per profile. Two `half_pair_gap0` cells sit at -0.98 % and
    -0.70 %, inside the +/-0.9 % those cells moved between the c30 and c31
    board runs of the same controller; sim is cycle-identical.
- **Depth 4 with H1 + the corrected H2: the placement band crosses zero,
  so it is not board-run.** The Micro Architect's test: three
  PLACE_DIRECTIVE routes, all at 75 MHz with the 0.2 ns uncertainty, and
  all must be >= 0.

  | place directive | WNS | WHS | LUT | slices |
  |---|---|---|---|---|
  | AltSpreadLogic_high (the default) | +0.062 | +0.028 | 55,370 | 96.85 % |
  | ExtraTimingOpt | +0.015 | +0.014 | 55,397 | 96.91 % |
  | ExtraNetDelay_high | **-0.155** (60 endpoints, TNS -4.426) | +0.029 | 55,958 | 98.86 % |

  The band is about 0.22 ns wide, the size the XDC budgets for, but it
  starts at +0.062 rather than at +0.2. That leaves no room for the spread,
  so this is not closure. Every failing path is inside the controller's
  record plane (`u_rd_heads` lookup to `u_rd_cam` `r_tot` enables, and
  `u_rd_cam` to `u_rd_heads`), not the harness. Per the ruling, the board
  run is not done; the next step is the Micro Architect's call.
