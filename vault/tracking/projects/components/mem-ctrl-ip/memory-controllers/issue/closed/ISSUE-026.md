# ISSUE-026: the comparison doc's ASAP7 area needs a flops / combinational / SRAM / total table

> Filed 2026-12-22 (Micro Architect): "in the perf comparison doc, can you file
> an issue to create a table for the asap7 that lists flops, combi, sram area,
> total area???? The current paragraph is unreadable."

**Priority:** P2
**Status:** closed (2026-12-22, the seventh edition of the comparison)
**Owner:** Claude (for the Micro Architect)

## Observation

The ASAP7 area appears in two places in
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/compare_three_way_2026-12-20.md`.
- In the summary bullet "Area in ASAP7" (line 129), GE, flop counts and
  um^2 for granite and pumice are run together in one sentence.
- In the "ASAP7 standard-cell area" section (line 695), the per-block table
  gives GE and flop counts. Area is in um^2 only as core and whole-top
  totals, and the SRAM macros are folded into a caption ("1,542-1,658 um^2
  per build").

Nowhere does the doc say how much of each controller's area is flops, how
much is combinational logic and how much is SRAM.

## Wanted

One table per build: granite (FIFO store), pumice (16), and the granite
record-store probes if they stay in the doc. Columns:

| build | flop area (um^2) | combinational area (um^2) | SRAM area (um^2) | total (um^2) |
|---|---|---|---|---|

- Totals for the core and for the whole top (with the AXI width converters),
  consistent with the existing core and top area rows.
- Flop count beside flop area, kept from today's table.
- The summary bullet then points at the table instead of listing figures.

## How

- The split needs the yosys `stat -liberty` cell lists from the 12-18 ASAP7
  runs, divided into sequential cells (DFF / latch), combinational cells and
  fakeram macros.
- If the run logs are gone, rerun the synthesis on the same commits.
- The doc follows the house style (rows and captions as now) and is
  regenerated through the Sherpa pipeline with the guide.

## Resolution 2026-12-22

Section 5.3 of `compare_three_way_2026-12-22.md` now has the table: flip-flop
count, flip-flop / combinational / SRAM area with each one's share, and the total,
for the core and the whole top of four builds (granite FIFO store, granite record
store 16 and 8, pumice). A second table splits it by block; fig11 draws the core
split. The bullets below the table interpret it and no longer list the numbers.

- The 12-18 run's scripts were gone, so the synthesis was rerun on the same
  commits. `asap7_area.py` and `asap7_tables.py` are now committed beside the
  page, and the CSV is `csv/asap7_area_2026-12-22.csv`.
- The rerun reads 1.0-2.6 % more core area than the 12-18 figures. The gap is
  in the glue logic; the blocks agree to within four flip-flops. The page says so.
- New finding: pumice's DFI plane, almost all of it the clock-crossing FIFOs,
  is 45 % of its core (23,432 flip-flops). Its builds have `DFI_CDC_EN=0`, so
  those FIFOs buy nothing.
- Handbook: `vault/handbook/asic/rtl-to-asap7-oss-flow.md` now points at the
  script and records two traps: slang flattens by default, and keeping every
  leaf module as hierarchy adds 2-5 % area.
