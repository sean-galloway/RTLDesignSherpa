# scoria sku100ab_nostreak (2026-12-06) vs gabbro sku100lane (2026-12-04) vs LiteDRAM sku100 (2026-12-06)

Genesys 2, DDR3 (1:4 DFI, k7ddrphy), the same char engines, harness_csr, bridge and host program (gabbro_char_profiles / pumice_char, txn-scale as run); all three on a 256-bit AXI port, peak 32 B x clk. MB/s per direction; ratio = scoria / other on fraction of each side's own port peak (per cycle; = MB/s ratio at equal clocks), geomean over the cells both ran. scoria = FR-FCFS pick core on the pooled CAM store (16 entries); gabbro = BANK_PICK on the per-bank FIFO store; both with the row lane (dual issue) on.

## Summary at `defaults` (each controller's power-on state)

| profile | cells | scoria/gabbro wr | scoria/gabbro rd | scoria/LiteDRAM wr | scoria/LiteDRAM rd | scoria wr/peak | scoria rd/peak | gabbro wr/peak | gabbro rd/peak | LiteDRAM wr/peak | LiteDRAM rd/peak | mism / not ok (scoria, all configs) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| multigen | 4 | 1.08 | 1.08 | 1.84 | 1.84 | 0.249 | 0.498 | 0.231 | 0.461 | 0.136 | 0.271 | 0 / 0 |

Across profiles at `defaults` (geomean of the per-profile geomeans): scoria/gabbro write 1.08, read 1.08; scoria/LiteDRAM write 1.84, read 1.84. scoria integrity over every row of every profile: 0 beats mismatched, 0 cells not ok.

Clocks in the CSVs (MHz, scoria / gabbro / LiteDRAM): 100 / 100 / 100.

## scoria / gabbro by config (write / read geomean, cells)

Each config is programmed by name on both maps (scoria_char_profiles.py module doc has the mapping and what has no scoria meaning).

| profile | defaults | open_page | close_page | bank_interleave |
|---|---|---|---|---|
| multigen | 1.08 / 1.08 (4) | 1.11 / 1.11 (4) |  |  |
| **all profiles** | 1.08 / 1.08 | 1.11 / 1.11 |  /  |  /  |

## Routed area and timing

| | instance | LUT | LUTRAM | FF | RAMB36 | RAMB18 | DSP | WNS (ns) | WHS (ns) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| scoria | u_ctrl (scoria_top_geared) | 28846 | 1394 | 12063 | 8 | 0 | 0 | +0.026 | +0.047 |
| gabbro | u_ctrl (gabbro_top_geared) | 9768 | 1038 | 8007 | 8 | 0 | 0 | +0.494 | +0.012 |
| LiteDRAM (estimate) | `ctrl` bucket of area_breakdown_2026-12-06.txt | 1730 | 146 | 1383 | 0.0 | - | - | - | - |

WNS / WHS are the whole design's (sys under the 0.200 ns setup uncertainty). The LiteDRAM figure is a bucket estimate (LUT cells, not sites), its controller only: no AXI frontend, no CSR file.

## Per cell

### multigen

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | incremental_bl8 | 784.3 | 1568.7 | 723.3 | 1446.6 | 434.2 | 868.4 | 1.08 | 1.08 | 1.81 | 1.81 |
| defaults | row_major_bl8 | 992.6 | 1985.3 | 1003.4 | 2006.9 | 525.8 | 1051.6 | 0.99 | 0.99 | 1.89 | 1.89 |
| defaults | col_major_bl8 | 624.0 | 1248.0 | 583.0 | 1166.0 | 411.9 | 823.8 | 1.07 | 1.07 | 1.52 | 1.52 |
| defaults | col_major_interleaved_bl8 | 832.4 | 1664.7 | 701.1 | 1402.3 | 377.2 | 754.4 | 1.19 | 1.19 | 2.21 | 2.21 |
| open_page | incremental_bl8 | 785.1 | 1570.1 | 723.3 | 1446.6 | 434.2 | 868.4 | 1.09 | 1.09 | 1.81 | 1.81 |
| open_page | row_major_bl8 | 992.6 | 1985.2 | 909.8 | 1819.5 | 525.8 | 1051.6 | 1.09 | 1.09 | 1.89 | 1.89 |
| open_page | col_major_bl8 | 624.0 | 1248.0 | 583.0 | 1166.0 | 411.9 | 823.7 | 1.07 | 1.07 | 1.51 | 1.51 |
| open_page | col_major_interleaved_bl8 | 832.5 | 1664.9 | 700.6 | 1401.1 | 377.2 | 754.4 | 1.19 | 1.19 | 2.21 | 2.21 |


## Abbreviations

ACT activate; AP auto-precharge; AXI Advanced eXtensible Interface; BL burst
length (DRAM); CAM content-addressable memory; CSR control/status register;
DFI DDR PHY Interface; DDR3 double data rate 3 SDRAM; FF flip-flop; FR-FCFS
first-ready first-come-first-served; LUT look-up table; MB/s megabytes per
second; PHY physical layer; RAMB36 / RAMB18 36 / 18 Kb block RAM; WHS worst
hold slack; WNS worst negative (setup) slack.
