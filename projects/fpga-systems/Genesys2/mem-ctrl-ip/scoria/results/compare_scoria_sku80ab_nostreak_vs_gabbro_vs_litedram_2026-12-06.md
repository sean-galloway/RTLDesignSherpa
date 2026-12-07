# scoria sku80ab_nostreak (2026-12-06) vs gabbro sku100lane (2026-12-04) vs LiteDRAM sku100 (2026-12-06)

Genesys 2, DDR3 (1:4 DFI, k7ddrphy), the same char engines, harness_csr, bridge and host program (gabbro_char_profiles / pumice_char, txn-scale as run); all three on a 256-bit AXI port, peak 32 B x clk. MB/s per direction; ratio = scoria / other on fraction of each side's own port peak (per cycle; = MB/s ratio at equal clocks), geomean over the cells both ran. scoria = FR-FCFS pick core on the pooled CAM store (16 entries); gabbro = BANK_PICK on the per-bank FIFO store; both with the row lane (dual issue) on.


**A/B, not scoria's defaults:** every scoria cell here ran with `SCHED_FAIR_CFG.streak_en = 0` (MC-037 streak cap off, written after bring-up by `scoria_char_profiles.py --knob`); "defaults" below names the pumice_char preset, not scoria's reset state. scoria's reset-state numbers are in compare_scoria_sku80_vs_gabbro_sku100lane_vs_litedram_sku100_2026-12-06.md.

## Summary at `defaults` (each controller's power-on state)

| profile | cells | scoria/gabbro wr | scoria/gabbro rd | scoria/LiteDRAM wr | scoria/LiteDRAM rd | scoria wr/peak | scoria rd/peak | gabbro wr/peak | gabbro rd/peak | LiteDRAM wr/peak | LiteDRAM rd/peak | mism / not ok (scoria, all configs) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| every | 17 | 1.00 | 1.00 | 1.37 | 1.31 | 0.769 | 0.813 | 0.770 | 0.813 | 0.561 | 0.619 | 0 / 0 |
| windows | 3 | 1.09 | 1.26 | 1.97 | 2.24 | 0.590 | 0.686 | 0.542 | 0.545 | 0.300 | 0.306 | 0 / 0 |
| half_threads | 16 | 1.00 | 1.00 | 3.65 | 3.55 | 0.472 | 0.474 | 0.471 | 0.472 | 0.129 | 0.133 | 0 / 0 |
| half_burst | 4 | 1.00 | 1.00 | 1.11 | 1.03 | 0.208 | 0.230 | 0.208 | 0.230 | 0.186 | 0.223 | 0 / 0 |
| half_burst8 | 4 | 1.01 | 1.01 | 3.75 | 4.04 | 0.414 | 0.452 | 0.411 | 0.448 | 0.110 | 0.112 | 0 / 0 |
| half_gap | 8 | 1.00 | 1.00 | 1.03 | 1.02 | 0.109 | 0.131 | 0.109 | 0.131 | 0.106 | 0.129 | 0 / 0 |
| concurrent | 4 | 1.08 | 1.08 | 2.18 | 2.18 | 0.398 | 0.398 | 0.368 | 0.368 | 0.183 | 0.183 | 0 / 0 |
| multigen | 4 | 1.05 | 1.05 | 1.78 | 1.78 | 0.241 | 0.482 | 0.231 | 0.461 | 0.136 | 0.271 | 0 / 0 |

Across profiles at `defaults` (geomean of the per-profile geomeans): scoria/gabbro write 1.03, read 1.05; scoria/LiteDRAM write 1.89, read 1.90. scoria integrity over every row of every profile: 0 beats mismatched, 0 cells not ok.

Clocks in the CSVs (MHz, scoria / gabbro / LiteDRAM): 80 / 100 / 100.

## scoria / gabbro by config (write / read geomean, cells)

Each config is programmed by name on both maps (scoria_char_profiles.py module doc has the mapping and what has no scoria meaning).

| profile | defaults | open_page | close_page | bank_interleave |
|---|---|---|---|---|
| every | 1.00 / 1.00 (17) | 1.00 / 1.00 (17) | 6.78 / 5.45 (17) | 1.67 / 1.54 (17) |
| windows | 1.09 / 1.26 (3) | 1.17 / 1.37 (3) | 4.25 / 3.95 (3) |  |
| half_threads | 1.00 / 1.00 (16) | 1.00 / 1.00 (16) | 4.18 / 3.24 (16) |  |
| half_burst | 1.00 / 1.00 (4) | 1.00 / 1.00 (4) | 4.91 / 4.08 (4) |  |
| half_burst8 | 1.01 / 1.01 (4) | 1.00 / 1.03 (4) | 2.80 / 2.35 (4) |  |
| half_gap | 1.00 / 1.00 (8) | 1.00 / 1.00 (8) | 2.61 / 2.35 (8) |  |
| concurrent | 1.08 / 1.08 (4) | 1.08 / 1.08 (4) |  |  |
| multigen | 1.05 / 1.05 (4) | 1.07 / 1.07 (4) |  |  |
| **all profiles** | 1.03 / 1.05 | 1.04 / 1.06 | 4.04 / 3.41 | 1.67 / 1.54 |

## Routed area and timing

| | instance | LUT | LUTRAM | FF | RAMB36 | RAMB18 | DSP | WNS (ns) | WHS (ns) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| scoria | u_ctrl (scoria_top_geared) | 29433 | 1394 | 12068 | 8 | 0 | 0 | +0.074 | +0.011 |
| gabbro | u_ctrl (gabbro_top_geared) | 9768 | 1038 | 8007 | 8 | 0 | 0 | +0.494 | +0.012 |
| LiteDRAM (estimate) | `ctrl` bucket of area_breakdown_2026-12-06.txt | 1730 | 146 | 1383 | 0.0 | - | - | - | - |

WNS / WHS are the whole design's (sys under the 0.200 ns setup uncertainty). The LiteDRAM figure is a bucket estimate (LUT cells, not sites), its controller only: no AXI frontend, no CSR file.

## Per cell

### every

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | incremental_bl4 | 2426.1 | 2437.8 | 3042.9 | 3045.6 | 2723.4 | 2769.3 | 0.80 | 0.80 | 0.89 | 0.88 |
| defaults | incremental_bl8 | 2426.2 | 2438.0 | 3043.4 | 3045.6 | 2723.4 | 2769.4 | 0.80 | 0.80 | 0.89 | 0.88 |
| defaults | incremental_bl16 | 2426.1 | 2438.0 | 3043.4 | 3045.8 | 2723.5 | 2769.4 | 0.80 | 0.80 | 0.89 | 0.88 |
| defaults | row_major_bl4 | 2428.5 | 2440.8 | 3044.0 | 3056.0 | 2892.6 | 2942.2 | 0.80 | 0.80 | 0.84 | 0.83 |
| defaults | row_major_bl8 | 2428.7 | 2440.9 | 3043.9 | 3056.4 | 2893.2 | 2942.1 | 0.80 | 0.80 | 0.84 | 0.83 |
| defaults | row_major_bl16 | 2428.7 | 2441.0 | 3044.1 | 3056.3 | 2892.9 | 2942.2 | 0.80 | 0.80 | 0.84 | 0.83 |
| defaults | col_major_bl4 | 816.4 | 1083.0 | 1017.4 | 1362.0 | 774.0 | 1176.6 | 0.80 | 0.80 | 1.05 | 0.92 |
| defaults | col_major_bl8 | 1214.4 | 1501.5 | 1534.3 | 1887.1 | 1223.2 | 1680.4 | 0.79 | 0.80 | 0.99 | 0.89 |
| defaults | col_major_bl16 | 1632.8 | 1859.8 | 2034.8 | 2330.2 | 1718.7 | 2138.7 | 0.80 | 0.80 | 0.95 | 0.87 |
| defaults | col_major_interleaved_bl4 | 2428.3 | 2428.4 | 3011.1 | 3031.3 | 802.1 | 807.5 | 0.81 | 0.80 | 3.03 | 3.01 |
| defaults | col_major_interleaved_bl8 | 2428.6 | 2436.8 | 3019.4 | 3027.9 | 1260.4 | 1276.7 | 0.80 | 0.80 | 1.93 | 1.91 |
| defaults | col_major_interleaved_bl16 | 2428.7 | 2438.7 | 3036.5 | 3019.5 | 1767.8 | 1796.9 | 0.80 | 0.81 | 1.37 | 1.36 |
| defaults | col_major_bl8_multiid | 1214.3 | 1501.5 | 1534.3 | 1887.2 | 1223.1 | 1680.5 | 0.79 | 0.80 | 0.99 | 0.89 |
| defaults | col_major_bl8_gap | 1204.7 | 1280.0 | 1504.2 | 1600.0 | 1223.1 | 1522.2 | 0.80 | 0.80 | 0.98 | 0.84 |
| defaults | incremental_bl8_multiid | 2426.0 | 2438.0 | 3043.4 | 3045.5 | 2723.4 | 2769.2 | 0.80 | 0.80 | 0.89 | 0.88 |
| defaults | row_major_bl8_multiid | 2428.6 | 2440.9 | 3044.1 | 3056.4 | 2892.8 | 2942.1 | 0.80 | 0.80 | 0.84 | 0.83 |
| defaults | col_major_interleaved_bl8_multiid | 2428.6 | 2436.8 | 3019.2 | 3027.9 | 1260.3 | 1276.7 | 0.80 | 0.80 | 1.93 | 1.91 |
| open_page | incremental_bl4 | 2425.7 | 2437.6 | 3043.5 | 3054.8 | 2723.4 | 2768.8 | 0.80 | 0.80 | 0.89 | 0.88 |
| open_page | incremental_bl8 | 2426.0 | 2438.0 | 3043.4 | 3055.1 | 2723.5 | 2769.5 | 0.80 | 0.80 | 0.89 | 0.88 |
| open_page | incremental_bl16 | 2426.1 | 2438.0 | 3043.6 | 3055.2 | 2723.5 | 2769.4 | 0.80 | 0.80 | 0.89 | 0.88 |
| open_page | row_major_bl4 | 2428.5 | 2440.6 | 3044.0 | 3056.0 | 2893.4 | 2941.6 | 0.80 | 0.80 | 0.84 | 0.83 |
| open_page | row_major_bl8 | 2428.7 | 2440.9 | 3043.9 | 3056.4 | 2893.2 | 2942.1 | 0.80 | 0.80 | 0.84 | 0.83 |
| open_page | row_major_bl16 | 2428.7 | 2441.0 | 3044.1 | 3056.4 | 2893.1 | 2942.0 | 0.80 | 0.80 | 0.84 | 0.83 |
| open_page | col_major_bl4 | 816.4 | 1088.5 | 1017.4 | 1362.0 | 774.0 | 1176.7 | 0.80 | 0.80 | 1.05 | 0.93 |
| open_page | col_major_bl8 | 1214.3 | 1501.5 | 1534.4 | 1887.1 | 1223.1 | 1680.5 | 0.79 | 0.80 | 0.99 | 0.89 |
| open_page | col_major_bl16 | 1632.8 | 1859.8 | 2034.8 | 2330.2 | 1718.6 | 2138.8 | 0.80 | 0.80 | 0.95 | 0.87 |
| open_page | col_major_interleaved_bl4 | 2428.4 | 2428.4 | 3028.6 | 3043.7 | 802.0 | 807.5 | 0.80 | 0.80 | 3.03 | 3.01 |
| open_page | col_major_interleaved_bl8 | 2428.6 | 2436.7 | 3035.8 | 3051.9 | 1260.4 | 1276.7 | 0.80 | 0.80 | 1.93 | 1.91 |
| open_page | col_major_interleaved_bl16 | 2428.6 | 2438.7 | 3036.6 | 3052.1 | 1767.8 | 1796.8 | 0.80 | 0.80 | 1.37 | 1.36 |
| open_page | col_major_bl8_multiid | 1214.3 | 1501.5 | 1534.4 | 1887.2 | 1223.1 | 1680.5 | 0.79 | 0.80 | 0.99 | 0.89 |
| open_page | col_major_bl8_gap | 1204.7 | 1280.0 | 1504.3 | 1600.0 | 1223.1 | 1522.2 | 0.80 | 0.80 | 0.98 | 0.84 |
| open_page | incremental_bl8_multiid | 2426.0 | 2438.0 | 3043.4 | 3055.1 | 2723.5 | 2769.2 | 0.80 | 0.80 | 0.89 | 0.88 |
| open_page | row_major_bl8_multiid | 2428.6 | 2440.9 | 3044.1 | 3056.2 | 2893.2 | 2941.8 | 0.80 | 0.80 | 0.84 | 0.83 |
| open_page | col_major_interleaved_bl8_multiid | 2428.6 | 2436.7 | 3035.9 | 3051.9 | 1260.4 | 1276.7 | 0.80 | 0.80 | 1.93 | 1.91 |
| close_page | incremental_bl4 | 2428.4 | 2440.6 | 287.3 | 382.9 | 2723.3 | 2769.3 | 8.45 | 6.37 | 0.89 | 0.88 |
| close_page | incremental_bl8 | 2428.6 | 2440.7 | 287.3 | 382.9 | 2723.8 | 2769.2 | 8.45 | 6.37 | 0.89 | 0.88 |
| close_page | incremental_bl16 | 2428.7 | 2440.7 | 287.3 | 382.9 | 2723.7 | 2769.2 | 8.45 | 6.37 | 0.89 | 0.88 |
| close_page | row_major_bl4 | 2428.5 | 2440.8 | 255.4 | 341.9 | 2893.4 | 2942.3 | 9.51 | 7.14 | 0.84 | 0.83 |
| close_page | row_major_bl8 | 2428.7 | 2440.9 | 255.4 | 341.9 | 2892.8 | 2941.8 | 9.51 | 7.14 | 0.84 | 0.83 |
| close_page | row_major_bl16 | 2428.6 | 2441.0 | 255.4 | 341.9 | 2892.9 | 2942.2 | 9.51 | 7.14 | 0.84 | 0.83 |
| close_page | col_major_bl4 | 816.4 | 1088.5 | 267.2 | 361.0 | 774.0 | 1176.7 | 3.05 | 3.01 | 1.05 | 0.93 |
| close_page | col_major_bl8 | 1214.3 | 1501.5 | 262.6 | 352.8 | 1223.1 | 1680.4 | 4.62 | 4.26 | 0.99 | 0.89 |
| close_page | col_major_bl16 | 1632.8 | 1859.8 | 258.5 | 346.1 | 1718.7 | 2138.8 | 6.32 | 5.37 | 0.95 | 0.87 |
| close_page | col_major_interleaved_bl4 | 2428.4 | 2428.7 | 1542.4 | 1706.5 | 802.1 | 807.5 | 1.57 | 1.42 | 3.03 | 3.01 |
| close_page | col_major_interleaved_bl8 | 2428.6 | 2436.7 | 947.5 | 1226.2 | 1260.3 | 1276.7 | 2.56 | 1.99 | 1.93 | 1.91 |
| close_page | col_major_interleaved_bl16 | 2428.7 | 2438.7 | 643.3 | 845.1 | 1767.8 | 1796.9 | 3.78 | 2.89 | 1.37 | 1.36 |
| close_page | col_major_bl8_multiid | 1214.3 | 1501.5 | 262.6 | 352.8 | 1223.1 | 1680.5 | 4.63 | 4.26 | 0.99 | 0.89 |
| close_page | col_major_bl8_gap | 1204.7 | 1279.9 | 262.6 | 352.8 | 1223.1 | 1522.2 | 4.59 | 3.63 | 0.98 | 0.84 |
| close_page | incremental_bl8_multiid | 2428.5 | 2440.6 | 287.3 | 382.9 | 2723.4 | 2769.2 | 8.45 | 6.37 | 0.89 | 0.88 |
| close_page | row_major_bl8_multiid | 2428.7 | 2440.9 | 255.4 | 341.9 | 2892.8 | 2942.1 | 9.51 | 7.14 | 0.84 | 0.83 |
| close_page | col_major_interleaved_bl8_multiid | 2428.7 | 2436.8 | 956.5 | 1226.2 | 1260.3 | 1276.7 | 2.54 | 1.99 | 1.93 | 1.91 |
| bank_interleave | incremental_bl4 | 2409.7 | 2415.5 | 1540.5 | 1655.7 | 2724.1 | 2769.3 | 1.56 | 1.46 | 0.88 | 0.87 |
| bank_interleave | incremental_bl8 | 2409.8 | 2415.6 | 1537.4 | 1656.6 | 2723.5 | 2769.1 | 1.57 | 1.46 | 0.88 | 0.87 |
| bank_interleave | incremental_bl16 | 2409.8 | 2415.5 | 1527.6 | 1655.4 | 2723.7 | 2769.4 | 1.58 | 1.46 | 0.88 | 0.87 |
| bank_interleave | row_major_bl4 | 2412.0 | 2415.4 | 1522.0 | 1524.6 | 2893.4 | 2941.6 | 1.58 | 1.58 | 0.83 | 0.82 |
| bank_interleave | row_major_bl8 | 2412.1 | 2415.5 | 1522.0 | 1696.3 | 2893.2 | 2942.1 | 1.58 | 1.42 | 0.83 | 0.82 |
| bank_interleave | row_major_bl16 | 2412.3 | 2415.5 | 1522.0 | 1524.3 | 2893.1 | 2942.0 | 1.58 | 1.58 | 0.83 | 0.82 |
| bank_interleave | col_major_bl4 | 1083.0 | 1041.9 | 1107.7 | 1526.1 | 774.0 | 1176.7 | 0.98 | 0.68 | 1.40 | 0.89 |
| bank_interleave | col_major_bl8 | 1675.9 | 2436.7 | 2223.5 | 2412.3 | 1223.2 | 1680.4 | 0.75 | 1.01 | 1.37 | 1.45 |
| bank_interleave | col_major_bl16 | 2286.5 | 2428.7 | 1774.3 | 2253.8 | 1718.7 | 2138.7 | 1.29 | 1.08 | 1.33 | 1.14 |
| bank_interleave | col_major_interleaved_bl4 | 2100.4 | 2165.9 | 968.2 | 1182.0 | 802.1 | 807.5 | 2.17 | 1.83 | 2.62 | 2.68 |
| bank_interleave | col_major_interleaved_bl8 | 2363.1 | 2418.3 | 1709.4 | 2228.4 | 1260.3 | 1276.7 | 1.38 | 1.09 | 1.87 | 1.89 |
| bank_interleave | col_major_interleaved_bl16 | 2400.5 | 2415.5 | 1576.0 | 2175.5 | 1767.8 | 1796.9 | 1.52 | 1.11 | 1.36 | 1.34 |
| bank_interleave | col_major_bl8_multiid | 1675.8 | 2436.7 | 2223.6 | 2412.1 | 1223.1 | 1680.5 | 0.75 | 1.01 | 1.37 | 1.45 |
| bank_interleave | col_major_bl8_gap | 1204.7 | 1280.0 | 1476.9 | 1600.0 | 1223.1 | 1522.2 | 0.82 | 0.80 | 0.98 | 0.84 |
| bank_interleave | incremental_bl8_multiid | 2409.7 | 2415.5 | 1527.8 | 1654.8 | 2723.6 | 2769.2 | 1.58 | 1.46 | 0.88 | 0.87 |
| bank_interleave | row_major_bl8_multiid | 2412.3 | 2415.5 | 1522.0 | 1698.9 | 2892.8 | 2942.1 | 1.58 | 1.42 | 0.83 | 0.82 |
| bank_interleave | col_major_interleaved_bl8_multiid | 2363.2 | 2418.3 | 1709.4 | 2228.3 | 1260.4 | 1276.7 | 1.38 | 1.09 | 1.87 | 1.89 |

### windows

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | mixed_bl8 | 869.1 | 915.9 | 811.2 | 733.4 | 549.2 | 549.2 | 1.07 | 1.25 | 1.58 | 1.67 |
| defaults | row_thrash_bl8 | 2363.1 | 2422.7 | 2888.1 | 2986.6 | 1244.0 | 1260.4 | 0.82 | 0.81 | 1.90 | 1.92 |
| defaults | random_bl8 | 1675.9 | 2436.9 | 2223.6 | 2417.6 | 1295.5 | 1360.6 | 0.75 | 1.01 | 1.29 | 1.79 |
| open_page | mixed_bl8 | 1190.4 | 1922.6 | 965.5 | 965.5 | 549.2 | 549.2 | 1.23 | 1.99 | 2.17 | 3.50 |
| open_page | row_thrash_bl8 | 2428.7 | 2436.8 | 3035.9 | 3052.1 | 1244.0 | 1260.4 | 0.80 | 0.80 | 1.95 | 1.93 |
| open_page | random_bl8 | 2274.9 | 2325.3 | 2746.1 | 2806.7 | 1295.5 | 1360.6 | 0.83 | 0.83 | 1.76 | 1.71 |
| close_page | mixed_bl8 | 1180.5 | 2059.3 | 233.3 | 345.6 | 549.2 | 549.2 | 5.06 | 5.96 | 2.15 | 3.75 |
| close_page | row_thrash_bl8 | 2428.6 | 2436.8 | 935.4 | 1197.9 | 1244.0 | 1260.3 | 2.60 | 2.03 | 1.95 | 1.93 |
| close_page | random_bl8 | 2206.2 | 2382.3 | 735.5 | 916.5 | 1295.6 | 1360.7 | 3.00 | 2.60 | 1.70 | 1.75 |

### half_threads

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | half_pair_thr1 | 1213.0 | 1218.4 | 1519.2 | 1520.3 | 1220.2 | 1425.5 | 0.80 | 0.80 | 0.99 | 0.85 |
| defaults | half_pair_thr2 | 1210.6 | 1215.4 | 1515.7 | 1515.7 | 358.0 | 364.0 | 0.80 | 0.80 | 3.38 | 3.34 |
| defaults | half_pair_thr3 | 1208.5 | 1212.7 | 1506.4 | 1507.1 | 355.5 | 360.8 | 0.80 | 0.80 | 3.40 | 3.36 |
| defaults | half_pair_thr4 | 1206.2 | 1211.3 | 1504.5 | 1506.5 | 352.8 | 358.1 | 0.80 | 0.80 | 3.42 | 3.38 |
| defaults | half_pair_thr5 | 1206.2 | 1211.0 | 1504.1 | 1506.4 | 352.8 | 358.0 | 0.80 | 0.80 | 3.42 | 3.38 |
| defaults | half_pair_thr6 | 1206.2 | 1211.0 | 1504.5 | 1506.5 | 352.8 | 358.1 | 0.80 | 0.80 | 3.42 | 3.38 |
| defaults | half_pair_thr7 | 1206.2 | 1211.2 | 1504.8 | 1506.4 | 352.8 | 358.0 | 0.80 | 0.80 | 3.42 | 3.38 |
| defaults | half_pair_thr8 | 1206.4 | 1211.3 | 1504.6 | 1506.4 | 352.7 | 358.0 | 0.80 | 0.80 | 3.42 | 3.38 |
| defaults | half_oct_thr1 | 1213.0 | 1219.5 | 1520.5 | 1520.4 | 1220.4 | 1425.5 | 0.80 | 0.80 | 0.99 | 0.86 |
| defaults | half_oct_thr2 | 1210.1 | 1215.3 | 1516.1 | 1516.0 | 358.0 | 364.0 | 0.80 | 0.80 | 3.38 | 3.34 |
| defaults | half_oct_thr3 | 1208.5 | 1213.1 | 1506.5 | 1507.0 | 355.5 | 360.8 | 0.80 | 0.80 | 3.40 | 3.36 |
| defaults | half_oct_thr4 | 1206.4 | 1211.0 | 1504.2 | 1505.9 | 352.8 | 358.0 | 0.80 | 0.80 | 3.42 | 3.38 |
| defaults | half_oct_thr5 | 1206.2 | 1211.0 | 1504.6 | 1506.0 | 352.8 | 358.1 | 0.80 | 0.80 | 3.42 | 3.38 |
| defaults | half_oct_thr6 | 1206.0 | 1211.0 | 1505.0 | 1506.5 | 352.7 | 358.1 | 0.80 | 0.80 | 3.42 | 3.38 |
| defaults | half_oct_thr7 | 1206.4 | 1211.0 | 1504.9 | 1506.5 | 352.8 | 358.1 | 0.80 | 0.80 | 3.42 | 3.38 |
| defaults | half_oct_thr8 | 1206.5 | 1211.2 | 1504.4 | 1506.6 | 352.6 | 358.1 | 0.80 | 0.80 | 3.42 | 3.38 |
| close_page | half_pair_thr1 | 1213.5 | 1219.0 | 135.3 | 180.4 | 1220.4 | 1425.3 | 8.97 | 6.76 | 0.99 | 0.86 |
| close_page | half_pair_thr2 | 1213.4 | 1218.8 | 260.4 | 315.9 | 358.0 | 364.0 | 4.66 | 3.86 | 3.39 | 3.35 |
| close_page | half_pair_thr3 | 1211.5 | 1217.5 | 357.4 | 466.4 | 355.5 | 360.7 | 3.39 | 2.61 | 3.41 | 3.38 |
| close_page | half_pair_thr4 | 1208.2 | 1215.0 | 472.4 | 614.8 | 352.8 | 358.1 | 2.56 | 1.98 | 3.43 | 3.39 |
| close_page | half_pair_thr5 | 1207.9 | 1215.1 | 472.5 | 615.1 | 352.8 | 358.0 | 2.56 | 1.98 | 3.42 | 3.39 |
| close_page | half_pair_thr6 | 1208.0 | 1215.0 | 472.4 | 614.7 | 352.7 | 358.1 | 2.56 | 1.98 | 3.42 | 3.39 |
| close_page | half_pair_thr7 | 1208.2 | 1215.1 | 472.5 | 614.8 | 352.7 | 358.1 | 2.56 | 1.98 | 3.43 | 3.39 |
| close_page | half_pair_thr8 | 1207.9 | 1215.0 | 472.5 | 614.6 | 352.8 | 358.1 | 2.56 | 1.98 | 3.42 | 3.39 |
| close_page | half_oct_thr1 | 1213.6 | 1218.9 | 135.3 | 180.4 | 1219.5 | 1425.5 | 8.97 | 6.76 | 1.00 | 0.86 |
| close_page | half_oct_thr2 | 1213.4 | 1218.1 | 260.2 | 315.9 | 358.1 | 364.0 | 4.66 | 3.86 | 3.39 | 3.35 |
| close_page | half_oct_thr3 | 1211.8 | 1217.5 | 357.2 | 466.4 | 355.5 | 360.8 | 3.39 | 2.61 | 3.41 | 3.37 |
| close_page | half_oct_thr4 | 1208.2 | 1214.9 | 472.5 | 614.8 | 352.8 | 358.0 | 2.56 | 1.98 | 3.43 | 3.39 |
| close_page | half_oct_thr5 | 1208.3 | 1215.2 | 472.5 | 614.6 | 352.7 | 358.1 | 2.56 | 1.98 | 3.43 | 3.39 |
| close_page | half_oct_thr6 | 1207.9 | 1214.8 | 472.5 | 614.8 | 352.7 | 358.1 | 2.56 | 1.98 | 3.42 | 3.39 |
| close_page | half_oct_thr7 | 1208.0 | 1215.2 | 472.5 | 614.8 | 352.8 | 358.1 | 2.56 | 1.98 | 3.42 | 3.39 |
| close_page | half_oct_thr8 | 1208.1 | 1215.1 | 472.5 | 614.6 | 352.7 | 358.1 | 2.56 | 1.98 | 3.43 | 3.39 |
| open_page | half_pair_thr1 | 1213.0 | 1218.4 | 1520.6 | 1522.1 | 1220.5 | 1425.8 | 0.80 | 0.80 | 0.99 | 0.85 |
| open_page | half_pair_thr2 | 1210.1 | 1216.0 | 1517.4 | 1524.4 | 358.0 | 364.0 | 0.80 | 0.80 | 3.38 | 3.34 |
| open_page | half_pair_thr3 | 1208.4 | 1213.1 | 1514.8 | 1518.9 | 355.5 | 360.7 | 0.80 | 0.80 | 3.40 | 3.36 |
| open_page | half_pair_thr4 | 1206.5 | 1211.0 | 1511.9 | 1515.3 | 352.7 | 358.1 | 0.80 | 0.80 | 3.42 | 3.38 |
| open_page | half_pair_thr5 | 1206.2 | 1211.0 | 1512.0 | 1515.2 | 352.8 | 358.1 | 0.80 | 0.80 | 3.42 | 3.38 |
| open_page | half_pair_thr6 | 1206.5 | 1211.3 | 1512.0 | 1514.8 | 352.7 | 358.0 | 0.80 | 0.80 | 3.42 | 3.38 |
| open_page | half_pair_thr7 | 1206.1 | 1211.1 | 1512.0 | 1515.3 | 352.8 | 358.1 | 0.80 | 0.80 | 3.42 | 3.38 |
| open_page | half_pair_thr8 | 1206.6 | 1211.0 | 1512.1 | 1515.1 | 352.7 | 358.0 | 0.80 | 0.80 | 3.42 | 3.38 |
| open_page | half_oct_thr1 | 1213.1 | 1218.4 | 1520.7 | 1522.3 | 1219.3 | 1425.3 | 0.80 | 0.80 | 0.99 | 0.85 |
| open_page | half_oct_thr2 | 1210.1 | 1215.4 | 1518.3 | 1524.3 | 358.0 | 364.1 | 0.80 | 0.80 | 3.38 | 3.34 |
| open_page | half_oct_thr3 | 1208.4 | 1212.9 | 1514.6 | 1518.1 | 355.5 | 360.7 | 0.80 | 0.80 | 3.40 | 3.36 |
| open_page | half_oct_thr4 | 1206.4 | 1211.0 | 1511.9 | 1515.2 | 352.7 | 358.1 | 0.80 | 0.80 | 3.42 | 3.38 |
| open_page | half_oct_thr5 | 1206.3 | 1211.2 | 1512.3 | 1515.2 | 352.7 | 358.1 | 0.80 | 0.80 | 3.42 | 3.38 |
| open_page | half_oct_thr6 | 1206.1 | 1211.3 | 1512.5 | 1515.2 | 352.8 | 358.0 | 0.80 | 0.80 | 3.42 | 3.38 |
| open_page | half_oct_thr7 | 1206.2 | 1211.0 | 1512.3 | 1515.7 | 352.8 | 358.0 | 0.80 | 0.80 | 3.42 | 3.38 |
| open_page | half_oct_thr8 | 1206.5 | 1211.0 | 1512.0 | 1515.3 | 352.7 | 358.0 | 0.80 | 0.80 | 3.42 | 3.38 |

### half_burst

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | half_pair | 1213.0 | 1218.4 | 1520.5 | 1520.3 | 1220.8 | 1427.8 | 0.80 | 0.80 | 0.99 | 0.85 |
| defaults | half_oct | 1213.0 | 1218.4 | 1520.7 | 1518.6 | 1219.1 | 1425.3 | 0.80 | 0.80 | 1.00 | 0.85 |
| defaults | half_pair_sweep | 232.7 | 284.4 | 290.9 | 355.5 | 290.9 | 355.4 | 0.80 | 0.80 | 0.80 | 0.80 |
| defaults | half_oct_sweep | 232.7 | 284.4 | 290.9 | 355.5 | 290.8 | 355.4 | 0.80 | 0.80 | 0.80 | 0.80 |
| close_page | half_pair | 1213.6 | 1219.0 | 135.3 | 180.4 | 1221.7 | 1425.3 | 8.97 | 6.76 | 0.99 | 0.86 |
| close_page | half_oct | 1213.6 | 1219.0 | 135.3 | 180.4 | 1220.9 | 1428.0 | 8.97 | 6.76 | 0.99 | 0.85 |
| close_page | half_pair_sweep | 232.7 | 284.4 | 135.3 | 180.4 | 290.9 | 355.2 | 1.72 | 1.58 | 0.80 | 0.80 |
| close_page | half_oct_sweep | 232.7 | 284.4 | 135.3 | 180.4 | 290.8 | 355.1 | 1.72 | 1.58 | 0.80 | 0.80 |
| open_page | half_pair | 1211.9 | 1219.4 | 1520.9 | 1521.9 | 1218.9 | 1425.3 | 0.80 | 0.80 | 0.99 | 0.86 |
| open_page | half_oct | 1213.0 | 1218.4 | 1519.2 | 1520.2 | 1220.0 | 1427.8 | 0.80 | 0.80 | 0.99 | 0.85 |
| open_page | half_pair_sweep | 232.7 | 284.4 | 290.9 | 355.5 | 290.9 | 355.1 | 0.80 | 0.80 | 0.80 | 0.80 |
| open_page | half_oct_sweep | 232.7 | 284.4 | 290.9 | 355.5 | 290.9 | 355.1 | 0.80 | 0.80 | 0.80 | 0.80 |

### half_burst8

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | half_pair | 1206.2 | 1211.0 | 1504.5 | 1505.9 | 352.8 | 358.1 | 0.80 | 0.80 | 3.42 | 3.38 |
| defaults | half_oct | 1206.5 | 1211.0 | 1504.5 | 1506.3 | 352.7 | 358.0 | 0.80 | 0.80 | 3.42 | 3.38 |
| defaults | half_pair_sweep | 930.4 | 1106.8 | 1150.6 | 1360.1 | 352.8 | 358.0 | 0.81 | 0.81 | 2.64 | 3.09 |
| defaults | half_oct_sweep | 930.4 | 1108.3 | 1150.8 | 1367.5 | 352.8 | 358.1 | 0.81 | 0.81 | 2.64 | 3.10 |
| close_page | half_pair | 1208.2 | 1215.1 | 472.5 | 615.3 | 352.7 | 358.0 | 2.56 | 1.97 | 3.43 | 3.39 |
| close_page | half_oct | 1208.3 | 1215.1 | 472.5 | 615.1 | 352.7 | 358.1 | 2.56 | 1.98 | 3.43 | 3.39 |
| close_page | half_pair_sweep | 929.9 | 1097.1 | 472.5 | 615.2 | 352.8 | 358.0 | 1.97 | 1.78 | 2.64 | 3.06 |
| close_page | half_oct_sweep | 929.7 | 1103.0 | 472.5 | 615.1 | 352.8 | 358.1 | 1.97 | 1.79 | 2.64 | 3.08 |
| open_page | half_pair | 1206.5 | 1211.0 | 1512.2 | 1515.1 | 352.7 | 358.1 | 0.80 | 0.80 | 3.42 | 3.38 |
| open_page | half_oct | 1206.1 | 1211.0 | 1512.0 | 1515.0 | 352.7 | 358.1 | 0.80 | 0.80 | 3.42 | 3.38 |
| open_page | half_pair_sweep | 930.4 | 1102.9 | 1151.4 | 1367.1 | 352.7 | 358.1 | 0.81 | 0.81 | 2.64 | 3.08 |
| open_page | half_oct_sweep | 930.3 | 1106.8 | 1151.8 | 1224.6 | 352.8 | 358.1 | 0.81 | 0.90 | 2.64 | 3.09 |

### half_gap

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | half_pair_gap0 | 1180.8 | 1203.6 | 1500.4 | 1489.5 | 1220.0 | 1433.4 | 0.79 | 0.81 | 0.97 | 0.84 |
| defaults | half_pair_gap1 | 424.2 | 629.2 | 530.4 | 786.9 | 516.5 | 742.4 | 0.80 | 0.80 | 0.82 | 0.85 |
| defaults | half_pair_gap2 | 318.7 | 422.0 | 398.2 | 528.7 | 398.9 | 514.7 | 0.80 | 0.80 | 0.80 | 0.82 |
| defaults | half_pair_gap3 | 254.4 | 317.4 | 318.9 | 397.5 | 319.4 | 397.2 | 0.80 | 0.80 | 0.80 | 0.80 |
| defaults | half_pair_gap4 | 211.8 | 254.4 | 266.0 | 318.4 | 264.0 | 315.9 | 0.80 | 0.80 | 0.80 | 0.81 |
| defaults | half_pair_gap5 | 182.5 | 212.3 | 228.1 | 265.6 | 227.2 | 265.5 | 0.80 | 0.80 | 0.80 | 0.80 |
| defaults | half_pair_gap6 | 159.8 | 182.1 | 199.7 | 227.8 | 199.8 | 226.0 | 0.80 | 0.80 | 0.80 | 0.81 |
| defaults | half_pair_gap7 | 142.0 | 159.4 | 177.5 | 199.5 | 177.5 | 199.4 | 0.80 | 0.80 | 0.80 | 0.80 |
| close_page | half_pair_gap0 | 1180.8 | 1172.4 | 133.5 | 177.8 | 1249.7 | 1433.4 | 8.85 | 6.59 | 0.94 | 0.82 |
| close_page | half_pair_gap1 | 424.2 | 629.2 | 133.8 | 177.3 | 516.5 | 737.0 | 3.17 | 3.55 | 0.82 | 0.85 |
| close_page | half_pair_gap2 | 318.7 | 422.0 | 133.0 | 177.9 | 394.3 | 515.1 | 2.40 | 2.37 | 0.81 | 0.82 |
| close_page | half_pair_gap3 | 255.2 | 317.4 | 133.2 | 177.4 | 317.5 | 397.2 | 1.92 | 1.79 | 0.80 | 0.80 |
| close_page | half_pair_gap4 | 212.8 | 254.4 | 133.6 | 177.4 | 266.3 | 317.0 | 1.59 | 1.43 | 0.80 | 0.80 |
| close_page | half_pair_gap5 | 182.5 | 212.3 | 133.3 | 177.9 | 228.3 | 264.6 | 1.37 | 1.19 | 0.80 | 0.80 |
| close_page | half_pair_gap6 | 159.7 | 182.1 | 133.0 | 177.3 | 199.8 | 227.8 | 1.20 | 1.03 | 0.80 | 0.80 |
| close_page | half_pair_gap7 | 142.0 | 159.4 | 133.8 | 177.3 | 177.7 | 199.4 | 1.06 | 0.90 | 0.80 | 0.80 |
| open_page | half_pair_gap0 | 1180.8 | 1202.5 | 1457.7 | 1493.5 | 1189.8 | 1433.4 | 0.81 | 0.81 | 0.99 | 0.84 |
| open_page | half_pair_gap1 | 424.2 | 629.2 | 529.0 | 782.4 | 516.5 | 744.7 | 0.80 | 0.80 | 0.82 | 0.84 |
| open_page | half_pair_gap2 | 318.7 | 422.0 | 398.0 | 528.7 | 398.9 | 515.1 | 0.80 | 0.80 | 0.80 | 0.82 |
| open_page | half_pair_gap3 | 255.2 | 317.4 | 318.4 | 397.5 | 316.3 | 396.4 | 0.80 | 0.80 | 0.81 | 0.80 |
| open_page | half_pair_gap4 | 212.8 | 254.4 | 265.9 | 318.4 | 266.3 | 318.3 | 0.80 | 0.80 | 0.80 | 0.80 |
| open_page | half_pair_gap5 | 182.3 | 212.3 | 228.1 | 265.6 | 227.5 | 265.5 | 0.80 | 0.80 | 0.80 | 0.80 |
| open_page | half_pair_gap6 | 159.8 | 182.1 | 199.6 | 227.8 | 199.8 | 227.8 | 0.80 | 0.80 | 0.80 | 0.80 |
| open_page | half_pair_gap7 | 142.0 | 159.4 | 177.4 | 199.5 | 177.7 | 199.4 | 0.80 | 0.80 | 0.80 | 0.80 |

### concurrent

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | incremental_bl8 | 1194.3 | 1194.3 | 1454.2 | 1454.2 | 548.1 | 548.1 | 0.82 | 0.82 | 2.18 | 2.18 |
| defaults | row_major_bl8 | 1197.7 | 1197.7 | 1498.2 | 1498.2 | 703.8 | 703.8 | 0.80 | 0.80 | 1.70 | 1.70 |
| defaults | col_major_bl8 | 665.2 | 665.2 | 843.6 | 843.6 | 545.6 | 545.6 | 0.79 | 0.79 | 1.22 | 1.22 |
| defaults | col_major_interleaved_bl8 | 1133.4 | 1133.4 | 1049.8 | 1049.8 | 556.5 | 556.5 | 1.08 | 1.08 | 2.04 | 2.04 |
| open_page | incremental_bl8 | 1190.9 | 1190.9 | 1457.2 | 1457.2 | 548.1 | 548.1 | 0.82 | 0.82 | 2.17 | 2.17 |
| open_page | row_major_bl8 | 1197.7 | 1197.7 | 1498.2 | 1498.2 | 703.8 | 703.8 | 0.80 | 0.80 | 1.70 | 1.70 |
| open_page | col_major_bl8 | 665.2 | 665.2 | 843.6 | 843.6 | 545.6 | 545.6 | 0.79 | 0.79 | 1.22 | 1.22 |
| open_page | col_major_interleaved_bl8 | 1133.6 | 1133.6 | 1049.8 | 1049.8 | 556.5 | 556.5 | 1.08 | 1.08 | 2.04 | 2.04 |

### multigen

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | incremental_bl8 | 608.2 | 1216.5 | 723.3 | 1446.6 | 434.2 | 868.4 | 0.84 | 0.84 | 1.40 | 1.40 |
| defaults | row_major_bl8 | 793.8 | 1587.5 | 1003.4 | 2006.9 | 525.8 | 1051.6 | 0.79 | 0.79 | 1.51 | 1.51 |
| defaults | col_major_bl8 | 462.7 | 925.5 | 583.0 | 1166.0 | 411.9 | 823.8 | 0.79 | 0.79 | 1.12 | 1.12 |
| defaults | col_major_interleaved_bl8 | 649.4 | 1298.9 | 701.1 | 1402.3 | 377.2 | 754.4 | 0.93 | 0.93 | 1.72 | 1.72 |
| open_page | incremental_bl8 | 608.7 | 1217.4 | 723.3 | 1446.6 | 434.2 | 868.4 | 0.84 | 0.84 | 1.40 | 1.40 |
| open_page | row_major_bl8 | 793.8 | 1587.5 | 909.8 | 1819.5 | 525.8 | 1051.6 | 0.87 | 0.87 | 1.51 | 1.51 |
| open_page | col_major_bl8 | 462.7 | 925.5 | 583.0 | 1166.0 | 411.9 | 823.7 | 0.79 | 0.79 | 1.12 | 1.12 |
| open_page | col_major_interleaved_bl8 | 650.4 | 1300.9 | 700.6 | 1401.1 | 377.2 | 754.4 | 0.93 | 0.93 | 1.72 | 1.72 |

