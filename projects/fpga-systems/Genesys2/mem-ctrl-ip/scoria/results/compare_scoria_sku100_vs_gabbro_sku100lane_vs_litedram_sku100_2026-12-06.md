# scoria sku100 (2026-12-06) vs gabbro sku100lane (2026-12-04) vs LiteDRAM sku100 (2026-12-06)

Genesys 2, DDR3 (1:4 DFI, k7ddrphy), the same char engines, harness_csr, bridge and host program (gabbro_char_profiles / pumice_char, txn-scale as run); all three on a 256-bit AXI port, peak 32 B x clk. MB/s per direction; ratio = scoria / other on fraction of each side's own port peak (per cycle; = MB/s ratio at equal clocks), geomean over the cells both ran. scoria = FR-FCFS pick core on the pooled CAM store (16 entries); gabbro = BANK_PICK on the per-bank FIFO store; both with the row lane (dual issue) on.

## Summary at `defaults` (each controller's power-on state)

| profile | cells | scoria/gabbro wr | scoria/gabbro rd | scoria/LiteDRAM wr | scoria/LiteDRAM rd | scoria wr/peak | scoria rd/peak | gabbro wr/peak | gabbro rd/peak | LiteDRAM wr/peak | LiteDRAM rd/peak | mism / not ok (scoria, all configs) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| every | 17 | 1.02 | 1.02 | 1.39 | 1.34 | 0.782 | 0.829 | 0.770 | 0.813 | 0.561 | 0.619 | 0 / 0 |
| windows | 3 | 1.13 | 1.18 | 2.05 | 2.11 | 0.614 | 0.645 | 0.542 | 0.545 | 0.300 | 0.306 | 0 / 0 |
| half_threads | 16 | 1.00 | 1.01 | 3.66 | 3.55 | 0.473 | 0.474 | 0.471 | 0.472 | 0.129 | 0.133 | 0 / 0 |
| half_burst | 4 | 0.99 | 0.99 | 1.10 | 1.02 | 0.206 | 0.228 | 0.208 | 0.230 | 0.186 | 0.223 | 0 / 0 |
| half_burst8 | 4 | 1.01 | 1.01 | 3.76 | 4.05 | 0.414 | 0.453 | 0.411 | 0.448 | 0.110 | 0.112 | 0 / 0 |
| half_gap | 8 | 1.00 | 1.00 | 1.03 | 1.01 | 0.109 | 0.130 | 0.109 | 0.131 | 0.106 | 0.129 | 0 / 0 |
| concurrent | 4 | 1.11 | 1.11 | 2.23 | 2.23 | 0.408 | 0.408 | 0.368 | 0.368 | 0.183 | 0.183 | 0 / 0 |
| multigen | 4 | 0.28 | 0.28 | 0.47 | 0.47 | 0.064 | 0.128 | 0.231 | 0.461 | 0.136 | 0.271 | 0 / 0 |

Across profiles at `defaults` (geomean of the per-profile geomeans): scoria/gabbro write 0.88, read 0.88; scoria/LiteDRAM write 1.62, read 1.61. scoria integrity over every row of every profile: 0 beats mismatched, 0 cells not ok.

Clocks in the CSVs (MHz, scoria / gabbro / LiteDRAM): 100 / 100 / 100.

## scoria / gabbro by config (write / read geomean, cells)

Each config is programmed by name on both maps (scoria_char_profiles.py module doc has the mapping and what has no scoria meaning).

| profile | defaults | open_page | close_page | bank_interleave |
|---|---|---|---|---|
| every | 1.02 / 1.02 (17) | 1.01 / 1.02 (17) | 6.90 / 5.56 (17) | 1.68 / 1.52 (17) |
| windows | 1.13 / 1.18 (3) | 1.17 / 1.31 (3) | 4.29 / 3.68 (3) |  |
| half_threads | 1.00 / 1.01 (16) | 1.00 / 1.00 (16) | 4.18 / 3.25 (16) |  |
| half_burst | 0.99 / 0.99 (4) | 0.99 / 0.99 (4) | 4.86 / 4.04 (4) |  |
| half_burst8 | 1.01 / 1.01 (4) | 1.00 / 1.03 (4) | 2.81 / 2.36 (4) |  |
| half_gap | 1.00 / 1.00 (8) | 1.00 / 0.99 (8) | 2.61 / 2.35 (8) |  |
| concurrent | 1.11 / 1.11 (4) | 1.11 / 1.11 (4) |  |  |
| multigen | 0.28 / 0.28 (4) | 0.28 / 0.28 (4) |  |  |
| **all profiles** | 0.88 / 0.88 | 0.88 / 0.90 | 4.05 / 3.38 | 1.68 / 1.52 |

## Routed area and timing

| | instance | LUT | LUTRAM | FF | RAMB36 | RAMB18 | DSP | WNS (ns) | WHS (ns) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| scoria | u_ctrl (scoria_top_geared) | 28846 | 1394 | 12063 | 8 | 0 | 0 | +0.026 | +0.047 |
| gabbro | u_ctrl (gabbro_top_geared) | 9768 | 1038 | 8007 | 8 | 0 | 0 | +0.494 | +0.012 |
| LiteDRAM (estimate) | `ctrl` bucket of area_breakdown_2026-12-06.txt | 1730 | 146 | 1383 | 0.0 | - | - | - | - |

WNS / WHS are the whole design's (sys under the 0.200 ns setup uncertainty). The LiteDRAM figure is a bucket estimate (LUT cells, not sites), its controller only: no AXI frontend, no CSR file.

## Per cell

### every

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | incremental_bl4 | 3045.5 | 3056.9 | 3042.9 | 3045.6 | 2723.4 | 2769.3 | 1.00 | 1.00 | 1.12 | 1.10 |
| defaults | incremental_bl8 | 3045.5 | 3056.7 | 3043.4 | 3045.6 | 2723.4 | 2769.4 | 1.00 | 1.00 | 1.12 | 1.10 |
| defaults | incremental_bl16 | 3045.6 | 3056.8 | 3043.4 | 3045.8 | 2723.5 | 2769.4 | 1.00 | 1.00 | 1.12 | 1.10 |
| defaults | row_major_bl4 | 3047.9 | 3060.3 | 3044.0 | 3056.0 | 2892.6 | 2942.2 | 1.00 | 1.00 | 1.05 | 1.04 |
| defaults | row_major_bl8 | 3048.2 | 3060.3 | 3043.9 | 3056.4 | 2893.2 | 2942.1 | 1.00 | 1.00 | 1.05 | 1.04 |
| defaults | row_major_bl16 | 3048.2 | 3060.5 | 3044.1 | 3056.3 | 2892.9 | 2942.2 | 1.00 | 1.00 | 1.05 | 1.04 |
| defaults | col_major_bl4 | 1115.9 | 1537.0 | 1017.4 | 1362.0 | 774.0 | 1176.6 | 1.10 | 1.13 | 1.44 | 1.31 |
| defaults | col_major_bl8 | 1634.4 | 2044.2 | 1534.3 | 1887.1 | 1223.2 | 1680.4 | 1.07 | 1.08 | 1.34 | 1.22 |
| defaults | col_major_bl16 | 2122.4 | 2450.5 | 2034.8 | 2330.2 | 1718.7 | 2138.7 | 1.04 | 1.05 | 1.23 | 1.15 |
| defaults | col_major_interleaved_bl4 | 3051.7 | 3052.1 | 3011.1 | 3031.3 | 802.1 | 807.5 | 1.01 | 1.01 | 3.80 | 3.78 |
| defaults | col_major_interleaved_bl8 | 3052.1 | 3055.1 | 3019.4 | 3027.9 | 1260.4 | 1276.7 | 1.01 | 1.01 | 2.42 | 2.39 |
| defaults | col_major_interleaved_bl16 | 3045.6 | 3058.7 | 3036.5 | 3019.5 | 1767.8 | 1796.9 | 1.00 | 1.01 | 1.72 | 1.70 |
| defaults | col_major_bl8_multiid | 1634.2 | 2044.2 | 1534.3 | 1887.2 | 1223.1 | 1680.5 | 1.07 | 1.08 | 1.34 | 1.22 |
| defaults | col_major_bl8_gap | 1505.9 | 1600.0 | 1504.2 | 1600.0 | 1223.1 | 1522.2 | 1.00 | 1.00 | 1.23 | 1.05 |
| defaults | incremental_bl8_multiid | 2912.3 | 2923.7 | 3043.4 | 3045.5 | 2723.4 | 2769.2 | 0.96 | 0.96 | 1.07 | 1.06 |
| defaults | row_major_bl8_multiid | 3048.0 | 3060.3 | 3044.1 | 3056.4 | 2892.8 | 2942.1 | 1.00 | 1.00 | 1.05 | 1.04 |
| defaults | col_major_interleaved_bl8_multiid | 3052.1 | 3055.1 | 3019.2 | 3027.9 | 1260.3 | 1276.7 | 1.01 | 1.01 | 2.42 | 2.39 |
| open_page | incremental_bl4 | 3045.4 | 3056.9 | 3043.5 | 3054.8 | 2723.4 | 2768.8 | 1.00 | 1.00 | 1.12 | 1.10 |
| open_page | incremental_bl8 | 3045.6 | 3056.7 | 3043.4 | 3055.1 | 2723.5 | 2769.5 | 1.00 | 1.00 | 1.12 | 1.10 |
| open_page | incremental_bl16 | 3045.6 | 3056.9 | 3043.6 | 3055.2 | 2723.5 | 2769.4 | 1.00 | 1.00 | 1.12 | 1.10 |
| open_page | row_major_bl4 | 3048.1 | 3059.9 | 3044.0 | 3056.0 | 2893.4 | 2941.6 | 1.00 | 1.00 | 1.05 | 1.04 |
| open_page | row_major_bl8 | 3048.0 | 3060.3 | 3043.9 | 3056.4 | 2893.2 | 2942.1 | 1.00 | 1.00 | 1.05 | 1.04 |
| open_page | row_major_bl16 | 3048.2 | 3060.4 | 3044.1 | 3056.4 | 2893.1 | 2942.0 | 1.00 | 1.00 | 1.05 | 1.04 |
| open_page | col_major_bl4 | 1115.9 | 1537.0 | 1017.4 | 1362.0 | 774.0 | 1176.7 | 1.10 | 1.13 | 1.44 | 1.31 |
| open_page | col_major_bl8 | 1634.4 | 2044.2 | 1534.4 | 1887.1 | 1223.1 | 1680.5 | 1.07 | 1.08 | 1.34 | 1.22 |
| open_page | col_major_bl16 | 2122.4 | 2450.5 | 2034.8 | 2330.2 | 1718.6 | 2138.8 | 1.04 | 1.05 | 1.23 | 1.15 |
| open_page | col_major_interleaved_bl4 | 3052.2 | 3051.7 | 3028.6 | 3043.7 | 802.0 | 807.5 | 1.01 | 1.00 | 3.81 | 3.78 |
| open_page | col_major_interleaved_bl8 | 3052.1 | 3055.1 | 3035.8 | 3051.9 | 1260.4 | 1276.7 | 1.01 | 1.00 | 2.42 | 2.39 |
| open_page | col_major_interleaved_bl16 | 3045.6 | 3058.8 | 3036.6 | 3052.1 | 1767.8 | 1796.8 | 1.00 | 1.00 | 1.72 | 1.70 |
| open_page | col_major_bl8_multiid | 1634.0 | 2044.2 | 1534.4 | 1887.2 | 1223.1 | 1680.5 | 1.06 | 1.08 | 1.34 | 1.22 |
| open_page | col_major_bl8_gap | 1505.9 | 1600.0 | 1504.3 | 1600.0 | 1223.1 | 1522.2 | 1.00 | 1.00 | 1.23 | 1.05 |
| open_page | incremental_bl8_multiid | 2909.6 | 2920.9 | 3043.4 | 3055.1 | 2723.5 | 2769.2 | 0.96 | 0.96 | 1.07 | 1.05 |
| open_page | row_major_bl8_multiid | 3048.0 | 3060.5 | 3044.1 | 3056.2 | 2893.2 | 2941.8 | 1.00 | 1.00 | 1.05 | 1.04 |
| open_page | col_major_interleaved_bl8_multiid | 3052.3 | 3055.1 | 3035.9 | 3051.9 | 1260.4 | 1276.7 | 1.01 | 1.00 | 2.42 | 2.39 |
| close_page | incremental_bl4 | 3048.1 | 3060.0 | 287.3 | 382.9 | 2723.3 | 2769.3 | 10.61 | 7.99 | 1.12 | 1.10 |
| close_page | incremental_bl8 | 3047.8 | 3060.0 | 287.3 | 382.9 | 2723.8 | 2769.2 | 10.61 | 7.99 | 1.12 | 1.11 |
| close_page | incremental_bl16 | 3048.0 | 3060.1 | 287.3 | 382.9 | 2723.7 | 2769.2 | 10.61 | 7.99 | 1.12 | 1.11 |
| close_page | row_major_bl4 | 3047.9 | 3060.3 | 255.4 | 341.9 | 2893.4 | 2942.3 | 11.93 | 8.95 | 1.05 | 1.04 |
| close_page | row_major_bl8 | 3048.0 | 3060.3 | 255.4 | 341.9 | 2892.8 | 2941.8 | 11.94 | 8.95 | 1.05 | 1.04 |
| close_page | row_major_bl16 | 3048.2 | 3060.5 | 255.4 | 341.9 | 2892.9 | 2942.2 | 11.94 | 8.95 | 1.05 | 1.04 |
| close_page | col_major_bl4 | 1115.9 | 1537.0 | 267.2 | 361.0 | 774.0 | 1176.7 | 4.18 | 4.26 | 1.44 | 1.31 |
| close_page | col_major_bl8 | 1634.4 | 2044.2 | 262.6 | 352.8 | 1223.1 | 1680.4 | 6.23 | 5.79 | 1.34 | 1.22 |
| close_page | col_major_bl16 | 2122.4 | 2450.6 | 258.5 | 346.1 | 1718.7 | 2138.8 | 8.21 | 7.08 | 1.23 | 1.15 |
| close_page | col_major_interleaved_bl4 | 3051.8 | 3052.1 | 1542.4 | 1706.5 | 802.1 | 807.5 | 1.98 | 1.79 | 3.80 | 3.78 |
| close_page | col_major_interleaved_bl8 | 3052.2 | 3055.1 | 947.5 | 1226.2 | 1260.3 | 1276.7 | 3.22 | 2.49 | 2.42 | 2.39 |
| close_page | col_major_interleaved_bl16 | 3045.6 | 3058.8 | 643.3 | 845.1 | 1767.8 | 1796.9 | 4.73 | 3.62 | 1.72 | 1.70 |
| close_page | col_major_bl8_multiid | 1633.5 | 2044.2 | 262.6 | 352.8 | 1223.1 | 1680.5 | 6.22 | 5.79 | 1.34 | 1.22 |
| close_page | col_major_bl8_gap | 1505.8 | 1600.0 | 262.6 | 352.8 | 1223.1 | 1522.2 | 5.74 | 4.53 | 1.23 | 1.05 |
| close_page | incremental_bl8_multiid | 2912.7 | 2925.4 | 287.3 | 382.9 | 2723.4 | 2769.2 | 10.14 | 7.64 | 1.07 | 1.06 |
| close_page | row_major_bl8_multiid | 3048.0 | 3060.3 | 255.4 | 341.9 | 2892.8 | 2942.1 | 11.94 | 8.95 | 1.05 | 1.04 |
| close_page | col_major_interleaved_bl8_multiid | 3052.1 | 3055.1 | 956.5 | 1226.2 | 1260.3 | 1276.7 | 3.19 | 2.49 | 2.42 | 2.39 |
| bank_interleave | incremental_bl4 | 3022.1 | 3035.6 | 1540.5 | 1655.7 | 2724.1 | 2769.3 | 1.96 | 1.83 | 1.11 | 1.10 |
| bank_interleave | incremental_bl8 | 3022.3 | 3035.8 | 1537.4 | 1656.6 | 2723.5 | 2769.1 | 1.97 | 1.83 | 1.11 | 1.10 |
| bank_interleave | incremental_bl16 | 3021.7 | 3035.8 | 1527.6 | 1655.4 | 2723.7 | 2769.4 | 1.98 | 1.83 | 1.11 | 1.10 |
| bank_interleave | row_major_bl4 | 3019.3 | 3035.1 | 1522.0 | 1524.6 | 2893.4 | 2941.6 | 1.98 | 1.99 | 1.04 | 1.03 |
| bank_interleave | row_major_bl8 | 3019.4 | 3035.8 | 1522.0 | 1696.3 | 2893.2 | 2942.1 | 1.98 | 1.79 | 1.04 | 1.03 |
| bank_interleave | row_major_bl16 | 3019.4 | 3035.8 | 1522.0 | 1524.3 | 2893.1 | 2942.0 | 1.98 | 1.99 | 1.04 | 1.03 |
| bank_interleave | col_major_bl4 | 1526.1 | 1751.6 | 1107.7 | 1526.1 | 774.0 | 1176.7 | 1.38 | 1.15 | 1.97 | 1.49 |
| bank_interleave | col_major_bl8 | 2182.6 | 2186.5 | 2223.5 | 2412.3 | 1223.2 | 1680.4 | 0.98 | 0.91 | 1.78 | 1.30 |
| bank_interleave | col_major_bl16 | 2625.6 | 3041.3 | 1774.3 | 2253.8 | 1718.7 | 2138.7 | 1.48 | 1.35 | 1.53 | 1.42 |
| bank_interleave | col_major_interleaved_bl4 | 2712.8 | 2958.3 | 968.2 | 1182.0 | 802.1 | 807.5 | 2.80 | 2.50 | 3.38 | 3.66 |
| bank_interleave | col_major_interleaved_bl8 | 2896.7 | 3036.3 | 1709.4 | 2228.4 | 1260.3 | 1276.7 | 1.69 | 1.36 | 2.30 | 2.38 |
| bank_interleave | col_major_interleaved_bl16 | 2965.4 | 3035.8 | 1576.0 | 2175.5 | 1767.8 | 1796.9 | 1.88 | 1.40 | 1.68 | 1.69 |
| bank_interleave | col_major_bl8_multiid | 2182.4 | 2186.5 | 2223.6 | 2412.1 | 1223.1 | 1680.5 | 0.98 | 0.91 | 1.78 | 1.30 |
| bank_interleave | col_major_bl8_gap | 1505.9 | 1599.9 | 1476.9 | 1600.0 | 1223.1 | 1522.2 | 1.02 | 1.00 | 1.23 | 1.05 |
| bank_interleave | incremental_bl8_multiid | 3022.3 | 3035.6 | 1527.8 | 1654.8 | 2723.6 | 2769.2 | 1.98 | 1.83 | 1.11 | 1.10 |
| bank_interleave | row_major_bl8_multiid | 3019.5 | 3035.8 | 1522.0 | 1698.9 | 2892.8 | 2942.1 | 1.98 | 1.79 | 1.04 | 1.03 |
| bank_interleave | col_major_interleaved_bl8_multiid | 2896.7 | 3036.4 | 1709.4 | 2228.3 | 1260.4 | 1276.7 | 1.69 | 1.36 | 2.30 | 2.38 |

### windows

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | mixed_bl8 | 1180.2 | 1321.2 | 811.2 | 733.4 | 549.2 | 549.2 | 1.45 | 1.80 | 2.15 | 2.41 |
| defaults | row_thrash_bl8 | 2940.6 | 3038.1 | 2888.1 | 2986.6 | 1244.0 | 1260.4 | 1.02 | 1.02 | 2.36 | 2.41 |
| defaults | random_bl8 | 2182.5 | 2192.8 | 2223.6 | 2417.6 | 1295.5 | 1360.6 | 0.98 | 0.91 | 1.68 | 1.61 |
| open_page | mixed_bl8 | 1490.9 | 2084.4 | 965.5 | 965.5 | 549.2 | 549.2 | 1.54 | 2.16 | 2.71 | 3.80 |
| open_page | row_thrash_bl8 | 3052.3 | 3056.9 | 3035.9 | 3052.1 | 1244.0 | 1260.4 | 1.01 | 1.00 | 2.45 | 2.43 |
| open_page | random_bl8 | 2865.7 | 2930.2 | 2746.1 | 2806.7 | 1295.5 | 1360.6 | 1.04 | 1.04 | 2.21 | 2.15 |
| close_page | mixed_bl8 | 1490.6 | 2067.7 | 233.3 | 345.6 | 549.2 | 549.2 | 6.39 | 5.98 | 2.71 | 3.76 |
| close_page | row_thrash_bl8 | 3052.2 | 3056.9 | 935.4 | 1197.9 | 1244.0 | 1260.3 | 3.26 | 2.55 | 2.45 | 2.43 |
| close_page | random_bl8 | 2778.6 | 2994.5 | 735.5 | 916.5 | 1295.6 | 1360.7 | 3.78 | 3.27 | 2.14 | 2.20 |

### half_threads

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | half_pair_thr1 | 1488.8 | 1493.8 | 1519.2 | 1520.3 | 1220.2 | 1425.5 | 0.98 | 0.98 | 1.22 | 1.05 |
| defaults | half_pair_thr2 | 1519.7 | 1524.6 | 1515.7 | 1515.7 | 358.0 | 364.0 | 1.00 | 1.01 | 4.25 | 4.19 |
| defaults | half_pair_thr3 | 1516.9 | 1521.5 | 1506.4 | 1507.1 | 355.5 | 360.8 | 1.01 | 1.01 | 4.27 | 4.22 |
| defaults | half_pair_thr4 | 1515.6 | 1519.1 | 1504.5 | 1506.5 | 352.8 | 358.1 | 1.01 | 1.01 | 4.30 | 4.24 |
| defaults | half_pair_thr5 | 1515.6 | 1519.0 | 1504.1 | 1506.4 | 352.8 | 358.0 | 1.01 | 1.01 | 4.30 | 4.24 |
| defaults | half_pair_thr6 | 1515.6 | 1519.6 | 1504.5 | 1506.5 | 352.8 | 358.1 | 1.01 | 1.01 | 4.30 | 4.24 |
| defaults | half_pair_thr7 | 1515.6 | 1519.1 | 1504.8 | 1506.4 | 352.8 | 358.0 | 1.01 | 1.01 | 4.30 | 4.24 |
| defaults | half_pair_thr8 | 1515.6 | 1519.2 | 1504.6 | 1506.4 | 352.7 | 358.0 | 1.01 | 1.01 | 4.30 | 4.24 |
| defaults | half_oct_thr1 | 1488.7 | 1493.8 | 1520.5 | 1520.4 | 1220.4 | 1425.5 | 0.98 | 0.98 | 1.22 | 1.05 |
| defaults | half_oct_thr2 | 1519.6 | 1524.7 | 1516.1 | 1516.0 | 358.0 | 364.0 | 1.00 | 1.01 | 4.24 | 4.19 |
| defaults | half_oct_thr3 | 1516.8 | 1521.4 | 1506.5 | 1507.0 | 355.5 | 360.8 | 1.01 | 1.01 | 4.27 | 4.22 |
| defaults | half_oct_thr4 | 1515.7 | 1519.2 | 1504.2 | 1505.9 | 352.8 | 358.0 | 1.01 | 1.01 | 4.30 | 4.24 |
| defaults | half_oct_thr5 | 1515.6 | 1519.5 | 1504.6 | 1506.0 | 352.8 | 358.1 | 1.01 | 1.01 | 4.30 | 4.24 |
| defaults | half_oct_thr6 | 1515.2 | 1519.1 | 1505.0 | 1506.5 | 352.7 | 358.1 | 1.01 | 1.01 | 4.30 | 4.24 |
| defaults | half_oct_thr7 | 1515.8 | 1519.1 | 1504.9 | 1506.5 | 352.8 | 358.1 | 1.01 | 1.01 | 4.30 | 4.24 |
| defaults | half_oct_thr8 | 1515.6 | 1519.1 | 1504.4 | 1506.6 | 352.6 | 358.1 | 1.01 | 1.01 | 4.30 | 4.24 |
| close_page | half_pair_thr1 | 1488.5 | 1493.6 | 135.3 | 180.4 | 1220.4 | 1425.3 | 11.01 | 8.28 | 1.22 | 1.05 |
| close_page | half_pair_thr2 | 1522.4 | 1528.5 | 260.4 | 315.9 | 358.0 | 364.0 | 5.85 | 4.84 | 4.25 | 4.20 |
| close_page | half_pair_thr3 | 1520.0 | 1526.3 | 357.4 | 466.4 | 355.5 | 360.7 | 4.25 | 3.27 | 4.28 | 4.23 |
| close_page | half_pair_thr4 | 1516.6 | 1525.4 | 472.4 | 614.8 | 352.8 | 358.1 | 3.21 | 2.48 | 4.30 | 4.26 |
| close_page | half_pair_thr5 | 1516.6 | 1525.3 | 472.5 | 615.1 | 352.8 | 358.0 | 3.21 | 2.48 | 4.30 | 4.26 |
| close_page | half_pair_thr6 | 1516.9 | 1525.4 | 472.4 | 614.7 | 352.7 | 358.1 | 3.21 | 2.48 | 4.30 | 4.26 |
| close_page | half_pair_thr7 | 1516.6 | 1525.4 | 472.5 | 614.8 | 352.7 | 358.1 | 3.21 | 2.48 | 4.30 | 4.26 |
| close_page | half_pair_thr8 | 1516.7 | 1525.4 | 472.5 | 614.6 | 352.8 | 358.1 | 3.21 | 2.48 | 4.30 | 4.26 |
| close_page | half_oct_thr1 | 1488.8 | 1493.8 | 135.3 | 180.4 | 1219.5 | 1425.5 | 11.00 | 8.28 | 1.22 | 1.05 |
| close_page | half_oct_thr2 | 1522.3 | 1528.5 | 260.2 | 315.9 | 358.1 | 364.0 | 5.85 | 4.84 | 4.25 | 4.20 |
| close_page | half_oct_thr3 | 1520.6 | 1526.3 | 357.2 | 466.4 | 355.5 | 360.8 | 4.26 | 3.27 | 4.28 | 4.23 |
| close_page | half_oct_thr4 | 1516.2 | 1525.4 | 472.5 | 614.8 | 352.8 | 358.0 | 3.21 | 2.48 | 4.30 | 4.26 |
| close_page | half_oct_thr5 | 1516.2 | 1525.0 | 472.5 | 614.6 | 352.7 | 358.1 | 3.21 | 2.48 | 4.30 | 4.26 |
| close_page | half_oct_thr6 | 1516.6 | 1525.2 | 472.5 | 614.8 | 352.7 | 358.1 | 3.21 | 2.48 | 4.30 | 4.26 |
| close_page | half_oct_thr7 | 1516.7 | 1525.0 | 472.5 | 614.8 | 352.8 | 358.1 | 3.21 | 2.48 | 4.30 | 4.26 |
| close_page | half_oct_thr8 | 1516.6 | 1525.3 | 472.5 | 614.6 | 352.7 | 358.1 | 3.21 | 2.48 | 4.30 | 4.26 |
| open_page | half_pair_thr1 | 1488.0 | 1493.0 | 1520.6 | 1522.1 | 1220.5 | 1425.8 | 0.98 | 0.98 | 1.22 | 1.05 |
| open_page | half_pair_thr2 | 1519.6 | 1524.7 | 1517.4 | 1524.4 | 358.0 | 364.0 | 1.00 | 1.00 | 4.24 | 4.19 |
| open_page | half_pair_thr3 | 1516.0 | 1521.0 | 1514.8 | 1518.9 | 355.5 | 360.7 | 1.00 | 1.00 | 4.26 | 4.22 |
| open_page | half_pair_thr4 | 1515.7 | 1519.1 | 1511.9 | 1515.3 | 352.7 | 358.1 | 1.00 | 1.00 | 4.30 | 4.24 |
| open_page | half_pair_thr5 | 1515.6 | 1519.1 | 1512.0 | 1515.2 | 352.8 | 358.1 | 1.00 | 1.00 | 4.30 | 4.24 |
| open_page | half_pair_thr6 | 1515.6 | 1519.6 | 1512.0 | 1514.8 | 352.7 | 358.0 | 1.00 | 1.00 | 4.30 | 4.24 |
| open_page | half_pair_thr7 | 1515.1 | 1519.1 | 1512.0 | 1515.3 | 352.8 | 358.1 | 1.00 | 1.00 | 4.29 | 4.24 |
| open_page | half_pair_thr8 | 1515.0 | 1519.2 | 1512.1 | 1515.1 | 352.7 | 358.0 | 1.00 | 1.00 | 4.30 | 4.24 |
| open_page | half_oct_thr1 | 1487.8 | 1492.9 | 1520.7 | 1522.3 | 1219.3 | 1425.3 | 0.98 | 0.98 | 1.22 | 1.05 |
| open_page | half_oct_thr2 | 1519.5 | 1524.2 | 1518.3 | 1524.3 | 358.0 | 364.1 | 1.00 | 1.00 | 4.24 | 4.19 |
| open_page | half_oct_thr3 | 1516.2 | 1521.4 | 1514.6 | 1518.1 | 355.5 | 360.7 | 1.00 | 1.00 | 4.26 | 4.22 |
| open_page | half_oct_thr4 | 1515.1 | 1519.2 | 1511.9 | 1515.2 | 352.7 | 358.1 | 1.00 | 1.00 | 4.30 | 4.24 |
| open_page | half_oct_thr5 | 1515.2 | 1519.2 | 1512.3 | 1515.2 | 352.7 | 358.1 | 1.00 | 1.00 | 4.30 | 4.24 |
| open_page | half_oct_thr6 | 1515.7 | 1519.0 | 1512.5 | 1515.2 | 352.8 | 358.0 | 1.00 | 1.00 | 4.30 | 4.24 |
| open_page | half_oct_thr7 | 1515.4 | 1519.1 | 1512.3 | 1515.7 | 352.8 | 358.0 | 1.00 | 1.00 | 4.30 | 4.24 |
| open_page | half_oct_thr8 | 1515.6 | 1519.5 | 1512.0 | 1515.3 | 352.7 | 358.0 | 1.00 | 1.00 | 4.30 | 4.24 |

### half_burst

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | half_pair | 1488.4 | 1493.6 | 1520.5 | 1520.3 | 1220.8 | 1427.8 | 0.98 | 0.98 | 1.22 | 1.05 |
| defaults | half_oct | 1488.5 | 1495.2 | 1520.7 | 1518.6 | 1219.1 | 1425.3 | 0.98 | 0.98 | 1.22 | 1.05 |
| defaults | half_pair_sweep | 290.9 | 355.5 | 290.9 | 355.5 | 290.9 | 355.4 | 1.00 | 1.00 | 1.00 | 1.00 |
| defaults | half_oct_sweep | 290.9 | 355.5 | 290.9 | 355.5 | 290.8 | 355.4 | 1.00 | 1.00 | 1.00 | 1.00 |
| close_page | half_pair | 1488.5 | 1494.0 | 135.3 | 180.4 | 1221.7 | 1425.3 | 11.00 | 8.28 | 1.22 | 1.05 |
| close_page | half_oct | 1487.3 | 1493.8 | 135.3 | 180.4 | 1220.9 | 1428.0 | 10.99 | 8.28 | 1.22 | 1.05 |
| close_page | half_pair_sweep | 290.9 | 355.5 | 135.3 | 180.4 | 290.9 | 355.2 | 2.15 | 1.97 | 1.00 | 1.00 |
| close_page | half_oct_sweep | 290.9 | 355.5 | 135.3 | 180.4 | 290.8 | 355.1 | 2.15 | 1.97 | 1.00 | 1.00 |
| open_page | half_pair | 1487.7 | 1492.8 | 1520.9 | 1521.9 | 1218.9 | 1425.3 | 0.98 | 0.98 | 1.22 | 1.05 |
| open_page | half_oct | 1487.8 | 1493.1 | 1519.2 | 1520.2 | 1220.0 | 1427.8 | 0.98 | 0.98 | 1.22 | 1.05 |
| open_page | half_pair_sweep | 290.9 | 355.5 | 290.9 | 355.5 | 290.9 | 355.1 | 1.00 | 1.00 | 1.00 | 1.00 |
| open_page | half_oct_sweep | 290.9 | 355.5 | 290.9 | 355.5 | 290.9 | 355.1 | 1.00 | 1.00 | 1.00 | 1.00 |

### half_burst8

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | half_pair | 1515.6 | 1519.6 | 1504.5 | 1505.9 | 352.8 | 358.1 | 1.01 | 1.01 | 4.30 | 4.24 |
| defaults | half_oct | 1515.5 | 1519.5 | 1504.5 | 1506.3 | 352.7 | 358.0 | 1.01 | 1.01 | 4.30 | 4.24 |
| defaults | half_pair_sweep | 1160.7 | 1384.2 | 1150.6 | 1360.1 | 352.8 | 358.0 | 1.01 | 1.02 | 3.29 | 3.87 |
| defaults | half_oct_sweep | 1160.6 | 1385.4 | 1150.8 | 1367.5 | 352.8 | 358.1 | 1.01 | 1.01 | 3.29 | 3.87 |
| close_page | half_pair | 1516.9 | 1525.3 | 472.5 | 615.3 | 352.7 | 358.0 | 3.21 | 2.48 | 4.30 | 4.26 |
| close_page | half_oct | 1516.8 | 1525.4 | 472.5 | 615.1 | 352.7 | 358.1 | 3.21 | 2.48 | 4.30 | 4.26 |
| close_page | half_pair_sweep | 1160.5 | 1386.3 | 472.5 | 615.2 | 352.8 | 358.0 | 2.46 | 2.25 | 3.29 | 3.87 |
| close_page | half_oct_sweep | 1160.2 | 1385.8 | 472.5 | 615.1 | 352.8 | 358.1 | 2.46 | 2.25 | 3.29 | 3.87 |
| open_page | half_pair | 1515.6 | 1520.9 | 1512.2 | 1515.1 | 352.7 | 358.1 | 1.00 | 1.00 | 4.30 | 4.25 |
| open_page | half_oct | 1515.2 | 1520.9 | 1512.0 | 1515.0 | 352.7 | 358.1 | 1.00 | 1.00 | 4.30 | 4.25 |
| open_page | half_pair_sweep | 1160.5 | 1377.1 | 1151.4 | 1367.1 | 352.7 | 358.1 | 1.01 | 1.01 | 3.29 | 3.85 |
| open_page | half_oct_sweep | 1160.4 | 1382.4 | 1151.8 | 1224.6 | 352.8 | 358.1 | 1.01 | 1.13 | 3.29 | 3.86 |

### half_gap

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | half_pair_gap0 | 1481.4 | 1466.8 | 1500.4 | 1489.5 | 1220.0 | 1433.4 | 0.99 | 0.98 | 1.21 | 1.02 |
| defaults | half_pair_gap1 | 530.2 | 776.9 | 530.4 | 786.9 | 516.5 | 742.4 | 1.00 | 0.99 | 1.03 | 1.05 |
| defaults | half_pair_gap2 | 395.6 | 527.2 | 398.2 | 528.7 | 398.9 | 514.7 | 0.99 | 1.00 | 0.99 | 1.02 |
| defaults | half_pair_gap3 | 319.0 | 396.7 | 318.9 | 397.5 | 319.4 | 397.2 | 1.00 | 1.00 | 1.00 | 1.00 |
| defaults | half_pair_gap4 | 266.0 | 318.0 | 266.0 | 318.4 | 264.0 | 315.9 | 1.00 | 1.00 | 1.01 | 1.01 |
| defaults | half_pair_gap5 | 228.1 | 265.3 | 228.1 | 265.6 | 227.2 | 265.5 | 1.00 | 1.00 | 1.00 | 1.00 |
| defaults | half_pair_gap6 | 199.6 | 227.6 | 199.7 | 227.8 | 199.8 | 226.0 | 1.00 | 1.00 | 1.00 | 1.01 |
| defaults | half_pair_gap7 | 177.6 | 199.3 | 177.5 | 199.5 | 177.5 | 199.4 | 1.00 | 1.00 | 1.00 | 1.00 |
| close_page | half_pair_gap0 | 1481.4 | 1466.8 | 133.5 | 177.8 | 1249.7 | 1433.4 | 11.10 | 8.25 | 1.19 | 1.02 |
| close_page | half_pair_gap1 | 530.2 | 785.4 | 133.8 | 177.3 | 516.5 | 737.0 | 3.96 | 4.43 | 1.03 | 1.07 |
| close_page | half_pair_gap2 | 398.4 | 527.2 | 133.0 | 177.9 | 394.3 | 515.1 | 2.99 | 2.96 | 1.01 | 1.02 |
| close_page | half_pair_gap3 | 319.0 | 396.7 | 133.2 | 177.4 | 317.5 | 397.2 | 2.40 | 2.24 | 1.00 | 1.00 |
| close_page | half_pair_gap4 | 266.0 | 318.0 | 133.6 | 177.4 | 266.3 | 317.0 | 1.99 | 1.79 | 1.00 | 1.00 |
| close_page | half_pair_gap5 | 228.1 | 265.3 | 133.3 | 177.9 | 228.3 | 264.6 | 1.71 | 1.49 | 1.00 | 1.00 |
| close_page | half_pair_gap6 | 199.6 | 227.6 | 133.0 | 177.3 | 199.8 | 227.8 | 1.50 | 1.28 | 1.00 | 1.00 |
| close_page | half_pair_gap7 | 177.5 | 199.3 | 133.8 | 177.3 | 177.7 | 199.4 | 1.33 | 1.12 | 1.00 | 1.00 |
| open_page | half_pair_gap0 | 1461.5 | 1465.5 | 1457.7 | 1493.5 | 1189.8 | 1433.4 | 1.00 | 0.98 | 1.23 | 1.02 |
| open_page | half_pair_gap1 | 530.2 | 777.6 | 529.0 | 782.4 | 516.5 | 744.7 | 1.00 | 0.99 | 1.03 | 1.04 |
| open_page | half_pair_gap2 | 398.4 | 527.2 | 398.0 | 528.7 | 398.9 | 515.1 | 1.00 | 1.00 | 1.00 | 1.02 |
| open_page | half_pair_gap3 | 319.0 | 395.5 | 318.4 | 397.5 | 316.3 | 396.4 | 1.00 | 0.99 | 1.01 | 1.00 |
| open_page | half_pair_gap4 | 266.0 | 318.0 | 265.9 | 318.4 | 266.3 | 318.3 | 1.00 | 1.00 | 1.00 | 1.00 |
| open_page | half_pair_gap5 | 228.1 | 265.3 | 228.1 | 265.6 | 227.5 | 265.5 | 1.00 | 1.00 | 1.00 | 1.00 |
| open_page | half_pair_gap6 | 199.7 | 227.6 | 199.6 | 227.8 | 199.8 | 227.8 | 1.00 | 1.00 | 1.00 | 1.00 |
| open_page | half_pair_gap7 | 177.6 | 198.4 | 177.4 | 199.5 | 177.7 | 199.4 | 1.00 | 0.99 | 1.00 | 1.00 |

### concurrent

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | incremental_bl8 | 1494.3 | 1494.3 | 1454.2 | 1454.2 | 548.1 | 548.1 | 1.03 | 1.03 | 2.73 | 2.73 |
| defaults | row_major_bl8 | 1499.1 | 1499.1 | 1498.2 | 1498.2 | 703.8 | 703.8 | 1.00 | 1.00 | 2.13 | 2.13 |
| defaults | col_major_bl8 | 903.1 | 903.1 | 843.6 | 843.6 | 545.6 | 545.6 | 1.07 | 1.07 | 1.66 | 1.66 |
| defaults | col_major_interleaved_bl8 | 1430.7 | 1430.7 | 1049.8 | 1049.8 | 556.5 | 556.5 | 1.36 | 1.36 | 2.57 | 2.57 |
| open_page | incremental_bl8 | 1494.7 | 1494.7 | 1457.2 | 1457.2 | 548.1 | 548.1 | 1.03 | 1.03 | 2.73 | 2.73 |
| open_page | row_major_bl8 | 1499.1 | 1499.1 | 1498.2 | 1498.2 | 703.8 | 703.8 | 1.00 | 1.00 | 2.13 | 2.13 |
| open_page | col_major_bl8 | 903.1 | 903.1 | 843.6 | 843.6 | 545.6 | 545.6 | 1.07 | 1.07 | 1.66 | 1.66 |
| open_page | col_major_interleaved_bl8 | 1430.7 | 1430.7 | 1049.8 | 1049.8 | 556.5 | 556.5 | 1.36 | 1.36 | 2.57 | 2.57 |

### multigen

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | incremental_bl8 | 59.9 | 119.7 | 723.3 | 1446.6 | 434.2 | 868.4 | 0.08 | 0.08 | 0.14 | 0.14 |
| defaults | row_major_bl8 | 55.9 | 111.7 | 1003.4 | 2006.9 | 525.8 | 1051.6 | 0.06 | 0.06 | 0.11 | 0.11 |
| defaults | col_major_bl8 | 624.0 | 1248.0 | 583.0 | 1166.0 | 411.9 | 823.8 | 1.07 | 1.07 | 1.52 | 1.52 |
| defaults | col_major_interleaved_bl8 | 832.5 | 1665.0 | 701.1 | 1402.3 | 377.2 | 754.4 | 1.19 | 1.19 | 2.21 | 2.21 |
| open_page | incremental_bl8 | 61.0 | 122.0 | 723.3 | 1446.6 | 434.2 | 868.4 | 0.08 | 0.08 | 0.14 | 0.14 |
| open_page | row_major_bl8 | 55.9 | 111.7 | 909.8 | 1819.5 | 525.8 | 1051.6 | 0.06 | 0.06 | 0.11 | 0.11 |
| open_page | col_major_bl8 | 624.0 | 1247.9 | 583.0 | 1166.0 | 411.9 | 823.7 | 1.07 | 1.07 | 1.51 | 1.51 |
| open_page | col_major_interleaved_bl8 | 832.4 | 1664.8 | 700.6 | 1401.1 | 377.2 | 754.4 | 1.19 | 1.19 | 2.21 | 2.21 |


## Abbreviations

ACT activate; AP auto-precharge; AXI Advanced eXtensible Interface; BL burst
length (DRAM); CAM content-addressable memory; CSR control/status register;
DFI DDR PHY Interface; DDR3 double data rate 3 SDRAM; FF flip-flop; FR-FCFS
first-ready first-come-first-served; LUT look-up table; MB/s megabytes per
second; PHY physical layer; RAMB36 / RAMB18 36 / 18 Kb block RAM; WHS worst
hold slack; WNS worst negative (setup) slack.
