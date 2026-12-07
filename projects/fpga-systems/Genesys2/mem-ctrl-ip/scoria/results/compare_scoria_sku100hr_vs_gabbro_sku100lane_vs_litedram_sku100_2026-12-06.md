# scoria sku100hr (2026-12-06) vs gabbro sku100lane (2026-12-04) vs LiteDRAM sku100 (2026-12-06)

Genesys 2, DDR3 (1:4 DFI, k7ddrphy), the same char engines, harness_csr, bridge and host program (gabbro_char_profiles / pumice_char, txn-scale as run); all three on a 256-bit AXI port, peak 32 B x clk. MB/s per direction; ratio = scoria / other on fraction of each side's own port peak (per cycle; = MB/s ratio at equal clocks), geomean over the cells both ran. scoria = the run named by its tag (sku100hr: BANK_PICK on the head-record CAM store, scoria TASK-013; earlier tags: FR-FCFS on the pooled CAM store), 16 entries; gabbro = BANK_PICK on the per-bank FIFO store; both with the row lane (dual issue) on.

## Summary at `defaults` (each controller's power-on state)

| profile | cells | scoria/gabbro wr | scoria/gabbro rd | scoria/LiteDRAM wr | scoria/LiteDRAM rd | scoria wr/peak | scoria rd/peak | gabbro wr/peak | gabbro rd/peak | LiteDRAM wr/peak | LiteDRAM rd/peak | mism / not ok (scoria, all configs) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| every | 17 | 0.95 | 0.95 | 1.30 | 1.25 | 0.732 | 0.774 | 0.770 | 0.813 | 0.561 | 0.619 | 0 / 0 |
| windows | 3 | 0.86 | 0.91 | 1.55 | 1.63 | 0.466 | 0.498 | 0.542 | 0.545 | 0.300 | 0.306 | 0 / 0 |
| half_threads | 16 | 0.99 | 0.99 | 3.63 | 3.51 | 0.469 | 0.468 | 0.471 | 0.472 | 0.129 | 0.133 | 0 / 0 |
| half_burst | 4 | 0.98 | 0.98 | 1.09 | 1.01 | 0.204 | 0.224 | 0.208 | 0.230 | 0.186 | 0.223 | 0 / 0 |
| half_burst8 | 4 | 1.00 | 1.00 | 3.74 | 3.99 | 0.412 | 0.447 | 0.411 | 0.448 | 0.110 | 0.112 | 0 / 0 |
| half_gap | 8 | 0.99 | 0.99 | 1.02 | 1.01 | 0.108 | 0.130 | 0.109 | 0.131 | 0.106 | 0.129 | 0 / 0 |
| concurrent | 4 | 0.91 | 0.91 | 1.83 | 1.83 | 0.334 | 0.334 | 0.368 | 0.368 | 0.183 | 0.183 | 0 / 0 |
| multigen | 4 | 0.95 | 0.95 | 1.61 | 1.61 | 0.219 | 0.438 | 0.231 | 0.461 | 0.136 | 0.271 | 0 / 0 |

Across profiles at `defaults` (geomean of the per-profile geomeans): scoria/gabbro write 0.95, read 0.96; scoria/LiteDRAM write 1.76, read 1.74. scoria integrity over every row of every profile: 0 beats mismatched, 0 cells not ok.

Clocks in the CSVs (MHz, scoria / gabbro / LiteDRAM): 100 / 100 / 100.

## scoria / gabbro by config (write / read geomean, cells)

Each config is programmed by name on both maps (scoria_char_profiles.py module doc has the mapping and what has no scoria meaning).

| profile | defaults | open_page | close_page | bank_interleave |
|---|---|---|---|---|
| every | 0.95 / 0.95 (17) | 1.00 / 0.99 (17) | 1.00 / 1.00 (17) | 1.01 / 0.98 (17) |
| windows | 0.86 / 0.91 (3) | 1.04 / 1.05 (3) | 1.07 / 0.97 (3) |  |
| half_threads | 0.99 / 0.99 (16) | 1.00 / 1.00 (16) | 1.00 / 1.00 (16) |  |
| half_burst | 0.98 / 0.98 (4) | 0.98 / 0.98 (4) | 1.00 / 1.00 (4) |  |
| half_burst8 | 1.00 / 1.00 (4) | 1.00 / 1.03 (4) | 1.00 / 1.00 (4) |  |
| half_gap | 0.99 / 0.99 (8) | 1.00 / 0.99 (8) | 1.00 / 1.00 (8) |  |
| concurrent | 0.91 / 0.91 (4) | 0.94 / 0.94 (4) |  |  |
| multigen | 0.95 / 0.95 (4) | 0.99 / 0.99 (4) |  |  |
| **all profiles** | 0.95 / 0.96 | 0.99 / 0.99 | 1.01 / 0.99 | 1.01 / 0.98 |

## Routed area and timing

| | instance | LUT | LUTRAM | FF | RAMB36 | RAMB18 | DSP | WNS (ns) | WHS (ns) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| scoria | u_ctrl (scoria_top_geared) | 27854 | 1408 | 11175 | 8 | 0 | 0 | +0.319 | +0.046 |
| gabbro | u_ctrl (gabbro_top_geared) | 9768 | 1038 | 8007 | 8 | 0 | 0 | +0.494 | +0.012 |
| LiteDRAM (estimate) | `ctrl` bucket of area_breakdown_2026-12-06.txt | 1730 | 146 | 1383 | 0.0 | - | - | - | - |

WNS / WHS are the whole design's (sys under the 0.200 ns setup uncertainty). The LiteDRAM figure is a bucket estimate (LUT cells, not sites), its controller only: no AXI frontend, no CSR file.

## Per cell

### every

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | incremental_bl4 | 3012.0 | 3011.7 | 3042.9 | 3045.6 | 2723.4 | 2769.3 | 0.99 | 0.99 | 1.11 | 1.09 |
| defaults | incremental_bl8 | 3012.0 | 3011.8 | 3043.4 | 3045.6 | 2723.4 | 2769.4 | 0.99 | 0.99 | 1.11 | 1.09 |
| defaults | incremental_bl16 | 3012.1 | 3012.0 | 3043.4 | 3045.8 | 2723.5 | 2769.4 | 0.99 | 0.99 | 1.11 | 1.09 |
| defaults | row_major_bl4 | 3043.6 | 3056.3 | 3044.0 | 3056.0 | 2892.6 | 2942.2 | 1.00 | 1.00 | 1.05 | 1.04 |
| defaults | row_major_bl8 | 3044.1 | 3056.3 | 3043.9 | 3056.4 | 2893.2 | 2942.1 | 1.00 | 1.00 | 1.05 | 1.04 |
| defaults | row_major_bl16 | 3044.1 | 3056.3 | 3044.1 | 3056.3 | 2892.9 | 2942.2 | 1.00 | 1.00 | 1.05 | 1.04 |
| defaults | col_major_bl4 | 935.4 | 1225.2 | 1017.4 | 1362.0 | 774.0 | 1176.6 | 0.92 | 0.90 | 1.21 | 1.04 |
| defaults | col_major_bl8 | 1444.1 | 1750.4 | 1534.3 | 1887.1 | 1223.2 | 1680.4 | 0.94 | 0.93 | 1.18 | 1.04 |
| defaults | col_major_bl16 | 1969.2 | 2231.7 | 2034.8 | 2330.2 | 1718.7 | 2138.7 | 0.97 | 0.96 | 1.15 | 1.04 |
| defaults | col_major_interleaved_bl4 | 2407.0 | 2484.7 | 3011.1 | 3031.3 | 802.1 | 807.5 | 0.80 | 0.82 | 3.00 | 3.08 |
| defaults | col_major_interleaved_bl8 | 2691.2 | 2730.6 | 3019.4 | 3027.9 | 1260.4 | 1276.7 | 0.89 | 0.90 | 2.14 | 2.14 |
| defaults | col_major_interleaved_bl16 | 3000.8 | 2975.7 | 3036.5 | 3019.5 | 1767.8 | 1796.9 | 0.99 | 0.99 | 1.70 | 1.66 |
| defaults | col_major_bl8_multiid | 1444.1 | 1750.4 | 1534.3 | 1887.2 | 1223.1 | 1680.5 | 0.94 | 0.93 | 1.18 | 1.04 |
| defaults | col_major_bl8_gap | 1444.1 | 1600.0 | 1504.2 | 1600.0 | 1223.1 | 1522.2 | 0.96 | 1.00 | 1.18 | 1.05 |
| defaults | incremental_bl8_multiid | 2800.7 | 2803.1 | 3043.4 | 3045.5 | 2723.4 | 2769.2 | 0.92 | 0.92 | 1.03 | 1.01 |
| defaults | row_major_bl8_multiid | 3043.9 | 3056.2 | 3044.1 | 3056.4 | 2892.8 | 2942.1 | 1.00 | 1.00 | 1.05 | 1.04 |
| defaults | col_major_interleaved_bl8_multiid | 2691.2 | 2730.4 | 3019.2 | 3027.9 | 1260.3 | 1276.7 | 0.89 | 0.90 | 2.14 | 2.14 |
| open_page | incremental_bl4 | 3043.3 | 3054.8 | 3043.5 | 3054.8 | 2723.4 | 2768.8 | 1.00 | 1.00 | 1.12 | 1.10 |
| open_page | incremental_bl8 | 3043.4 | 3055.0 | 3043.4 | 3055.1 | 2723.5 | 2769.5 | 1.00 | 1.00 | 1.12 | 1.10 |
| open_page | incremental_bl16 | 3043.3 | 3055.2 | 3043.6 | 3055.2 | 2723.5 | 2769.4 | 1.00 | 1.00 | 1.12 | 1.10 |
| open_page | row_major_bl4 | 3044.0 | 3056.0 | 3044.0 | 3056.0 | 2893.4 | 2941.6 | 1.00 | 1.00 | 1.05 | 1.04 |
| open_page | row_major_bl8 | 3043.9 | 3056.2 | 3043.9 | 3056.4 | 2893.2 | 2942.1 | 1.00 | 1.00 | 1.05 | 1.04 |
| open_page | row_major_bl16 | 3044.1 | 3056.4 | 3044.1 | 3056.4 | 2893.1 | 2942.0 | 1.00 | 1.00 | 1.05 | 1.04 |
| open_page | col_major_bl4 | 1017.4 | 1361.9 | 1017.4 | 1362.0 | 774.0 | 1176.7 | 1.00 | 1.00 | 1.31 | 1.16 |
| open_page | col_major_bl8 | 1534.3 | 1887.1 | 1534.4 | 1887.1 | 1223.1 | 1680.5 | 1.00 | 1.00 | 1.25 | 1.12 |
| open_page | col_major_bl16 | 2034.8 | 2330.2 | 2034.8 | 2330.2 | 1718.6 | 2138.8 | 1.00 | 1.00 | 1.18 | 1.09 |
| open_page | col_major_interleaved_bl4 | 3019.4 | 3012.4 | 3028.6 | 3043.7 | 802.0 | 807.5 | 1.00 | 0.99 | 3.76 | 3.73 |
| open_page | col_major_interleaved_bl8 | 3035.9 | 3035.6 | 3035.8 | 3051.9 | 1260.4 | 1276.7 | 1.00 | 0.99 | 2.41 | 2.38 |
| open_page | col_major_interleaved_bl16 | 3036.6 | 3032.5 | 3036.6 | 3052.1 | 1767.8 | 1796.8 | 1.00 | 0.99 | 1.72 | 1.69 |
| open_page | col_major_bl8_multiid | 1534.3 | 1887.1 | 1534.4 | 1887.2 | 1223.1 | 1680.5 | 1.00 | 1.00 | 1.25 | 1.12 |
| open_page | col_major_bl8_gap | 1505.9 | 1599.9 | 1504.3 | 1600.0 | 1223.1 | 1522.2 | 1.00 | 1.00 | 1.23 | 1.05 |
| open_page | incremental_bl8_multiid | 2825.3 | 2836.8 | 3043.4 | 3055.1 | 2723.5 | 2769.2 | 0.93 | 0.93 | 1.04 | 1.02 |
| open_page | row_major_bl8_multiid | 3044.1 | 3056.2 | 3044.1 | 3056.2 | 2893.2 | 2941.8 | 1.00 | 1.00 | 1.05 | 1.04 |
| open_page | col_major_interleaved_bl8_multiid | 3035.7 | 3035.8 | 3035.9 | 3051.9 | 1260.4 | 1276.7 | 1.00 | 0.99 | 2.41 | 2.38 |
| close_page | incremental_bl4 | 287.3 | 382.9 | 287.3 | 382.9 | 2723.3 | 2769.3 | 1.00 | 1.00 | 0.11 | 0.14 |
| close_page | incremental_bl8 | 287.3 | 382.9 | 287.3 | 382.9 | 2723.8 | 2769.2 | 1.00 | 1.00 | 0.11 | 0.14 |
| close_page | incremental_bl16 | 287.3 | 382.9 | 287.3 | 382.9 | 2723.7 | 2769.2 | 1.00 | 1.00 | 0.11 | 0.14 |
| close_page | row_major_bl4 | 255.4 | 341.9 | 255.4 | 341.9 | 2893.4 | 2942.3 | 1.00 | 1.00 | 0.09 | 0.12 |
| close_page | row_major_bl8 | 255.4 | 341.9 | 255.4 | 341.9 | 2892.8 | 2941.8 | 1.00 | 1.00 | 0.09 | 0.12 |
| close_page | row_major_bl16 | 255.4 | 341.9 | 255.4 | 341.9 | 2892.9 | 2942.2 | 1.00 | 1.00 | 0.09 | 0.12 |
| close_page | col_major_bl4 | 267.2 | 361.0 | 267.2 | 361.0 | 774.0 | 1176.7 | 1.00 | 1.00 | 0.35 | 0.31 |
| close_page | col_major_bl8 | 262.6 | 352.8 | 262.6 | 352.8 | 1223.1 | 1680.4 | 1.00 | 1.00 | 0.21 | 0.21 |
| close_page | col_major_bl16 | 258.5 | 346.1 | 258.5 | 346.1 | 1718.7 | 2138.8 | 1.00 | 1.00 | 0.15 | 0.16 |
| close_page | col_major_interleaved_bl4 | 1591.2 | 1771.3 | 1542.4 | 1706.5 | 802.1 | 807.5 | 1.03 | 1.04 | 1.98 | 2.19 |
| close_page | col_major_interleaved_bl8 | 951.8 | 1225.2 | 947.5 | 1226.2 | 1260.3 | 1276.7 | 1.00 | 1.00 | 0.76 | 0.96 |
| close_page | col_major_interleaved_bl16 | 656.4 | 836.9 | 643.3 | 845.1 | 1767.8 | 1796.9 | 1.02 | 0.99 | 0.37 | 0.47 |
| close_page | col_major_bl8_multiid | 262.6 | 352.8 | 262.6 | 352.8 | 1223.1 | 1680.5 | 1.00 | 1.00 | 0.21 | 0.21 |
| close_page | col_major_bl8_gap | 262.6 | 352.8 | 262.6 | 352.8 | 1223.1 | 1522.2 | 1.00 | 1.00 | 0.21 | 0.23 |
| close_page | incremental_bl8_multiid | 289.6 | 380.1 | 287.3 | 382.9 | 2723.4 | 2769.2 | 1.01 | 0.99 | 0.11 | 0.14 |
| close_page | row_major_bl8_multiid | 255.4 | 341.9 | 255.4 | 341.9 | 2892.8 | 2942.1 | 1.00 | 1.00 | 0.09 | 0.12 |
| close_page | col_major_interleaved_bl8_multiid | 951.8 | 1263.4 | 956.5 | 1226.2 | 1260.3 | 1276.7 | 1.00 | 1.03 | 0.76 | 0.99 |
| bank_interleave | incremental_bl4 | 1527.7 | 1657.0 | 1540.5 | 1655.7 | 2724.1 | 2769.3 | 0.99 | 1.00 | 0.56 | 0.60 |
| bank_interleave | incremental_bl8 | 1527.7 | 1654.8 | 1537.4 | 1656.6 | 2723.5 | 2769.1 | 0.99 | 1.00 | 0.56 | 0.60 |
| bank_interleave | incremental_bl16 | 1527.7 | 1655.5 | 1527.6 | 1655.4 | 2723.7 | 2769.4 | 1.00 | 1.00 | 0.56 | 0.60 |
| bank_interleave | row_major_bl4 | 1522.0 | 1524.9 | 1522.0 | 1524.6 | 2893.4 | 2941.6 | 1.00 | 1.00 | 0.53 | 0.52 |
| bank_interleave | row_major_bl8 | 1522.0 | 1524.3 | 1522.0 | 1696.3 | 2893.2 | 2942.1 | 1.00 | 0.90 | 0.53 | 0.52 |
| bank_interleave | row_major_bl16 | 1522.0 | 1524.3 | 1522.0 | 1524.3 | 2893.1 | 2942.0 | 1.00 | 1.00 | 0.53 | 0.52 |
| bank_interleave | col_major_bl4 | 1107.7 | 1526.1 | 1107.7 | 1526.1 | 774.0 | 1176.7 | 1.00 | 1.00 | 1.43 | 1.30 |
| bank_interleave | col_major_bl8 | 2223.4 | 2406.0 | 2223.5 | 2412.3 | 1223.2 | 1680.4 | 1.00 | 1.00 | 1.82 | 1.43 |
| bank_interleave | col_major_bl16 | 1919.6 | 2123.6 | 1774.3 | 2253.8 | 1718.7 | 2138.7 | 1.08 | 0.94 | 1.12 | 0.99 |
| bank_interleave | col_major_interleaved_bl4 | 937.7 | 1181.2 | 968.2 | 1182.0 | 802.1 | 807.5 | 0.97 | 1.00 | 1.17 | 1.46 |
| bank_interleave | col_major_interleaved_bl8 | 1746.1 | 2104.2 | 1709.4 | 2228.4 | 1260.3 | 1276.7 | 1.02 | 0.94 | 1.39 | 1.65 |
| bank_interleave | col_major_interleaved_bl16 | 1575.3 | 2175.3 | 1576.0 | 2175.5 | 1767.8 | 1796.9 | 1.00 | 1.00 | 0.89 | 1.21 |
| bank_interleave | col_major_bl8_multiid | 2223.6 | 2406.4 | 2223.6 | 2412.1 | 1223.1 | 1680.5 | 1.00 | 1.00 | 1.82 | 1.43 |
| bank_interleave | col_major_bl8_gap | 1505.8 | 1600.0 | 1476.9 | 1600.0 | 1223.1 | 1522.2 | 1.02 | 1.00 | 1.23 | 1.05 |
| bank_interleave | incremental_bl8_multiid | 1527.7 | 1655.8 | 1527.8 | 1654.8 | 2723.6 | 2769.2 | 1.00 | 1.00 | 0.56 | 0.60 |
| bank_interleave | row_major_bl8_multiid | 1522.0 | 1524.2 | 1522.0 | 1698.9 | 2892.8 | 2942.1 | 1.00 | 0.90 | 0.53 | 0.52 |
| bank_interleave | col_major_interleaved_bl8_multiid | 1821.8 | 2103.1 | 1709.4 | 2228.3 | 1260.4 | 1276.7 | 1.07 | 0.94 | 1.45 | 1.65 |

### windows

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | mixed_bl8 | 947.4 | 1104.0 | 811.2 | 733.4 | 549.2 | 549.2 | 1.17 | 1.51 | 1.72 | 2.01 |
| defaults | row_thrash_bl8 | 2581.3 | 2559.7 | 2888.1 | 2986.6 | 1244.0 | 1260.4 | 0.89 | 0.86 | 2.08 | 2.03 |
| defaults | random_bl8 | 1355.9 | 1433.2 | 2223.6 | 2417.6 | 1295.5 | 1360.6 | 0.61 | 0.59 | 1.05 | 1.05 |
| open_page | mixed_bl8 | 1076.2 | 1115.9 | 965.5 | 965.5 | 549.2 | 549.2 | 1.11 | 1.16 | 1.96 | 2.03 |
| open_page | row_thrash_bl8 | 3034.1 | 3035.9 | 3035.9 | 3052.1 | 1244.0 | 1260.4 | 1.00 | 0.99 | 2.44 | 2.41 |
| open_page | random_bl8 | 2800.3 | 2787.1 | 2746.1 | 2806.7 | 1295.5 | 1360.6 | 1.02 | 0.99 | 2.16 | 2.05 |
| close_page | mixed_bl8 | 288.7 | 311.8 | 233.3 | 345.6 | 549.2 | 549.2 | 1.24 | 0.90 | 0.53 | 0.57 |
| close_page | row_thrash_bl8 | 930.9 | 1214.3 | 935.4 | 1197.9 | 1244.0 | 1260.3 | 1.00 | 1.01 | 0.75 | 0.96 |
| close_page | random_bl8 | 739.9 | 911.0 | 735.5 | 916.5 | 1295.6 | 1360.7 | 1.01 | 0.99 | 0.57 | 0.67 |

### half_threads

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | half_pair_thr1 | 1463.0 | 1448.2 | 1519.2 | 1520.3 | 1220.2 | 1425.5 | 0.96 | 0.95 | 1.20 | 1.02 |
| defaults | half_pair_thr2 | 1512.3 | 1512.8 | 1515.7 | 1515.7 | 358.0 | 364.0 | 1.00 | 1.00 | 4.22 | 4.16 |
| defaults | half_pair_thr3 | 1507.0 | 1507.1 | 1506.4 | 1507.1 | 355.5 | 360.8 | 1.00 | 1.00 | 4.24 | 4.18 |
| defaults | half_pair_thr4 | 1504.1 | 1505.1 | 1504.5 | 1506.5 | 352.8 | 358.1 | 1.00 | 1.00 | 4.26 | 4.20 |
| defaults | half_pair_thr5 | 1504.2 | 1504.6 | 1504.1 | 1506.4 | 352.8 | 358.0 | 1.00 | 1.00 | 4.26 | 4.20 |
| defaults | half_pair_thr6 | 1504.0 | 1504.7 | 1504.5 | 1506.5 | 352.8 | 358.1 | 1.00 | 1.00 | 4.26 | 4.20 |
| defaults | half_pair_thr7 | 1504.1 | 1504.6 | 1504.8 | 1506.4 | 352.8 | 358.0 | 1.00 | 1.00 | 4.26 | 4.20 |
| defaults | half_pair_thr8 | 1503.7 | 1504.7 | 1504.6 | 1506.4 | 352.7 | 358.0 | 1.00 | 1.00 | 4.26 | 4.20 |
| defaults | half_oct_thr1 | 1460.8 | 1449.8 | 1520.5 | 1520.4 | 1220.4 | 1425.5 | 0.96 | 0.95 | 1.20 | 1.02 |
| defaults | half_oct_thr2 | 1512.4 | 1512.8 | 1516.1 | 1516.0 | 358.0 | 364.0 | 1.00 | 1.00 | 4.22 | 4.16 |
| defaults | half_oct_thr3 | 1507.2 | 1507.3 | 1506.5 | 1507.0 | 355.5 | 360.8 | 1.00 | 1.00 | 4.24 | 4.18 |
| defaults | half_oct_thr4 | 1503.8 | 1505.3 | 1504.2 | 1505.9 | 352.8 | 358.0 | 1.00 | 1.00 | 4.26 | 4.20 |
| defaults | half_oct_thr5 | 1504.3 | 1505.2 | 1504.6 | 1506.0 | 352.8 | 358.1 | 1.00 | 1.00 | 4.26 | 4.20 |
| defaults | half_oct_thr6 | 1504.2 | 1505.2 | 1505.0 | 1506.5 | 352.7 | 358.1 | 1.00 | 1.00 | 4.26 | 4.20 |
| defaults | half_oct_thr7 | 1503.7 | 1504.8 | 1504.9 | 1506.5 | 352.8 | 358.1 | 1.00 | 1.00 | 4.26 | 4.20 |
| defaults | half_oct_thr8 | 1503.7 | 1504.8 | 1504.4 | 1506.6 | 352.6 | 358.1 | 1.00 | 1.00 | 4.26 | 4.20 |
| close_page | half_pair_thr1 | 135.6 | 179.8 | 135.3 | 180.4 | 1220.4 | 1425.3 | 1.00 | 1.00 | 0.11 | 0.13 |
| close_page | half_pair_thr2 | 259.5 | 315.9 | 260.4 | 315.9 | 358.0 | 364.0 | 1.00 | 1.00 | 0.72 | 0.87 |
| close_page | half_pair_thr3 | 356.3 | 466.4 | 357.4 | 466.4 | 355.5 | 360.7 | 1.00 | 1.00 | 1.00 | 1.29 |
| close_page | half_pair_thr4 | 472.6 | 614.4 | 472.4 | 614.8 | 352.8 | 358.1 | 1.00 | 1.00 | 1.34 | 1.72 |
| close_page | half_pair_thr5 | 472.6 | 614.4 | 472.5 | 615.1 | 352.8 | 358.0 | 1.00 | 1.00 | 1.34 | 1.72 |
| close_page | half_pair_thr6 | 472.6 | 614.3 | 472.4 | 614.7 | 352.7 | 358.1 | 1.00 | 1.00 | 1.34 | 1.72 |
| close_page | half_pair_thr7 | 472.6 | 614.4 | 472.5 | 614.8 | 352.7 | 358.1 | 1.00 | 1.00 | 1.34 | 1.72 |
| close_page | half_pair_thr8 | 472.5 | 614.3 | 472.5 | 614.6 | 352.8 | 358.1 | 1.00 | 1.00 | 1.34 | 1.72 |
| close_page | half_oct_thr1 | 135.6 | 179.8 | 135.3 | 180.4 | 1219.5 | 1425.5 | 1.00 | 1.00 | 0.11 | 0.13 |
| close_page | half_oct_thr2 | 259.6 | 315.8 | 260.2 | 315.9 | 358.1 | 364.0 | 1.00 | 1.00 | 0.72 | 0.87 |
| close_page | half_oct_thr3 | 356.3 | 466.5 | 357.2 | 466.4 | 355.5 | 360.8 | 1.00 | 1.00 | 1.00 | 1.29 |
| close_page | half_oct_thr4 | 472.6 | 614.2 | 472.5 | 614.8 | 352.8 | 358.0 | 1.00 | 1.00 | 1.34 | 1.72 |
| close_page | half_oct_thr5 | 472.6 | 614.3 | 472.5 | 614.6 | 352.7 | 358.1 | 1.00 | 1.00 | 1.34 | 1.72 |
| close_page | half_oct_thr6 | 472.5 | 614.5 | 472.5 | 614.8 | 352.7 | 358.1 | 1.00 | 1.00 | 1.34 | 1.72 |
| close_page | half_oct_thr7 | 472.6 | 614.4 | 472.5 | 614.8 | 352.8 | 358.1 | 1.00 | 1.00 | 1.34 | 1.72 |
| close_page | half_oct_thr8 | 472.6 | 614.2 | 472.5 | 614.6 | 352.7 | 358.1 | 1.00 | 1.00 | 1.34 | 1.72 |
| open_page | half_pair_thr1 | 1465.6 | 1469.9 | 1520.6 | 1522.1 | 1220.5 | 1425.8 | 0.96 | 0.97 | 1.20 | 1.03 |
| open_page | half_pair_thr2 | 1517.8 | 1524.2 | 1517.4 | 1524.4 | 358.0 | 364.0 | 1.00 | 1.00 | 4.24 | 4.19 |
| open_page | half_pair_thr3 | 1514.7 | 1518.8 | 1514.8 | 1518.9 | 355.5 | 360.7 | 1.00 | 1.00 | 4.26 | 4.21 |
| open_page | half_pair_thr4 | 1512.2 | 1515.2 | 1511.9 | 1515.3 | 352.7 | 358.1 | 1.00 | 1.00 | 4.29 | 4.23 |
| open_page | half_pair_thr5 | 1511.9 | 1515.2 | 1512.0 | 1515.2 | 352.8 | 358.1 | 1.00 | 1.00 | 4.29 | 4.23 |
| open_page | half_pair_thr6 | 1511.9 | 1515.5 | 1512.0 | 1514.8 | 352.7 | 358.0 | 1.00 | 1.00 | 4.29 | 4.23 |
| open_page | half_pair_thr7 | 1511.7 | 1515.2 | 1512.0 | 1515.3 | 352.8 | 358.1 | 1.00 | 1.00 | 4.29 | 4.23 |
| open_page | half_pair_thr8 | 1511.8 | 1515.2 | 1512.1 | 1515.1 | 352.7 | 358.0 | 1.00 | 1.00 | 4.29 | 4.23 |
| open_page | half_oct_thr1 | 1464.5 | 1470.4 | 1520.7 | 1522.3 | 1219.3 | 1425.3 | 0.96 | 0.97 | 1.20 | 1.03 |
| open_page | half_oct_thr2 | 1518.1 | 1524.2 | 1518.3 | 1524.3 | 358.0 | 364.1 | 1.00 | 1.00 | 4.24 | 4.19 |
| open_page | half_oct_thr3 | 1514.8 | 1518.7 | 1514.6 | 1518.1 | 355.5 | 360.7 | 1.00 | 1.00 | 4.26 | 4.21 |
| open_page | half_oct_thr4 | 1511.9 | 1515.1 | 1511.9 | 1515.2 | 352.7 | 358.1 | 1.00 | 1.00 | 4.29 | 4.23 |
| open_page | half_oct_thr5 | 1512.0 | 1515.3 | 1512.3 | 1515.2 | 352.7 | 358.1 | 1.00 | 1.00 | 4.29 | 4.23 |
| open_page | half_oct_thr6 | 1512.2 | 1515.2 | 1512.5 | 1515.2 | 352.8 | 358.0 | 1.00 | 1.00 | 4.29 | 4.23 |
| open_page | half_oct_thr7 | 1512.0 | 1515.1 | 1512.3 | 1515.7 | 352.8 | 358.0 | 1.00 | 1.00 | 4.29 | 4.23 |
| open_page | half_oct_thr8 | 1511.9 | 1515.0 | 1512.0 | 1515.3 | 352.7 | 358.0 | 1.00 | 1.00 | 4.29 | 4.23 |

### half_burst

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | half_pair | 1461.2 | 1448.9 | 1520.5 | 1520.3 | 1220.8 | 1427.8 | 0.96 | 0.95 | 1.20 | 1.01 |
| defaults | half_oct | 1461.5 | 1450.2 | 1520.7 | 1518.6 | 1219.1 | 1425.3 | 0.96 | 0.95 | 1.20 | 1.02 |
| defaults | half_pair_sweep | 290.9 | 355.5 | 290.9 | 355.5 | 290.9 | 355.4 | 1.00 | 1.00 | 1.00 | 1.00 |
| defaults | half_oct_sweep | 290.9 | 355.5 | 290.9 | 355.5 | 290.8 | 355.4 | 1.00 | 1.00 | 1.00 | 1.00 |
| close_page | half_pair | 135.7 | 179.8 | 135.3 | 180.4 | 1221.7 | 1425.3 | 1.00 | 1.00 | 0.11 | 0.13 |
| close_page | half_oct | 135.7 | 179.8 | 135.3 | 180.4 | 1220.9 | 1428.0 | 1.00 | 1.00 | 0.11 | 0.13 |
| close_page | half_pair_sweep | 135.6 | 179.7 | 135.3 | 180.4 | 290.9 | 355.2 | 1.00 | 1.00 | 0.47 | 0.51 |
| close_page | half_oct_sweep | 135.6 | 179.8 | 135.3 | 180.4 | 290.8 | 355.1 | 1.00 | 1.00 | 0.47 | 0.51 |
| open_page | half_pair | 1463.8 | 1469.1 | 1520.9 | 1521.9 | 1218.9 | 1425.3 | 0.96 | 0.97 | 1.20 | 1.03 |
| open_page | half_oct | 1464.0 | 1468.6 | 1519.2 | 1520.2 | 1220.0 | 1427.8 | 0.96 | 0.97 | 1.20 | 1.03 |
| open_page | half_pair_sweep | 290.9 | 355.5 | 290.9 | 355.5 | 290.9 | 355.1 | 1.00 | 1.00 | 1.00 | 1.00 |
| open_page | half_oct_sweep | 290.9 | 355.4 | 290.9 | 355.5 | 290.9 | 355.1 | 1.00 | 1.00 | 1.00 | 1.00 |

### half_burst8

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | half_pair | 1503.7 | 1505.0 | 1504.5 | 1505.9 | 352.8 | 358.1 | 1.00 | 1.00 | 4.26 | 4.20 |
| defaults | half_oct | 1503.7 | 1505.2 | 1504.5 | 1506.3 | 352.7 | 358.0 | 1.00 | 1.00 | 4.26 | 4.20 |
| defaults | half_pair_sweep | 1156.5 | 1361.1 | 1150.6 | 1360.1 | 352.8 | 358.0 | 1.01 | 1.00 | 3.28 | 3.80 |
| defaults | half_oct_sweep | 1156.2 | 1353.6 | 1150.8 | 1367.5 | 352.8 | 358.1 | 1.00 | 0.99 | 3.28 | 3.78 |
| close_page | half_pair | 472.5 | 614.2 | 472.5 | 615.3 | 352.7 | 358.0 | 1.00 | 1.00 | 1.34 | 1.72 |
| close_page | half_oct | 472.6 | 614.4 | 472.5 | 615.1 | 352.7 | 358.1 | 1.00 | 1.00 | 1.34 | 1.72 |
| close_page | half_pair_sweep | 472.6 | 614.3 | 472.5 | 615.2 | 352.8 | 358.0 | 1.00 | 1.00 | 1.34 | 1.72 |
| close_page | half_oct_sweep | 472.5 | 614.4 | 472.5 | 615.1 | 352.8 | 358.1 | 1.00 | 1.00 | 1.34 | 1.72 |
| open_page | half_pair | 1511.9 | 1514.8 | 1512.2 | 1515.1 | 352.7 | 358.1 | 1.00 | 1.00 | 4.29 | 4.23 |
| open_page | half_oct | 1512.5 | 1515.4 | 1512.0 | 1515.0 | 352.7 | 358.1 | 1.00 | 1.00 | 4.29 | 4.23 |
| open_page | half_pair_sweep | 1157.2 | 1355.6 | 1151.4 | 1367.1 | 352.7 | 358.1 | 1.01 | 0.99 | 3.28 | 3.79 |
| open_page | half_oct_sweep | 1156.8 | 1364.8 | 1151.8 | 1224.6 | 352.8 | 358.1 | 1.00 | 1.11 | 3.28 | 3.81 |

### half_gap

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | half_pair_gap0 | 1422.2 | 1386.1 | 1500.4 | 1489.5 | 1220.0 | 1433.4 | 0.95 | 0.93 | 1.17 | 0.97 |
| defaults | half_pair_gap1 | 530.7 | 785.4 | 530.4 | 786.9 | 516.5 | 742.4 | 1.00 | 1.00 | 1.03 | 1.06 |
| defaults | half_pair_gap2 | 398.4 | 527.2 | 398.2 | 528.7 | 398.9 | 514.7 | 1.00 | 1.00 | 1.00 | 1.02 |
| defaults | half_pair_gap3 | 319.1 | 396.7 | 318.9 | 397.5 | 319.4 | 397.2 | 1.00 | 1.00 | 1.00 | 1.00 |
| defaults | half_pair_gap4 | 266.1 | 318.0 | 266.0 | 318.4 | 264.0 | 315.9 | 1.00 | 1.00 | 1.01 | 1.01 |
| defaults | half_pair_gap5 | 228.2 | 265.3 | 228.1 | 265.6 | 227.2 | 265.5 | 1.00 | 1.00 | 1.00 | 1.00 |
| defaults | half_pair_gap6 | 199.7 | 227.6 | 199.7 | 227.8 | 199.8 | 226.0 | 1.00 | 1.00 | 1.00 | 1.01 |
| defaults | half_pair_gap7 | 177.6 | 199.3 | 177.5 | 199.5 | 177.5 | 199.4 | 1.00 | 1.00 | 1.00 | 1.00 |
| close_page | half_pair_gap0 | 133.8 | 177.7 | 133.5 | 177.8 | 1249.7 | 1433.4 | 1.00 | 1.00 | 0.11 | 0.12 |
| close_page | half_pair_gap1 | 133.4 | 177.7 | 133.8 | 177.3 | 516.5 | 737.0 | 1.00 | 1.00 | 0.26 | 0.24 |
| close_page | half_pair_gap2 | 133.4 | 176.9 | 133.0 | 177.9 | 394.3 | 515.1 | 1.00 | 0.99 | 0.34 | 0.34 |
| close_page | half_pair_gap3 | 133.3 | 176.9 | 133.2 | 177.4 | 317.5 | 397.2 | 1.00 | 1.00 | 0.42 | 0.45 |
| close_page | half_pair_gap4 | 133.7 | 176.9 | 133.6 | 177.4 | 266.3 | 317.0 | 1.00 | 1.00 | 0.50 | 0.56 |
| close_page | half_pair_gap5 | 133.4 | 176.9 | 133.3 | 177.9 | 228.3 | 264.6 | 1.00 | 0.99 | 0.58 | 0.67 |
| close_page | half_pair_gap6 | 133.4 | 176.8 | 133.0 | 177.3 | 199.8 | 227.8 | 1.00 | 1.00 | 0.67 | 0.78 |
| close_page | half_pair_gap7 | 134.0 | 176.8 | 133.8 | 177.3 | 177.7 | 199.4 | 1.00 | 1.00 | 0.75 | 0.89 |
| open_page | half_pair_gap0 | 1451.2 | 1446.1 | 1457.7 | 1493.5 | 1189.8 | 1433.4 | 1.00 | 0.97 | 1.22 | 1.01 |
| open_page | half_pair_gap1 | 528.9 | 782.8 | 529.0 | 782.4 | 516.5 | 744.7 | 1.00 | 1.00 | 1.02 | 1.05 |
| open_page | half_pair_gap2 | 397.6 | 527.2 | 398.0 | 528.7 | 398.9 | 515.1 | 1.00 | 1.00 | 1.00 | 1.02 |
| open_page | half_pair_gap3 | 319.1 | 395.4 | 318.4 | 397.5 | 316.3 | 396.4 | 1.00 | 0.99 | 1.01 | 1.00 |
| open_page | half_pair_gap4 | 266.1 | 318.0 | 265.9 | 318.4 | 266.3 | 318.3 | 1.00 | 1.00 | 1.00 | 1.00 |
| open_page | half_pair_gap5 | 228.2 | 264.4 | 228.1 | 265.6 | 227.5 | 265.5 | 1.00 | 1.00 | 1.00 | 1.00 |
| open_page | half_pair_gap6 | 199.6 | 227.6 | 199.6 | 227.8 | 199.8 | 227.8 | 1.00 | 1.00 | 1.00 | 1.00 |
| open_page | half_pair_gap7 | 177.5 | 199.3 | 177.4 | 199.5 | 177.7 | 199.4 | 1.00 | 1.00 | 1.00 | 1.00 |

### concurrent

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | incremental_bl8 | 1218.3 | 1218.3 | 1454.2 | 1454.2 | 548.1 | 548.1 | 0.84 | 0.84 | 2.22 | 2.22 |
| defaults | row_major_bl8 | 1219.7 | 1219.7 | 1498.2 | 1498.2 | 703.8 | 703.8 | 0.81 | 0.81 | 1.73 | 1.73 |
| defaults | col_major_bl8 | 777.3 | 777.3 | 843.6 | 843.6 | 545.6 | 545.6 | 0.92 | 0.92 | 1.42 | 1.42 |
| defaults | col_major_interleaved_bl8 | 1125.3 | 1125.3 | 1049.8 | 1049.8 | 556.5 | 556.5 | 1.07 | 1.07 | 2.02 | 2.02 |
| open_page | incremental_bl8 | 1218.5 | 1218.5 | 1457.2 | 1457.2 | 548.1 | 548.1 | 0.84 | 0.84 | 2.22 | 2.22 |
| open_page | row_major_bl8 | 1219.7 | 1219.7 | 1498.2 | 1498.2 | 703.8 | 703.8 | 0.81 | 0.81 | 1.73 | 1.73 |
| open_page | col_major_bl8 | 831.5 | 831.5 | 843.6 | 843.6 | 545.6 | 545.6 | 0.99 | 0.99 | 1.52 | 1.52 |
| open_page | col_major_interleaved_bl8 | 1204.4 | 1204.4 | 1049.8 | 1049.8 | 556.5 | 556.5 | 1.15 | 1.15 | 2.16 | 2.16 |

### multigen

| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd | LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | incremental_bl8 | 705.2 | 1410.4 | 723.3 | 1446.6 | 434.2 | 868.4 | 0.97 | 0.97 | 1.62 | 1.62 |
| defaults | row_major_bl8 | 804.1 | 1608.3 | 1003.4 | 2006.9 | 525.8 | 1051.6 | 0.80 | 0.80 | 1.53 | 1.53 |
| defaults | col_major_bl8 | 538.3 | 1076.6 | 583.0 | 1166.0 | 411.9 | 823.8 | 0.92 | 0.92 | 1.31 | 1.31 |
| defaults | col_major_interleaved_bl8 | 787.1 | 1574.1 | 701.1 | 1402.3 | 377.2 | 754.4 | 1.12 | 1.12 | 2.09 | 2.09 |
| open_page | incremental_bl8 | 708.0 | 1416.0 | 723.3 | 1446.6 | 434.2 | 868.4 | 0.98 | 0.98 | 1.63 | 1.63 |
| open_page | row_major_bl8 | 790.8 | 1581.7 | 909.8 | 1819.5 | 525.8 | 1051.6 | 0.87 | 0.87 | 1.50 | 1.50 |
| open_page | col_major_bl8 | 577.1 | 1154.3 | 583.0 | 1166.0 | 411.9 | 823.7 | 0.99 | 0.99 | 1.40 | 1.40 |
| open_page | col_major_interleaved_bl8 | 784.8 | 1569.6 | 700.6 | 1401.1 | 377.2 | 754.4 | 1.12 | 1.12 | 2.08 | 2.08 |

