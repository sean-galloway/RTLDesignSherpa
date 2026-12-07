# gabbro sku100lane (2026-12-04) vs LiteDRAM sku100 (2026-12-06), config defaults

Genesys 2, DDR3-800 (100 MHz controller, 1:4), the same char engines, harness_csr, bridge and host program; both on a 256-bit AXI port, peak 32 B x 100 MHz = 3200 MB/s. MB/s per direction; ratio = gabbro / LiteDRAM. LiteDRAM runs as generated under every config name (its configs are no-ops), so its rows per config are repeats.

## Summary

| profile | cells | wr ratio (geomean) | rd ratio (geomean) | gabbro wr/peak | gabbro rd/peak | LiteDRAM wr/peak | LiteDRAM rd/peak | gabbro mism / not ok | LiteDRAM mism / not ok | LiteDRAM repeat spread |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|---:|
| every | 17 | 1.37 | 1.31 | 0.770 | 0.813 | 0.561 | 0.619 | 0 / 0 | 0 / 0 | 1.000 |
| windows | 3 | 1.81 | 1.78 | 0.542 | 0.545 | 0.300 | 0.306 | 0 / 0 | 0 / 0 | 1.000 |
| half_threads | 16 | 3.65 | 3.54 | 0.471 | 0.472 | 0.129 | 0.133 | 0 / 0 | 0 / 0 | 1.000 |
| half_burst | 4 | 1.12 | 1.03 | 0.208 | 0.230 | 0.186 | 0.223 | 0 / 0 | 0 / 0 | 1.000 |
| half_burst8 | 4 | 3.73 | 4.00 | 0.411 | 0.448 | 0.110 | 0.112 | 0 / 0 | 0 / 0 | 1.000 |
| half_gap | 8 | 1.03 | 1.02 | 0.109 | 0.131 | 0.106 | 0.129 | 0 / 0 | 0 / 0 | 1.000 |
| concurrent | 4 | 2.01 | 2.01 | 0.368 | 0.368 | 0.183 | 0.183 | 0 / 0 | 0 / 0 | 1.000 |
| multigen | 4 | 1.70 | 1.70 | 0.231 | 0.461 | 0.136 | 0.271 | 0 / 0 | 0 / 0 | 1.000 |

Across profiles (geomean of the per-profile geomeans): write 1.84, read 1.82.

## By gabbro config

gabbro / LiteDRAM geomean per profile and gabbro config (write / read). `defaults` and `open_page` are gabbro's open-page ROW_MAJOR power-on paging, LiteDRAM's like-for-like; `close_page` and `bank_interleave` run gabbro under another policy against the same LiteDRAM.

| profile | defaults | open_page | close_page | bank_interleave |
|---|---|---|---|---|
| every | 1.37 / 1.31 (17) |  |  |  |
| windows | 1.81 / 1.78 (3) |  |  |  |
| half_threads | 3.65 / 3.54 (16) |  |  |  |
| half_burst | 1.12 / 1.03 (4) |  |  |  |
| half_burst8 | 3.73 / 4.00 (4) |  |  |  |
| half_gap | 1.03 / 1.02 (8) |  |  |  |
| concurrent | 2.01 / 2.01 (4) |  |  |  |
| multigen | 1.70 / 1.70 (4) |  |  |  |

### every

| config | scenario | gabbro wr | gabbro rd | gabbro wr/peak | gabbro rd/peak | LiteDRAM wr | LiteDRAM rd | LiteDRAM wr/peak | LiteDRAM rd/peak | wr ratio | rd ratio |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | incremental_bl4 | 3042.9 | 3045.6 | 0.951 | 0.952 | 2723.4 | 2769.3 | 0.851 | 0.865 | 1.12 | 1.10 |
| defaults | incremental_bl8 | 3043.4 | 3045.6 | 0.951 | 0.952 | 2723.4 | 2769.4 | 0.851 | 0.865 | 1.12 | 1.10 |
| defaults | incremental_bl16 | 3043.4 | 3045.8 | 0.951 | 0.952 | 2723.5 | 2769.4 | 0.851 | 0.865 | 1.12 | 1.10 |
| defaults | row_major_bl4 | 3044.0 | 3056.0 | 0.951 | 0.955 | 2892.6 | 2942.2 | 0.904 | 0.919 | 1.05 | 1.04 |
| defaults | row_major_bl8 | 3043.9 | 3056.4 | 0.951 | 0.955 | 2893.2 | 2942.1 | 0.904 | 0.919 | 1.05 | 1.04 |
| defaults | row_major_bl16 | 3044.1 | 3056.3 | 0.951 | 0.955 | 2892.9 | 2942.2 | 0.904 | 0.919 | 1.05 | 1.04 |
| defaults | col_major_bl4 | 1017.4 | 1362.0 | 0.318 | 0.426 | 774.0 | 1176.6 | 0.242 | 0.368 | 1.31 | 1.16 |
| defaults | col_major_bl8 | 1534.3 | 1887.1 | 0.479 | 0.590 | 1223.2 | 1680.4 | 0.382 | 0.525 | 1.25 | 1.12 |
| defaults | col_major_bl16 | 2034.8 | 2330.2 | 0.636 | 0.728 | 1718.7 | 2138.7 | 0.537 | 0.668 | 1.18 | 1.09 |
| defaults | col_major_interleaved_bl4 | 3011.1 | 3031.3 | 0.941 | 0.947 | 802.1 | 807.5 | 0.251 | 0.252 | 3.75 | 3.75 |
| defaults | col_major_interleaved_bl8 | 3019.4 | 3027.9 | 0.944 | 0.946 | 1260.4 | 1276.7 | 0.394 | 0.399 | 2.40 | 2.37 |
| defaults | col_major_interleaved_bl16 | 3036.5 | 3019.5 | 0.949 | 0.944 | 1767.8 | 1796.9 | 0.552 | 0.562 | 1.72 | 1.68 |
| defaults | col_major_bl8_multiid | 1534.3 | 1887.2 | 0.479 | 0.590 | 1223.1 | 1680.5 | 0.382 | 0.525 | 1.25 | 1.12 |
| defaults | col_major_bl8_gap | 1504.2 | 1600.0 | 0.470 | 0.500 | 1223.1 | 1522.2 | 0.382 | 0.476 | 1.23 | 1.05 |
| defaults | incremental_bl8_multiid | 3043.4 | 3045.5 | 0.951 | 0.952 | 2723.4 | 2769.2 | 0.851 | 0.865 | 1.12 | 1.10 |
| defaults | row_major_bl8_multiid | 3044.1 | 3056.4 | 0.951 | 0.955 | 2892.8 | 2942.1 | 0.904 | 0.919 | 1.05 | 1.04 |
| defaults | col_major_interleaved_bl8_multiid | 3019.2 | 3027.9 | 0.944 | 0.946 | 1260.3 | 1276.7 | 0.394 | 0.399 | 2.40 | 2.37 |

### windows

| config | scenario | gabbro wr | gabbro rd | gabbro wr/peak | gabbro rd/peak | LiteDRAM wr | LiteDRAM rd | LiteDRAM wr/peak | LiteDRAM rd/peak | wr ratio | rd ratio |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | mixed_bl8 | 811.2 | 733.4 | 0.254 | 0.229 | 549.2 | 549.2 | 0.172 | 0.172 | 1.48 | 1.34 |
| defaults | row_thrash_bl8 | 2888.1 | 2986.6 | 0.903 | 0.933 | 1244.0 | 1260.4 | 0.389 | 0.394 | 2.32 | 2.37 |
| defaults | random_bl8 | 2223.6 | 2417.6 | 0.695 | 0.756 | 1295.5 | 1360.6 | 0.405 | 0.425 | 1.72 | 1.78 |

### half_threads

| config | scenario | gabbro wr | gabbro rd | gabbro wr/peak | gabbro rd/peak | LiteDRAM wr | LiteDRAM rd | LiteDRAM wr/peak | LiteDRAM rd/peak | wr ratio | rd ratio |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | half_pair_thr1 | 1519.2 | 1520.3 | 0.475 | 0.475 | 1220.2 | 1425.5 | 0.381 | 0.445 | 1.24 | 1.07 |
| defaults | half_pair_thr2 | 1515.7 | 1515.7 | 0.474 | 0.474 | 358.0 | 364.0 | 0.112 | 0.114 | 4.23 | 4.16 |
| defaults | half_pair_thr3 | 1506.4 | 1507.1 | 0.471 | 0.471 | 355.5 | 360.8 | 0.111 | 0.113 | 4.24 | 4.18 |
| defaults | half_pair_thr4 | 1504.5 | 1506.5 | 0.470 | 0.471 | 352.8 | 358.1 | 0.110 | 0.112 | 4.26 | 4.21 |
| defaults | half_pair_thr5 | 1504.1 | 1506.4 | 0.470 | 0.471 | 352.8 | 358.0 | 0.110 | 0.112 | 4.26 | 4.21 |
| defaults | half_pair_thr6 | 1504.5 | 1506.5 | 0.470 | 0.471 | 352.8 | 358.1 | 0.110 | 0.112 | 4.27 | 4.21 |
| defaults | half_pair_thr7 | 1504.8 | 1506.4 | 0.470 | 0.471 | 352.8 | 358.0 | 0.110 | 0.112 | 4.27 | 4.21 |
| defaults | half_pair_thr8 | 1504.6 | 1506.4 | 0.470 | 0.471 | 352.7 | 358.0 | 0.110 | 0.112 | 4.27 | 4.21 |
| defaults | half_oct_thr1 | 1520.5 | 1520.4 | 0.475 | 0.475 | 1220.4 | 1425.5 | 0.381 | 0.445 | 1.25 | 1.07 |
| defaults | half_oct_thr2 | 1516.1 | 1516.0 | 0.474 | 0.474 | 358.0 | 364.0 | 0.112 | 0.114 | 4.24 | 4.17 |
| defaults | half_oct_thr3 | 1506.5 | 1507.0 | 0.471 | 0.471 | 355.5 | 360.8 | 0.111 | 0.113 | 4.24 | 4.18 |
| defaults | half_oct_thr4 | 1504.2 | 1505.9 | 0.470 | 0.471 | 352.8 | 358.0 | 0.110 | 0.112 | 4.26 | 4.21 |
| defaults | half_oct_thr5 | 1504.6 | 1506.0 | 0.470 | 0.471 | 352.8 | 358.1 | 0.110 | 0.112 | 4.27 | 4.21 |
| defaults | half_oct_thr6 | 1505.0 | 1506.5 | 0.470 | 0.471 | 352.7 | 358.1 | 0.110 | 0.112 | 4.27 | 4.21 |
| defaults | half_oct_thr7 | 1504.9 | 1506.5 | 0.470 | 0.471 | 352.8 | 358.1 | 0.110 | 0.112 | 4.27 | 4.21 |
| defaults | half_oct_thr8 | 1504.4 | 1506.6 | 0.470 | 0.471 | 352.6 | 358.1 | 0.110 | 0.112 | 4.27 | 4.21 |

### half_burst

| config | scenario | gabbro wr | gabbro rd | gabbro wr/peak | gabbro rd/peak | LiteDRAM wr | LiteDRAM rd | LiteDRAM wr/peak | LiteDRAM rd/peak | wr ratio | rd ratio |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | half_pair | 1520.5 | 1520.3 | 0.475 | 0.475 | 1220.8 | 1427.8 | 0.381 | 0.446 | 1.25 | 1.06 |
| defaults | half_oct | 1520.7 | 1518.6 | 0.475 | 0.475 | 1219.1 | 1425.3 | 0.381 | 0.445 | 1.25 | 1.07 |
| defaults | half_pair_sweep | 290.9 | 355.5 | 0.091 | 0.111 | 290.9 | 355.4 | 0.091 | 0.111 | 1.00 | 1.00 |
| defaults | half_oct_sweep | 290.9 | 355.5 | 0.091 | 0.111 | 290.8 | 355.4 | 0.091 | 0.111 | 1.00 | 1.00 |

### half_burst8

| config | scenario | gabbro wr | gabbro rd | gabbro wr/peak | gabbro rd/peak | LiteDRAM wr | LiteDRAM rd | LiteDRAM wr/peak | LiteDRAM rd/peak | wr ratio | rd ratio |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | half_pair | 1504.5 | 1505.9 | 0.470 | 0.471 | 352.8 | 358.1 | 0.110 | 0.112 | 4.26 | 4.21 |
| defaults | half_oct | 1504.5 | 1506.3 | 0.470 | 0.471 | 352.7 | 358.0 | 0.110 | 0.112 | 4.27 | 4.21 |
| defaults | half_pair_sweep | 1150.6 | 1360.1 | 0.360 | 0.425 | 352.8 | 358.0 | 0.110 | 0.112 | 3.26 | 3.80 |
| defaults | half_oct_sweep | 1150.8 | 1367.5 | 0.360 | 0.427 | 352.8 | 358.1 | 0.110 | 0.112 | 3.26 | 3.82 |

### half_gap

| config | scenario | gabbro wr | gabbro rd | gabbro wr/peak | gabbro rd/peak | LiteDRAM wr | LiteDRAM rd | LiteDRAM wr/peak | LiteDRAM rd/peak | wr ratio | rd ratio |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | half_pair_gap0 | 1500.4 | 1489.5 | 0.469 | 0.465 | 1220.0 | 1433.4 | 0.381 | 0.448 | 1.23 | 1.04 |
| defaults | half_pair_gap1 | 530.4 | 786.9 | 0.166 | 0.246 | 516.5 | 742.4 | 0.161 | 0.232 | 1.03 | 1.06 |
| defaults | half_pair_gap2 | 398.2 | 528.7 | 0.124 | 0.165 | 398.9 | 514.7 | 0.125 | 0.161 | 1.00 | 1.03 |
| defaults | half_pair_gap3 | 318.9 | 397.5 | 0.100 | 0.124 | 319.4 | 397.2 | 0.100 | 0.124 | 1.00 | 1.00 |
| defaults | half_pair_gap4 | 266.0 | 318.4 | 0.083 | 0.100 | 264.0 | 315.9 | 0.083 | 0.099 | 1.01 | 1.01 |
| defaults | half_pair_gap5 | 228.1 | 265.6 | 0.071 | 0.083 | 227.2 | 265.5 | 0.071 | 0.083 | 1.00 | 1.00 |
| defaults | half_pair_gap6 | 199.7 | 227.8 | 0.062 | 0.071 | 199.8 | 226.0 | 0.062 | 0.071 | 1.00 | 1.01 |
| defaults | half_pair_gap7 | 177.5 | 199.5 | 0.055 | 0.062 | 177.5 | 199.4 | 0.055 | 0.062 | 1.00 | 1.00 |

### concurrent

| config | scenario | gabbro wr | gabbro rd | gabbro wr/peak | gabbro rd/peak | LiteDRAM wr | LiteDRAM rd | LiteDRAM wr/peak | LiteDRAM rd/peak | wr ratio | rd ratio |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | incremental_bl8 | 1454.2 | 1454.2 | 0.454 | 0.454 | 548.1 | 548.1 | 0.171 | 0.171 | 2.65 | 2.65 |
| defaults | row_major_bl8 | 1498.2 | 1498.2 | 0.468 | 0.468 | 703.8 | 703.8 | 0.220 | 0.220 | 2.13 | 2.13 |
| defaults | col_major_bl8 | 843.6 | 843.6 | 0.264 | 0.264 | 545.6 | 545.6 | 0.171 | 0.171 | 1.55 | 1.55 |
| defaults | col_major_interleaved_bl8 | 1049.8 | 1049.8 | 0.328 | 0.328 | 556.5 | 556.5 | 0.174 | 0.174 | 1.89 | 1.89 |

### multigen

| config | scenario | gabbro wr | gabbro rd | gabbro wr/peak | gabbro rd/peak | LiteDRAM wr | LiteDRAM rd | LiteDRAM wr/peak | LiteDRAM rd/peak | wr ratio | rd ratio |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| defaults | incremental_bl8 | 723.3 | 1446.6 | 0.226 | 0.452 | 434.2 | 868.4 | 0.136 | 0.271 | 1.67 | 1.67 |
| defaults | row_major_bl8 | 1003.4 | 2006.9 | 0.314 | 0.627 | 525.8 | 1051.6 | 0.164 | 0.329 | 1.91 | 1.91 |
| defaults | col_major_bl8 | 583.0 | 1166.0 | 0.182 | 0.364 | 411.9 | 823.8 | 0.129 | 0.257 | 1.42 | 1.42 |
| defaults | col_major_interleaved_bl8 | 701.1 | 1402.3 | 0.219 | 0.438 | 377.2 | 754.4 | 0.118 | 0.236 | 1.86 | 1.86 |

