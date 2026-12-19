basalt TASK-002: the larger-cache builds on the Genesys2 (gabbro DDR3,
100 MHz), 2026-12-18. The Micro Architect chose the two geometries:
256 KB / 8 ways, and the PRD maximum, 512 KB / 16 ways.

Bitstreams: RTL at 6cdb4d8d3 (the basalt RTL is that of bc50dcd7f).
Each was built from a clean worktree with BASALT_CACHE_KB / BASALT_WAYS
set; the rest is the shipped t5v8 configuration (MSHR 8, victim 8, 3 write
slots, SPEC_EN 1, GABBRO_PERF_CNT 1, Explore placement). The baseline is the
issue001t 128 KB / 8 bitstream, which has the same RTL. sha256 values are in
bitstreams.sha256; the .bit files are not committed.

Timing and cost (routed; the reports carry the 0.267 ns clock uncertainty;
reports_k256w8/, reports_k512w16/, and ../issue001t_2026-12-18/reports for
the baseline):

  build          WNS      WHS     basalt LUT / FF    BRAM tiles (rig)  worst path
  128 KB / 8    +0.705   +0.040    9,996 / 6,348      76 of 445        r_ws_st -> r_rs_st, 15 levels
  256 KB / 8    +0.821   +0.047   10,342 / 6,621     140 of 445        r_ws_wt -> r_m_line CE, 19 levels
  512 KB / 16   +0.652   +0.038   11,562 / 6,813     272 of 445        r_lk_line -> LRU rank LUTRAM, 10 levels (88% route)

Sim first (FULL from clean, 0 reruns): the basalt component suite 444
passed. That is 412 plus 32 new cells: test_basalt_top at 256/8 and 512/16
(FUNC at the board configuration, FULL x MSHR x victim x policy) and
test_basalt_parity mix_100k at both. The Genesys2 rig cosim passed 9 cells,
including the new test_basalt_gabbro_geom[k256w8, k512w16] built with the
bitstreams' defines: a region that fits rereads with 0 controller reads, and
the flush evicts the whole cache (4096 / 8192 lines).

Board (one board_lock session, logs/board_summary.txt): base, k256w8,
k512w16, base again. Each ran basalt_regs, init, write_read and basalt_ab
over regions 16k, 64k, 128k, 256k, 512k, 1m and 2m (512k and 2m are new
run_basalt_ab regions), read depths 1, 4 and 16, and both ID modes: 42 rows
a run. Every sequence passed on all four runs: 0 failed rows, 0 mismatched or
stray beats. The client's GEOM register reported each build's geometry.

Reproducibility: base and base2 are cycle-identical on every pass that
basalt serves alone (a fitting region's basalt rd2, and its write pass).
Every pass that reaches DRAM moves a little (largest whole-sequence change
0.27%): the refresh phase against the pass start (handbook
dv/measure-over-the-window.md).

basalt / bypass time (lower is better), rd2 and the whole sequence
(wr + rd1 + rd2), at 128 / 256 / 512 KB:

                     rd2  128    256    512 |  seq  128    256    512
  16k_d1_counter       0.607  0.607  0.604 |       0.687  0.686  0.686
  16k_d4_counter       0.892  0.910  0.904 |       0.912  0.916  0.921
  16k_d16_counter      0.992  0.992  0.992 |       0.994  0.995  0.995
  64k_d1_counter       0.606  0.606  0.606 |       0.686  0.686  0.686
  64k_d4_counter       0.895  0.899  0.896 |       0.913  0.915  0.913
  64k_d16_counter      0.998  0.998  0.998 |       0.999  0.998  0.999
  128k_d1_counter      0.606  0.606  0.606 |       0.686  0.686  0.686
  128k_d4_counter      0.897  0.896  0.898 |       0.914  0.913  0.914
  128k_d16_counter     0.998  0.999  0.999 |       0.999  0.999  0.999
  256k_d1_counter      1.219  0.606  0.606 |       1.139  0.686  0.686
  256k_d4_counter      1.229  0.898  0.897 |       1.211  0.914  0.914
  256k_d16_counter     1.052  1.000  1.000 |       1.068  1.000  1.000
  512k_d1_counter      1.218  1.219  0.606 |       1.135  1.139  0.686
  512k_d4_counter      1.228  1.227  0.898 |       1.177  1.211  0.914
  512k_d16_counter     1.044  1.045  1.000 |       1.048  1.062  1.000
  1m_d1_counter        1.219  1.219  1.219 |       1.133  1.135  1.139
  1m_d4_counter        1.228  1.227  1.228 |       1.160  1.177  1.211
  1m_d16_counter       1.045  1.045  1.044 |       1.042  1.049  1.061
  2m_d1_counter        1.219  1.219  1.219 |       1.132  1.133  1.135
  2m_d4_counter        1.228  1.228  1.228 |       1.151  1.160  1.177
  2m_d16_counter       1.045  1.047  1.045 |       1.040  1.043  1.049
  16k_d1_fixed         0.607  0.606  0.607 |       0.687  0.685  0.686
  16k_d4_fixed         0.528  0.530  0.528 |       0.584  0.583  0.583
  16k_d16_fixed        0.531  0.529  0.528 |       0.589  0.587  0.587
  64k_d1_fixed         0.606  0.606  0.606 |       0.686  0.686  0.685
  64k_d4_fixed         0.529  0.529  0.529 |       0.584  0.584  0.584
  64k_d16_fixed        0.529  0.529  0.529 |       0.587  0.587  0.587
  128k_d1_fixed        0.606  0.606  0.606 |       0.686  0.686  0.686
  128k_d4_fixed        0.529  0.529  0.529 |       0.583  0.583  0.583
  128k_d16_fixed       0.529  0.529  0.529 |       0.587  0.587  0.587
  256k_d1_fixed        1.218  0.606  0.606 |       1.139  0.686  0.686
  256k_d4_fixed        1.294  0.529  0.529 |       1.268  0.583  0.583
  256k_d16_fixed       1.294  0.529  0.529 |       1.277  0.587  0.587
  512k_d1_fixed        1.218  1.218  0.606 |       1.135  1.139  0.686
  512k_d4_fixed        1.294  1.294  0.529 |       1.260  1.269  0.583
  512k_d16_fixed       1.294  1.294  0.529 |       1.268  1.277  0.587
  1m_d1_fixed          1.219  1.219  1.219 |       1.133  1.135  1.139
  1m_d4_fixed          1.294  1.294  1.294 |       1.256  1.260  1.268
  1m_d16_fixed         1.294  1.294  1.294 |       1.264  1.268  1.277
  2m_d1_fixed          1.219  1.219  1.219 |       1.132  1.133  1.135
  2m_d4_fixed          1.294  1.294  1.294 |       1.254  1.256  1.260
  2m_d16_fixed         1.294  1.294  1.294 |       1.262  1.264  1.268

Reading:
- A region that fits gives the same ratio at every geometry: 0.61 at depth
  1, about 0.90 at depth 4, 0.99-1.00 at depth 16 (counter IDs), and 0.53
  with a fixed ID (gabbro's bypass serves one ID's reads in series). Each
  larger cache moves the next region from over capacity to fitting: 256k
  goes from 1.22 / 1.23 / 1.05 (counter, depth 1/4/16) to the fitting
  ratios at 256 KB, and 512k does so at 512 KB.
- Over capacity, rd2 is the same at every geometry (1.22 depth 1, 1.23
  depth 4, 1.04-1.05 depth 16; 1.29 with a fixed ID), so a larger cache does
  not cost its misses anything.
- The whole sequence over capacity gets a few percent worse with a larger
  cache (1m d4 counter 1.16 / 1.18 / 1.21), all in rd1. The write pass leaves
  a cache-full of dirty lines (2048 / 4096 / 8192), and rd1 writes them back
  between its fills: about 3.7 cycles a write-back more than in the write
  pass. That is TASK-007's interleaved write-back cost, scaled by the cache
  size, not a new effect.

Files:
  basalt_ab_geom_{base,k256w8,k512w16,base2}_*.json   the four runs
  csv/basalt_geom_2026-12-18.csv   every row and pass, both sides, gabbro PERF
  logs/   programming, sequence output, board summary, build summary
