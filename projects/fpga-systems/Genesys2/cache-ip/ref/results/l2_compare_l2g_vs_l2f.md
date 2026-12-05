## basalt's observer exact on rig (a): build l2g against l2f

Build `l2g` (`build-bringup/fpga/bitstream/ref_onyxl2_l2g_2026-12-04.bit`,
ExtraTimingOpt placement, md5 79c59cfadd006672455c9d9ad9222765, sha256
07ccf41830e5b744a1fc5617829a73350384d6772cccd07eff83d607847c5fb7) replaces
the rig's MonBus drain. Board sweeps `perf_sweep_onyxl2_l2g_*_20261205T054145Z.json`.

### Why l2f lost events

Measured in sim on l2f's drain (`observer_exact_test`, r128k_we64, depth 16,
1,500 transactions a side), packets per cycle:

| Stage | Rate |
|---|---|
| Offered by the four clients (handshakes plus intake losses) | 1.71 (cache 0 0.55, cache 1 0.55, onyx 0.38, basalt 0.23) |
| Into the arbiter | 0.216 (0.054 per client) |
| Out of the arbiter, into `monbus_axil4_group_1wr` | 0.216 |
| Into the tally (3 AXI-lite beats a packet) | 0.215 |

The group and AXI-lite record path capped the whole chain at 0.216, so each
round-robin client got a quarter: 0.054. That matches the board, where
basalt's captured rate saturated near 0.05 events a cycle. Every client lost
roughly three packets in four. No single path that carries one packet a cycle
can carry 1.71, so a faster arbiter or group alone would not have been enough.

### The change

Each MonBus client now has its own tally lane: a two-deep `gaxi_skid_buffer`
feeding a `monbus_pkt_tally` that takes one packet a cycle (`ONE_PER_CYCLE`, an
overlapped read-modify-write with a one-entry forward register). The four
lanes sit behind the existing count, config-write and config-read apertures
(`monbus_tally_lanes_axil`): config writes go to every lane, a bin reads as the
saturating sum of the lanes, and the 16 first-event slots (4 per lane) read
as one list. The host interface and bin map are unchanged. Nothing is
arbitrated. A client is backpressured only while the host freezes or clears.
`L2_CNT_SEL` 16 and 17 read basalt's and onyx's lost-event counts, summed from
the rises of each observer's `mon_dropped` and cumulative since `CTRL[0]`.
These are exact up to the 8-bit saturation; beyond it they still read at
least 255, so a loss can never read as zero. There is no basalt RTL change.

Sim after the change (same cell): 1.685 packets a cycle handed over and
tallied, no cycle with a client waiting on its lane, basalt 0 losses, and
basalt bins equal its counters.

### Timing, l2g (`results/budget_l2g_2026-12-04/`)

| Placement | WNS (0.2 ns uncertainty included) | Failing endpoints | LUTs | Worst path | Worst observer-drain path |
|---|---|---|---|---|---|
| AltSpreadLogic_high | +0.398 ns | 0 | 42,443 | test memory BRAM address | +0.797 ns |
| ExtraTimingOpt | +0.398 ns | 0 | 42,443 | test memory BRAM address | (same placement as AltSpreadLogic_high) |
| Explore | +0.050 ns | 0 | 42,366 | test memory BRAM address | +1.097 ns |
| Default (added) | +0.082 ns | 0 | 42,361 | test memory BRAM address | +1.048 ns |

AltSpreadLogic_high and ExtraTimingOpt converged on the same placement
(post-place checksum 15a9d150a), so Default was built as a distinct third
point. l2f had +0.489 / +0.661 / +0.180 ns and 39,604 LUTs; the drain costs
about 2,840 LUTs. Every placement's worst path is `u_mem` (the rig's test
memory), as in l2f's Explore, and its margin is thinner now (+0.050 ns at
worst). The observer's own paths keep at least 0.8 ns.

### Board, l2g: basalt's observer against its counters

The l2f sequence: init, dfirst at lat 0 / 128, smoke, single / dual / hot at
lat 0 / 16 / 32 / 64 / 128, io. 21 steps, all rc 0. A cell is exact when all
11 classes equal basalt's counters, using this pairing: RD_HIT = rd_hit,
RD_MISS = rd_miss, WR_ALLOC = wr_alloc, WR_MERGE = wr_hit + wr_merge,
PASS = pass_rd + pass_wr, EVICT = evict_dev, FILL = mem_rd - pass_rd,
VICTIM = mem_wr - pass_wr, VICT_ERR = vict_err, MSHR_FULL = mshr_full and
VICT_FULL = vict_full. The cyc/txn column counts cells whose run cycles on
both injectors equal l2f's.

| Sweep | MEM_LAT | Cells | basalt exact (l2g) | basalt exact (l2f) | basalt drop reports | basalt lost | basalt events | onyx lost | onyx drop rpts | L1 drop rpts (core/axi/j7) | UNEXPECTED | errors | cyc/txn == l2f |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| dfirst | 0 | 5 | 5 | 0 | 0 | 0 | 127222 | 2443 | 1118 | 6697/0/10695 | 0 | 0 | 5/5 |
| dfirst | 128 | 5 | 5 | 0 | 0 | 0 | 124970 | 2443 | 1118 | 6695/0/10695 | 0 | 0 | 5/5 |
| single | 0 | 55 | 55 | 35 | 0 | 0 | 323352 | 2995 | 1069 | 13347/0/19121 | 0 | 0 | 55/55 |
| single | 16 | 55 | 55 | 35 | 0 | 0 | 322060 | 2995 | 1069 | 13347/0/19121 | 0 | 0 | 55/55 |
| single | 32 | 55 | 55 | 35 | 0 | 0 | 322060 | 2995 | 1069 | 13347/0/19121 | 0 | 0 | 55/55 |
| single | 64 | 55 | 55 | 35 | 0 | 0 | 322060 | 2995 | 1069 | 13347/0/19121 | 0 | 0 | 55/55 |
| single | 128 | 55 | 55 | 35 | 0 | 0 | 322060 | 2995 | 1069 | 13347/0/19121 | 0 | 0 | 55/55 |
| dual | 0 | 55 | 55 | 10 | 0 | 0 | 1133340 | 12460 | 5437 | 29480/0/66620 | 0 | 0 | 55/55 |
| dual | 16 | 55 | 55 | 10 | 0 | 0 | 1134008 | 12593 | 5467 | 29387/0/66784 | 0 | 0 | 55/55 |
| dual | 32 | 55 | 55 | 10 | 0 | 0 | 1133655 | 12505 | 5353 | 29197/0/66852 | 0 | 0 | 55/55 |
| dual | 64 | 55 | 55 | 10 | 0 | 0 | 1133312 | 12428 | 5338 | 29216/0/66847 | 0 | 0 | 55/55 |
| dual | 128 | 55 | 55 | 10 | 0 | 0 | 1132999 | 12537 | 5340 | 29008/0/67077 | 0 | 0 | 55/55 |
| hot | 0 | 5 | 5 | 0 | 0 | 0 | 221941 | 2762 | 1902 | 8632/0/13118 | 0 | 0 | 5/5 |
| hot | 16 | 5 | 5 | 0 | 0 | 0 | 221888 | 2762 | 1902 | 8632/0/13118 | 0 | 0 | 5/5 |
| hot | 32 | 5 | 5 | 0 | 0 | 0 | 221888 | 2762 | 1902 | 8632/0/13118 | 0 | 0 | 5/5 |
| hot | 64 | 5 | 5 | 0 | 0 | 0 | 221888 | 2762 | 1902 | 8632/0/13118 | 0 | 0 | 5/5 |
| hot | 128 | 5 | 5 | 0 | 0 | 0 | 221888 | 2762 | 1902 | 8632/0/13118 | 0 | 0 | 5/5 |
| **all** | | 585 | 585 | 225 | 0 | 0 | 8640591 | 96194 | 44026 | | 0 | 0 | 585/585 |

- basalt: 585 of 585 cells exact (l2f: 225), 0 drop reports, 0 lost events.
  The heaviest cell, dual r128k_we64 at depth 16 and lat 0, ran 0.160 basalt
  events a cycle, all of them binned.
- The observer does not move the measured path. Every cell's run cycles on
  both injectors equal l2f's, and the cycles-per-transaction ratio against
  l2f is 1.000 in every cell (section below).
- The onyx and L1 observers still lose events, but the drain is ready every
  cycle when they do (sim: zero waiting cycles on every lane). The losses come
  from bursts larger than their own intakes take:
  - onyx: 2-deep holders per class, onyx `mon_dropped` > 0 in 243 of 585 cells.
  - jet-prime: l1_monlite and jet_prime_monlite queues behind jet_prime_top's
    internal 3-client arbiter; drop reports in 391 of 585 cells.
  - Sim, FULL r128k_we64: onyx lost 1,052; cache 0 lost 904 in l1_monlite and
    4,742 in jet_prime_monlite.
  Fixing those means changing the onyx or jet-prime observer RTL, which is
  outside this change. Unlike before, onyx's losses are now counted exactly
  (`L2_CNT_SEL` 17, which equals the intake's losses event for event in sim).
- A first pass of this run had the `smoke` and `io` steps exit 2: the
  sequence runner needs `init` scheduled in the same invocation. That pass
  had 6 depth-1 lat-0 cells whose cycles differed from l2f, because the
  carried-in state was missing smoke's traffic. It was discarded and the
  whole sequence rerun with `init smoke` / `init smoke io`. The rerun is the
  data above.

## basalt on the reference rig, basalt build l2g, no-L2 build l2b (l2_compare.py --bin l2g --base-bin l2b --sel6-vs l2f)

### Criterion 4: errors and CRCs

| Sweep | MEM_LAT | SEL 4 rows | SEL 4 bad | SEL 6 rows | SEL 6 bad | CRC rows compared | CRC mismatches |
|---|---|---|---|---|---|---|---|
| dfirst | 0 | 5 | 0 | 5 | 0 | 5 | 0 |
| dfirst | 128 | 5 | 0 | 5 | 0 | 5 | 0 |
| dual | 0 | 55 | 0 | 55 | 0 | 5 | disjoint64k_we64/d1, disjoint64k_we64/d2, disjoint64k_we64/d4, disjoint64k_we64/d8, disjoint64k_we64/d16 |
| dual | 16 | 55 | 0 | 55 | 0 | 5 | disjoint64k_we64/d1, disjoint64k_we64/d2, disjoint64k_we64/d4, disjoint64k_we64/d8, disjoint64k_we64/d16 |
| dual | 32 | 55 | 0 | 55 | 0 | 5 | disjoint64k_we64/d1, disjoint64k_we64/d2, disjoint64k_we64/d4, disjoint64k_we64/d8, disjoint64k_we64/d16 |
| dual | 64 | 55 | 0 | 55 | 0 | 5 | disjoint64k_we64/d1, disjoint64k_we64/d2, disjoint64k_we64/d4, disjoint64k_we64/d8, disjoint64k_we64/d16 |
| dual | 128 | 55 | 0 | 55 | 0 | 5 | disjoint64k_we64/d1, disjoint64k_we64/d2, disjoint64k_we64/d4, disjoint64k_we64/d8, disjoint64k_we64/d16 |
| hot | 0 | 5 | 0 | 5 | 0 | 0 | 0 |
| hot | 16 | 5 | 0 | 5 | 0 | 0 | 0 |
| hot | 32 | 5 | 0 | 5 | 0 | 0 | 0 |
| hot | 64 | 5 | 0 | 5 | 0 | 0 | 0 |
| hot | 128 | 5 | 0 | 5 | 0 | 0 | 0 |
| single | 0 | 55 | 0 | 55 | 0 | 55 | 0 |
| single | 16 | 55 | 0 | 55 | 0 | 55 | 0 |
| single | 32 | 55 | 0 | 55 | 0 | 55 | 0 |
| single | 64 | 55 | 0 | 55 | 0 | 55 | 0 |
| single | 128 | 55 | 0 | 55 | 0 | 55 | 0 |

### Criterion 5, single: cycles per transaction, SEL 6 / SEL 4

| Config | Depth | lat 0 | lat 16 | lat 32 | lat 64 | lat 128 | Break-even lat |
|---|---|---|---|---|---|---|---|
| smoke4k_we64 | 1 | 0.999 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r4k_we0 | 1 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r4k_we255 | 1 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r1k_we64 | 1 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r64b_we64 | 1 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r16k_we64 | 1 | 1.008 | 0.981 | 0.954 | 0.904 | 0.818 | 5 |
| r64k_we64 | 1 | 1.160 | 0.725 | 0.517 | 0.329 | 0.191 | 6 |
| r64k_we255 | 1 | 1.159 | 0.726 | 0.519 | 0.331 | 0.192 | 6 |
| r128k_we64 | 1 | 1.204 | 0.711 | 0.500 | 0.314 | 0.180 | 7 |
| disjoint64k_we64 | 1 | 1.161 | 0.724 | 0.517 | 0.329 | 0.190 | 6 |
| smoke4k_we64_repeat | 1 | 1.003 | 0.993 | 0.983 | 0.964 | 0.929 | 4 |
| smoke4k_we64 | 2 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r4k_we0 | 2 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r4k_we255 | 2 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r1k_we64 | 2 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r64b_we64 | 2 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r16k_we64 | 2 | 1.011 | 0.972 | 0.934 | 0.866 | 0.757 | 4 |
| r64k_we64 | 2 | 1.161 | 0.740 | 0.532 | 0.340 | 0.198 | 6 |
| r64k_we255 | 2 | 1.153 | 0.842 | 0.606 | 0.388 | 0.226 | 8 |
| r128k_we64 | 2 | 1.179 | 0.745 | 0.528 | 0.334 | 0.192 | 7 |
| disjoint64k_we64 | 2 | 1.162 | 0.740 | 0.532 | 0.340 | 0.198 | 6 |
| smoke4k_we64_repeat | 2 | 1.004 | 0.991 | 0.979 | 0.955 | 0.910 | 5 |
| smoke4k_we64 | 4 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r4k_we0 | 4 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r4k_we255 | 4 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r1k_we64 | 4 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r64b_we64 | 4 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r16k_we64 | 4 | 1.013 | 0.968 | 0.922 | 0.844 | 0.721 | 5 |
| r64k_we64 | 4 | 1.099 | 0.810 | 0.602 | 0.394 | 0.232 | 5 |
| r64k_we255 | 4 | 1.132 | 1.000 | 0.832 | 0.562 | 0.334 | 16 |
| r128k_we64 | 4 | 1.083 | 0.897 | 0.686 | 0.444 | 0.259 | 7 |
| disjoint64k_we64 | 4 | 1.098 | 0.811 | 0.603 | 0.394 | 0.233 | 5 |
| smoke4k_we64_repeat | 4 | 1.003 | 0.991 | 0.978 | 0.952 | 0.904 | 4 |
| smoke4k_we64 | 8 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r4k_we0 | 8 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r4k_we255 | 8 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r1k_we64 | 8 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r64b_we64 | 8 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r16k_we64 | 8 | 1.009 | 0.977 | 0.944 | 0.883 | 0.781 | 4 |
| r64k_we64 | 8 | 1.060 | 0.903 | 0.766 | 0.549 | 0.334 | 6 |
| r64k_we255 | 8 | 1.118 | 1.092 | 1.035 | 0.861 | 0.550 | 38 |
| r128k_we64 | 8 | 1.052 | 0.953 | 0.858 | 0.700 | 0.437 | 8 |
| disjoint64k_we64 | 8 | 1.058 | 0.903 | 0.766 | 0.551 | 0.335 | 6 |
| smoke4k_we64_repeat | 8 | 1.002 | 0.994 | 0.984 | 0.963 | 0.925 | 5 |
| smoke4k_we64 | 16 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r4k_we0 | 16 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r4k_we255 | 16 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r1k_we64 | 16 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r64b_we64 | 16 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | <= 0 |
| r16k_we64 | 16 | 1.007 | 0.978 | 0.948 | 0.892 | 0.797 | 4 |
| r64k_we64 | 16 | 1.054 | 0.926 | 0.814 | 0.628 | 0.387 | 7 |
| r64k_we255 | 16 | 1.116 | 1.104 | 1.076 | 0.963 | 0.660 | 54 |
| r128k_we64 | 16 | 1.053 | 0.956 | 0.874 | 0.769 | 0.496 | 9 |
| disjoint64k_we64 | 16 | 1.053 | 0.926 | 0.815 | 0.631 | 0.389 | 7 |
| smoke4k_we64_repeat | 16 | 1.002 | 0.994 | 0.986 | 0.970 | 0.938 | 4 |

### Criterion 5, single: basalt hit rate and memory traffic, depth 1

| Config | MEM_LAT | L2 read hit % | mem rd SEL 4 | mem rd SEL 6 | mem wr SEL 4 | mem wr SEL 6 | cycles added per onyx txn |
|---|---|---|---|---|---|---|---|
| smoke4k_we64 | 0 | 100.0 | 16 | 0 | 16 | 0 | -3.2 |
| r4k_we0 | 0 | - | 0 | 0 | 0 | 0 | - |
| r4k_we255 | 0 | - | 0 | 0 | 0 | 0 | +0.0 |
| r1k_we64 | 0 | - | 0 | 0 | 0 | 0 | - |
| r64b_we64 | 0 | - | 0 | 0 | 0 | 0 | - |
| r16k_we64 | 0 | 100.0 | 119 | 0 | 22 | 0 | +4.0 |
| r64k_we64 | 0 | 100.0 | 10104 | 0 | 2472 | 0 | +4.0 |
| r64k_we255 | 0 | 100.0 | 10093 | 0 | 9823 | 0 | +3.9 |
| r128k_we64 | 0 | 93.2 | 14988 | 1024 | 4059 | 256 | +4.7 |
| disjoint64k_we64 | 0 | 100.0 | 10193 | 0 | 2476 | 0 | +4.0 |
| smoke4k_we64_repeat | 0 | 100.0 | 38 | 0 | 9 | 0 | +4.0 |
| smoke4k_we64 | 16 | - | 0 | 0 | 0 | 0 | - |
| r4k_we0 | 16 | - | 0 | 0 | 0 | 0 | - |
| r4k_we255 | 16 | - | 0 | 0 | 0 | 0 | +0.0 |
| r1k_we64 | 16 | - | 0 | 0 | 0 | 0 | - |
| r64b_we64 | 16 | - | 0 | 0 | 0 | 0 | - |
| r16k_we64 | 16 | 100.0 | 113 | 0 | 32 | 0 | -11.0 |
| r64k_we64 | 16 | 100.0 | 10094 | 0 | 2494 | 0 | -11.0 |
| r64k_we255 | 16 | 100.0 | 10093 | 0 | 9823 | 0 | -10.8 |
| r128k_we64 | 16 | 100.0 | 14988 | 0 | 4059 | 0 | -11.0 |
| disjoint64k_we64 | 16 | 100.0 | 10193 | 0 | 2476 | 0 | -11.0 |
| smoke4k_we64_repeat | 16 | 100.0 | 38 | 0 | 9 | 0 | -11.0 |
| smoke4k_we64 | 32 | - | 0 | 0 | 0 | 0 | - |
| r4k_we0 | 32 | - | 0 | 0 | 0 | 0 | - |
| r4k_we255 | 32 | - | 0 | 0 | 0 | 0 | +0.0 |
| r1k_we64 | 32 | - | 0 | 0 | 0 | 0 | - |
| r64b_we64 | 32 | - | 0 | 0 | 0 | 0 | - |
| r16k_we64 | 32 | 100.0 | 113 | 0 | 32 | 0 | -27.0 |
| r64k_we64 | 32 | 100.0 | 10094 | 0 | 2494 | 0 | -27.0 |
| r64k_we255 | 32 | 100.0 | 10093 | 0 | 9823 | 0 | -26.6 |
| r128k_we64 | 32 | 100.0 | 14988 | 0 | 4059 | 0 | -27.0 |
| disjoint64k_we64 | 32 | 100.0 | 10193 | 0 | 2476 | 0 | -27.0 |
| smoke4k_we64_repeat | 32 | 100.0 | 38 | 0 | 9 | 0 | -27.0 |
| smoke4k_we64 | 64 | - | 0 | 0 | 0 | 0 | - |
| r4k_we0 | 64 | - | 0 | 0 | 0 | 0 | - |
| r4k_we255 | 64 | - | 0 | 0 | 0 | 0 | +0.0 |
| r1k_we64 | 64 | - | 0 | 0 | 0 | 0 | - |
| r64b_we64 | 64 | - | 0 | 0 | 0 | 0 | - |
| r16k_we64 | 64 | 100.0 | 113 | 0 | 32 | 0 | -59.0 |
| r64k_we64 | 64 | 100.0 | 10094 | 0 | 2494 | 0 | -59.0 |
| r64k_we255 | 64 | 100.0 | 10093 | 0 | 9823 | 0 | -58.0 |
| r128k_we64 | 64 | 100.0 | 14988 | 0 | 4059 | 0 | -59.0 |
| disjoint64k_we64 | 64 | 100.0 | 10193 | 0 | 2476 | 0 | -59.0 |
| smoke4k_we64_repeat | 64 | 100.0 | 38 | 0 | 9 | 0 | -59.0 |
| smoke4k_we64 | 128 | - | 0 | 0 | 0 | 0 | - |
| r4k_we0 | 128 | - | 0 | 0 | 0 | 0 | - |
| r4k_we255 | 128 | - | 0 | 0 | 0 | 0 | +0.0 |
| r1k_we64 | 128 | - | 0 | 0 | 0 | 0 | - |
| r64b_we64 | 128 | - | 0 | 0 | 0 | 0 | - |
| r16k_we64 | 128 | 100.0 | 113 | 0 | 32 | 0 | -123.0 |
| r64k_we64 | 128 | 100.0 | 10094 | 0 | 2494 | 0 | -123.0 |
| r64k_we255 | 128 | 100.0 | 10093 | 0 | 9823 | 0 | -121.0 |
| r128k_we64 | 128 | 100.0 | 14988 | 0 | 4059 | 0 | -123.0 |
| disjoint64k_we64 | 128 | 100.0 | 10193 | 0 | 2476 | 0 | -123.0 |
| smoke4k_we64_repeat | 128 | 100.0 | 38 | 0 | 9 | 0 | -123.0 |

### Criterion 5, dual: cycles per transaction, SEL 6 / SEL 4

| Config | Depth | lat 0 | lat 16 | lat 32 | lat 64 | lat 128 | Break-even lat |
|---|---|---|---|---|---|---|---|
| smoke4k_we64 | 1 | 0.999 | 0.991 | 0.981 | 0.936 | 0.855 | <= 0 |
| r4k_we0 | 1 | 1.000 | 1.000 | 1.000 | 0.999 | 0.999 | <= 0 |
| r4k_we255 | 1 | 0.998 | 0.999 | 0.988 | 0.978 | 0.944 | <= 0 |
| r1k_we64 | 1 | 1.004 | 1.006 | 0.980 | 0.883 | 0.690 | 20 |
| r64b_we64 | 1 | 1.025 | 0.939 | 0.746 | 0.591 | 0.481 | 5 |
| r16k_we64 | 1 | 0.997 | 0.984 | 0.971 | 0.938 | 0.863 | <= 0 |
| r64k_we64 | 1 | 1.106 | 0.774 | 0.579 | 0.384 | 0.229 | 5 |
| r64k_we255 | 1 | 1.042 | 0.885 | 0.744 | 0.565 | 0.378 | 4 |
| r128k_we64 | 1 | 1.147 | 0.760 | 0.559 | 0.370 | 0.230 | 6 |
| disjoint64k_we64 | 1 | 1.190 | 0.804 | 0.605 | 0.421 | 0.285 | 8 |
| smoke4k_we64_repeat | 1 | 1.001 | 0.998 | 0.978 | 0.948 | 0.845 | 5 |
| smoke4k_we64 | 2 | 1.010 | 1.003 | 0.984 | 0.955 | 0.816 | 19 |
| r4k_we0 | 2 | 0.997 | 0.998 | 0.998 | 0.997 | 0.997 | <= 0 |
| r4k_we255 | 2 | 1.081 | 1.099 | 1.080 | 1.049 | 0.964 | 101 |
| r1k_we64 | 2 | 0.993 | 1.014 | 1.025 | 0.884 | 0.649 | <= 0 |
| r64b_we64 | 2 | 1.056 | 0.912 | 0.769 | 0.655 | 0.543 | 6 |
| r16k_we64 | 2 | 0.997 | 0.987 | 0.975 | 0.926 | 0.835 | <= 0 |
| r64k_we64 | 2 | 1.055 | 0.830 | 0.633 | 0.423 | 0.253 | 4 |
| r64k_we255 | 2 | 1.158 | 1.134 | 1.017 | 0.785 | 0.520 | 34 |
| r128k_we64 | 2 | 1.067 | 0.861 | 0.648 | 0.436 | 0.274 | 5 |
| disjoint64k_we64 | 2 | 1.109 | 0.852 | 0.650 | 0.452 | 0.302 | 7 |
| smoke4k_we64_repeat | 2 | 1.005 | 1.000 | 0.982 | 0.930 | 0.795 | 15 |
| smoke4k_we64 | 4 | 1.008 | 1.013 | 1.004 | 0.944 | 0.811 | 34 |
| r4k_we0 | 4 | 1.003 | 1.001 | 1.000 | 1.001 | 1.000 | 32 |
| r4k_we255 | 4 | 1.016 | 1.009 | 1.022 | 0.996 | 0.949 | 59 |
| r1k_we64 | 4 | 0.984 | 1.001 | 1.023 | 0.864 | 0.571 | <= 0 |
| r64b_we64 | 4 | 1.064 | 0.901 | 0.775 | 0.713 | 0.610 | 6 |
| r16k_we64 | 4 | 1.014 | 1.008 | 0.997 | 0.955 | 0.859 | 28 |
| r64k_we64 | 4 | 1.026 | 0.947 | 0.797 | 0.564 | 0.343 | 5 |
| r64k_we255 | 4 | 1.163 | 1.162 | 1.152 | 1.070 | 0.749 | 78 |
| r128k_we64 | 4 | 1.031 | 0.997 | 0.890 | 0.658 | 0.418 | 15 |
| disjoint64k_we64 | 4 | 1.037 | 0.943 | 0.788 | 0.567 | 0.373 | 6 |
| smoke4k_we64_repeat | 4 | 1.005 | 1.000 | 0.993 | 0.936 | 0.789 | 17 |
| smoke4k_we64 | 8 | 1.000 | 1.004 | 0.994 | 0.951 | 0.784 | 22 |
| r4k_we0 | 8 | 1.000 | 1.000 | 1.002 | 1.001 | 1.000 | <= 0 |
| r4k_we255 | 8 | 0.874 | 0.874 | 0.879 | 0.868 | 0.820 | <= 0 |
| r1k_we64 | 8 | 0.983 | 0.978 | 1.030 | 0.859 | 0.557 | <= 0 |
| r64b_we64 | 8 | 1.065 | 0.899 | 0.785 | 0.687 | 0.610 | 6 |
| r16k_we64 | 8 | 1.024 | 1.021 | 1.019 | 0.983 | 0.906 | 49 |
| r64k_we64 | 8 | 1.008 | 0.993 | 0.956 | 0.799 | 0.529 | 9 |
| r64k_we255 | 8 | 1.166 | 1.169 | 1.165 | 1.159 | 1.057 | > 128 |
| r128k_we64 | 8 | 1.019 | 1.024 | 1.004 | 0.923 | 0.675 | 34 |
| disjoint64k_we64 | 8 | 1.009 | 0.999 | 0.944 | 0.782 | 0.543 | 15 |
| smoke4k_we64_repeat | 8 | 1.014 | 1.027 | 1.014 | 0.961 | 0.792 | 40 |
| smoke4k_we64 | 16 | 1.016 | 1.017 | 1.008 | 0.969 | 0.794 | 39 |
| r4k_we0 | 16 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | > 128 |
| r4k_we255 | 16 | 0.860 | 0.849 | 0.866 | 0.861 | 0.795 | <= 0 |
| r1k_we64 | 16 | 1.011 | 1.007 | 1.035 | 0.884 | 0.593 | 39 |
| r64b_we64 | 16 | 1.067 | 0.901 | 0.780 | 0.687 | 0.605 | 6 |
| r16k_we64 | 16 | 1.028 | 1.026 | 1.035 | 1.000 | 0.920 | 64 |
| r64k_we64 | 16 | 1.010 | 1.004 | 0.986 | 0.878 | 0.620 | 20 |
| r64k_we255 | 16 | 1.160 | 1.165 | 1.168 | 1.161 | 1.122 | > 128 |
| r128k_we64 | 16 | 1.017 | 1.018 | 1.010 | 0.971 | 0.765 | 40 |
| disjoint64k_we64 | 16 | 1.009 | 1.007 | 0.973 | 0.860 | 0.620 | 19 |
| smoke4k_we64_repeat | 16 | 1.007 | 1.007 | 1.009 | 0.963 | 0.796 | 38 |

### Criterion 5, dual: basalt hit rate and memory traffic, depth 1

| Config | MEM_LAT | L2 read hit % | mem rd SEL 4 | mem rd SEL 6 | mem wr SEL 4 | mem wr SEL 6 | cycles added per onyx txn |
|---|---|---|---|---|---|---|---|
| smoke4k_we64 | 0 | 100.0 | 5182 | 0 | 5182 | 0 | -0.1 |
| r4k_we0 | 0 | 100.0 | 16 | 0 | 16 | 0 | +0.0 |
| r4k_we255 | 0 | 100.0 | 20425 | 0 | 20425 | 0 | -0.1 |
| r1k_we64 | 0 | 100.0 | 5695 | 0 | 5695 | 0 | +0.1 |
| r64b_we64 | 0 | 100.0 | 6709 | 0 | 6148 | 0 | +1.2 |
| r16k_we64 | 0 | 100.0 | 5397 | 0 | 5232 | 64 | -0.5 |
| r64k_we64 | 0 | 100.0 | 21773 | 0 | 6412 | 0 | +2.9 |
| r64k_we255 | 0 | 100.0 | 25882 | 0 | 25521 | 0 | +1.3 |
| r128k_we64 | 0 | 99.7 | 30395 | 97 | 8363 | 97 | +3.6 |
| disjoint64k_we64 | 0 | 93.6 | 20360 | 1303 | 4954 | 567 | +4.7 |
| smoke4k_we64_repeat | 0 | 100.0 | 5237 | 0 | 5272 | 0 | +0.1 |
| smoke4k_we64 | 16 | 100.0 | 5229 | 0 | 5229 | 0 | -0.5 |
| r4k_we0 | 16 | 100.0 | 16 | 0 | 16 | 0 | -1.4 |
| r4k_we255 | 16 | 100.0 | 20428 | 0 | 20428 | 0 | -0.0 |
| r1k_we64 | 16 | 100.0 | 5692 | 0 | 5692 | 0 | +0.2 |
| r64b_we64 | 16 | 100.0 | 6522 | 0 | 5736 | 0 | -3.2 |
| r16k_we64 | 16 | 100.0 | 5308 | 0 | 5142 | 0 | -0.8 |
| r64k_we64 | 16 | 100.0 | 21712 | 0 | 6355 | 0 | -8.9 |
| r64k_we255 | 16 | 100.0 | 25872 | 0 | 25503 | 0 | -4.3 |
| r128k_we64 | 16 | 96.6 | 30390 | 1024 | 8348 | 256 | -9.1 |
| disjoint64k_we64 | 16 | 93.8 | 20360 | 1254 | 4955 | 516 | -8.9 |
| smoke4k_we64_repeat | 16 | 100.0 | 5225 | 0 | 5260 | 0 | -0.0 |
| smoke4k_we64 | 32 | 100.0 | 5222 | 0 | 5222 | 0 | -1.1 |
| r4k_we0 | 32 | 100.0 | 16 | 0 | 16 | 0 | -0.8 |
| r4k_we255 | 32 | 100.0 | 20453 | 0 | 20453 | 0 | -0.4 |
| r1k_we64 | 32 | 100.0 | 5484 | 0 | 5484 | 0 | -1.4 |
| r64b_we64 | 32 | 100.0 | 5932 | 0 | 4685 | 0 | -18.6 |
| r16k_we64 | 32 | 100.0 | 5232 | 0 | 5066 | 0 | -1.4 |
| r64k_we64 | 32 | 100.0 | 21758 | 0 | 6398 | 0 | -22.1 |
| r64k_we255 | 32 | 100.0 | 25818 | 0 | 25459 | 0 | -11.1 |
| r128k_we64 | 32 | 96.6 | 30395 | 1024 | 8342 | 256 | -23.2 |
| disjoint64k_we64 | 32 | 94.0 | 20360 | 1221 | 4955 | 483 | -23.8 |
| smoke4k_we64_repeat | 32 | 100.0 | 5261 | 0 | 5296 | 0 | -1.3 |
| smoke4k_we64 | 64 | 100.0 | 5198 | 0 | 5198 | 0 | -3.8 |
| r4k_we0 | 64 | 100.0 | 16 | 0 | 16 | 0 | -1.4 |
| r4k_we255 | 64 | 100.0 | 20336 | 0 | 20336 | 0 | -0.8 |
| r1k_we64 | 64 | 100.0 | 5090 | 0 | 5090 | 0 | -8.5 |
| r64b_we64 | 64 | 100.0 | 4975 | 0 | 3782 | 0 | -45.5 |
| r16k_we64 | 64 | 100.0 | 5213 | 0 | 5047 | 0 | -3.5 |
| r64k_we64 | 64 | 100.0 | 21755 | 0 | 6397 | 0 | -48.7 |
| r64k_we255 | 64 | 100.0 | 25807 | 0 | 25444 | 0 | -25.0 |
| r128k_we64 | 64 | 96.6 | 30405 | 1024 | 8352 | 256 | -51.7 |
| disjoint64k_we64 | 64 | 94.2 | 20358 | 1179 | 4951 | 436 | -54.0 |
| smoke4k_we64_repeat | 64 | 100.0 | 5081 | 0 | 5116 | 0 | -3.0 |
| smoke4k_we64 | 128 | 100.0 | 4966 | 0 | 4966 | 0 | -9.9 |
| r4k_we0 | 128 | 100.0 | 16 | 0 | 16 | 0 | -1.4 |
| r4k_we255 | 128 | 100.0 | 19667 | 0 | 19667 | 0 | -2.2 |
| r1k_we64 | 128 | 100.0 | 4550 | 0 | 4550 | 0 | -32.2 |
| r64b_we64 | 128 | 100.0 | 3669 | 0 | 2783 | 0 | -95.4 |
| r16k_we64 | 128 | 100.0 | 5202 | 0 | 5036 | 0 | -8.9 |
| r64k_we64 | 128 | 100.0 | 21754 | 0 | 6394 | 0 | -102.4 |
| r64k_we255 | 128 | 100.0 | 25936 | 0 | 25565 | 0 | -53.9 |
| r128k_we64 | 128 | 96.6 | 30410 | 1024 | 8367 | 256 | -108.9 |
| disjoint64k_we64 | 128 | 94.5 | 20357 | 1122 | 4949 | 376 | -114.8 |
| smoke4k_we64_repeat | 128 | 100.0 | 4850 | 0 | 4885 | 0 | -10.8 |

### Criterion 5, hot: cycles per transaction, SEL 6 / SEL 4

| Config | Depth | lat 0 | lat 16 | lat 32 | lat 64 | lat 128 | Break-even lat |
|---|---|---|---|---|---|---|---|
| hot16_we179 | 1 | 1.052 | 0.878 | 0.721 | 0.517 | 0.323 | 5 |
| hot16_we179 | 2 | 1.075 | 0.988 | 0.822 | 0.580 | 0.358 | 14 |
| hot16_we179 | 4 | 1.123 | 1.097 | 0.997 | 0.745 | 0.460 | 32 |
| hot16_we179 | 8 | 1.123 | 1.126 | 1.083 | 0.887 | 0.569 | 45 |
| hot16_we179 | 16 | 1.128 | 1.125 | 1.092 | 0.924 | 0.593 | 50 |

### Criterion 5, hot: basalt hit rate and memory traffic, depth 1

| Config | MEM_LAT | L2 read hit % | mem rd SEL 4 | mem rd SEL 6 | mem wr SEL 4 | mem wr SEL 6 | cycles added per onyx txn |
|---|---|---|---|---|---|---|---|
| hot16_we179 | 0 | 100.0 | 25181 | 0 | 20902 | 0 | +1.6 |
| hot16_we179 | 16 | 100.0 | 25016 | 0 | 20505 | 0 | -4.3 |
| hot16_we179 | 32 | 100.0 | 24948 | 0 | 20378 | 0 | -12.5 |
| hot16_we179 | 64 | 100.0 | 24948 | 0 | 20284 | 0 | -30.2 |
| hot16_we179 | 128 | 100.0 | 24803 | 0 | 20081 | 0 | -67.7 |

### basalt l2g / basalt l2f: SEL 6 cycles per transaction

| Sweep | MEM_LAT | Depth | Cells | Min | Median | Max | Median, cells that moved |
|---|---|---|---|---|---|---|---|
| dfirst | 0 | 1 | 1 | 1.000 | 1.000 | 1.000 | - |
| dfirst | 0 | 2 | 1 | 1.000 | 1.000 | 1.000 | - |
| dfirst | 0 | 4 | 1 | 1.000 | 1.000 | 1.000 | - |
| dfirst | 0 | 8 | 1 | 1.000 | 1.000 | 1.000 | - |
| dfirst | 0 | 16 | 1 | 1.000 | 1.000 | 1.000 | - |
| dfirst | 128 | 1 | 1 | 1.000 | 1.000 | 1.000 | - |
| dfirst | 128 | 2 | 1 | 1.000 | 1.000 | 1.000 | - |
| dfirst | 128 | 4 | 1 | 1.000 | 1.000 | 1.000 | - |
| dfirst | 128 | 8 | 1 | 1.000 | 1.000 | 1.000 | - |
| dfirst | 128 | 16 | 1 | 1.000 | 1.000 | 1.000 | - |
| dual | 0 | 1 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 0 | 2 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 0 | 4 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 0 | 8 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 0 | 16 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 16 | 1 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 16 | 2 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 16 | 4 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 16 | 8 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 16 | 16 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 32 | 1 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 32 | 2 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 32 | 4 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 32 | 8 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 32 | 16 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 64 | 1 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 64 | 2 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 64 | 4 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 64 | 8 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 64 | 16 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 128 | 1 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 128 | 2 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 128 | 4 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 128 | 8 | 11 | 1.000 | 1.000 | 1.000 | - |
| dual | 128 | 16 | 11 | 1.000 | 1.000 | 1.000 | - |
| hot | 0 | 1 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 0 | 2 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 0 | 4 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 0 | 8 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 0 | 16 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 16 | 1 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 16 | 2 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 16 | 4 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 16 | 8 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 16 | 16 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 32 | 1 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 32 | 2 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 32 | 4 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 32 | 8 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 32 | 16 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 64 | 1 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 64 | 2 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 64 | 4 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 64 | 8 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 64 | 16 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 128 | 1 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 128 | 2 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 128 | 4 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 128 | 8 | 1 | 1.000 | 1.000 | 1.000 | - |
| hot | 128 | 16 | 1 | 1.000 | 1.000 | 1.000 | - |
| single | 0 | 1 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 0 | 2 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 0 | 4 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 0 | 8 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 0 | 16 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 16 | 1 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 16 | 2 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 16 | 4 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 16 | 8 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 16 | 16 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 32 | 1 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 32 | 2 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 32 | 4 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 32 | 8 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 32 | 16 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 64 | 1 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 64 | 2 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 64 | 4 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 64 | 8 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 64 | 16 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 128 | 1 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 128 | 2 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 128 | 4 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 128 | 8 | 11 | 1.000 | 1.000 | 1.000 | - |
| single | 128 | 16 | 11 | 1.000 | 1.000 | 1.000 | - |

