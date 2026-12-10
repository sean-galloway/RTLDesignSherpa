basalt TASK-006 board baseline with gabbro's PERF_* counters
(memory-controllers MC-042, 4f151edb5), Genesys2, 2026-12-09.

Built from clean worktrees of d840adf97 (the rig builds GABBRO_PERF_CNT 1;
every basalt_ab pass records gabbro's counter window as mc_perf). basalt is
unchanged from ../gabbrofix_2026-12-09/ (t5v8: 128 KB, 8 ways, 8 MSHRs,
victim 8, 3 write slots); GEOM read back as that. Each worktree sourced its
own env_python; every Vivado log names no main-tree source.

  pc  (Explore, bitstream kept here)

All four sequences pass, 30/30 A/B rows, 0 failed rows, one programming.
Counters, all 120 windows (30 rows x wr/rd1/rd2 on both sides; plus the
flush): hit + empty + conflict = RD, and on every read pass RD = 2 x the
line reads across the controller port.

Repeat of ../gabbrofix_2026-12-09/: every pass within 3% (5 passes moved
over 1%, both ways: 16k bypass wr/rd1 1.5-1.7%, 256k_d4_fixed l2 rd1 +2.8%,
256k_d16_fixed l2 rd1 -2.3%). rd2 ratios unchanged (1m d4 counter 1.277).

What the counters show (mean read-queue depth q = occupancy sum / pass
cycles; lat = gabbro's AR-to-first-R mean, cycles):

                    ratio   q l2  q byp  lat l2  lat byp  ACT l2/byp
  1m_d1 rd2         1.286   0.44   0.57   18.6    18.7     1.22
  1m_d4_counter rd2 1.277   1.77   2.28   18.9    19.0     1.07
  1m_d16_counter rd2 1.066  5.33  13.74   41.5   106.0     1.04
  1m_d4_fixed rd2   1.375   0.51   0.68   19.0    18.4     1.31
  256k_d4_counter rd1 1.833 2.07   2.27   31.8    19.0     9.05
  1m_d4_counter rd1 1.414   1.86   2.28   22.1    19.0     3.10
  256k_d16_counter rd1 1.476 5.18 13.71   57.5   105.8     4.67 (AR stall 6,581)

rd2 (clean victims, the pass TASK-006 speculates on): gabbro serves basalt's
reads exactly as fast as the bypass's (same latency, row hits within 2
points). The gap is time inside basalt, which shows up at the controller
as fewer reads in flight. That is the time an AR at the pick takes back.
rd1 (dirty victims): 3-9x the bypass's ACTs and up to 1.7x its read
latency; the write-backs interleaved with the fills close rows, and at d16
gabbro back-pressures basalt's AR. A speculative read cannot fire there
(the gate is shut while a write is outstanding).

Timing (sys 100 MHz, 0.200 ns uncertainty budget, 0 failing endpoints),
setup / hold WNS:
  AltSpreadLogic_high  +0.118 / +0.054
  Explore              +1.020 / +0.034   (the board bitstream)
  ExtraNetDelay_high   +0.813 / +0.010
Utilization (Explore): 63,188 LUT / 62,063 FF.

csv/basalt_perfcnt_2026-12-09.csv: per row, side and pass: pass cycles,
port line reads / writes, every counter, gabbro's mean read latency and the
mean read-queue depth over the pass.
