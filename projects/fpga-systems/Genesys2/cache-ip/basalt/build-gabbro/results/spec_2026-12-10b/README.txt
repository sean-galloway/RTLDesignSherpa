basalt TASK-006 step 3, the victim filter (ca6ca172e): the speculative
memory AR with mode 1 holding off while a recent miss needed a victim job,
SPEC_EN 1, Genesys2, 2026-12-10.

Built from clean worktrees of ca6ca172e with BASALT_SPEC_EN=1 (t5v8: 128 KB,
8 ways, 8 MSHRs, victim 8, 3 write slots; GEOM read back with spec_en 1).
GABBRO_PERF_CNT 1. Each worktree sourced its own env_python; no Vivado log
names a main-tree source.

  basalt_gabbro_spec_2026-12-10b.bit  (Explore; sha256 in bitstreams.sha256)

The design is ../spec_2026-12-10/'s (5144a61de: adopt always; skip the
early burst and reissue with a victim job; a registered owner vector) plus
one predictor change. cfg_spec_mode is now:
  0 off
  1 predicted: a miss among the last four read verdicts, and none of those
    four a miss whose victim needed a job (r_sp_vhist)
  2 always
  3 predicted on misses alone (the filter off; ../spec_2026-12-10/'s mode 1)

Run (one programming): basalt_ab_spec_modes0123_20261210_023234.json,
--spec-modes 0,1,2,3, 120 rows (<row>_sp<mode>); logs/spec.ab_modes0123.log.
All sequences pass, 0 failed rows.

basalt / bypass time per pass, and memrd (basalt's line reads at the
controller port) in modes 0 / 1 / 3:

                         mode 0  mode 1  mode 2  mode 3   memrd m0 / m1 / m3
  256k_d1_counter rd2     1.286   1.219   1.218   1.219    4096 / 4096 / 4096
  1m_d4_counter   rd2     1.277   1.228   1.228   1.228    16384 / 16384 / 16384
  1m_d4_fixed     rd2     1.375   1.294   1.294   1.294    16384 / 16384 / 16384
  256k_d1_counter rd1     1.543   1.510   1.895   1.895    4096 / 4096 / 6143
  256k_d4_fixed   rd1     1.647   1.647   2.114   2.113    4096 / 4097 / 6144
  1m_d1_counter   rd1     1.350   1.291   1.388   1.388    16384 / 16385 / 18432
  1m_d4_fixed     rd1     1.442   1.372   1.499   1.499    16384 / 16385 / 18432
  256k_d16_counter rd1    1.465   1.468   1.368   1.356    4096 / 4097 / 4196
  1m_d16_counter  rd1     1.169   1.171   1.140   1.143    16384 / 16386 / 16489

- rd2 (clean victims): mode 1 keeps the full 4-6%, as before.
- rd1 (dirty victims): mode 1 is never measurably slower than mode 0 on an
  over-capacity row (worst +0.005, 256k_d16_counter rd2) and reads at most
  2 lines more than mode 0 in such a pass. (The largest mode 1 - mode 0
  difference anywhere, +0.018, is a 16k row's short pass; 16k_d16_counter
  rd2 spreads 0.975..0.992 across modes 0, 1 and 3, which read no line.)
  Where the pass's victims turn clean partway through
  (1m rows: the cache holds only the last 128 KB written), mode 1
  speculates on the clean stretch and gains: 1m_d4_fixed 1.442 -> 1.372,
  1m_d1 1.350 -> 1.291. Modes 2 and 3 repeat ../spec_2026-12-10/'s rd1
  regression (skip and reissue on every dirty-victim miss; +12.5 to +50%
  line reads).
- The filter gives up the partly-dirty gain mode 3 takes at d16 counter
  (256k 1.356 vs 1.468; 1m 1.143 vs 1.171). There a dirty victim is often
  in the window, so mode 1 holds off.
- All-hit rows (16k..128k): mode 1 reads 0..4 lines in a pass; mode 2 reads
  every hit's line (no time cost).
- gabbro ACT follows memrd: mode 1 within 1-3% of mode 0 on every
  over-capacity row, lower on the rows where it gains (1m_d4_fixed rd2 2,560
  -> 2,365).

Timing (sys 100 MHz, 0.200 ns uncertainty budget, 0 failing endpoints),
setup / hold WNS:
  SPEC_EN 1 AltSpreadLogic_high  +0.736 / +0.044
  SPEC_EN 1 Explore              +0.655 / +0.034   (the board bitstream)
  SPEC_EN 1 ExtraNetDelay_high   +0.917 / +0.043
Utilization (Explore): 63,623 LUT / 62,185 FF; SPEC_EN 0 is unchanged by
the filter (5144a61de: 63,343 / 62,065), so +280 LUT / +120 FF.

csv/basalt_spec_2026-12-10b.csv: per row, spec mode and pass: pass cycles
both sides, ratio, port line reads and every gabbro counter.
