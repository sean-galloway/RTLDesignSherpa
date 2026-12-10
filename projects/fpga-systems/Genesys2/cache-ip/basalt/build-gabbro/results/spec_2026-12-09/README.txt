basalt TASK-006 step 3, first design: the speculative memory AR at the
lookup's pick (SPEC_EN 1), Genesys2, 2026-12-09.

Built from clean worktrees of a8e436c84 with BASALT_SPEC_EN=1 (t5v8: 128 KB,
8 ways, 8 MSHRs, victim 8, 3 write slots; GEOM read back with spec_en 1).
GABBRO_PERF_CNT 1. Each worktree sourced its own env_python; no Vivado log
names a main-tree source.

  spec1 (Explore, bitstream kept here)

This is the FIRST step 3 design: a verdict adopts its reserved MSHR only
when the fill needs no victim job; with a dirty or fenced victim the
speculative read is dropped and the fill takes another MSHR. That design
missed 75 MHz on the Nexys A7 rig and was replaced by 5144a61de (adopt
always; skip the early burst and reissue with a victim job; a registered
owner vector). Its board run is ../spec_2026-12-10/. This directory is the
record of the first design's board behaviour.

Runs (one programming):
  basalt_ab_spec_mode1_20261209_223556.json   cfg_spec_mode 1 (the reset
      default), 30 rows; logs/spec.ab_mode1.log
  basalt_ab_spec_modes012_20261209_223757.json  --spec-modes 0,1,2, 90 rows
      (rows named <row>_sp<mode>); logs/spec.ab_modes012.log
All sequences pass, 0 failed rows.

basalt / bypass time per pass, modes 0 / 1 / 2 (memrd = basalt's line reads
at the controller port; the read pass reads 4,096 or 16,384 lines):

                       mode 0  mode 1  mode 2   memrd m0 / m1 / m2
  256k_d1_counter rd2   1.286   1.218   1.219   4096 / 4096 / 4096
  1m_d4_counter   rd2   1.277   1.228   1.228   16384 / 16384 / 16384
  1m_d4_fixed     rd2   1.375   1.294   1.294   16384 / 16384 / 16384
  256k_d1_counter rd1   1.542   1.487   1.487   4096 / 6094 / 6096
  256k_d16_counter rd1  1.473   1.346   1.344   4096 / 4206 / 4198
  1m_d4_fixed     rd1   1.439   1.372   1.372   16384 / 18427 / 18430
  16k_d1_counter  rd2   0.606   0.607   0.606   0 / 0 / 256
  128k_d1_counter rd2   0.606   0.606   0.606   0 / 0 / 2048

- rd2 (clean victims, every read a miss): 4-6% of pass time back, no
  wasted read. This is the time inside basalt the baseline
  (../perfcnt_2026-12-09/) located.
- rd1 (dirty victims): faster too, but at d1 / fixed up to +50% line reads:
  each dirty-victim miss reads its line twice (the dropped speculative read
  and the fill's own), and ACT rises with them.
- All-hit rows (16k..128k): mode 2 reads every hit's line for nothing (memrd
  = the pass's reads) at no time cost; mode 1 (predicted: a miss in the last
  4 verdicts) reads 0..4. Mode 1 matches mode 2's time everywhere it helps.

Timing (sys 100 MHz, 0.200 ns uncertainty budget, 0 failing endpoints),
setup / hold WNS:
  AltSpreadLogic_high  +0.840 / +0.026
  Explore              +0.846 / +0.031   (the board bitstream)
  ExtraNetDelay_high   +0.765 / +0.036
Utilization (Explore): 63,652 LUT / 62,165 FF (SPEC_EN 0 at d840adf97:
63,188 / 62,063).

csv/basalt_spec_2026-12-09.csv: per row, spec mode and pass: pass cycles
both sides, ratio, port line reads and every gabbro counter.
