basalt TASK-006 step 3, the 75 MHz restructure (5144a61de): the speculative
memory AR at the lookup's pick, SPEC_EN 1, Genesys2, 2026-12-10.

Built from clean worktrees of 5144a61de with BASALT_SPEC_EN=1 (t5v8: 128 KB,
8 ways, 8 MSHRs, victim 8, 3 write slots; GEOM read back with spec_en 1),
and SPEC_EN 0 at Explore beside it for area. GABBRO_PERF_CNT 1. Each
worktree sourced its own env_python; no Vivado log names a main-tree source.

  spec1 (Explore, bitstream kept here)

Against the first design (../spec_2026-12-09/): a verdict adopts its
reserved MSHR whatever the victim; with a victim job the early burst is
skipped (taken and discarded) and the AR reissues on the same MSHR once the
victim is out and the skipped burst has drained; the owner compares read a
registered owner vector.

Run (one programming): basalt_ab_spec_modes012_20261210_011321.json,
--spec-modes 0,1,2, 90 rows (<row>_sp<mode>); logs/spec.ab_modes012.log.
All sequences pass, 0 failed rows.

basalt / bypass time per pass (memrd = basalt's line reads at the port):

                         mode 0  mode 1  mode 2  first design m1  memrd m1
  256k_d1_counter rd2     1.286   1.219   1.218   1.218           4096
  1m_d4_counter   rd2     1.277   1.228   1.228   1.228           16384
  1m_d4_fixed     rd2     1.375   1.294   1.294   1.294           16384
  256k_d1_counter rd1     1.543   1.895   1.895   1.487           6143
  256k_d4_fixed   rd1     1.687   2.114   2.114   1.603           6144
  1m_d4_fixed     rd1     1.453   1.499   1.499   1.372           18432
  256k_d16_counter rd1    1.466   1.360   1.351   1.346           4198

- rd2 (clean victims): the same 4-6% as the first design, no wasted read.
- rd1 (dirty victims): WORSE than mode 0 where every miss evicts a dirty
  line (d1 and the fixed rows): the fill's own AR now waits for the skipped
  burst to come back from memory, where the first design's fill took
  another MSHR and its AR left as soon as the victim job allowed. Line
  reads are +50% there in both designs. Where only some victims are dirty
  (counter d4 / d16) it still gains.
- All-hit rows: unchanged from the first design (mode 2 reads every hit's
  line; mode 1 0..4).

This regression is what TASK-006's next change addresses: mode 1 stops
speculating while a recent verdict needed a victim job.

Timing (sys 100 MHz, 0.200 ns uncertainty budget, 0 failing endpoints),
setup / hold WNS:
  SPEC_EN 1 AltSpreadLogic_high  +0.090 / +0.048
  SPEC_EN 1 Explore              +0.682 / +0.023   (the board bitstream)
  SPEC_EN 1 ExtraNetDelay_high   +0.755 / +0.044
  SPEC_EN 0 Explore              +1.103 / +0.029
Utilization (Explore): SPEC_EN 1 63,550 LUT / 62,181 FF; SPEC_EN 0 63,343 /
62,065 (+207 LUT / +116 FF).

csv/basalt_spec_2026-12-10.csv: per row, spec mode and pass: pass cycles
both sides, ratio, port line reads and every gabbro counter.
