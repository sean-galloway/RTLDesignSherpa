basalt ISSUE-001: the sticky wake (a56f7e495), Genesys2, 2026-12-15 (evening).

What changed: a write slot, the read slot's walk, or a read-table entry that
was waiting stays a pick candidate from the first cycle in which a bit it
waits on is clear, until its next verdict. It goes on top of the write
claim (efca479a7, ../issue001_2026-12-15).

Bitstreams are not committed; their sha256 values are in bitstreams.sha256.
Both were built from clean worktrees of a56f7e495, each of which sourced its
own env_python. gabbro's generated k7ddrphy was copied in, because it is
untracked.

basalt rig (build-gabbro):
  - t5v8, the same build as task007b and issue001: 128 KB, 8 ways, 8 MSHRs,
    victim 8, 3 write slots, SPEC_EN 1. GABBRO_PERF_CNT 1, directive
    Explore.
  - Setup WNS +0.588 ns. issue001 was +0.855 and task007b +0.175.
  - The worst setup path is in basalt_ctrl: r_c_mset -> r_rs_cur CE, the
    read slot's walk advance.
  - WHS +0.050 ns. issue001 was +0.008.
  - basalt_top uses 10,011 LUTs and 6,350 FFs. issue001 used 10,014 /
    6,335, so the wake costs +15 FF. LUTs are within placement noise.
  - reports/ holds the build's reports.

ref SEL 6, onyxl2 (ref/build-bringup):
  - WNS +0.378 ns, WHS +0.048 ns. issue001 was +0.402 / +0.051.
  - The worst path is in jet-prime control (r_fq_cnt), not basalt.
  - reports_onyxl2/ holds the build's reports.

Board: one board_lock session, every step rc=0 (logs/board_summary.txt).

basalt A-B-A, with the task007b host recipe and rows, leveled from
../k7_leveling.json:
  new   basalt_ab_i2_new_20261215_190152.json   this bitstream
  old   basalt_ab_i2_old_20261215_190301.json   ../task007b_2026-12-10
  new2  basalt_ab_i2_new2_20261215_190411.json  this bitstream again
- Every sequence passed on all three runs, with 0 failed rows.
- Every read pass returned data_ok with 0 mismatched beats.
- Neutral:
  - The worst seq row where both new runs are worse than old is +0.26%
    (16k_d16_counter).
  - The largest single rd1 change is 16k_d4_counter in new, +1.70%. new2
    on the same row is -0.3%.
  - 1m_d16_counter is -1.2% (better) in both new runs.
- Against issue001's i1_new (the claim alone, same rows), the worst seq row
  where both runs are worse is +0.19%.
- The engines write and then read in separate phases, so neither race the
  wake closes arises on this rig.
- csv/basalt_issue001b_2026-12-15.csv has, per run, row and pass: cycles on
  both sides, the ratio, line reads and the gabbro counters.

onyxl2 (ref/results/perf_sweep_onyxl2_b2_*_20261216T030133Z.json; same
sweeps as b14 and b1, ref-l2 profile, mem-lat 0/16/32/64/128):
- 585 cells. 0 errors, 0 unexpected.
- Response and write-data CRCs are identical to b14 and to b1 on every cell.
- The largest cycle change is in the dual disjoint64k_we64 cells, where both
  cores write into the shared L2:
  - against b14: 25 cells, -0.42%..+0.39%;
  - against b1: -0.56%..+0.46%.
  These are the same cells that moved, both ways, between b1 and b14.
