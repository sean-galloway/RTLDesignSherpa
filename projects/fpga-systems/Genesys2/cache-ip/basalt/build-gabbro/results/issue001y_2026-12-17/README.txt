basalt ISSUE-001: the victim claim holds younger writes too (a8e667523), Genesys2, 2026-12-17.

What changed: while an older write slot holds a victim claim (in practice
a walking end-point write told WAIT on a victim entry), a younger write
slot's verdict that would take a victim entry (an ALLOC with a dirty
victim, or its own walk's dirty line) is told WAIT on the older slot's
claim bit. b0580ca47 (../issue001w_2026-12-16) held only reads back.

Bitstreams are not committed; their sha256 values are in bitstreams.sha256.
Both were built from clean worktrees of a8e667523, each sourcing its own
env_python, with the gitignored vendor/ trees and gabbro's untracked
k7ddrphy copied in.

basalt rig (build-gabbro):
  - t5v8, the same build as task007b, issue001, issue001b and issue001w:
    128 KB, 8 ways, 8 MSHRs, victim 8, 3 write slots, SPEC_EN 1.
    GABBRO_PERF_CNT 1, directive Explore.
  - Setup WNS +0.187 ns (issue001w +0.705), WHS +0.008 ns (+0.050).
  - The worst 20 setup paths are all one net outside basalt: gabbro's
    read converter reset synchronizer to its start_reg CLR pins
    (u_harness/u_macro/u_ctrl/g_conv.u_rd_conv), recovery, 0 logic
    levels, 98% route. No basalt path is among them (>= +0.286 ns).
    The margin is inside the ~0.2 ns placement spread: recorded, not
    claimed as closure; the path is gabbro's (a placement outcome).
  - basalt_top 10,077 LUT / 6,350 FF (issue001w 10,006 / 6,350): no new
    flops.
  - reports/ holds the build's reports.

ref SEL 6, onyxl2 (ref/build-bringup):
  - WNS +0.547 ns, WHS +0.053 ns (issue001w +0.331 / +0.044).
  - reports_onyxl2/ holds the build's reports.

Board: one board_lock session, every step rc=0 (logs/board_summary.txt).

basalt A-B-A, with the task007b host recipe and rows, leveled from
../k7_leveling.json:
  new   basalt_ab_y1_new_20261217_122159.json   this bitstream
  old   basalt_ab_y1_old_20261217_122309.json   ../task007b_2026-12-10
  new2  basalt_ab_y1_new2_20261217_122419.json  this bitstream again
- Every sequence passed on all three runs, with 0 failed rows.
- Every read pass returned data_ok with 0 mismatched beats.
- Neutral:
  - The worst seq row where both new runs are worse than old is +0.51%
    (16k_d4_counter), against +0.62% in issue001w.
  - The largest single rd1 change is 16k_d4_counter in new, +1.97%; new2
    on the same row is +0.3%.
  - 1m_d16_counter is -1.7% / -1.2% (better) in both new runs, as before.
- The engines write and then read in separate phases, and no walking
  write races younger writes for a victim entry on this rig; the walkw
  cells of test_basalt_reblock build that race in sim.
- csv/basalt_issue001y_2026-12-17.csv has, per run, row and pass: cycles
  on both sides, the ratio, line reads and the gabbro counters.

onyxl2 (ref/results/perf_sweep_onyxl2_y1_*_20261217T202130Z.json; same
sweeps as b2, b14 and w1, ref-l2 profile, mem-lat 0/16/32/64/128):
- 585 cells. 0 errors, 0 unexpected.
- Response and write-data CRCs identical to w1 and b14 on every cell.
- Against w1 (issue001w) every cell has the same cycle count.
- Against b14: the dual disjoint64k_we64 cells, -0.42%..+0.39%, as in w1.
