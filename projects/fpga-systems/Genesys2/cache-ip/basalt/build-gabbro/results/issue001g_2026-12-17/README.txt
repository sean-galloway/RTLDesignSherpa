basalt ISSUE-001: G1 takes the oldest claimed or walking write slot (9175b5716), Genesys2, 2026-12-17.

What changed: under G1 (a claimed write slot's priority for the pick) the
slot taken is the oldest candidate that holds a claim or walks, not the
oldest claimed one. A walk woken without a claim (after an MSHR wait or a
step) is no longer passed over for a younger W_LOOK write whose claim woke
in the same cycle. ../issue001y_2026-12-17 is the build before it.

Bitstreams are not committed; their sha256 values are in bitstreams.sha256.
Both were built from clean worktrees of 9175b5716 (rebased onto main as
26c199d9a; cache-ip and formal/basalt are identical), each sourcing its own
env_python, with the gitignored vendor/ trees and gabbro's untracked
k7ddrphy copied in (logs/build.txt).

basalt rig (build-gabbro):
  - t5v8, the same build as task007b and issue001..issue001y: 128 KB,
    8 ways, 8 MSHRs, victim 8, 3 write slots, SPEC_EN 1. GABBRO_PERF_CNT 1,
    directive Explore.
  - Setup WNS +0.843 ns (issue001y +0.187), WHS +0.013 ns (+0.008).
  - basalt_top (u_l2) 10,115 LUT / 6,350 FF (issue001y 10,077 / 6,350):
    no new flops.
  - reports/ holds the build's reports.

ref SEL 6, onyxl2 (ref/build-bringup):
  - WNS +0.432 ns, WHS +0.021 ns (issue001y +0.547 / +0.053).
  - reports_onyxl2/ holds the build's reports.

Board: one board_lock session, every step rc=0 (logs/board_summary.txt).

basalt A-B-A, with the task007b host recipe and rows, leveled from
../k7_leveling.json:
  new   basalt_ab_g1_new_20261217_174712.json   this bitstream
  old   basalt_ab_g1_old_20261217_174834.json   ../task007b_2026-12-10
  new2  basalt_ab_g1_new2_20261217_174954.json  this bitstream again
- Every sequence passed on all three runs, with 0 failed rows.
- Every read pass returned data_ok with 0 mismatched beats.
- Neutral:
  - The worst seq row where both new runs are worse than old is +0.61%
    (16k_d16_counter).
  - That row's rd1 is +1.8% in both new runs, but it is the old run that
    moved: 16k_d16_counter reads rd1 0.992 in 28 of the 32 A-B-A runs kept
    here since 2026-12-06 (this pass and task007b's own included). The
    other four are 0.975 (this old run), 0.977 (gabbrofix_2026-12-09),
    0.981 (spec_2026-12-09) and 0.990 (perf_2026-12-06).
  - 256k_d16_counter and 1m_d16_counter are -1.1% / -1.3% (better) in
    both new runs.
- The engines write and then read in separate phases, and no walk waits
  on an MSHR while a younger write waits on a claim on this rig; the g1
  cells of test_basalt_reblock build that race in sim.
- csv/basalt_issue001g_2026-12-17.csv has, per run, row and pass: cycles
  on both sides, the ratio, line reads and the gabbro counters.

onyxl2 (ref/results/perf_sweep_onyxl2_g1_*_20261218T014646Z.json; same
sweeps as b2, b14, w1 and y1, ref-l2 profile, mem-lat 0/16/32/64/128):
- 585 cells. 0 errors, 0 unexpected.
- Response and write-data CRCs identical to y1 on every cell.
- Against y1 (issue001y) every cell has the same cycle count.
