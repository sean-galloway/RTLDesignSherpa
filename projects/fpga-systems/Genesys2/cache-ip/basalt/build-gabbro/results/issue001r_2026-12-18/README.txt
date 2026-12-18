basalt ISSUE-001: the read slot's victim claim (bd3b09f4a), Genesys2, 2026-12-18.

What changed: a read-slot walk step told WAIT for a free victim entry holds a
claim until its next verdict. Other lookups that would take a victim entry
wait, and the read slot takes the next pick once a candidate.
../issue001g_2026-12-17 is the build before it.

Bitstreams are not committed; their sha256 values are in bitstreams.sha256.
Both were built from clean worktrees of bd3b09f4a, each sourcing its own
env_python, with the gitignored vendor/ trees and gabbro's untracked
k7ddrphy copied in (logs/build.txt).

basalt rig (build-gabbro):
  - t5v8, the same build as task007b and issue001..issue001g: 128 KB,
    8 ways, 8 MSHRs, victim 8, 3 write slots, SPEC_EN 1. GABBRO_PERF_CNT 1,
    directive Explore.
  - Setup WNS +0.567 ns (issue001g +0.843), WHS +0.029 ns (+0.013).
  - basalt_top (u_l2) 10,071 LUT / 6,351 FF (issue001g 10,115 / 6,350):
    +1 FF, the claim flag r_rs_vc.
  - reports/ holds the build's reports.

ref SEL 6, onyxl2 (ref/build-bringup):
  - WNS +0.391 ns, WHS +0.054 ns (issue001g +0.432 / +0.021).
  - reports_onyxl2/ holds the build's reports.

Board: one board_lock session, every step rc=0 (logs/board_summary.txt).

basalt A-B-A, with the task007b host recipe and rows, leveled from
../k7_leveling.json:
  new   basalt_ab_rc_new_20261218_094705.json   this bitstream
  old   basalt_ab_rc_old_20261218_094823.json   ../task007b_2026-12-10
  new2  basalt_ab_rc_new2_20261218_094932.json  this bitstream again
- Every sequence passed on all three runs, with 0 failed rows.
- Every read pass (150 per run) returned data_ok with 0 mismatched beats.
- Neutral:
  - The worst seq row where both new runs are worse than old is +0.41%.
  - The largest single rd1 change is 16k_d4_counter in new2, +1.97%; new
    on the same row is +0.23%. This row moved by similar amounts in single
    runs on 12-15 (+1.70% / -0.3%).
  - 1m_d16_counter is -1.5% / -1.3% (better) in both new runs.
- The engines write and then read in separate phases, and no read-slot walk
  waits for a victim entry on this rig; the rswalk cells of
  test_basalt_reblock build that race in sim.
- csv/basalt_issue001r_2026-12-18.csv has, per run, row and pass: cycles
  on both sides, the ratio, line reads and the gabbro counters.

onyxl2 (ref/results/perf_sweep_onyxl2_rc_*_20261218T174638Z.json; same
sweeps as b2, b14, w1, y1 and g1, ref-l2 profile, mem-lat 0/16/32/64/128):
- 585 cells. 0 errors, 0 unexpected.
- Response and write-data CRCs identical to g1 on every cell.
- Against g1 (issue001g) every cell has the same cycle count.
