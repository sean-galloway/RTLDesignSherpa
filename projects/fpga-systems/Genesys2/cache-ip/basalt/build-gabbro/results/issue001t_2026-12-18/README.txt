basalt ISSUE-001: the read slot keeps its turn (b451696d7), with the pick
kind restructured for timing (bc50dcd7f), Genesys2, 2026-12-18.

What changed:
  - b451696d7: a claimed write no longer takes the pick on the read slot's
    turn while the read slot is a candidate, so a chain of claimed writes
    cannot starve a read-slot walk.
  - bc50dcd7f: the pick kind is one flat priority (the read slot first on
    its claim or its turn, then a claimed write, then the round robin), and
    the read slot's wake leaves out the claim bits. A basalt build of
    b451696d7 alone met timing by only +0.126 ns (17 levels, read-table
    eligibility through the pick kind to the tag address); that build was
    not run on the board.
../issue001r_2026-12-18 is the build before it.

Bitstreams are not committed; their sha256 values are in bitstreams.sha256.
Both were built from clean worktrees of bc50dcd7f, each sourcing its own
env_python, with the gitignored vendor/ trees and gabbro's untracked
k7ddrphy copied in (logs/build.txt).

basalt rig (build-gabbro):
  - t5v8, the same build as task007b and issue001..issue001r: 128 KB,
    8 ways, 8 MSHRs, victim 8, 3 write slots, SPEC_EN 1. GABBRO_PERF_CNT 1,
    directive Explore.
  - Setup WNS +0.705 ns (issue001r +0.567), WHS +0.040 ns (+0.029). Worst
    path r_ws_st to r_rs_st, 15 levels; the pick path is no longer worst.
  - basalt_top (u_l2) 9,996 LUT / 6,348 FF (issue001r 10,071 / 6,351).
  - reports/ holds the build's reports.

ref SEL 6, onyxl2 (ref/build-bringup):
  - WNS +0.561 ns, WHS +0.047 ns (issue001r +0.391 / +0.054).
  - reports_onyxl2/ holds the build's reports.

Rig sims, FULL from clean at bc50dcd7f: Genesys2 basalt 7/7, Genesys2 ref
30/30, NexysA7 basalt 3/3, 0 reruns.

Board: one board_lock session, every step rc=0 (logs/board_summary.txt).

basalt A-B-A, with the task007b host recipe and rows, leveled from
../k7_leveling.json:
  new   basalt_ab_rt_new_20261218_122854.json   this bitstream
  old   basalt_ab_rt_old_20261218_123004.json   ../task007b_2026-12-10
  new2  basalt_ab_rt_new2_20261218_123114.json  this bitstream again
- Every sequence passed on all three runs, with 0 failed rows.
- Every read pass (150 per run) returned data_ok with 0 mismatched beats.
- Neutral:
  - The worst seq row where both new runs are worse than old is +0.09%.
  - The largest rd1 loss is 64k_d4_counter in new2, +0.45%; new on the
    same row is +0.00%.
  - 1m_d16_counter is -1.40% / -1.12% (seq, better) in both new runs.
- The engines write and then read in separate phases, so no claimed write
  competes with a read-slot walk on this rig; the rsturn cells of
  test_basalt_reblock build that race in sim.
- csv/basalt_issue001t_2026-12-18.csv has, per run, row and pass: cycles
  on both sides, the ratio, line reads and the gabbro counters.

onyxl2 (ref/results/perf_sweep_onyxl2_rt_*_20261218T202836Z.json; same
sweeps as b2, b14, w1, y1, g1 and rc, ref-l2 profile, mem-lat
0/16/32/64/128):
- 585 cells. 0 errors, 0 unexpected.
- Response and write-data CRCs identical to rc (issue001r) on every cell.
- Against rc every cell has the same cycle count.
