basalt ISSUE-001: the W_WALK victim claim (b0580ca47), Genesys2, 2026-12-16.

What changed: a walking (end-point) write told WAIT on a victim entry holds
the claim until its next walk verdict. Meanwhile no read takes a victim
entry, and the walk takes the next pick. It goes on top of the sticky wake
(a56f7e495, ../issue001b_2026-12-15).

Bitstreams are not committed; their sha256 values are in bitstreams.sha256.
Both were built from clean worktrees of b0580ca47, each of which sourced its
own env_python. gabbro's generated k7ddrphy was copied in, because it is
untracked.

basalt rig (build-gabbro):
  - t5v8, the same build as task007b, issue001 and issue001b: 128 KB,
    8 ways, 8 MSHRs, victim 8, 3 write slots, SPEC_EN 1. GABBRO_PERF_CNT 1,
    directive Explore.
  - Setup WNS +0.705 ns. issue001b was +0.588.
  - The worst setup path is in basalt_ctrl: r_ws_wt -> r_m_own, through
    the claim and the verdict.
  - WHS +0.050 ns.
  - basalt_top uses 10,006 LUTs and 6,350 FFs. issue001b used 10,011 /
    6,350: no new flops, and the LUT count is within placement noise.
  - reports/ holds the build's reports.

ref SEL 6, onyxl2 (ref/build-bringup):
  - WNS +0.331 ns, WHS +0.044 ns. issue001b was +0.378 / +0.048.
  - The worst path is in jet-prime (u_fill -> u_control r_sn_state), not
    basalt.
  - reports_onyxl2/ holds the build's reports.

Board: one board_lock session, every step rc=0 (logs/board_summary.txt).

basalt A-B-A, with the task007b host recipe and rows, leveled from
../k7_leveling.json:
  new   basalt_ab_w1_new_20261216_082359.json   this bitstream
  old   basalt_ab_w1_old_20261216_082509.json   ../task007b_2026-12-10
  new2  basalt_ab_w1_new2_20261216_082619.json  this bitstream again
- Every sequence passed on all three runs, with 0 failed rows.
- Every read pass returned data_ok with 0 mismatched beats.
- Neutral:
  - The worst seq row where both new runs are worse than old is +0.62%
    (16k_d4_counter; new +0.5%, new2 +0.5%).
  - The largest single rd1 change is 256k_d16_counter in new, +1.45%; new2
    on the same row is +0.4%.
  - 1m_d16_counter is -1.1% (better) in both new runs, as in issue001b.
- The engines write and then read in separate phases, so the race the
  claim closes (reads evicting dirty lines while a write walks) does not
  arise on this rig; the walk cells of test_basalt_reblock build it in sim.
- csv/basalt_issue001w_2026-12-16.csv has, per run, row and pass: cycles on
  both sides, the ratio, line reads and the gabbro counters.

onyxl2 (ref/results/perf_sweep_onyxl2_w1_*_20261216T162338Z.json; same
sweeps as b2 and b14, ref-l2 profile, mem-lat 0/16/32/64/128):
- 585 cells. 0 errors, 0 unexpected.
- Response and write-data CRCs are identical to b2 and to b14 on every cell.
- Against b2 (issue001b) every cell has the same cycle count.
- Against b14: the dual disjoint64k_we64 cells, -0.42%..+0.39%, as in b2.
