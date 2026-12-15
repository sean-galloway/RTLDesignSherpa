basalt ISSUE-001: the write claim guard (efca479a7), Genesys2, 2026-12-15.
A write slot sent back to WAIT wins the next lookup, and reads that would
re-block it wait on its claim bit.

Bitstreams are not committed (sha256 in bitstreams.sha256). Both were built
from clean worktrees of efca479a7, each of which sourced its own env_python.
gabbro's generated k7ddrphy was copied in, because it is untracked.
efca479a7 already carries the shared converter/common fix 3f2b3e0a0.

basalt rig (build-gabbro):
  - t5v8, the same build as task007b: 128 KB, 8 ways, 8 MSHRs, victim 8,
    3 write slots, SPEC_EN 1. GABBRO_PERF_CNT 1, directive Explore.
  - setup WNS +0.855 ns (task007b: +0.175). The worst setup path is in
    basalt_ctrl (r_m_own -> r_rs_st).
  - WHS +0.008 ns. The worst hold path is a harness read-engine skid
    buffer, not basalt.
  - basalt_top 10,014 LUTs / 6,335 FFs, against 9,971 / 6,283 for task007b.
    The guard costs +43 LUT and +52 FF.
  - reports/ holds the build's reports.

ref SEL 6, onyxl2 (ref/build-bringup):
  - WNS +0.402 ns, WHS +0.051 ns. The worst path is in jet-prime control,
    not basalt.
  - reports_onyxl2/ holds the build's reports.

Board: one board_lock session, every step rc=0 (logs/board_summary.txt).

basalt A-B-A, using the task007b host recipe and rows, leveled from
../k7_leveling.json:
  new   basalt_ab_i1_new_20261215_140031.json   this bitstream
  old   basalt_ab_i1_old_20261215_140149.json   ../task007b_2026-12-10
  new2  basalt_ab_i1_new2_20261215_140307.json  this bitstream again
- Every sequence passed on all three runs, with 0 failed rows.
- Every read pass returned data_ok with 0 mismatched beats.
- basalt / bypass time:

                     rd1 new   old   new2 | seq new   old   new2
  256k_d1_counter     1.256  1.255  1.256 |  1.139  1.139  1.139
  256k_d4_counter     1.432  1.433  1.434 |  1.209  1.210  1.210
  256k_d16_counter    1.145  1.132  1.140 |  1.073  1.068  1.072
  256k_d4_fixed       1.335  1.335  1.335 |  1.268  1.268  1.268
  1m_d4_counter       1.279  1.279  1.279 |  1.160  1.160  1.160
  1m_d16_fixed        1.304  1.304  1.305 |  1.264  1.264  1.264
  16k_d4_counter      0.891  0.906  0.905 |  0.910  0.918  0.923

- Neutral. The worst cell is 256k_d16_counter rd1, +1.14% in new and
  +0.44% in new2. task007b's own A-B-A spread on that row was 0.6%.
- On seq, no row is worse than old by more than 0.31% in both new runs.
- This was expected: the engines write and then read in separate phases,
  so the write re-block the guard bounds does not arise here.
- csv/basalt_issue001_2026-12-15.csv has, per run, row and pass: cycles on
  both sides, the ratio, line reads and the gabbro counters.

onyxl2 against b14 (ref/results/perf_sweep_onyxl2_b1_*_20261215T220004Z.json
against perf_sweep_onyxl2_b14_*_20261214T171136Z.json; same sweeps, ref-l2
profile, mem-lat 0/16/32/64/128):
- 585 cells. 0 errors, 0 incomplete.
- Response and write-data CRCs are identical on every cell.
- 564 cells are cycle-identical. The 21 that changed are all dual
  disjoint64k_we64, the cell where both cores write into the shared L2.
  The largest change is |0.29%|, the net is +2,100 cycles, and they go both
  ways.
- MISS, FILL_START and core-drop bins match within 15 packets of 700k.
- The guard reorders lookups there; data and completion are unchanged.
