basalt TASK-007 step 2: the early victim job (4f70828ce), Genesys2,
2026-12-10.

Bitstream: basalt_gabbro_task007b_2026-12-10.bit (sha256 in bitstreams.sha256).
It was built from a clean worktree of 4f70828ce, which sourced its own
env_python. gabbro's generated k7ddrphy_100mhz was copied in, because it is
untracked.
  - t5v8: 128 KB, 8 ways, 8 MSHRs, victim 8, 3 write slots; SPEC_EN 1 with
    spec_mode 1 at reset.
  - GABBRO_PERF_CNT 1. Directive Explore.
  - setup WNS +0.175 ns (0.2 ns uncertainty budget in), WHS +0.045 ns.
    The worst path is a reset synchroniser into gabbro's read converter,
    not basalt.
  - basalt_top 9,971 LUTs / 6,283 FFs, against 9,978 / 6,283 in
    ../spec_2026-12-10b.
  - reports/ holds the build's reports.

Host: gabbro_cfgs.RIG_DEFAULT = hash. init writes ADDR_MAP.hash_en 1 on
both bitstreams, so both sides of every row run with gabbro's bank hash.

The A/B was run in one session, in A-B-A order, with the same host and the
same default rows, levelled from ../k7_leveling.json:
  new   basalt_ab_t7b_new_20261210_224525.json   this bitstream
  old   basalt_ab_t7b_old_20261210_224750.json   ../spec_2026-12-10b (TASK-006's shipped build)
  new2  basalt_ab_t7b_new2_20261210_224909.json  this bitstream again
Every sequence passed on all three, with 0 failed rows. Logs are in logs/.

basalt / bypass time for rd1 (dirty victims) and for the whole sequence:

                     rd1 old   new   new2 | seq old   new   new2
  256k_d1_counter     1.427  1.255  1.256 |  1.200  1.139  1.139
  256k_d4_counter     1.526  1.434  1.434 |  1.242  1.211  1.210
  256k_d16_counter    1.136  1.133  1.140 |  1.068  1.065  1.069
  256k_d4_fixed       1.563  1.335  1.335 |  1.368  1.268  1.268
  256k_d16_fixed      1.564  1.336  1.335 |  1.377  1.277  1.277
  1m_d1_counter       1.271  1.228  1.228 |  1.148  1.133  1.133
  1m_d4_counter       1.302  1.279  1.279 |  1.168  1.160  1.160
  1m_d4_fixed         1.361  1.304  1.304 |  1.281  1.256  1.256
  1m_d16_fixed        1.362  1.305  1.305 |  1.289  1.264  1.264

- No pass of any row is worse than old by more than 0.5% in both new runs.
  rd2 (clean victims) and the cache-fitting rows are unchanged.
- 256k d1 rd1 1.255 matches the step-1 projection (about 1.27). The 11
  cycles a dirty miss are gone from the serial rows.
- At d4 the counter row gains less (1.526 -> 1.434): there the copy engine
  is often busy with an earlier victim, as in simulation.
- gabbro in rd1: 256k d1 ACT 1185 -> 1029-1034, mean read latency
  18.7 -> 18.2 cycles; 256k d4 fixed ACT 1105 -> 934.

csv/basalt_task007b_2026-12-10.csv: per run, row and pass, cycles on both
sides, ratio, line reads, gabbro counters.
