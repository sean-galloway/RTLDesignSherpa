basalt TASK-007 step 1: gabbro's bank hash (ADDR_MAP.hash_en) under basalt's
dirty write-backs, Genesys2, 2026-12-10.

Bitstream: ../spec_2026-12-10b/basalt_gabbro_spec_2026-12-10b.bit (sha256
0f2cd2ce..., committed there; not copied here). It is the shipped basalt
default, SPEC_EN 1 with CTRL.spec_mode at reset (1, filtered predicted), t5v8
(128 KB, 8 ways, 8 MSHRs, victim 8, 3 write slots), GABBRO_PERF_CNT 1.
Programmed once (logs/mcfg.program.log); leveling from ../k7_leveling.json.

The setting is a gabbro CSR written between rows (bin/gabbro_cfgs.py, the
run_basalt_ab.py --mc-cfgs sweep). Every row writes its region before it
reads it, on both sides, so no data crosses a map change.
  base  ADDR_MAP.hash_en 0 (gabbro's reset: row-major, bank_lsb 10)
  hash  ADDR_MAP.hash_en 1, hash_seed 0: bank ^= fold(row)

Why it matters: under the row-major map a basalt victim shares its fill's
set index (byte bits [13:6]; bank is [14:12]) and differs only in the tag,
so it is in the fill's bank and another row. In rd1 every write-back closes
the row the reads have open. The hash folds the row into the bank, so the
victim moves to another bank.

Runs (one programming), all sequences pass, 0 failed rows:
  basalt_ab_20261210_192229.json          default rows, no setting written
                                          (= base; a reproducibility check)
  basalt_ab_t7hash_20261210_192410.json   --mc-cfgs base,hash, every region
  basalt_ab_t7hash_rev_20261210_192641.json  --mc-cfgs hash,base, 256k and 1m
                                          (the order reversed)
  logs/mcfg.ab_base_hash.log, logs/mcfg.ab_hash_base_rev.log

basalt / bypass time, rd1 and the whole sequence (wr + rd1 + rd2), base / hash
(run 1; run 2's agree within 0.01 except the bimodal base rows marked *):

                       rd1 base  rd1 hash   seq base  seq hash   rd1 ACT basalt base / hash
  256k_d1_counter       1.508     1.427      1.229     1.200     4435 / 1182
  256k_d4_counter       1.801     1.523      1.335     1.241     2147 / 456
  256k_d16_counter      1.476     1.143      1.181     1.068     1036 / 413
  1m_d1_counter         1.291     1.271      1.155     1.148     6480 / 3234
  1m_d4_counter         1.372     1.302      1.191     1.168     2929 / 1240
  1m_d16_counter        1.172     1.087      1.084     1.056     1710 / 1127
  256k_d4_fixed         1.606*    1.564      1.386*    1.368     4459 / 1106
  256k_d16_fixed        1.647*    1.564      1.413*    1.377     4485 / 1064
  1m_d4_fixed           1.382*    1.361      1.290*    1.281     6261 / 2862

* base read 1.604 .. 1.647 across the three runs on these rows (bimodal);
  hash read 1.563 / 1.564 every time.

- Every hash row is at or below every base run of it.
- gabbro's mean read latency in rd1 falls toward rd2's: 256k d4 counter
  31.7 -> 23.1 (rd2 19.1); 256k d1 21.5 -> 18.7 (rd2 17.7).
- rd2 (clean victims, no writes), the fit rows (16k..128k, no memory
  traffic through basalt) and every bypass pass are unchanged (bypass rd1
  cycles within 0.1%): the bypass reads sequentially, and the hash moves
  nothing a sequential stream keeps open.

csv/basalt_mcfg_2026-12-10.csv: per run, row, setting and pass: cycles both
sides, ratio, line reads, every gabbro counter.
