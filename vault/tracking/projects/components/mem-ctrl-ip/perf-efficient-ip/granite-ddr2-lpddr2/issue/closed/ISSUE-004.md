# ISSUE-004: the granite perf proxy does not reproduce the board on multi-thread half-burst -- 67 / 94 MB/s in sim against 282-290 on the board

> Source: memory-controllers MC-031 investigation (filed in the granite lane: one controller), 2026-11-30.

**Priority:** P2 -- the proxy is the board-free gate for granite perf work;
on this family it predicts a 4x collapse the board does not show, so any
granite A/B on the thread profiles from the proxy is unusable until this is
explained.
**Status:** closed 2026-12-16 -- the proxy ran a different address walk, not a different controller; at the board's size the proxy matches the board within 0.05%
**Owner:** TBD

## The observation

`test_granite_char_perf.py::test_granite_char_perf` with
`TEST_FAMILIES=half_pair TEST_NUM_GEN=4 TEST_HALF_THREADS=4
TEST_HALF_BURSTS=4000` (the board's size; 32,000 host transactions,
128,000 bytes per direction), 75 MHz board point, lane on:

| run | W / R MB/s | ACTs | mismatched |
|---|---|---|---|
| granite proxy, pool 16 (SKU) | 67.3 / 94.1 | 47,576 | 0 |
| granite proxy, pool 8 | 67.0 / 91.0 | -- | 0 |
| granite board `sku75head` `defaults` `half_pair_thr4` | 282-290 | -- | 0 |
| pumice proxy, pool 8, same knobs | 147.9 / 185.8 | -- | 0 |
| pumice board `sku75bug006` | 147 / 185 | -- | 0 |

The pumice proxy reproduces its board to the MB/s on the same family code
(`build-perf/host/half_burst_family.py`, shared with the board); the granite
proxy is a factor of four off. 47,576 ACTs for 64,000 column commands is a
row change nearly every column. The DRAM model's soft counters report large
tRCD / tRP / tRC / tFAW counts on this run
(`perf_dump_test_granite_char_perf_n8.json.viol.json`), but the same
counters are non-zero on the granite `col_major` run that matches the board
(332 / 386 vs 333 / 390), so they are not by themselves the discriminator.

**It follows the pick core, not granite's store.** The pumice proxy with
`TEST_SCHED_CORE=1` (BANK_PICK, granite's core; pool 16, MC-031 RTL) on the
same cell reads 64.0 / 59.6 with 52,594 ACTs and as many PREs -- granite's
proxy picture. Pumice's own FR-FCFS core on the same build reads 212 / 216
with 5,841 ACTs. So in sim, BANK_PICK on this pattern closes a row nearly
every column; on the granite board it does not.

## Candidates, unchecked

- A configuration the board host programs for granite that the proxy's half
  family path does not (page policy, direction mode, `ADDR_MAP.bank_lsb`).
- A difference between `granite_char_uart_tb_top`'s defaults and the
  `sku75head` bitstream's build knobs.

## Done when

The proxy and the board agree on `half_pair_thr4` within a few percent, or
this records why the cell cannot be proxied.

## Closed 2026-12-16: the cell was not the board's cell

The board's `half_pair_thr4` is 32,000 transactions PER THREAD
(`pumice_char.py:1748`, `n_bursts = txn_count // 2`, per thread; board CSV
`char_granite_sku75iss018_half_threads_2026-12-16.csv` row thr4: txn_count
32,000, bytes_moved 512,000). The proxy knob `TEST_HALF_BURSTS` is bursts per
thread (`test_granite_char_perf.py:801-804`), so the board's size is
`TEST_HALF_BURSTS=16000`, not 4000 as filed above.

The size sets each thread's start (`half_burst_family.py:139`, thread t at
`t * n_bursts * 8`). At 4000 the four threads start at (bank, row) (0,0),
(7,1), (7,3), (6,5) and chase each other 768 B apart: at every step two
threads share a bank on different rows, so BANK_PICK correctly closes a row
nearly every column. At 16000 they start in banks 0, 6, 5, 3, 3,072 B apart,
and never share a bank. Pumice's FR-FCFS core absorbed the same-bank thrash,
which is why the gap followed the pick core.

| run (75 MHz, defaults) | bursts / thread | W / R MB/s | ACT + row-lane ACT |
|---|---|---|---|
| proxy, filed size, today's tree | 4000 | 198.2 / 248.7 | 4,744 + 765 |
| proxy, board size, today's tree | 16000 | 287.8 / 288.0 | 916 + 1,429 |
| board `sku75iss018` | 16000 | 287.92 / 288.05 | -- |

Cycles 133,380 / 133,304 in the proxy against 133,371 / 133,308 on the board;
0 mismatched. No CSR or build-knob difference is needed to explain it. One
build difference exists and plays no part on this cell (one direction per
pass): the proxy builds `DIR_BATCH_MAX = 255` (`test_granite_char_perf.py:1322`)
where the board harness defaults to 0 (no cap).

Confirming run (env knobs only):
`TEST_FAMILIES=half_pair TEST_NUM_GEN=4 TEST_HALF_THREADS=4 TEST_HALF_BURSTS=16000 python3 -m pytest -q test_granite_char_perf.py::test_granite_char_perf`
in `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/dv/tests` (9 m 12 s, 1 passed).
