# ISSUE-004: the granite perf proxy does not reproduce the board on multi-thread half-burst -- 67 / 94 MB/s in sim against 282-290 on the board

> Source: memory-controllers MC-031 investigation (filed in the granite lane: one controller), 2026-11-30.

**Priority:** P2 -- the proxy is the board-free gate for granite perf work;
on this family it predicts a 4x collapse the board does not show, so any
granite A/B on the thread profiles from the proxy is unusable until this is
explained.
**Status:** open 2026-11-30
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
