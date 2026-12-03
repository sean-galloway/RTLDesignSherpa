# ISSUE-002: with memory close, basalt costs the dual write-heavy rows up to 1.67x though it serves them without memory traffic

**Priority:** P2
**Status:** open
**Owner:** TBD

Filed 2026-12-03 from basalt TASK-001 step 6, the second board run (build
`l2b`, onyx BUG-009 fixed). Results:
`projects/fpga-systems/Genesys2/cache-ip/ref/results/perf_sweep_{onyx,onyxl2}_l2b_*`,
tables from `ref/bin/l2_compare.py --bin l2b`.

## What was measured

Cycles per transaction, SEL 6 (onyx + basalt) over SEL 4 (onyx), dual
sweep and hot set:

| Row | Depth | lat 0 | lat 16 | lat 32 | lat 64 | lat 128 |
|---|---|---|---|---|---|---|
| hot16_we179 | 1 | 1.167 | 0.976 | 0.802 | 0.575 | 0.360 |
| hot16_we179 | 16 | 1.576 | 1.571 | 1.526 | 1.290 | 0.829 |
| r64k_we255 | 1 | 1.370 | 1.164 | 0.978 | 0.743 | 0.497 |
| r64k_we255 | 16 | 1.669 | 1.675 | 1.680 | 1.670 | 1.613 |
| r16k_we64 | 16 | 1.190 | 1.188 | 1.197 | 1.157 | 1.065 |

On the hot set basalt serves everything: 100% read hits, every absorption
and write-back a write hit, and 0 memory reads and 0 memory writes. Without
basalt memory sees about 25,000 reads and 20,000 writes. The cycles go up
anyway, by 1.17x at depth 1 and 1.58x at depth 16, with memory 0 cycles
away.

## What is known

- A read hit costs 2.0 cycles per onyx transaction over the block RAM at
  latency 0 (single-core sweep, depth 1; 2.0 in sim as well).
- onyx's write port carries one write burst at a time, system-wide, from
  selection to `BRESP` (onyx MAS 2.6), so every cycle basalt adds to a
  write hit's `BRESP` is serial across both cores.
- A single core shows it once it keeps many writes in flight: r64k_we255
  in the single-core sweep is 1.095 at depth 1 but 1.514 at depth 16 at
  latency 0 (0.895 at 128). The read-heavy rows stay within 1.06-1.12 at
  latency 0.

## Not known

Where the write-side cycles go: basalt's W line buffer, the classify, the
array merge, or the `BRESP` timing (MAS 2.x, the write slot). The next step
is to measure a write hit's AW-to-B latency in basalt against the block
RAM's, in sim on the rig (SEL 6 against SEL 4). Then decide whether it is a
basalt change, an onyx change, or the recorded cost of an L2 below a
one-write port.
