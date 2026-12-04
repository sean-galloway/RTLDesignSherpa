# ISSUE-005: basalt takes 2.6-3.6x the bypass's time for a pass of allocating writes at depth 4 and 16 on rig (b)

**Priority:** P2
**Status:** open
**Owner:** TBD

Filed 2026-12-03 from basalt ISSUE-002's close-out. Seen on every rig (b) A/B
run since step 7 (`NexysA7/cache-ip/basalt/build-granite/results/basalt_ab_*.json`,
the `wr` pass); not recorded until now. The first write pass of each row
writes a cold region, so every write allocates.

## What was measured

Rig (b) A/B, `results/basalt_ab_20261203_211845.json` (build after ISSUE-002 and
ISSUE-004), cycles of the write pass, basalt / bypass:

| Region | Depth 1 | Depth 4 | Depth 16 |
|---|---|---|---|
| 16 KB - 128 KB (fit) | 0.98 | 2.61-2.64 | 2.61-2.64 |
| 256 KB | 1.15 | 3.18 | 3.18-3.19 |
| 1 MB | 1.27 | 3.59 | 3.59 |

: Rig (b) write pass, basalt / bypass (counter and fixed ID alike)

At zero delay (`test_basalt_latency`) an allocating whole-line write takes 21
cycles from AW to B, 13 of them after `WLAST`.

## What is known

- basalt takes one upstream write at a time (`s_axi_awready` only with the
  write slot idle, MAS 2.6), and granite's engines keep several writes in
  flight. At depth 1 the two sides are level; from depth 4 the bypass
  pipelines and basalt does not.
- An allocating write is still looked up after `WLAST`. ISSUE-002's early
  lookup only covers hits, because alloc against pass depends on the
  strobes. It is then copied into the way after its verdict.
- Over capacity, the victims' drains add memory writes to the same pass.

## What would settle it

Either a measurement showing which of the two dominates on rig (b) (the one
write at a time, or the post-`WLAST` lookup and copy), followed by the change
for it, or a decision that this is v1's recorded cost. The options, in
growing size:

- An early lookup for an allocating write whose AW is a whole line
  write-back. It reserves the way at the AW and starts the victim. If the
  strobes turn out partial, it falls back to a fill-and-merge.
- A second write slot (two W line buffers), so a write can be taken while
  the previous one is copied.
