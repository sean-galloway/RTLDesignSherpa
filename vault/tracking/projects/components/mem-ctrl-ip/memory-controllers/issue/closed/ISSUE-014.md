# ISSUE-014: proposal: ADDR_MAP.hash_en resets to 0; an L2 client's write-backs land in its fills' bank

> Source: basalt TASK-007 step 1 (cache-ip), 2026-12-10. Filed by the basalt
> session as a PROPOSAL: the controller RTL is not ours to change.

**Priority:** P2 -- a reset value; no defect, a measured performance cost to any
cache client under the default map.
**Status:** closed (no action, 2026-12-21)
**Owner:** memory-controllers (decision); basalt supplies the evidence

## What was seen

Every controller here (gabbro, granite, pumice, scoria) resets `ADDR_MAP` to
the row-major map (`bank_lsb` = COL_WIDTH) with `hash_en` 0. Under that map a
set-associative cache's victim and the line that replaces it share the set
index and differ only in the tag, i.e. only in the row bits. On gabbro
(bank_lsb 10: byte [11:2] column, [14:12] bank, row from 15) basalt's set
index [13:6] puts every write-back in the bank the read fills are using, in
another row: each write-back closes the row the reads have open.

The field already exists (`bank ^= fold(row) ^ hash_seed`). With it set, the
victim moves to another bank. Genesys2 board, basalt_ab, shipped bitstream
(`Genesys2/cache-ip/basalt/build-gabbro/results/mcfg_2026-12-10/`), basalt /
bypass time on the read pass that evicts dirty lines (rd1):

| Row | hash_en 0 | hash_en 1 | rd1 ACT, 0 / 1 |
|---|---|---|---|
| 256k, read depth 1 | 1.508 | 1.427 | 4435 / 1182 |
| 256k, read depth 4 | 1.801 | 1.523 | 2147 / 456 |
| 256k, read depth 16 | 1.476 | 1.143 | 1036 / 413 |
| 1m, read depth 4 | 1.372 | 1.302 | 2929 / 1240 |

- No row was worse; the plain sequential bypass (a straight stream), the
  clean-victim pass and every cache-fitting row are unchanged (bypass rd1
  cycles within 0.1 %).
- gabbro's mean read latency in that pass, 256k depth 4: 31.7 -> 23.1 cycles.
- Repeated in the reversed order; the base rows are bimodal run to run
  (1.604 .. 1.647), the hash rows repeat to 0.001.

## Proposal

Reset `ADDR_MAP.hash_en` to 1 (seed 0) on gabbro, and on granite if the same
measurement holds there (same map and field; not measured: the Nexys A7 basalt
rig is build-only). pumice and scoria are research controllers: their call.

Things the owner must weigh, which the basalt session did not measure:
- the controller's own char suites (row_major / col_major / bank_interleave
  families) are built around the reset map; a hashed reset moves their bank
  pattern and their reference numbers;
- any host that assumes a fixed address-to-bank map (leveling, probe strides).

Until decided, the basalt Genesys2 rig writes `hash_en` 1 itself at init
(`bin/gabbro_cfgs.py` RIG_DEFAULT; `--mc-cfg base` restores the reset map).

## Resolves into

A task on gabbro (and granite) to change the reset value with its char
re-run, or a recorded no-action (clients set the CSR).

## Ruling 2026-12-21 (Micro Architect): the reset stays 0

"On if it is used the majority of the time, but mostly a don't care." It is not
used the majority of the time: only basalt's Genesys2 rig sets it
(`gabbro_cfgs.py` RIG_DEFAULT). Every other host, characterization flow and test
runs with 0, and their reference numbers are for that map. No RTL change; a
cache client sets the CSR, as basalt does.
