---
title: gabbro-ddr3-lpddr3 tasks
summary: Task rollup for the gabbro-ddr3-lpddr3 product (projects/components/mem-ctrl-ip/product-ip/gabbro-ddr3-lpddr3).
---

# gabbro-ddr3-lpddr3 — task rollup

**Next ID: TASK-002** — never recycle a number, even when its task closed.

**Every item is its own file**, `<ID>.md`, filed under the directory for its
state (`open/`, `active/`, `closed/`, `dropped/`, `deferred/`). Moving an
item between states is `git mv`, so an item is in exactly one state by
construction.

## Lanes

| Lane | For | Next ID |
|---|---|---|
| [task/](task/INDEX.md) | planned work we decided to do | `TASK-002` |

## Open shortlist

- TASK-001 (active, 2026-12-03): gabbro on Genesys2 -- DDR3 blocks to
  common-ip, gabbro core / CSRs / DV, then board. Built and on the board
  (row lane, 100 MHz, 2026-12-04); stays on the per-bank FIFO store (MC-046
  not taken, 2026-12-20). Left: the `windows` / `mixed_bl8` read gap.
