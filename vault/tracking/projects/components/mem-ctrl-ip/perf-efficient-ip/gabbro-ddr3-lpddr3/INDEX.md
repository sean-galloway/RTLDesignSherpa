---
title: gabbro-ddr3-lpddr3 tasks
summary: Task rollup for the gabbro-ddr3-lpddr3 product (projects/components/mem-ctrl-ip/perf-efficient-ip/gabbro-ddr3-lpddr3).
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

None. TASK-001 (gabbro on Genesys2: DDR3 blocks to common-ip, core / CSRs /
DV, board with the row lane at 100 MHz) closed 2026-12-21; gabbro stays on the
per-bank FIFO store (MC-046 dropped).
