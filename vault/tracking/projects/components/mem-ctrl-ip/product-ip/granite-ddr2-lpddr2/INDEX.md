---
title: granite-ddr2-lpddr2 tasks
summary: Task rollup for the granite-ddr2-lpddr2 product (projects/components/mem-ctrl-ip/product-ip/granite-ddr2-lpddr2).
---

# granite-ddr2-lpddr2 — task rollup

**Next ID: TASK-010** — never recycle a number, even when its task closed.

**Every item is its own file**, `<ID>.md`, filed under the directory for its
state (`open/`, `active/`, `closed/`, `dropped/`, `deferred/`). Moving an
item between states is `git mv`, so an item is in exactly one state by
construction.

## Lanes

| Lane | For | Next ID |
|---|---|---|
| [task/](task/INDEX.md) | planned work we decided to do | `TASK-010` |
| [bug/](bug/INDEX.md) | defects with a reproduction | `BUG-002` |
| [issue/](issue/INDEX.md) | undiagnosed problems | `ISSUE-006` |

## Open shortlist

Nothing open or active in any lane (checked 2026-12-20). ISSUE-003, ISSUE-004
and ISSUE-005 were filed and closed after the 2026-11-09 summary below (see
[issue/INDEX.md](issue/INDEX.md)). Granite's live work is tracked in the
cross-controller lanes (`memory-controllers/`): granite is on the per-bank FIFO
store again since 2026-12-18 (959490acf, MC-045 reverted), and the open items
that touch it there are BUG-010, BUG-012, BUG-020 (formal), ISSUE-019 and
MC-050.

No task open or active. TASK-003 (100 MHz, ahead of LiteDRAM) and TASK-007
(narrow beats, fixed by `mc_axi4_narrow_pack`) closed 2026-11-02; TASK-001,
TASK-002, TASK-006 and TASK-008 are closed. Two deferred: TASK-004 (timing
margin levers), TASK-009 (1:4 board first DQ word). TASK-005 (half-width
aggregator) dropped 2026-11-03: the store combiner does its job.
No bug open or active: BUG-001 (same-id write B order across banks; was
ISSUE-001, reproduced 2026-11-05) was fixed 2026-11-06 by the AW-order B release
queue and closed 2026-11-07. No open issue: ISSUE-002 (the 100 MHz board
"failure" of 2026-11-09) was the host running the 75 MHz read-path pair and was
closed the same day with the host fix. See
[bug/INDEX.md](bug/INDEX.md), [issue/INDEX.md](issue/INDEX.md), [task/INDEX.md](task/INDEX.md).
