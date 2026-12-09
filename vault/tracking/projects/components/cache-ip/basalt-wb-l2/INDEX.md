---
title: cache-ip/basalt-wb-l2 tasks
summary: Task rollup for the basalt memory-side write-back L2 (projects/components/cache-ip/basalt-wb-l2).
---

# projects/components/cache-ip/basalt-wb-l2 — task rollup

**Every item is its own file**, `<ID>.md`, filed under the directory for its
state (`open/`, `active/`, `closed/`, `dropped/`). Moving an item between states
is `git mv`, so an item is in exactly one state by construction.

## Lanes

| Lane | open | active | closed | dropped | deferred |
|---|---|---|---|---|---|
| [task/](task/INDEX.md) | 0 | 3 | 3 | 0 | 0 |
| [bug/](bug/INDEX.md) | 0 | 0 | 1 | 0 | 0 |
| [issue/](issue/INDEX.md) | 1 | 0 | 5 | 0 | 0 |

Counts exclude the reserved `-000` template in each lane. **Each lane
carries its own `Next ID`** — see the lane INDEXes.

Item numbers are scoped to THIS area AND to its lane. Cite one from outside as
"cache-ip/basalt-wb-l2 TASK-001".

## Created 2026-10-31
