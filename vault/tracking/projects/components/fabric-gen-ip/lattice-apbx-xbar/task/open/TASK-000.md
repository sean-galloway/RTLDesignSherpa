# TASK-000: TEMPLATE — copy this file, never file against it

**Priority:** P3
**Status:** open
**Owner:** TBD

ID 000 is a reserved dummy in every area and every lane. Real tasks start at TASK-001.

**What belongs in this lane:** planned work we have decided to do: a feature, a refactor, a migration, a cleanup. It starts from intent, not from a failure.

## How to file one

1. `bin/check_task_ids.py --next projects/components/fabric-gen-ip/lattice-apbx-xbar/task` gives the ID.
2. Copy this file to `open/<ID>.md`, then make the H1 `# <ID>: <title>`.
3. Bump `Next ID:` and add the item to `task/INDEX.md`.

Move states with `git mv open/<ID>.md active/<ID>.md`; keep the status line in step with the directory.
