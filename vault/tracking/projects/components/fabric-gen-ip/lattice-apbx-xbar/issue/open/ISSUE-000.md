# ISSUE-000: TEMPLATE — copy this file, never file against it

**Priority:** P3
**Status:** open
**Owner:** TBD

ID 000 is a reserved dummy in every area and every lane. Real issues start at ISSUE-001.

**What belongs in this lane:** an observed problem that is not yet a diagnosed defect or a decided piece of work: an anomaly, a risk, an open question. It RESOLVES INTO a bug, a task, or a recorded no-action.

## How to file one

1. `bin/check_task_ids.py --next projects/components/fabric-gen-ip/lattice-apbx-xbar/issue` gives the ID.
2. Copy this file to `open/<ID>.md`, then make the H1 `# <ID>: <title>`.
3. Bump `Next ID:` and add the item to `issue/INDEX.md`.

Move states with `git mv open/<ID>.md active/<ID>.md`; keep the status line in step with the directory.
