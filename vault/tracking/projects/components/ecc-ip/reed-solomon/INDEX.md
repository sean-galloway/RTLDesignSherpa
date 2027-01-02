# reed-solomon — task rollup

## Lanes

| Lane | open | active | closed | dropped | deferred |
|---|---|---|---|---|---|
| [task/](task/INDEX.md) | 5 | 0 | 4 | 0 | 1 |
| [bug/](bug/INDEX.md) | 5 | 0 | 0 | 0 | 0 |
| [issue/](issue/INDEX.md) | 0 | 0 | 0 | 0 | 0 |

Each item is its own file in the lane/state directory. See [the convention](../../../../INDEX.md) for definitions.

## Open shortlist

- **BUG-005** — erasure-unit FULL crashes the golden model on the `f_over` case.
- **BUG-004** — AXI4-loop and AXIS decoder TBs reject model-confirmed beyond-radius miscorrections.
- **BUG-003** — decoder AXIS queued TID/TDEST corruption, dynamically reproduced.
- **BUG-001** — decoder AXIS queued verdict overwrite, dynamically reproduced.
- **BUG-002** — shared AXI read engine never completes an empty job.
- **TASK-006** — convert fifteen raw reset blocks to the global macros.
- **TASK-007** — close DV reset-method and mid-block recovery gaps.
- **TASK-008** — add RS formal safety harnesses.
- **TASK-010** — update stale RS HAS adapter documentation.
- **TASK-009** — integrate ECC into standard lint/regression/coverage flows.
- **TASK-003** (deferred) — first consumer selection, pending a named memory-controller consumer.
