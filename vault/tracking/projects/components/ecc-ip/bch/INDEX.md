# bch — task rollup

## Lanes

| Lane | open | active | closed | dropped | deferred |
|---|---|---|---|---|---|
| [task/](task/INDEX.md) | 8 | 0 | 7 | 0 | 0 |
| [bug/](bug/INDEX.md) | 4 | 0 | 0 | 0 | 0 |
| [issue/](issue/INDEX.md) | 0 | 0 | 0 | 0 | 0 |

Each item is its own file in the lane/state directory. See [the convention](../../../../INDEX.md) for definitions.

## Open shortlist

- **BUG-004** — Chien TB scores out-of-contract locators above degree t.
- **BUG-003** — flash AXI4-loop FULL exceeds its 2048-beat test memories and wraps.
- **BUG-002** — decoder AXIS queued verdict overwrite, dynamically reproduced.
- **TASK-008** — convert seven raw reset blocks to the global macros.
- **TASK-009** — correct decoder block-buffer memory hints/reset behavior.
- **TASK-010** — make the BCH golden-model self-check enforce and classify its verdict.
- **TASK-011** — add mid-block reset and recovery tests.
- **TASK-012** — add BCH formal safety harnesses.
- **TASK-015** — add BCH AXI4 end-to-end error-injection coverage.
- **TASK-014** — correct BCH interface and verification documentation.
- **TASK-013** — add an ECC-specific Verilator resource policy.
- **BUG-001** — historical galois dependency failure; current imports work and clean regression reconciliation is pending.
