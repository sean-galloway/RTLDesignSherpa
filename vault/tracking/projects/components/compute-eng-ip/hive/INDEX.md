<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# projects/components/compute-eng-ip/hive — tasks

**Next ID: TASK-002** — never recycle a number, even when its item closed.

Each item is **its own file**, `<ID>.md`, inside the directory for its state. Moving an item between states is `git mv`.

| State | Count | What |
|---|---|---|
| [open/](task/open/) | 1 | accepted, not started |
| [active/](task/active/) | 0 | in progress right now |
| [closed/](task/closed/) | 0 | done (kept for history) |
| [dropped/](task/dropped/) | 0 | ended without completing |
| [deferred/](task/deferred/) | 0 | parked pending a named condition |

## Open

- **TASK-000** — hive Phase 1 RTL: finish the five blocks and close the CN-04 rotation issue
- **TASK-001** — HIVE-C on peregrine (`CORE_FLAVOR=peregrine`), VexRiscv retired; moved from riscv-ip/peregrine-rv32im TASK-004

## Bugs

- **BUG-001** — `axis_injector` overwrites a stalled packet on a later commit
- **BUG-002** — `ctrl_net_slave` cannot select the register addressed by OP_READ_REG

## Issues

- **ISSUE-001** — packet strobes can be lost across `traffic_counter` clock domains
- **ISSUE-002** — urgent traffic can starve non-urgent HIVE uplinks
