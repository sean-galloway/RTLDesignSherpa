<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# gabbro-ddr3-lpddr3 — tasks

**Next ID: TASK-002** — never recycle a number, even when its item closed.

Planned work we have decided to do: a feature, a refactor, a migration, a
cleanup. It starts from intent, not from a failure.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one
state by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 0 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 1 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

None yet.

## Active

None.

## Closed

- **TASK-001** -- gabbro, the DDR3 product: granite's composition on the DDR3
  stack, Genesys2 board; scoria's DDR3 blocks promoted to common-ip. On the
  board since 2026-12-04; per-bank FIFO store (ruled 2026-12-20). CLOSED 2026-12-21.
  [closed/TASK-001.md](closed/TASK-001.md).
