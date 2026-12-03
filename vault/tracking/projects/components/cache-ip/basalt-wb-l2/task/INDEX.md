<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/cache-ip/basalt-wb-l2 — tasks

**Next ID: TASK-002** — never recycle a number, even when its item closed.

Planned work we have decided to do: a feature, a refactor, a migration, a cleanup. It starts from intent, not from a failure.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 0 | accepted, not started |
| [active/](active/) | 1 | in progress right now |
| [closed/](closed/) | 0 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

(none)

## Active

- **TASK-001** ([page](active/TASK-001.md)) — basalt v1, the memory-side write-back L2 per the D rulings (PRD v0.4, 2026-12-01): RTL, standalone transparency test, D9 observer, cache_sim parity, formal, onyx pair-rig, the Genesys2 reference rig with a latency stage and the Nexys A7 with granite. Done when PRD criteria 1-6 hold. Filed and started 2026-12-02; steps 1-5 done (RTL core and transparency test, D9 observer, cache_sim parity, formal, onyx pair rig).

## Closed

(none)
