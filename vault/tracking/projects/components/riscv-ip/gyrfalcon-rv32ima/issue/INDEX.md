<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/riscv-ip/gyrfalcon-rv32ima — issues

**Next ID: ISSUE-003** — never recycle a number, even when its item closed.

An anomaly, risk, or open question not yet diagnosed: it resolves INTO a bug, a task, or a recorded no-action.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 1 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 1 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **ISSUE-002** — core_props prove_flush, core_deep and rename_props flush/ckpt stopped at 30 minutes; recorded runtimes are longer

## Active

(none)

## Closed
- **ISSUE-001** — `fence` lets younger cached loads issue before older stores drain. Closed 2026-12-02: PRD §4.5 amended to the RTL; the load hold is a precondition of the §4.9 coherent-rig hook
