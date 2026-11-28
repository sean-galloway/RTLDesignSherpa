<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/riscv-ip/merlin-rv32i — issues

**Next ID: ISSUE-003** — never recycle a number, even when its item closed.

An anomaly, risk, or open question not yet diagnosed: it resolves INTO a bug, a task, or a recorded no-action.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 2 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 0 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **ISSUE-001** — the load-use stall compares the raw rs1/rs2 fields: a load followed by LUI/AUIPC/JAL or an I-type whose immediate bits equal its rd stalls for nothing (cost on real code not yet measured)
- **ISSUE-002** — the kestrel book's merlin teaser leaves out the load-to-branch interlock (2 bubbles at distance 0, 1 at distance 1); the MAS has it

## Active

(none)

## Closed

(none)
