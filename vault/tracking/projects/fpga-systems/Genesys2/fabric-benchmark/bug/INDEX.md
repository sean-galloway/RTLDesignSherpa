<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# projects/fpga-systems/Genesys2/fabric-benchmark — bugs

**Next ID: BUG-002** — never recycle a number, even when its item closed.

A DEFECT with a reproduction: something behaves wrongly and we can say what correct looks like. If you cannot state the expected behaviour, it is an ISSUE, not a bug.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 0 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 1 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

(none)

## Active

(none)

## Deferred

(none)

## Closed

- **BUG-001** ([page](closed/BUG-001.md)) — `test_fb_fabric[litex-gate]` hung until the sim timeout: the TB took the BFM's address timeout as proof of 'never accepted', and the BFM now holds VALID (RDS-DV b6484a4). Fixed in the TB, closed 2026-12-06.
