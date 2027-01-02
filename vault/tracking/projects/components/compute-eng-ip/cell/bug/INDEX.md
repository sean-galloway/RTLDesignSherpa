<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# projects/components/compute-eng-ip/cell — bugs

**Next ID: BUG-007** — never recycle a number, even when its item closed.

A DEFECT with a reproduction: something behaves wrongly and we can say what correct looks like. If you cannot state the expected behaviour, it is an ISSUE, not a bug.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 6 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 0 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **BUG-001** -- test_cell has no `full` level: the full cell fails at module load (KeyError)
- **BUG-002** -- wrong-destination multi-beat MEM packets write input memory
- **BUG-003** -- multi-beat CFG packets strand `in_pkt` and block later traffic
- **BUG-004** -- odd-address read permanently suppresses ARREADY
- **BUG-005** -- soft reset is level-held and does not clear IRQ_STATUS
- **BUG-006** -- out-of-range MEM payload wraps address and overwrites earlier lines

## Active

(none)

## Closed

(none)
