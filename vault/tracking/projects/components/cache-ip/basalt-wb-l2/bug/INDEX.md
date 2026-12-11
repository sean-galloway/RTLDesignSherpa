<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/cache-ip/basalt-wb-l2 — bugs

**Next ID: BUG-003** — never recycle a number, even when its item closed.

A DEFECT with a reproduction: something behaves wrongly and we can say what correct looks like. If you cannot state the expected behaviour, it is an ISSUE, not a bug.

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

- **BUG-002** -- test_basalt_flush's reordering guard fails all six FULL depth-2 counter-ID cells (0 mismatches;
  fails the same on the commit that added the test). Test bound or read-table pick. [open/BUG-002.md](open/BUG-002.md).

## Active

(none)

## Closed

- **BUG-001** ([page](closed/BUG-001.md)) — the flush read 1,984 of 2,048 beats "wrong" with depth 8 and counter IDs. Not a basalt defect: the engines' read checker matched R in AR order against basalt's legal cross-ID reorder; fixed as rtl/amba BUG-043. Closed 2026-12-06.
