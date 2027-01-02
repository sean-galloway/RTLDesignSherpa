<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# projects/components/ecc-ip/bch — bugs

**Next ID: BUG-005** — never recycle a number, even when its item closed.

A DEFECT with a reproduction: something behaves wrongly and we can say what correct looks like. If you cannot state the expected behaviour, it is an ISSUE, not a bug.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 4 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 0 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **BUG-004** ([page](open/BUG-004.md)) — Chien TB scores full software locators above degree t against a truncated `(t+1)*m`-bit hardware input. Filed 2026-12-31.
- **BUG-003** ([page](open/BUG-003.md)) — flash AXI4-loop FULL requires 2064 message and 2112 codeword beats with only 2048 memory words; address truncation aliases earlier blocks. Filed 2026-12-31.
- **BUG-002** ([page](open/BUG-002.md)) — decoder AXIS overwrites a queued clean verdict with the following corrected verdict when one-beat-output blocks stall; clean-then-corrected replay confirmed. Filed 2026-12-31.
- **BUG-001** — every bch FUB test fails to import: `galois` is not in requirements.txt or the venv. Current audit found both dependencies pinned and imports working; clean regression reconciliation pending.
