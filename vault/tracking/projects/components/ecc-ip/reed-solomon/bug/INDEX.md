<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# projects/components/ecc-ip/reed-solomon — bugs

**Next ID: BUG-006** — never recycle a number, even when its item closed.

A DEFECT with a reproduction: something behaves wrongly and we can say what correct looks like. If you cannot state the expected behaviour, it is an ISSUE, not a bug.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 5 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 0 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **BUG-005** ([page](open/BUG-005.md)) — all four erasure-unit FULL profiles crash the golden model with `IndexError` on the `f=2t+1` case before functional reporting. Filed 2026-12-31.
- **BUG-004** ([page](open/BUG-004.md)) — AXI4-loop and AXIS decoder TBs demand uncorrectable for every beyond-radius erasure case; exact golden replays match the RTL's valid-codeword miscorrections. Filed 2026-12-31.
- **BUG-003** ([page](open/BUG-003.md)) — decoder AXIS corrupts queued TID/TDEST sidebands; two-block stall replay produced the first block's metadata twice. Filed 2026-12-31.
- **BUG-002** ([page](open/BUG-002.md)) — shared AXI read engine leaves `cfg_done=0` forever for a zero-beat job while the write engine completes; affects RS and BCH tops. Filed 2026-12-31.
- **BUG-001** ([page](open/BUG-001.md)) — decoder AXIS overwrites queued per-block verdicts for one-beat-output profiles under stall; clean-then-corrected replay confirmed. Filed 2026-12-31.
