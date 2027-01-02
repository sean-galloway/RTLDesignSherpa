<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/cache-ip/onyx-ace-ccu — tasks

**Next ID: TASK-004** — never recycle a number, even when its item closed.

Planned work we have decided to do: a feature, a refactor, a migration, a cleanup. It starts from intent, not from a failure.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 1 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 2 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **TASK-003** ([page](open/TASK-003.md)) — re-prove onyx safety/liveness on current flats; recorded N=2 PASS names older flat `f77bfd0f`, current is `ace3863c`. Filed 2026-12-30.

## Active

(none)

## Closed

- **TASK-002** ([page](closed/TASK-002.md)) — require positive ACE compliance-check counts in the onyx pair rig, following the snoop-gather rig's existing pattern. Filed 2026-12-30. CLOSED 2026-12-30.
- **TASK-001** ([page](closed/TASK-001.md)) — onyx v1, the ACE coherency unit per the D rulings (PRD v0.7, 2026-11-20): N-port culsans-shape CCU decoding RNSD/RU/CU/WB/Evict, broadcast snoop, tagged gather from a transaction table, per-address scoreboard, adjudicated data source with the memory read alongside the snoop and a deferred-read mode, monlite taps behind USE_MONITOR; the existing ACE BFM (RDS-DV, 2026-10-05) verified on onyx's gather shapes first, then the core generalizing `jet_prime_pair_fabric` to N ports on real ACE signaling, the D7 adapter for jet-prime, a fabric-style formal argument, Pattern-B DV, the reference rig with two jet-primes and the Genesys2 sweeps. Done when PRD criteria 1-6 hold, the sixth being cycles per transaction equal to the pair fabric it replaces. Filed 2026-11-20. **Closed 2026-11-30:** criteria 1, 2 and 4-6 met; criterion 3 met except the gather bound G3 (onyx ISSUE-003), proven 2026-12-01 when ISSUE-003 closed.
