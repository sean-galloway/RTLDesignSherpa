<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/cache-ip/basalt-wb-l2 — tasks

**Next ID: TASK-006** — never recycle a number, even when its item closed.

Planned work we have decided to do: a feature, a refactor, a migration, a cleanup. It starts from intent, not from a failure.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 0 | accepted, not started |
| [active/](active/) | 3 | in progress right now |
| [closed/](closed/) | 2 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

## Active

- **TASK-001** ([page](active/TASK-001.md)) — basalt v1, the memory-side write-back L2 per the D rulings (PRD v0.4, 2026-12-01): RTL, standalone transparency test, D9 observer, cache_sim parity, formal, onyx pair-rig, the Genesys2 reference rig with a latency stage and the Nexys A7 with granite. Done when PRD criteria 1-6 hold. Filed and started 2026-12-02; steps 1-5 done (RTL core and transparency test, D9 observer, cache_sim parity, formal, onyx pair rig).

- **TASK-002** ([page](active/TASK-002.md)) — cache-ip board work moves to the Genesys2 with gabbro DDR3: basalt at an EXT_AXI insertion point in gabbro's rig, a gabbro 1x4 bridge, 64-bit engines geared by gabbro. Filed 2026-12-04; started 2026-12-05.

- **TASK-005** ([page](active/TASK-005.md)) — over-capacity read misses (rd2) are 1.35-1.46x the bypass on the board: about +12.4 cycles of miss latency at depth 1-4, the MSHR bound at depth 16, and one read per ID on fixed rows. Budget the miss path, then recommend. Filed 2026-12-07 from TASK-004; started 2026-12-07.

## Closed

- **TASK-004** ([page](closed/TASK-004.md)) — write path to 8 cycles a line over capacity. Filed 2026-12-06 from ISSUE-006. Closed 2026-12-07: the write copy follows the victim copy-out, back-to-back copy engine, pipelined drain, VICTIM_DEPTH 1..8. Board 8.07-8.12 a line (0.96-1.01x the bypass); the Micro Architect confirmed 3 slots with victim 8 on the rig.

- **TASK-003** ([page](closed/TASK-003.md)) — a third write slot: `WR_SLOTS` 2 to 4 in basalt_ctrl, 2 unchanged cycle for cycle; DV, formal, the Genesys2 board A/B. Filed and started 2026-12-06 from ISSUE-006. Closed 2026-12-07: formal proven at 3 slots (generalised harness, `FWS`); the Micro Architect keeps the rig at 3.
