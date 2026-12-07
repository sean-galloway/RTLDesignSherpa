<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/cache-ip/basalt-wb-l2 — tasks

**Next ID: TASK-005** — never recycle a number, even when its item closed.

Planned work we have decided to do: a feature, a refactor, a migration, a cleanup. It starts from intent, not from a failure.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 1 | accepted, not started |
| [active/](active/) | 3 | in progress right now |
| [closed/](closed/) | 0 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **TASK-004** ([page](open/TASK-004.md)) — investigate restructuring the write path to reach 8 cycles a line (slot at WLAST, copy while beats arrive, the lookup on the WLAST cycle); measurements and a recommendation. Filed 2026-12-06 from ISSUE-006.

## Active

- **TASK-001** ([page](active/TASK-001.md)) — basalt v1, the memory-side write-back L2 per the D rulings (PRD v0.4, 2026-12-01): RTL, standalone transparency test, D9 observer, cache_sim parity, formal, onyx pair-rig, the Genesys2 reference rig with a latency stage and the Nexys A7 with granite. Done when PRD criteria 1-6 hold. Filed and started 2026-12-02; steps 1-5 done (RTL core and transparency test, D9 observer, cache_sim parity, formal, onyx pair rig).

- **TASK-002** ([page](active/TASK-002.md)) — cache-ip board work moves to the Genesys2 with gabbro DDR3: basalt at an EXT_AXI insertion point in gabbro's rig, a gabbro 1x4 bridge, 64-bit engines geared by gabbro. Filed 2026-12-04; started 2026-12-05.

- **TASK-003** ([page](active/TASK-003.md)) — a third write slot: `WR_SLOTS` 2 to 4 in basalt_ctrl, 2 unchanged cycle for cycle; DV, formal, the Genesys2 board A/B. Filed and started 2026-12-06 from ISSUE-006. Formal proven at 3 slots 2026-12-07 (generalised harness, `FWS`); left: the Micro Architect's pick of the rig value.

## Closed

(none)
