<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/cache-ip/basalt-wb-l2 — tasks

**Next ID: TASK-010** — never recycle a number, even when its item closed.

Planned work we have decided to do: a feature, a refactor, a migration, a cleanup. It starts from intent, not from a failure.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 0 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 9 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

(none)

## Active


(none)

## Closed

- **TASK-009** ([page](closed/TASK-009.md)) — replace the basalt latency wrappers' hard-coded gate level with a real REG_LEVEL grid and TEST_LEVEL-dependent work. Filed 2026-12-30. CLOSED 2026-12-30.
- **TASK-002** ([page](closed/TASK-002.md)) — cache-ip board work on the Genesys2 with gabbro DDR3: basalt at an EXT_AXI insertion point in gabbro's rig, a gabbro 1x4 bridge, 64-bit engines geared by gabbro; larger caches 256 KB / 8 ways and 512 KB / 16 ways built and board-passed. Filed 2026-12-04; started 2026-12-05; closed 2026-12-18 by the Micro Architect.
- **TASK-001** ([page](closed/TASK-001.md)) — basalt v1, the memory-side write-back L2 per the D rulings. PRD criteria 1-6 hold; T1 data integrity is off formal by decision. Closed 2026-12-18, when ISSUE-001 (criterion 3's time bounds) closed.
- **TASK-008** ([page](closed/TASK-008.md)) — the book-conformance chapter and the drifted HAS chapters brought to the MAS and RTL, the owner rule restored, and the block diagram redrawn as built (two fresh-reviewer rounds). Closed 2026-12-12 on the Micro Architect's word.

- **TASK-007** ([page](closed/TASK-007.md)) — the DRAM row cost of dirty write-backs interleaved with read fills. Filed 2026-12-09, started 2026-12-10. Closed 2026-12-11 by the Micro Architect: gabbro's row-major map put every victim in its fill's bank, fixed by ADDR_MAP.hash_en on the rig (reset-value proposal memory-controllers ISSUE-014); basalt's 11-cycle copy wait removed (a dirty fill's AR leaves once the copy-out started), board rd1 256k d1 1.427 -> 1.255x the bypass, no area change. Batched drains not taken.

- **TASK-006** ([page](closed/TASK-006.md)) — a memory AR issued in parallel with the lookup, to hide the 4 lookup cycles in front of every read miss. Filed and started 2026-12-09 when TASK-005 closed. Closed 2026-12-10, taken: SPEC_EN 1 and cfg_spec_mode 1 (predicted, victim-filtered) are the defaults. On the Genesys2 board rd2 drops 4-6% (1m d4 counter 1.277x -> 1.228x the bypass) with no wasted read, and rd1 is never slower. Builds close 100 MHz on the Genesys2 and 75 MHz on the Nexys A7, for about +270 LUT. The skip path is proved by k-induction (12/12 unbounded at FSPEC 1).

- **TASK-005** ([page](closed/TASK-005.md)) — over-capacity read misses vs the bypass. Filed and started 2026-12-07 from TASK-004. Closed 2026-12-09: (a)+(b) taken (miss AR to first R 14 -> 12); on the board with gabbro's fast-read release fix, rd2 1.277x the bypass at 1m d4 counter and 1.375x on fixed rows, rd1 fixed rows faster than before the task. (c)-(f) not taken; the lookup itself goes to TASK-006.

- **TASK-004** ([page](closed/TASK-004.md)) — write path to 8 cycles a line over capacity. Filed 2026-12-06 from ISSUE-006. Closed 2026-12-07: the write copy follows the victim copy-out, back-to-back copy engine, pipelined drain, VICTIM_DEPTH 1..8. Board 8.07-8.12 a line (0.96-1.01x the bypass); the Micro Architect confirmed 3 slots with victim 8 on the rig.

- **TASK-003** ([page](closed/TASK-003.md)) — a third write slot: `WR_SLOTS` 2 to 4 in basalt_ctrl, 2 unchanged cycle for cycle; DV, formal, the Genesys2 board A/B. Filed and started 2026-12-06 from ISSUE-006. Closed 2026-12-07: formal proven at 3 slots (generalised harness, `FWS`); the Micro Architect keeps the rig at 3.
