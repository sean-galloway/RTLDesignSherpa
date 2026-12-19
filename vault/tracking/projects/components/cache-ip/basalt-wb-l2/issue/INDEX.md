<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/cache-ip/basalt-wb-l2 — issues

**Next ID: ISSUE-007** — never recycle a number, even when its item closed.

An anomaly, risk, or open question not yet diagnosed: it resolves INTO a bug, a task, or a recorded no-action.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 0 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 6 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

(none)

## Active

(none)

## Closed

- **ISSUE-001** ([page](closed/ISSUE-001.md)) — the MSHR, victim and write-response time bounds (PRD criterion 3, T6). A read could re-block a waiting write without limit. The fixes were the write claim and sticky wake, the W_WALK, younger-write and read-slot victim claims, G1's walk slot and the read slot's turn. The bounds harness proves MSHR < 626, victim < 206 and BRESP within 5,467,636 cycles of WLAST, under a fair environment. Closed 2026-12-18 (the Micro Architect)
- **ISSUE-006** ([page](closed/ISSUE-006.md)) — allocating writes took 11 cycles a line against the bypass's 8 at depth 4 and 16 (Genesys2 board): each write holds one of two slots AW to B for about 21 cycles. The copy-start trim took a cycle a write (84f90fc24); resolved into basalt TASK-003 (a third write slot) and TASK-004 (investigate reaching 8). Closed 2026-12-06
- **ISSUE-005** ([page](closed/ISSUE-005.md)) — a pass of allocating writes took 2.6-3.6x the bypass at depth 4 and 16 on rig (b): one upstream write at a time; fixed 2026-12-04 by a second write slot (fit rows 2.61-2.64 -> 1.31-1.32, 22.0 -> 11.0 cycles a line), both rigs passed; formal on that RTL proven unbounded 2026-12-05, T1 off formal (Micro Architect). Closed 2026-12-05
- **ISSUE-002** ([page](closed/ISSUE-002.md)) — with memory close, basalt cost the dual write-heavy rows up to 1.67x; fixed 2026-12-03 by the early write lookup (a write hit takes its way from the cycle after AW and streams beats in): rig (a) l2d dual worst at latency 0 1.748 -> 1.190, a line write hit 21 -> 13 cycles AW to B. Allocating writes split out as ISSUE-005. Closed 2026-12-03
- **ISSUE-004** ([page](closed/ISSUE-004.md)) — basalt's Artix-7 margin at 75 MHz depended on the implementation flow; fixed 2026-12-03 with four structural cuts (the R pick readiness flop, registered owner compares, the registered tag write, registered counter strobes): out of context +0.373 ns default flow, +0.226..+0.252 ns over three board-flow placements; rig (b) +0.170..+0.465 ns. Formal suite in. Closed 2026-12-03
- **ISSUE-003** ([page](closed/ISSUE-003.md)) — basalt missed 75 MHz on the Nexys A7 by 2.2 ns; fixed 2026-12-03 (d9fbb3cb5): the lookup compare cycle, the registered LRU update, the response table's two-stage R path. Three placements +0.102..+0.340 ns under the 0.2 ns budget; formal suite in. Closed 2026-12-03
