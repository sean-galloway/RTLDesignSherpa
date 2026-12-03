<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/cache-ip/basalt-wb-l2 — issues

**Next ID: ISSUE-004** — never recycle a number, even when its item closed.

An anomaly, risk, or open question not yet diagnosed: it resolves INTO a bug, a task, or a recorded no-action.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 3 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 0 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **ISSUE-001** ([page](open/ISSUE-001.md)) — the MSHR, victim and write-response time bounds (PRD criterion 3, T6) are not yet proven by BMC at the formal geometry; k-induction (onyx ISSUE-003's route) or the rig latency tails. Filed 2026-12-02 from TASK-001 step 4
- **ISSUE-002** ([page](open/ISSUE-002.md)) — with memory close, basalt costs the dual write-heavy rows up to 1.67x though it serves them without memory traffic; where a write hit's cycles go is not yet measured. Filed 2026-12-03 from TASK-001 step 6
- **ISSUE-003** ([page](open/ISSUE-003.md)) — basalt misses 75 MHz on the Nexys A7 (Artix-7 -1) by 2.2 ns: the lookup verdict and the LRU update in one cycle (17 levels), the response table's ordering (20); PRD criterion 6 and rig (b) wait on a structural fix. Filed 2026-12-03 from TASK-001 step 7

## Active

(none)

## Closed

(none)
