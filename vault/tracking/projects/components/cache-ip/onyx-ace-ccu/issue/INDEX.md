<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/cache-ip/onyx-ace-ccu — issues

**Next ID: ISSUE-005** — never recycle a number, even when its item closed.

An anomaly, risk, or open question not yet diagnosed: it resolves INTO a bug, a task, or a recorded no-action.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 1 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 3 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **ISSUE-004** ([page](open/ISSUE-004.md)) — onyx's absorption writes go to memory as Device (AWCACHE 0000), so an L2 below onyx (basalt) evicts its copy and passes each one through; correct, but a cost to basalt's measured claim. Filed 2026-12-02 from basalt TASK-001 step 5

## Active

(none)

## Closed

- **ISSUE-003** ([page](closed/ISSUE-003.md)) — the gather bound G3 (a CD beat refused at most SIG cycles) is BMC-clean through steps 34 / 21 / 20 at N = 2 / 3 / 4 but not proven; open question whether three IO-owned slots can owe CRs at once (SIG = 1 at N = 3). Filed 2026-11-30 at TASK-001's close. **Closed 2026-12-01:** G3 PROVEN by k-induction at N = 2 / 3 / 4 with three IO write-port lemmas; the three-IO-slot state is unreachable; no RTL change
- **ISSUE-002** ([page](closed/ISSUE-002.md)) — a snarfed write-back victim still drains after passing the line dirty; wider than filed: a coherence bug between any two writers, reproduced with two caches as jet-prime BUG-002. Resolved 2026-11-24 on both sides (the cache ends a passed-on entry; onyx and the pair fabric order same-line write-backs by presentation); closed 2026-11-25 on the proofs (filed 2026-11-23)
- **ISSUE-001** ([page](closed/ISSUE-001.md)) — onyx's observer put per-transaction classes on the low-bandwidth MonBus with no class knob; closed 2026-11-22 into TASK-001 step 6c: the ocelus mask layers on `onyx_monlite`, reset to the rare class (filed 2026-11-22)
