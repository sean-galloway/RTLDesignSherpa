<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/cache-ip/onyx-ace-ccu — issues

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

- **ISSUE-006** ([page](closed/ISSUE-006.md)) — N3 liveness: a snoop answer against a fabric that holds R behind the snoop is unproven. Filed 2026-12-14 from the N3 ruling. **2026-12-19:** assume-guarantee split done: every cache proven to answer with its fill R held anywhere (prove_rstall); onyx DEFER_AR=0 deadlocks only against a cache that breaks IHI0022E C6.6.1 (prove_mf_ilv trace); E-scale gap recorded; **Closed 2026-12-20** on the Micro Architect's word.
- **ISSUE-005** ([page](closed/ISSUE-005.md)) — D8 rested on a PROPOSED invariant and N3 (pending-fill rule) was open. Invariant 5 ratified 2026-12-11; N3 decided 2026-12-14 with amber BUG-009 (fabric liveness split to ISSUE-006). Closed 2026-12-14 on the Micro Architect's word.
- **ISSUE-004** ([page](closed/ISSUE-004.md)) — onyx's absorption writes went to memory as Device (AWCACHE 0000). Filed 2026-12-02 from basalt TASK-001 step 5; **closed 2026-12-03 as a duplicate of BUG-009**, fixed the same day
- **ISSUE-003** ([page](closed/ISSUE-003.md)) — the gather bound G3 (a CD beat refused at most SIG cycles) is BMC-clean through steps 34 / 21 / 20 at N = 2 / 3 / 4 but not proven; open question whether three IO-owned slots can owe CRs at once (SIG = 1 at N = 3). Filed 2026-11-30 at TASK-001's close. **Closed 2026-12-01:** G3 PROVEN by k-induction at N = 2 / 3 / 4 with three IO write-port lemmas; the three-IO-slot state is unreachable; no RTL change
- **ISSUE-002** ([page](closed/ISSUE-002.md)) — a snarfed write-back victim still drains after passing the line dirty; wider than filed: a coherence bug between any two writers, reproduced with two caches as jet-prime BUG-002. Resolved 2026-11-24 on both sides (the cache ends a passed-on entry; onyx and the pair fabric order same-line write-backs by presentation); closed 2026-11-25 on the proofs (filed 2026-11-23)
- **ISSUE-001** ([page](closed/ISSUE-001.md)) — onyx's observer put per-transaction classes on the low-bandwidth MonBus with no class knob; closed 2026-11-22 into TASK-001 step 6c: the ocelus mask layers on `onyx_monlite`, reset to the rare class (filed 2026-11-22)
