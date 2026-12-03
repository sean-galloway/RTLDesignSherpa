<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/cache-ip/onyx-ace-ccu — bugs

**Next ID: BUG-010** — never recycle a number, even when its item closed.

A DEFECT with a reproduction: something behaves wrongly and we can say what correct looks like. If you cannot state the expected behaviour, it is an ISSUE, not a bug.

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

- **BUG-009** ([page](closed/BUG-009.md)) — an absorption was written with AWCACHE = 0000 (Device), so a cache below onyx would not allocate it; now `4'b1111` and the requester's AWPROT. Found 2026-12-01 by the basalt guideline audit; **fixed and closed 2026-12-03** with basalt TASK-001 step 6 (on the board every absorption became a basalt write hit; the hot set's memory traffic went to 0)
- **BUG-001** ([page](closed/BUG-001.md)) — a killed upgrade's CleanUnique, snooped as MakeInvalid, dropped the stores of a peer that took the line Modified in between; now snooped CleanInvalid (IHI 0022). Found and fixed 2026-11-26 by the core-alone rig; closed 2026-11-27 on the proofs (`prove` and `prove_book` PASS on the fixed flat)
- **BUG-002** ([page](closed/BUG-002.md)) — a memory read could issue while a write to the same line was in flight on the memory port, returning pre-write bytes; the read now waits out the write port's burst to its line. Found and fixed 2026-11-26 by the core-alone rig; closed 2026-11-27 on the proofs (`prove` and `prove_book` PASS on the fixed flat)
- **BUG-003** ([page](closed/BUG-003.md)) — a stale write-back drain held behind a newer owner's absorption landed after it (a third requester needed: the IO port); an old write-back now goes first and the absorption waits for it. Found and fixed 2026-11-26 by the pair rig's full level; closed 2026-11-27 on the proofs (`prove` and `prove_book` PASS on the fixed flat)
- **BUG-004** ([page](closed/BUG-004.md)) — the grant's rotating pointer plus the per-line lock can starve a requester on a contended line (an IO polling a line overtakes cache 0 without bound). Found 2026-11-27 by the liveness harness (L1b). **Fixed 2026-11-28**; closed 2026-11-28 on the safety re-proofs (`prove`, `prove_book` PASS at N = 2, 3, 4)
- **BUG-005** ([page](closed/BUG-005.md)) — two yielding same-line write-backs can block each other forever at the write port (`r_aw_yield` re-arms while any same-line AW is presented); N >= 3, or N = 2 with back-to-back same-line AWs. Found 2026-11-27 by the liveness harness (L4.yield). **Fixed 2026-11-28**; closed 2026-11-28 on the safety re-proofs (`prove`, `prove_book` PASS at N = 2, 3, 4)
- **BUG-006** ([page](closed/BUG-006.md)) — a replay can starve behind its requester's streaming memory beats (`r_rpl_hold` arms only after a refused replay beat). Found 2026-11-27 by the liveness harness (L2.rpl). **Fixed 2026-11-28**; closed 2026-11-28 on the safety re-proofs (`prove`, `prove_book` PASS at N = 2, 3, 4)
- **BUG-007** ([page](closed/BUG-007.md)) — the absorption pick is lowest-slot-first; a due absorption starves behind re-granted lower slots. Found 2026-11-29 by the liveness harness (`ap_l2_absovt`, step 33, N = 2 / 3). **Fixed 2026-11-29** (918f8e5e6, the hybrid slot pick); closed 2026-11-30 on the overtake bounds (tight) and the safety re-proofs
- **BUG-008** ([page](closed/BUG-008.md)) — the replay load is lowest-slot-first; a requester's replay starves behind its own lower slots. Found 2026-11-29 by the liveness harness (`ap_l2_rplovt` step 24 at K = 4; `ap_l2_rpl` step 70 at K = 1). **Fixed 2026-11-29** (918f8e5e6, the hybrid slot pick); closed 2026-11-30 on the overtake bounds and the safety re-proofs
