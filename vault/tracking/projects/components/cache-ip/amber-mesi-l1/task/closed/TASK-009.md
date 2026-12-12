# TASK-009: a bounded post-ownership store commit window (Chinnakonda §8.1, §10.11)

> Source: the Chinnakonda conformance review of the cache-ip HAS/MAS (external review, 2026-12-10), each finding verified against the book (print section numbers) and the docs/RTL by the cache-ip session the same day.

**Priority:** P1
**Status:** closed (started and closed 2026-12-11)
**Owner:** cache-ip

## Why

Chinnakonda §8.1 (item 1, and item 4: hold snoops off "for a fixed number of cycles") and §10.11: once a store has ownership, it must complete before an incoming snoop can take ownership away. This covers ordinary stores and CleanUnique/ReadUnique upgrades, not only exclusives.

amber records it only as an exclusive-store hook (`amber_has/ch03_architecture/04_coherence_fsm.md:116`) and exercises snoop-killed upgrades (`amber_mas/ch05_verification/01_kmap_verdicts.md:104`, `UpgradeKilledByInvalidatingSnoop`). In the RTL `l1_control.sv:999-1001` (OH_MISS_FILL) checks `snoop_gnt` before `fill_seen_q && fill_done_q`, so a snoop still wins after the ownership response arrived and before the store commits; the store then replays and fetches again. FILL_WRITE -> REPLAY -> LOOKUP -> HIT_WR cannot be snooped, so only the response-to-commit window is open.

jet already has the fix: the commit-window gate (`jet_mas/ch02_blocks/01_jet_control.md:81`, :270-290), snoops held from the ownership grant to the commit retire (about 5 cycles), with a pending-snoop throttle bounding the total wait (added after formal L3 found a 113-cycle starvation).

## Plan

Port jet's gate and throttle to amber (or common-ip, if it is the shared control), correct the HAS's framing (ordinary stores too), keep the snoop-killed-upgrade verdicts that are still reachable outside the window.

## Done when

The window is in the RTL with its bound, a formal property shows an owned store commits before an invalidating snoop is answered and that the snoop wait is bounded (both mutation-checked), amber's regression is clean, and the HAS/MAS say so.

Validated in a small batch by a fresh reviewer given the book sections and the changed files, not this item's conclusions; the verdict is recorded here.

## Work (2026-12-11)

**RTL** (`common-ip/rtl/fub/l1_control.sv`). `sn_fill_ok` drops once the fill's response is complete (`fill_resp_done = fill_done_q || ctrl_fill_done`; `fill_done` is l1_fill's F_DONE, one cycle after RLAST). FILL_WRITE, REPLAY, LOOKUP and HIT_* already granted nothing, so a snoop waits for the IDLE after the commit: at most 6 cycles from the done cycle.

The window covers stores, upgrades and loads, as jet's gate does. It does not look at the snoop's address. Jet's pending-snoop throttle has no counterpart here, because a blocking cache completes one fill at a time.

The window opens where ACE first lets a same-line snoop in: after RACK, one cycle after RLAST (IHI0022E §C6). `l1_snoop_resp` pins SKID_DEPTH_AC to 2, the registered AC skid that brings such a snoop to control no earlier than F_DONE.

**Withdrawn: a hold from the first landed beat (PF_GUARD 1).** It was added in answer to the first review's G1 and committed in dc2c85806. The second review showed it bought nothing:
- ACE sends no same-line snoop between the first beat and RACK.
- amber's pair fabric never snoops a cache whose fill is in flight.

It also cost something. On fabrics that hold the shared R channel behind a pending CR (onyx, the jet-prime pair fabric), it made the owed beats wait on this cache's grant: a deadlock if memory reorders across IDs. And it made BUG-009's pending-fill answer path dead at PF_GUARD 1. It was removed.

**Formal** (`formal/amber/amber_control`).

The liveness harness runs on the PF_GUARD 0 and 1 flats (`_pfg` tasks, plus the `cover-live` target), depth 126, and passes:
- `ap_cw_no_grant`: no grant from the completion to the response.
- `ap_cw_bounded`: at most 5 non-snoop cycles.
- `ap_sn_wait_bounded`: a held snoop's CPU-side wait is at most 24.
- Both maxima are reached by covers, and 25 is unreachable.
- The window of a request killed by a snoop ordered earlier ends at its re-miss. So the two claims no longer lean on `as_replay_hits` (second review, G3).
- New assumption `as_acc_lookup_same_tags`: the LOOKUP after a non-fast accept sees the accept's tags. It is sound for the real array, which is not written between the two, and both reviews confirmed that. Without it, free tags alternate HIT_RD -> LOOKUP -> HIT_RD forever.

Mutants killed:
- the gate removed (`ap_cw_no_grant`);
- the gate on the latch only (`ap_cw_no_grant`);
- a stuck REPLAY (`ap_cw_bounded`).

The safety harness (exact tag model, PF_GUARD 0) adds `ap_cw_owned_store_hits` and `ap_cw_owned_no_refill`: a write whose fill commits with no snoop effect recorded is answered by HIT_WR and never refetches. This is the "owned, therefore commits" half. It does not by itself catch the bug, because on the old RTL the post-done grant records a pend and so removes the trigger. The no-grant half is the liveness harness's. The BMC passes at depth 48 (1 h 04 min).

**DV.** `CommitWindowHoldsSnoop` in `test_l1_control` runs at func and full. The `_pfg` cells run it at PF_GUARD 1, and the harness gained a PF_GUARD parameter for them.

Cases: a store miss, an upgrade and a load miss, each with a READ_UNIQUE snoop raised in the `fill_done` cycle or the cycle after, to the same line or to an absent one.

Checks:
- one fill, and the post-fill install state;
- the response before the grant;
- no grant in the window;
- at most 6 cycles from the done cycle;
- the same-line snoop answered with the committed bytes.

Mutants killed: the gate removed, and the gate on the latch only.

**Reviews** (fresh rds-rtl-review, given the book's §7.8, §8.1, §8.2 and §10.11).

Round 1 found the gate correct on every path asked about (upgrade, done-during-snoop, bus error, READ_FILL_E, clean-all, refetch, `snoop_safe`). It raised:
- G1, the beat-level hold: taken, then withdrawn after round 2.
- G2, the AC skid: pinned.
- G3, an assumption-implied property: moved to the safety harness.
- G4, covers not in the flow and the safety proof not re-run: both done.
- G5, the done-cycle DV: added.
- Doc nits: fixed.

Round 2 found the beat hold's deadlock and dead-path cost, and several more problems:
- B1, the docs misstated a pre-window same-line snoop at PF_GUARD 1 with no beat landed. In fact it is answered not present, with no pend, and the fill installs normally. Fixed.
- G3, the window claims leaned on `as_replay_hits`. Fixed by ending the window at the re-miss.
- G4, the safety properties' limit and their cover evidence. The limit is stated above, and `cp_cw_owned_store` is reached in the repo's cover run.
- G5, no load case and no other-line case in DV. Both added.
- Nits: a cover at the 5-cycle maximum, and the README depth and cover list.

Known limit: the proofs show a bounded hold. Forward progress for a request whose line is repeatedly taken by snoops ordered before it is the fabric's arbitration, outside a blocking L1's control.

**Regressions on the final RTL** (each after clean-all):
- amber FULL 127/127.
- common-ip FULL 271/271.
- onyx FULL 75/75.
- peregrine FUNC 82/82.
- gyrfalcon FUNC 266/266.
- Genesys2 amber rig FUNC 4/4.

Formal:
- Live prove, cover, prove_pfg and cover_pfg: PASS.
- Safety BMC, depth 48: PASS.
- Safety cover: PASS, `cp_cw_owned_store` reached at step 27.

## Sim harness and board (2026-12-11)

The Micro Architect's order: all simulation (component, then the FPGA sim harness), then the board with timing closed, and only then formal. The formal above was run before the board step; the board step closes the gap.

Only one board rig builds `l1_control`: the Genesys2 amber pair rig. The ref rig (jet-prime, onyx, basalt) and the basalt rig do not. peregrine and gyrfalcon tie the snoop port idle, so the gate folds away there.

- Sim harness: Genesys2 amber rig FULL 6/6 (clean build, worktree at 13498fc0f).
- Build: bin16, from a clean worktree at 13498fc0f (TASK-009 plus BUG-009). Timing met at 100 MHz under the 0.2 ns uncertainty: WNS +0.656 (bin15 +0.463), WHS +0.056, 0 failing endpoints. 18,490 LUT.
- Board, Genesys 2: program (identity verified), init and smoke PASS, dual and single sweeps rc=0, each from a fresh programming. Both sweeps are 55/55 cells identical to bin15 (2026-12-01): cycles, response CRCs, counters, histograms and tally bins. The latch banks match 55/55 except for the free-running timestamp. 0 errors, 0 UNEXPECTED.

The cycle-identical result also means the rig's stimulus never puts a snoop into a commit window. The board shows the change costs nothing and breaks nothing; the window itself is exercised by the l1_control directed test and the formal, not by the board.

## Closed (2026-12-11)

Closed on the Micro Architect's word, after the board step: rig sim FULL 6/6, bin16 timing met (WNS +0.656), board 55/55 identical to bin15 in both sweeps (4fc50f845).
