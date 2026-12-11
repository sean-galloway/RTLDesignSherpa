# TASK-009: a bounded post-ownership store commit window (Chinnakonda §8.1, §10.11)

> Source: the Chinnakonda conformance review of the cache-ip HAS/MAS (external review, 2026-12-10), each finding verified against the book (print section numbers) and the docs/RTL by the cache-ip session the same day.

**Priority:** P1
**Status:** active (started 2026-12-11)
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

**RTL** (`common-ip/rtl/fub/l1_control.sv`): `sn_fill_ok` drops once the line is this cache's (`line_held`). From then on MISS_FILL grants nothing. FILL_WRITE, REPLAY, LOOKUP and HIT_* already granted nothing, so the snoop waits for the IDLE that follows the commit.

"This cache's" depends on the build:
- **PF_GUARD 1, true fill** (amber_top and amber_ace_top): from the first landed beat. From that beat on the bypass would answer at the post-fill state, so the fabric has ordered this fill first. The remaining beats are owed (§7.8), and BUG-009's CD stall already relied on that.
- **Upgrade, or PF_GUARD 0:** from the fill's completion (`ctrl_fill_done` = F_DONE, or `fill_done_q`).

The window covers stores, upgrades and loads, as jet's gate does. The hold does not look at the snoop's address. Jet's pending-snoop throttle has no counterpart here, because a blocking cache completes one fill at a time. `l1_snoop_resp` pins SKID_DEPTH_AC to 2: an upgrade's window starts at F_DONE, and the registered AC skid is what keeps a post-RACK snoop from arriving earlier.

**Formal** (`formal/amber/amber_control`).

The liveness harness runs on both flats (PF_GUARD 0 and 1; new `_pfg` tasks and a `cover-live` target), depth 126, and both pass:
- `ap_cw_no_grant`: no grant while the line is held.
- `ap_cw_bounded`: done to response is at most 5 non-snoop cycles.
- `ap_hold_bounded`: the whole hold is at most 5 at PF_GUARD 0 and at most 17 at PF_GUARD 1 (reached).
- `ap_sn_wait_bounded`: a held snoop waits at most 24 CPU-side cycles at PF_GUARD 0 and 35 at PF_GUARD 1. Both maxima are reached, and 25 and 36 are unreachable.
- New assumption `as_acc_lookup_same_tags`: the LOOKUP after a non-fast accept sees the accept's tags. It is sound for the real array, which is not written between the two, and the reviewer confirmed that. Without it, free tags alternate HIT_RD -> LOOKUP -> HIT_RD forever.

The safety harness (exact tag model) gets:
- `ap_cw_owned_store_hits`: a write whose fill commits with no snoop effect recorded is answered by HIT_WR.
- `ap_cw_owned_no_refill`: such a write never fetches again.

These replace `ap_cw_store_commits`, which the review showed was implied by the liveness harness's `as_replay_hits`.

Mutants killed:
- the gate removed (`ap_cw_no_grant`);
- the gate on the latch only (`ap_cw_no_grant`);
- a stuck REPLAY (`ap_cw_bounded`).

**DV.** `CommitWindowHoldsSnoop` in `test_l1_control` runs at func and full. The new `_pfg` cells run it at PF_GUARD 1, and the harness gained a PF_GUARD parameter for them.

Cases:
- a store miss and an upgrade, with the snoop raised the cycle after `fill_done`;
- the same two, with the snoop raised in the `fill_done` cycle itself;
- at PF_GUARD 1, a store with the snoop raised after the first beat.

Each case checks:
- one fill, and the line installs M;
- the response comes before the grant, with no grant inside the window;
- the window's bound;
- the snoop is answered at M with the stored bytes.

DV mutants killed:
- the gate removed (the store is killed and fetched again);
- the gate on the latch only (the done-cycle cases);
- the beat term removed (the `_pfg` cells).

**Review** (fresh rds-rtl-review, given the book's §8.1, §8.2 and §10.11 and the diff). The gate was found correct and complete on every path asked about:
- an upgrade;
- a fill completing during a snoop;
- a bus-error fill;
- READ_FILL_E;
- the clean-all walk;
- the refetch after a killed request;
- no deadlock with `l1_snoop_resp` or a fabric.

Its findings, all taken:
- (G1) PF_GUARD fills were held only from F_DONE, while the bypass treated the fill as ordered first from the first beat. The hold now starts at the first beat.
- (G2) The upgrade window relied on the AC skid latency. It is pinned now, with a comment.
- (G3) `ap_cw_store_commits` was implied by an assumption. It moved to the safety harness.
- (G4) The live covers were not in the flow (`cover-live` added), and the safety proof had to be re-run.
- (G5) DV did not test the `ctrl_fill_done` half of the gate. The done-cycle cases were added.
- Doc nits: the off-by-one, the citations (§8.1 item 6 for loads), the stale grant lists, and the flat path churn (regenerated against the canonical root).

Known limit: the proofs show a bounded hold. They do not show forward progress for a request whose line is repeatedly taken by snoops ordered before it, which is the fabric's arbitration, outside a blocking L1's control.

**Regressions on the final RTL** (each after clean-all):
- amber FULL 127/127.
- common-ip FULL 271/271, including the four new `_pfg` cells.
- onyx FULL 75/75.
- peregrine FUNC 82/82.
- gyrfalcon FUNC 266/266.
- Genesys2 amber rig FUNC 4/4.

The safety harness's cover passes. `cp_cw_owned_store` is reached at step 27, and the pending-fill grant covers are still reached. The safety BMC (depth 48, about 4.5 h) was started on the final flat and was still running at commit time.

Not done: a Vivado re-time. The change adds two registered terms to the snoop-grant AND. peregrine and gyrfalcon tie the snoop port idle, so it folds away there. The coherent Genesys2 builds were not rebuilt.

Remaining: the safety BMC verdict, the Micro Architect's word to close, and a fresh-reviewer pass on the fixes to the review's findings.
