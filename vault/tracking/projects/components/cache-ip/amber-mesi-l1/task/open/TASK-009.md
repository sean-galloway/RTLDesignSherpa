# TASK-009: a bounded post-ownership store commit window (Chinnakonda §8.1, §10.11)

> Source: the Chinnakonda conformance review of the cache-ip HAS/MAS (external review, 2026-12-10), each finding verified against the book (print section numbers) and the docs/RTL by the cache-ip session the same day.

**Priority:** P1
**Status:** open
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
