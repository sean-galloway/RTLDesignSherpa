# ISSUE-004: pending-fill snoop answer: post-fill state without data, and an invalidate applied after the fill installs

> Source: the Chinnakonda conformance review of the cache-ip HAS/MAS (external review, 2026-12-10), each finding verified against the book (print section numbers) and the docs/RTL by the cache-ip session the same day.

**Priority:** P2
**Status:** open
**Owner:** cache-ip

## What was seen

jet answers a snoop that matches a pending fill with the post-fill state's IsShared/WasUnique and no data (`CRRESP_NO_DT`) before every beat has landed, and data only once all beats have (`jet_control.sv:1012-1018`, :2221; `jet_mas/ch02_blocks/01_jet_control.md:263`; `common-ip/docs/l1_shared_core.md:90`). It never stalls the snoop, which the book allows. The answer claims no data it lacks (no DataTransfer, no PassDirty), so it is not the deadlock amber BUG-009 has. It is not the book's literal "not present" either (Chinnakonda §7.8), and the formal target "pending-fill answer is never at the Invalid row" (`jet_mas/ch05_verification/01_formal_targets.md:52`) proves the shape, not §7.8 conformance.

Open: when the interconnect ordered the snooping transaction before this fill, the snoop's invalidate is applied after the fill installs (`l1_shared_core.md:90`). That can take away an ownership jet was just granted (a forward-progress risk, interacting with the commit-window gate), and nobody has traced whether a dirty store can be lost.

## Resolves into

A recorded no-action with the argument written into the MAS (and the formal target renamed to what it proves), or a bug if a lost store or an unbounded ownership loss is reachable.

Validated in a small batch by a fresh reviewer given the book sections and the changed files, not this item's conclusions; the verdict is recorded here.
