# ISSUE-040: granite top: the cell with more outstanding traffic than the store pool is still an xfail

**Priority:** P2
**Status:** open 2026-12-29 (reported by the 2026-12-29 external audit, not fixed)
**Owner:** TBD
**Filed:** 2026-12-29 (external correctness audit at commit bf9c051ca; report and evidence: [audit/2026-12-29-kimi/final-audit-report.md](../../audit/2026-12-29-kimi/final-audit-report.md))
**Affects:** granite DV

## What

`test_granite_top_geared.py:336-363` marks the `NUM_ENTRIES=8, GRANITE_MANY=12` cell a non-strict xfail because its DFI model replays writes in scheduler-coupled order. The shared store and scheduler bench covers the real store and pick core at depth with more than N bursts; the gap is integrated top-level data correctness with traffic beyond the pool. Since MC-065 the pool IS 8 on granite, so this is the shipping size.

## Evidence

As reported by the audit.
