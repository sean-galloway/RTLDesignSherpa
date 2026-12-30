# ISSUE-039: pumice run-board-geom leaves 18 plain top cells at the default geometry

**Priority:** P2
**Status:** open 2026-12-29 (reported by the 2026-12-29 external audit, not fixed)
**Owner:** TBD
**Filed:** 2026-12-29 (external correctness audit at commit bf9c051ca; report and evidence: [audit/2026-12-29-kimi/final-audit-report.md](../../audit/2026-12-29-kimi/final-audit-report.md))
**Affects:** pumice DV

## What

`research-ip/pumice-ddr2-lpddr2/dv/tests/Makefile:156` exports `TEST_DRAM_*`, but the generic runner in `test_pumice_top.py:1705-1709` hardcodes `DRAM_BEAT_WIDTH=64` and `DRAM_BL=8`. The 18 ordinary `_FUNC` cells therefore run BL8 / 64-bit in the board-geometry pass. Directed tests do build BL4 / x16, so the board geometry is covered in part; the target overstates its breadth.

## Evidence

Audit run: default top 311 passed / 4 skipped; board-geometry top 310 passed / 4 skipped / 1 xfailed.
