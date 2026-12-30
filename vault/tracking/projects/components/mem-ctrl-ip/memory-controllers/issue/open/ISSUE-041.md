# ISSUE-041: scoria: no full traffic test through scoria_top, and scoria_top_geared has no test

**Priority:** P2
**Status:** open 2026-12-29 (reported by the 2026-12-29 external audit, not fixed)
**Owner:** TBD
**Filed:** 2026-12-29 (external correctness audit at commit bf9c051ca; report and evidence: [audit/2026-12-29-kimi/final-audit-report.md](../../audit/2026-12-29-kimi/final-audit-report.md))
**Affects:** scoria DV

## What

`scoria_top` has CSR and gear tests but no AXI to CSR to core to DFI to PHY traffic test; `scoria_top_geared` has no direct DV test. Also `mc_dfi_3p1_cmd_path.sv:531-550` omits lane-2 commands from its DFI history checker, and scoria leaves the scheduler-side `HAS_CMD_HISTORY` at 0. andesite's new geared top (2026-12-29) has the same gap: linted at three widths, never simulated.

## Evidence

As reported by the audit; the andesite note is this session's.
