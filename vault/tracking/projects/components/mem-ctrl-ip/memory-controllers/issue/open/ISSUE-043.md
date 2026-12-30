# ISSUE-043: formal/mc_common: six proofs do not converge

**Priority:** P2
**Status:** open 2026-12-29 (reported by the 2026-12-29 external audit, not fixed)
**Owner:** TBD
**Filed:** 2026-12-29 (external correctness audit at commit bf9c051ca; report and evidence: [audit/2026-12-29-kimi/final-audit-report.md](../../audit/2026-12-29-kimi/final-audit-report.md))
**Affects:** formal/mc_common

## What

`mc_agg_wr` (stopped after 4 h 13 min), `mc_bank_queue`, `mc_burst_split`, `mc_rd_return_ring_id`, `mc_rec_pick`, `mc_rec_rd_return` (30-minute limit each). Non-convergence is not a pass.

## Evidence

`audit/2026-12-29-kimi/formal-remaining-status.tsv` and `formal_tasks/prove_*.log`.
