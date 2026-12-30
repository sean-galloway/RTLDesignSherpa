# ISSUE-042: formal/mc_common: five proof targets and two cover targets are broken in the dispatch

**Priority:** P2
**Status:** open 2026-12-29 (reported by the 2026-12-29 external audit, not fixed)
**Owner:** TBD
**Filed:** 2026-12-29 (external correctness audit at commit bf9c051ca; report and evidence: [audit/2026-12-29-kimi/final-audit-report.md](../../audit/2026-12-29-kimi/final-audit-report.md))
**Affects:** formal/mc_common

## What

`formal/mc_common/Makefile:51-70` does not run each module's configured task set. Broken proofs: `mc_axi4_rec_plane` (its filelist no longer exists), `mc_bank_timers`, `mc_cmd_arb_bank`, `mc_cmd_release`, `mc_dir_adapt`. Broken covers: `mc_axi4_rec_plane`, `mc_cmd_release`. Mutation, equivalence and regression tasks are omitted by the area-level `make all`.

## Evidence

`audit/2026-12-29-kimi/formal-summary.txt`, `formal-remaining-status.tsv`, `formal_tasks/`. 19 of 30 proofs and 28 of 30 covers passed; no completed proof gave a counterexample. Formal runs last (ruling 2026-12-11).
