# ISSUE-002: Generated books do not reproduce and generator revisions are stale

**Priority:** P2
**Status:** open -- 2026-12-31
**Owner:** TBD

## Anomaly

The four current books generate successfully with explicitly supplied revisions, but all eight DOCX/PDF bodies differ from the checked-in books. Checked-in versions include many external PRD/design documents that fresh books omit.

Generator defaults are also stale: ALU-INFER 0.1 vs current 0.50, cell 0.12 vs current 0.14, HIVE HAS/MAS 0.1 vs current 0.4/0.3.

## Expected investigation

Determine whether the intended book content includes the external documents and reconcile the current `md_to_docx.py` behavior with the checked-in books. Regenerate and compare DOCX/PDF bodies, then update default revisions so an unqualified generator invocation produces the current release.

## Evidence

`reports/compute-eng-ip-audit/2026-12-31/book-comparison-status.tsv`, `logs/book_diff_*`, and `scratch/books/`. Archived editions were excluded from current-status comparison. This is generated-collateral non-reproducibility, not proof by itself that current Markdown is stale. Found by the compute-eng-ip audit.
