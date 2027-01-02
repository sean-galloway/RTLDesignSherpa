# TASK-014: Correct BCH interface and verification documentation

**Priority:** P2
**Status:** open
**Owner:** TBD
**Found:** 2026-12-31, ecc-ip audit continuation

## Evidence

The BCH core interface documentation says the block buffer is not reset and claims next-block acceptance during correction. The landed core content-resets its buffers and is single-outstanding. The verification matrix names B=1 while test configurations use B=8/32. The AXIS encoder exposes a raw core `frame_err` pulse, but the documentation does not define an unambiguous external sampling contract. Book builds succeed with TeX math-conversion warnings; generator version defaults also lag the published 0.3 books.

## Definition of done

Describe current buffer/reset and single-outstanding behavior, correct the tested B profiles, and specify or clarify the AXIS `frame_err` sampling contract. Resolve documentation generation warnings/version drift, regenerate the BCH HAS/MAS books, and rerun citation, link, workbook, and diagram checks.

Evidence: `reports/ecc-ip-audit/2026-12-31/final-audit-report.md` and its book/workbook logs.
