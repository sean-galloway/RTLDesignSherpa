# TASK-010: Bring RS HAS adapter documentation up to the landed RTL

**Priority:** P2
**Status:** open
**Owner:** TBD
**Found:** 2026-12-31, ecc-ip audit continuation

## Evidence

RS HAS adapter chapters describe pre-RTL parameters and interfaces, including `AXIS_MONITOR`, `JOB_IF`, `byte_count`, and old erasure names. The architecture sketch and FUB catalog are historical design notes rather than accurate descriptions of the landed modules. All four HAS/MAS books regenerate, so this is stale source documentation rather than generator drift. Book generation also emits TeX math-conversion warnings, and generators default to version 0.1 while current books are 0.3.

## Definition of done

Update adapter parameters, ports, erasure controls, and FUB/catalog descriptions against current RTL and filelists. Resolve TeX conversion warnings and align generator version defaults with the published books. Regenerate all RS HAS/MAS outputs, compare content, and rerun the documentation link/diagram gates.

Evidence: `reports/ecc-ip-audit/2026-12-31/final-audit-report.md` and `logs/book-comparison.json`.
