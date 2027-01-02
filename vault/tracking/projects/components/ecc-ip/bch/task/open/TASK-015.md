# TASK-015: Add BCH AXI4 end-to-end error-injection coverage

**Priority:** P1
**Status:** open
**Owner:** TBD
**Found:** 2026-12-31, ecc-ip audit continuation

## Evidence

BCH AXI4 memory-to-memory loop tests are error-free only. They prove transport and clean encode/decode chaining but do not check decoder correction, uncorrectable passthrough, counters, or status through the AXI4 wrappers and memories. Core and AXIS tests do not close this memory-to-memory path.

## Definition of done

Add deterministic and randomized error injection to the BCH AXI4 loop across clean, within-radius, and beyond-radius cases, including partial beats and both tested data widths. Score data and per-block verdict/counters against the BCH golden model; classify beyond-radius outcomes rather than assuming every case is uncorrectable. Run clean GATE/FUNC/FULL and coverage.

Evidence: `reports/ecc-ip-audit/2026-12-31/final-audit-report.md` validation findings.
