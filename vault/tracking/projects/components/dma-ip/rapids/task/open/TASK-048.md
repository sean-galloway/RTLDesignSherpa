# TASK-048: establish formal coverage for current RAPIDS byte, firmware, CXS and tile variants

**Status:** OPEN
**Priority:** P2
**Found by:** 2026-12-31 DMA-IP correctness audit

## Gap

The 13 RAPIDS formal units cover the Beats FUBs/control engines and two byte AXIS macro paths. There are no RAPIDS formal units for the byte scheduler/read/write/descriptor engines, shared engines, rapids-g scheduler/sequencer/register arbiter, CXS planes, tile credit/header/landing/intake/return/stall blocks, or generated top variants.

Existing simulation and equivalence suites are substantial, and all 27 committed STREAM/RAPIDS flats were current at audit time. Six existing RAPIDS z3 tasks timed out at 120 s but passed with Bitwuzla in scratch retries; migrate those engines after normal-target reproduction. This task records the unproven current-variant surface rather than alleging a functional failure.

## Completion evidence

Prioritize port-level safety/liveness contracts for channel reset, valid/ready stability, allocation/commit conservation, per-stream framing and credit conservation. Add mutation-checked external harnesses and valid flats, or record a specific inspection/simulation rationale for each excluded block.
