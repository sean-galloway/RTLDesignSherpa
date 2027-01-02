# TASK-027: bring legacy STREAM DV and formal collateral under the current contract

**Status:** OPEN
**Priority:** P2
**Found by:** 2026-12-31 DMA-IP correctness audit

## Findings

- Several legacy STREAM tests export/read `TEST_LEVEL` but run fixed transaction counts in every level. Examples include descriptor-engine requests, profiler scenarios, and SRAM tests whose wrappers pass explicit fixed counts that override the TB level configuration. Raw checker output and adjudication are in `reports/dma-ip-audit/2026-12-31/logs/test-levels-by-area.log`; rehost-only findings are false positives.
- Nine STREAM RTL files still contain 32 concurrent `assert property` statements under `ifdef FORMAL`. Projects/components policy puts properties in external formal harnesses, and the documented sv2v flow does not compile these concurrent in-RTL properties. The RAPIDS copies were removed by rapids TASK-022.
- Nine existing STREAM z3 tasks timed out at the audit's 120 s budget but all nine passed with Bitwuzla in scratch retries (including covers), mostly in seconds. Migrate the affected `.sby` engines after reproducing the results through their normal Make targets.
- stream-g has equivalence simulation but no dedicated formal units for its scheduler, sequencer integration or generated tops. The existing active formal Makefile also excludes `stream_core` as deferred.

## Completion evidence

GATE/FUNC/FULL change real work depth, in-RTL concurrent SVA is removed or migrated to executable external harnesses with mutation checks, and the formal inventory states and measures the stream-g/core coverage decision.
