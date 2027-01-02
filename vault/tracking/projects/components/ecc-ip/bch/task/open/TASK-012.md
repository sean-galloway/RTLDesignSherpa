# TASK-012: Add formal harnesses for BCH codec safety properties

**Priority:** P1
**Status:** open
**Owner:** TBD
**Found:** 2026-12-31, focused ecc-ip audit

## Evidence

No BCH `.sby`, formal harness, flat, cover, or mutation result exists in the component or central formal tree. BCH PRD R6 explicitly names formal properties; the only central filename matches are for unrelated `formal/common/dataint_ecc_hamming`.

DV covers many profiles but does not provide free-environment proofs for valid/payload stability, release-only correction, or uncorrectable passthrough.

## Definition of done

Add filelist-derived formal units with explicit bounded versus unbounded claims and current-flat checks. At minimum prove or bound: systematic encoder output; syndrome completion; odd/even syndrome reconstruction; locator/root agreement; no output alteration on uncorrectable/frame-err blocks; output status/data alignment including queued AXIS blocks; valid and payload stability under stalls; and empty-job completion. Reach meaningful covers before trusting passes, mutation-check every property, and archive engine/depth/runtime evidence.
