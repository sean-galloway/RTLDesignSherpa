# TASK-008: Add formal harnesses for RS codec safety properties

**Priority:** P1
**Status:** open
**Owner:** TBD
**Found:** 2026-12-31, focused ecc-ip audit

## Evidence

No Reed-Solomon `.sby`, formal harness, flat, cover, or mutation result exists in the component or central formal tree. RS PRD R6 names solver invariants as natural formal targets. Current DV is extensive but environment-constrained and does not prove free-peer protocol behavior or queued status/data alignment.

## Definition of done

Add filelist-derived formal units with explicit proof bounds, current-flat checks, and non-vacuous covers. Cover systematic encoding; syndrome/solver/Chien/Forney invariants for both solvers; erasure budget handling; post-correction zero syndromes; exact uncorrectable/frame-err passthrough; valid/payload stability; release-on-verdict; AXIS queued status/data alignment; and empty AXI job completion. Mutation-check every property and record engine/depth/runtime evidence. Reuse the shared units for imported BCH engine behavior where appropriate.
