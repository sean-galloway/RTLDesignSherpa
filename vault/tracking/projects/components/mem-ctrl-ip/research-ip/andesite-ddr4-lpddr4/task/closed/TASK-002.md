# TASK-002: Author the andesite HAS v0.1 and the family docs seed
> Docs tranche: `docs/superpowers/plans/2026-10-03-andesite-docs-tranche.md`
> Spec: `docs/superpowers/specs/2026-10-03-andesite-bootstrap-design.md`

**Priority:** P2
**Status:** closed 2026-10-04 — the HAS v0.1 is complete and Micro Architect-reviewed
(book assembly at 8160747d); the family docs seed landed in the same tranche
**Owner:** TBD

Write the andesite Hardware Architecture Specification v0.1
(`projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/docs/andesite_has/`):
DDR4-led with LPDDR4 per-chapter deltas, every block marked INHERITED /
MODIFIED / NEW relative to scoria, DFI 4.0 PHY boundary, sim-only — plus the
family-level docs seed under `projects/components/mem-ctrl-ip/docs/`
(mem_ctrl_pkg shared-core design, family doctrine, DFI boundary lineage,
JEDEC generation deltas). Filed as TASK-002 because TASK-001 was already taken
by the advanced-modes survey (SDD ledger ruling, 2026-10-04). Closes when the
HAS book is Micro Architect-reviewed complete at v0.1 and the family docs seed is
committed.
