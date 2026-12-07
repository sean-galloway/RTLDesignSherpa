# TASK-001: import the Antmicro reference designs with their provenance

**Priority:** P2
**Status:** open
**Owner:** TBD

Filed 2026-12-06 at the Micro Architect's request (area created the same day; see the area INDEX for the decisions settled at creation).

Bring the Antmicro sources the carrier is derived from into the repo, read-only, so every later change is a diff against a known revision.

Scope:

- Repositories: `antmicro/ddr5-tester` (RDIMM DDR5 Tester, rev 2.x with the XCAU25P-2FFVB676I), the LPDDR4 Test Board, and the LPDDR4 and DDR5 testbeds (`antmicro/lpddr4-testbed`, `antmicro/ddr5-testbed`). Record each one's commit hash and board revision.
- Licence: the designs are Apache 2.0. Keep the LICENSE and NOTICE files and record the attribution in the area README.
- Placement: decide between a vendored copy under `projects/fpga-systems/DramTester-KU5P/hw/reference/` and git submodules. Measure the size first; KiCad projects with 3D models can be large.
- Our working copy (the one TASK-004/005 edit) goes in `hw/kicad/`, copied from the reference at the recorded hash, never edited in `hw/reference/`.
- Record the KiCad version the sources need and pin it for the area.

Done when: the reference sources are in the repo at recorded hashes, they open cleanly in the pinned KiCad version, and the working copy exists as an unmodified starting point (first commit = the reference, so later diffs show only our changes).
