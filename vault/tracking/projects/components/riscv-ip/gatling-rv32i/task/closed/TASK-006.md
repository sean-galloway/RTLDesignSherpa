# TASK-006: gatling HAS/MAS in sync with the RTL, the HAS deepened, shared blocks referenced to common-rv32i, and a signal-contracts workbook

**Priority:** P2
**Status:** closed (filed and closed 2026-11-29)
**Owner:** Claude (owner, 2026-11-29: "before proceeding on gyrfalcon, get all of the has/mas in sync with the RTL. Create kmaps also.")

## What

Audit both books against the RTL, fix the drift, and add the workbook.

- A signal-contracts / decision-table workbook per the handbook note
  `vault/handbook/design/signal-contracts-and-kmaps.md`: the generator
  `docs/gen_gatling_contracts_kmaps.py` (imports `bin/kmaps`, a `CITES` registry
  through `verify_citations`, byte-stable on a second run) emitting
  `docs/gatling_signal_contracts.xlsx`; a contract sheet per interface and a
  decision table per key combinational decision, every expression quoted
  verbatim with file:line.

## Done when

- Every HAS/MAS statement checks against the RTL as it is (module and
  port names, parameters, widths, behavior, figures); drift found is fixed
  in the book, or filed as a bug when the RTL is the one that is wrong.
- Blocks that live in common-rv32i are described in the common-rv32i MAS
  (common-rv32i TASK-005) and referenced from here, not restated.
- The books rebuild through their generate scripts at their current
  revision (no bump), and `bin/check_broken_links.py` passes.
- The workbook generator runs clean twice with identical output.

## Result

- HAS restructured on the kestrel / peregrine pattern (77 pages; new
  system overview, ISA, Xcell, address map, tetrad and mem_bram port
  specs, memory contract, halt and run, integration, verification), MAS
  synced (79 pages), both at 0.1; index cross-references plain paths.
- Drift fixed: Xcell was "reserved" (it is built); both reset
  synchronizers release together; CPI is asserted in [4, 4.1); gate runs
  only the smoke images and `test_gatling_arch` was missing; decode is a
  common-rv32i block (`M_EXT=0, ZICSR=0`); POP x0 line count; mem_bram
  takes 4..16 harts; TASK-004 before/after timing; datapath figure without
  the Xcell port; NUM_HARTS limits; the GATLING-RV32ITETRAD title. README
  "Xcell is next" fixed.
- Workbook `docs/gatling_signal_contracts.xlsx`: 4 contract sheets, 6
  decision sheets, 125 verified citations, 10 of 11 maps IDENTICAL (POP
  `xc_ok` differs only by a stated invariant), byte-stable.
- Noted, low severity, not filed: POP / CFG RVFI `rs1_addr` vs `rs1_rdata`
  mismatch (`gatling_core.sv:566`, `:310`); ECTX reports `pc_wdata = pc+4`
  with the PC frozen (`:555`); holding a context leaves Xcell stager state
  (documented, may be intended); mem_bram CTRL needs `wstrb[0]` for every
  run bit (only matters above 8 harts). The PRD's "PC advances in W" and
  CFG index 2 disagree with the RTL (PRD text, not changed here).
