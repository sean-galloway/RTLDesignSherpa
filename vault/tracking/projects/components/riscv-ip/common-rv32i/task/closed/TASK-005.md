# TASK-005: common-rv32i MAS for the shared blocks, and its signal-contracts workbook

**Priority:** P2
**Status:** closed (filed and closed 2026-11-29)
**Owner:** Claude (owner, 2026-11-29: "before proceeding on gyrfalcon, get all of the has/mas in sync with the RTL. Create kmaps also.")

## What

The shared blocks (rv32i_pkg, rv32i_decode, rv32i_imm_gen, rv32i_alu,
rv32_csr_pkg, rv32_csr, rv32_mdu, rv32_bpred, rv32_icache, rv32_clint,
rv32_uc_axi, rv32_axi4_arb) get one MAS here,
`docs/common_rv32i_mas/`, one chapter per block; the cores' books
reference these chapters instead of restating them (Micro Architect 2026-11-29:
"common can have the mas for common blocks, then the ip that use them can
reference the common md files").

- A signal-contracts / decision-table workbook per the handbook note
  `vault/handbook/design/signal-contracts-and-kmaps.md`: the generator
  `docs/gen_common_rv32i_contracts_kmaps.py` (imports `bin/kmaps`, a `CITES` registry
  through `verify_citations`, byte-stable on a second run) emitting
  `docs/common_rv32i_signal_contracts.xlsx`; a contract sheet per interface and a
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

- `docs/common_rv32i_mas/` v0.1 (156 pages): overview with which core
  instantiates which block with which parameters; one chapter per block
  (rv32i_pkg, rv32i_decode, rv32i_imm_gen, rv32i_alu, rv32_csr_pkg,
  rv32_csr, rv32_mdu, rv32_bpred, rv32_icache, rv32_clint, rv32_uc_axi,
  rv32_axi4_arb); verification map. Port and parameter tables generated
  from the RTL (`gen_port_tables.py --check` in the build); seven diagrams
  (decode and ALU redrawn from kestrel's to the current RTL).
- Workbook `docs/common_rv32i_signal_contracts.xlsx`
  (`gen_common_rv32i_contracts_kmaps.py`): 10 contract sheets (71 rows),
  17 decision tables and 6 K-maps (all IDENTICAL to the RTL), 159 verified
  citations, byte-stable, both gates mutation-tested.
- Drift fixed against the old prose: the CSR file's interrupt priority
  (bus error first), its reset values (`mstatus` reads 0x1800), a
  non-existent "BEIE", the read-only-range check being the cores' job; the
  arbiter's `STRBW` localparam missing from the old table; ALU and decode
  figures.
- Found: common-rv32i BUG-001 (rv32_axi4_arb's WVALID waits for the AW
  handshake). Not filed: `rv32_clint.sv:119-125` cancels the whole 64-bit
  increment on a write to either `mtime` half (the comment says only the
  written half); harmless, comment to fix with the next CLINT change.
