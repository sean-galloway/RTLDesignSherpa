# TASK-005: merlin HAS/MAS in sync with the RTL and complete (figures, PDFs), shared blocks referenced to common-rv32i, and a signal-contracts workbook

**Priority:** P2
**Status:** closed (filed and closed 2026-11-29)
**Owner:** Claude (owner, 2026-11-29: "before proceeding on gyrfalcon, get all of the has/mas in sync with the RTL. Create kmaps also.")

## What

merlin's books are about half peregrine's depth, have no figures and were
never built to PDF (no generate scripts).  Bring them to the kestrel /
peregrine standard at v0.1.

- A signal-contracts / decision-table workbook per the handbook note
  `vault/handbook/design/signal-contracts-and-kmaps.md`: the generator
  `docs/gen_merlin_contracts_kmaps.py` (imports `bin/kmaps`, a `CITES` registry
  through `verify_citations`, byte-stable on a second run) emitting
  `docs/merlin_signal_contracts.xlsx`; a contract sheet per interface and a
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

- MAS (107 pages) and HAS (63) rewritten against the RTL, built at 0.1
  for the first time (new generate scripts, styles, logos); index
  cross-references are plain paths. Block chapters consolidated into
  pipeline registers and hazard; new memory / mem_wait and halt chapters;
  HAS verification summary.
- Figures: graphviz block diagrams (pipeline, forwarding, interlocks and
  flushes, halt, load / store, system context) and cycle grids and
  waveforms drawn from a Verilator trace of `merlin_tb_top`
  (`gen_merlin_figures.py`, byte-stable over two passes).
- Drift fixed: load-use is load in EX / consumer in ID; no
  `dv/testplans`; riscv-formal is 42 checks with bitwuzla and mem_wait;
  `kestrel_regfile` is kestrel's; FENCE.I decodes as a no-op; a load-fed
  branch at distance 1 costs 2 bubbles. The PRD's M7 (half-cycle register
  file) and §4.3 (registered-read BRAM) disagree with the as-built bypass
  and the combinational benches: books describe both, PRD not edited.
- Workbook `docs/merlin_signal_contracts.xlsx`: 6 contract sheets (25
  rows), 10 decision sheets, ~110 verified citations, byte-stable, gates
  mutation-tested.
- Found: merlin BUG-001 (halt_cause reloaded after the halt; reproduced in
  simulation). Noted: `dmem_wstrb` is not gated by `mem_wait` (the books
  now state a memory writes only on `dmem_req && |dmem_wstrb`); stale
  `imm` / `WB_LINK` / `WB_LUI` package comments; no benchmark CPI yet;
  FPGA numbers predate ISSUE-001 (flagged in the HAS).
