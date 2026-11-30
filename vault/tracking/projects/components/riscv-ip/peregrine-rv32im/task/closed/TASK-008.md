# TASK-008: peregrine HAS/MAS in sync with the RTL, the moved rv32_* chapters replaced by references to common-rv32i, and a signal-contracts workbook

**Priority:** P2
**Status:** closed (filed and closed 2026-11-29)
**Owner:** Claude (owner, 2026-11-29: "before proceeding on gyrfalcon, get all of the has/mas in sync with the RTL. Create kmaps also.")

## What

Audit both books against the RTL, fix the drift, and add the workbook.

- A signal-contracts / decision-table workbook per the handbook note
  `vault/handbook/design/signal-contracts-and-kmaps.md`: the generator
  `docs/gen_peregrine_contracts_kmaps.py` (imports `bin/kmaps`, a `CITES` registry
  through `verify_citations`, byte-stable on a second run) emitting
  `docs/peregrine_signal_contracts.xlsx`; a contract sheet per interface and a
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

- HAS (88 pages), MAS (142) and *Simplified RV32IM* (80) rebuilt at 0.1;
  index cross-references are plain paths (they had embedded other books).
- MAS `ch02_blocks` 02/03/04/07/09/10/11 renamed `rv32_*` and rewritten as
  "in peregrine" sections (instance, parameters set, every connection,
  link to the common chapter); `gen_port_tables.py` gained generated
  instance tables (`GEN:inst`), which fail on a missing or unconnected port.
- Drift fixed: CSR constants are `rv32_csr_pkg`'s; `EXC_IFAULT` and
  `if_id_t.ifault`; mcause 1/5/7/16; the predictor write rule (`| ex_m_irq`);
  `mem_irq_lv` / `irq_take` / `~wb_fault` in the commit terms; the
  registered interrupt decision (latency 2-3, not 1-2); load-use costs
  (TASK-006); WB is not a forwarding source to EX; amber's `READ_FILL_E` /
  `BUS_ERR_EN`; `UC_BASE` / `UC_MASK`; the traps and D-side diagrams; HAS
  bus errors built (TASK-005); FULL 107/107, top_props covers 14/14, the
  study book's M-unit interrupt story (TASK-007).
- Workbook `docs/peregrine_signal_contracts.xlsx`: 5 contract sheets (34
  rows), 6 decision sheets (hazard, flush and PC, MEM commit, M unit,
  D-side, bus error), 169 verified citations, 25 maps IDENTICAL and 1
  differing only by stated invariants, byte-stable, gates mutation-tested.
- No functional RTL defect found. Noted: `peregrine_hazard.sv:99-102`
  compares the raw rs fields whether or not they are read, so an I-type /
  LUI / AUIPC / JAL whose immediate bits match a load's rd takes an
  unneeded bubble (cycles, never correctness); `peregrine_hazard.sv:41`
  names a test that does not exist; `simplified_rv32im/gen_figures.py`
  uses inkscape (the handbook's known silent failure here).
