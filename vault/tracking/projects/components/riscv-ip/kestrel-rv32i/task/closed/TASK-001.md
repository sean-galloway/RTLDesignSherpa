# TASK-001: kestrel HAS/MAS in sync with the RTL, shared blocks referenced to common-rv32i, and a signal-contracts workbook

**Priority:** P2
**Status:** closed (filed and closed 2026-11-29)
**Owner:** Claude (owner, 2026-11-29: "before proceeding on gyrfalcon, get all of the has/mas in sync with the RTL. Create kmaps also.")

## What

Audit both books against the RTL, fix the drift, and add the workbook.

- A signal-contracts / decision-table workbook per the handbook note
  `vault/handbook/design/signal-contracts-and-kmaps.md`: the generator
  `docs/gen_kestrel_contracts_kmaps.py` (imports `bin/kmaps`, a `CITES` registry
  through `verify_citations`, byte-stable on a second run) emitting
  `docs/kestrel_signal_contracts.xlsx`; a contract sheet per interface and a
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

- HAS (75 pages), MAS (100) and *Simplified RV32I* (117) rebuilt at 0.1.
  Index cross-references are plain paths now: `--expand-index` had been
  embedding the linked books (the MAS was 140 pages with them).
- Drift fixed: `dmem_we` is not a port; x0 is zeroed by the core, not the
  register file; one shared 33-bit compare; the next-PC adders are not the
  ALU; `rvfi_valid` and the undocumented internal `reset_sync`; the halt
  hold behavior; the 16-output decode bundle; imm_gen selects by opcode;
  `kestrel_mem_bram` missing from inventories and tables; filelists, TB
  tops, testplans, coverage (96.9%); bitwuzla, not z3; the loader index.
- Shared decode / imm_gen / ALU are kestrel-instance sections linking to
  the common-rv32i MAS.
- Workbook `docs/kestrel_signal_contracts.xlsx`: 8 contract sheets, 14
  decision sheets, 136 verified citations, decode invariants proven over a
  Python mirror (131,584 keys), byte-stable, gates mutation-tested. The
  decode mirror is hand-written, not cross-checked against the RTL in sim.
- Found: kestrel BUG-001 (halt cause 4/5 not held), BUG-002 (BRAM top:
  a first-instruction load not held). Not filed: the loader indexes its
  arrays with byte-address bits [13:0] (a 16 KB window aliasing every
  0x4000; documented in the MAS); `halt_now` not gated by reset.
