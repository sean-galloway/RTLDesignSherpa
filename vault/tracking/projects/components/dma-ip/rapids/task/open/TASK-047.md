# TASK-047: reconcile RAPIDS HAS/MAS/PRD with current RTL and generated books

**Status:** OPEN
**Priority:** P2
**Found by:** 2026-12-31 DMA-IP correctness audit

## Findings

- The PRD retains retired pre-beats architecture, credit, integration and coverage statements that conflict with the current byte/beats/g inventory.
- Multiple MAS port tables omit current control-engine, packet-record, commit, tile, monitor, reset and debug interfaces. Examples are listed in `reports/dma-ip-audit/2026-12-31/logs/doc-interface-audit.md`; high-impact cases include scheduler/group, sink/source AXIS wrappers, and top/core chapters.
- Shared Beats chapters are used for byte modules by name substitution even where the byte interface has gained additional ports; this needs explicit deltas rather than an assumption that the chapters are identical.
- `docs/gen_rapids_signal_contracts_kmaps.py` fails its own citation guard with 47 stale citations. It also explicitly labels the source-drain contract and K-map sheets superseded and not repairable by citation retargeting because their signals and premises no longer exist (`:205-231`), while still building those sheets into the workbook. See `logs/rapids-workbook-check.log` in the audit bundle.
- Generator defaults are stale: byte scripts default to `0.2` and Beats scripts to `0.6`, while current indexes/published books are substantially newer.
- Visual review found two concrete figure errors: byte `01_byte_block_diagram.png` labels the source/sink SRAMs as eight FIFOs while the same figure supports 8 or 16 channels; Beats `ch02_whole_unit.png` titles the external top clock/reset as `clk`/`rst_n` although the generated top exposes `aclk`/`aresetn`.

The audit rebuilt all four RAPIDS books successfully and found zero broken links; the findings concern semantic drift and version metadata.

## Completion evidence

Each current module/interface has an accurate port/contract reference, historical PRD sections are clearly separated or removed, shared-chapter deltas are explicit, and generator revisions match current books.
