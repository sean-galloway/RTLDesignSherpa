# Diagram notes: memory-controller specifics

**The binding, repo-wide rules are in the handbook:
`vault/handbook/authoring/block-diagrams.md`.** This file keeps only what
a reader of the mem-ctrl-ip figures needs on top of that: how the three
flows map onto a DDR memory controller, and the label vocabulary. It is
not a second copy of the rules.

`01_whole_unit.dot` in this directory is the family whole-unit figure and
the handbook's reference implementation. It is drawn from the RTL as every
core composes it since 2026-12-27: one `mc_axi4_plane`, one storage-plane
(`mc_store_cam` or `mc_store_bank_fifo`), `mc_scheduler_plane` with
BANK_PICK, one DFI plane.

## The three flows in a memory controller

| Flow | Direction | Geography |
|---|---|---|
| **Command** | strictly top-down | the centre column: AXI channels, the record intakes, the storage-plane, the per-bank head records, the scheduler trapezium, the release line, the DFI plane, the PHY bar. Commands never share an arrow with data. |
| **Write data** | top-down, own route | enters with the write channel, is padded to whole DRAM bursts in the axi4-plane, waits in the storage-plane's write data buffer, and leaves down the left edge into the DFI plane's write side. |
| **Read data** | back up, own route, green | out of the DFI plane's read side, up the right edge into the read return of the axi4-plane (ring or FIFO by `RD_RETURN_RING`), then through the read intake to the AXI read channel. |

## Label vocabulary

| Where | Labels |
|---|---|
| Into the scheduler trapezium | `head records per bank`, `commit slot` / `issue slot` (dashed, back to the store), `INIT / MRS / REF`, `ZQ / MRR (grant back)`, `timer window`, `PRE request` (dashed, from page policy) |
| Scheduler output (narrow edge, heavy) | `DDR Command` |
| Data lanes | `Write data (commit order)`, `Read data (issue order)` |
| PHY bar crossings | `Write to DDR`, `DDR Command`, `Read from DDR` |
| Sideband (dashed) | `return entry (one per DRAM burst)` |

The trapezium is drawn only for the command scheduler.

## Figures in this directory

| File | Figure |
|---|---|
| `01_whole_unit` | 3.1 the whole unit |
| `02_plane_stack` | 4.1 the plane stack and the two per-controller choices |
| `03_record_seam` | 5.1 the record seam |
| `04_dfi_generations` | 6.1 a DFI plane |
| `05_lineup` | 9.1 the line-up (a matrix; `// render: no-key`) |

Render with `./regenerate_all_graphviz.sh`.
