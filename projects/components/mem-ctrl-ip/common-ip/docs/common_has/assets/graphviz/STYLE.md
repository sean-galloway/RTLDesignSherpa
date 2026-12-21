# Diagram house style: memory-controller specifics

**The binding, repo-wide rules live in the handbook:
`vault/handbook/authoring/block-diagrams.md`.** They cover the prime
directive, the nine rules, labels, palette, rendering, layout recipes and
render-then-read verification. This file keeps only what a reader of the
mem-ctrl-ip diagrams needs on top of that: how the flows map onto a DDR
memory controller, and the label vocabulary. The general rules started
here and moved to the handbook on 2026-10-12, so that there is one copy.

The reference the Micro Architect chose
(`design-a-ddr-memory-controller-i-top-level-diagram.webp`) is the classic
DDR-MC course diagram. `01_whole_unit.dot` in this directory implements it
and is the reference implementation for the whole repo. It is drawn from
the RTL (`common-ip/rtl/macro/*_plane.sv` as `pumice_core` composes them
on the record store; granite and gabbro compose the per-burst path with the
per-bank FIFO store) and kept consistent with the per-plane figures in `common_mas/assets/graphviz/`.

## The three flows in a memory controller

A reader must be able to answer, from the drawing alone:

1. *Where does a command come from, and how does it reach the DRAM?*
2. *Where does write data enter, and by what route does it leave?*
3. *Where does read data come back, and how does it get home?*

| Flow | Direction | Geography |
|---|---|---|
| **Command** | strictly top-down | the center column: channels, then packetizers/intakes, the record pools, the per-bank head records (which land straight on the scheduler; there is no separate arbitration stage), the scheduler, the release line, the DFI plane and the PHY. Commands never share an arrow with data. |
| **Write data** | top-down, own route | enters with the write channel, waits in the write CAM's slot pool (`mc_rec_wr_cam`) and leaves by its own path: the commit stream down the left edge into the DFI plane's write side, then to the PHY. There is no merge or forward buffer. |
| **Read data** | **back up**, own route | returns from the PHY on a separate route: out of the DFI plane's read side, up the right edge into the return FIFO (`mc_rec_rd_return`, entry taken at issue, drained in issue order), then through the read intake home to the AXI read channel. The record store has no snarf. On the per-burst path (gabbro, scoria) the same lane is the reorder ring `mc_rd_return_ring`, and the snarf is a dashed host-side hop from the write CAM to the read intake. |

Per-plane diagrams apply the same discipline at plane scale, with the plane
edge as the boundary bar.

## Rank geography

- The pools sit above the scheduler's wide edge (a center spine and an
  alignment point keep them there); the per-bank head records sit on the
  spine between them and the trapezium, sharing that rank with the
  maintenance requesters (init + refresh, the training plane) and the
  return FIFO.
- The write data lane drops down the left edge on its own point scaffold and
  enters the DFI plane's left side; the read return leaves the DFI plane's
  right side and climbs the right edge on point scaffolds. The two lanes
  mirror each other.
- Timing control sits beside the trapezium (same-rank `xlabel`); page policy
  sits one rank below it, dashed up into it.
- Configuration registers sit with no edge; the label states "sideband
  config to all planes".

## Label vocabulary

| Where | Labels |
|---|---|
| Into the scheduler trapezium | `head records per bank`, `commit slot` / `issue slot` (dashed, back to the CAMs), `INIT / MRS / REF`, `ZQ / MRR (grant back)`, `timer window` (a same-rank `xlabel`), `PRE request` (dashed, from page policy) |
| Scheduler output (narrow edge, `penwidth=1.8`) | `DDR Command` (through the release line) |
| Data lanes | `Write data (commit order)`, `Read data (issue order)`, `drain (issue order)` |
| PHY bar crossings | `Write to DDR`, `DDR Command`, `Read from DDR` |
| Sideband (dashed) | `entry at issue`; on the per-burst path `ticket at insert / issue`, `snarf probe / hit + data` |

The scheduler is the family's trapezium (handbook rule 9). It is drawn only
for the command scheduler, `mc_scheduler_plane` with its pick core (BANK_PICK,
`mc_cmd_arb_bank`, in the figure).

## Rendering

`regenerate_all_graphviz.sh` in this directory renders every `.dot` to a
150 dpi PNG8. Copy it into any new `assets/graphviz/` directory.
