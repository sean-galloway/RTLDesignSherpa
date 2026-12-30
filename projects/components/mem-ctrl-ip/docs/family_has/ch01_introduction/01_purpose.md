<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/sean-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/sean-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

# Overview

## What the family is

mem-ctrl-ip is a family of DRAM controllers for DDR2, DDR3 and DDR4 (with
the LPDDR generation of each) built from one shared set of blocks,
`common-ip/`. A controller is a composition core that instantiates the
shared planes, a package of defaults, a register block and a top. The
blocks are the family; a controller is a configuration of them.

Since 2026-12-27 every core builds the same four-stage stack
(memory-controllers MC-062, MC-060):

1. **One axi4-plane**, `mc_axi4_plane`, the same module in every
   controller. It turns host AXI4 bursts into records
   (`common-ip/rtl/macro/mc_axi4_plane.sv:7-12`).
2. **One storage-plane**, chosen from two: the record CAM store
   `mc_store_cam` (`common-ip/rtl/macro/mc_store_cam.sv:7-10`) or the
   per-bank FIFO store `mc_store_bank_fifo`
   (`common-ip/rtl/macro/mc_store_bank_fifo.sv:7-10`).
3. **One scheduler plane**, `mc_scheduler_plane`, with the BANK_PICK pick
   core `mc_cmd_arb_bank`
   (`common-ip/rtl/macro/mc_scheduler_plane.sv:1569-1570`).
4. **One DFI plane**, chosen by DRAM generation: `mc_dfi_2p1_plane`,
   `mc_dfi_3p1_plane` or `mc_dfi_4p0_plane`.

## The whole unit in one figure

### Figure 3.1: The mem-ctrl-ip whole unit

![The mem-ctrl-ip whole unit: AXI channels at the top, the storage-plane and the scheduler in the middle, the DDR PHY bar at the bottom](../assets/graphviz/01_whole_unit.png)

**Source:** [01_whole_unit.dot](../assets/graphviz/01_whole_unit.dot)

The figure holds for every controller. Three flows cross it.

- **Command** runs down the centre. The record intakes of the axi4-plane
  apply the address map and cut each AW and AR into one record per page
  chunk it touches (`mc_axi4_plane.sv:21-22`). The records wait in the
  storage-plane. The storage-plane shows the scheduler, per bank and per
  direction, its two front requests as head records. The scheduler picks
  one command per cycle among the head records and the maintenance
  requests (init, mode-register set, refresh, calibration). The winner
  passes the release line `mc_cmd_release` into the DFI plane and crosses
  to the PHY.
- **Write data** goes down the left. The axi4-plane pads the W beats to
  whole DRAM bursts; the storage-plane buffers them and hands them to the
  DFI plane in commit order. One B per AW goes back to the host.
- **Read data** climbs the right. The DFI plane returns it in issue order
  to the read return inside the axi4-plane, which is a ring that restores
  AR order or a plain FIFO, by the build parameter `RD_RETURN_RING`
  (`mc_axi4_plane.sv:26-36`).

Chapter 4 takes the stack plane by plane; Chapter 5 takes the two
interfaces in the middle of the figure.

## The flavors

The Micro Architect set four flavors, one directory each
(`README.md:65-70`). A flavor is a choice of storage-plane and of what the
scheduler is asked to do; the axi4-plane, the scheduler plane and the DFI
planes are the same.

| Flavor | What it is for | Controllers |
|---|---|---|
| budget | The least area, for traffic that keeps one or two banks active | aplite (DDR2), planned |
| PARE-MS | The PARE multi-stream scheduler | rhyolite (DDR2), planned |
| perf-efficient | High performance at modest area: the products | granite (DDR2), gabbro (DDR3), diorite (DDR4, simulated since 2026-12-29, no board) |
| research | The proving ground: a new idea is built here first | pumice (DDR2), scoria (DDR3), andesite (DDR4) |

: Table 3.1: The four flavors (`README.md:65-70`)

Chapter 9 gives the line-up in full. The two built flavors each have a
class book: the
[research class HAS](../../research_has/research_has_index.md) and the
[perf-efficient class HAS](../../perf_efficient_has/perf_efficient_has_index.md).

## What this book is for

A reader can answer from this one book:

1. What the planes are, what each one owns, and which parts a controller
   chooses (Chapter 4).
2. What the interface between the planes is, and which properties of it
   never change (Chapter 5).
3. Why the DFI revision is a block and not a parameter (Chapter 6).
4. Which rules every block and every controller follows (Chapter 7).
5. Where each block lives and which controller builds it (Chapter 8), and
   which controllers exist (Chapter 9).

The book does not contain per-block microarchitecture (the
[common MAS](../../common_mas/common_mas_index.md)), what one controller
sets on a plane (that controller's MAS, listed in Chapter 2), register
maps (the controller books), or JEDEC and DFI clause detail
([04_jedec_generation_deltas.md](../../../common-ip/docs/04_jedec_generation_deltas.md),
[03_dfi_boundary_lineage.md](../../../common-ip/docs/03_dfi_boundary_lineage.md)).
Each question has one address.

## What this book binds

- The plane stack and the name and job of every plane (Chapter 4).
- The record seam and its invariants (Chapter 5).
- The DFI plane naming (Chapter 6).
- Doctrines 6 to 15 (Chapter 7). The original five doctrines in
  [02_family_doctrine.md](../../../common-ip/docs/02_family_doctrine.md)
  remain in force and are not restated.
- The common-ip layout and the line-up (Chapters 8 and 9).

## How blocks come to be shared

A block moves into common-ip when it has two live customers. A block with
one customer stays with its controller (doctrine 11). This is why the DDR2
and DDR3 init, mode-register, refresh and training blocks are in common-ip
(two controllers each) and, since 2026-12-29, the DDR4 equivalents too: they were andesite's own
and moved to common-ip as `mc_xddr4_*` when diorite became their second
customer.

History, in one paragraph: the shared tree was first extracted on
2026-10-09 to 2026-10-10 from three research controllers that each carried
a copy of the same logic. Between then and 2026-12-27 the family carried
several host planes and stores side by side. On 2026-12-27 the Micro
Architect ruled one axi4-plane and two storage-planes; every other store
and the two older host planes were moved to `common-ip/rtl/*/archive/` and
no controller builds them (memory-controllers MC-062). Older documents that
name `mc_storage_plane`, `mc_axi4_rec_plane` or an "entry store" describe
that earlier tree.
