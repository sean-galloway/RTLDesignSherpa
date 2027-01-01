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

# The Line-Up: Flavors and Controllers

## Overview

The family is a matrix: four flavors by three DRAM generations, on one
common stack. The flavors were set by the Micro Architect and each has a
directory (`README.md:65-70`). A controller is named after an igneous
rock; its directory is the compound `<codename>-<protocols>`.

### Figure 9.1: The line-up

![The line-up: four flavors by three DRAM generations, with the storage-plane and read return of each built controller](../assets/graphviz/05_lineup.png)

**Source:** [05_lineup.dot](../assets/graphviz/05_lineup.dot)

## The flavors

| Flavor | Directory | What it is for | Storage-plane |
|---|---|---|---|
| budget | `budget-ip/` | The least area, for traffic that keeps one or two banks active | `mc_store_bank_fifo` with `NUM_QUEUES` 1 to 3 |
| PARE-MS | `pare-ms-ip/` | The PARE multi-stream scheduler | Not settled: modelled first |
| perf-efficient | `perf-efficient-ip/` | High performance at modest area: the products | `mc_store_bank_fifo` with one queue per bank |
| research | `research-ip/` | The proving ground: an idea is built here first, and may spend area to find what is reachable | `mc_store_cam` |

: Table 9.1: The flavors (`README.md:65-70`; `common-ip/rtl/fub/mc_bank_fifo_store.sv:121-126`)

## The controllers

| Controller | Flavor | DRAM | DFI plane | State |
|---|---|---|---|---|
| **granite** | perf-efficient | DDR2 / LPDDR2 | `mc_dfi_2p1_plane` | Built; board: Nexys A7 |
| **gabbro** | perf-efficient | DDR3 | `mc_dfi_3p1_plane` | Built; board: Genesys 2 |
| **diorite** | perf-efficient | DDR4 / LPDDR4 | `mc_dfi_4p0_plane` | Built and simulated, no board: `diorite_core`, `diorite_top_geared`, `diorite_csr` (2026-12-29, uncommitted); LPDDR4 does not initialise |
| **pumice** | research | DDR2 / LPDDR2 | `mc_dfi_2p1_plane` | Built; board: Nexys A7 |
| **scoria** | research | DDR3 / LPDDR3 | `mc_dfi_3p1_plane` | Built; board: Genesys 2 |
| **andesite** | research | DDR4 / LPDDR4 | `mc_dfi_4p0_plane` | Built and simulated (core, two tops, register block, 2026-12-29); no board; LPDDR4 does not initialise |
| aplite | budget | DDR2 | `mc_dfi_2p1_plane` | granite's RTL with its build options fixed in one wrapper (`budget-ip/aplite-ddr2-lpddr2/`, memory-controllers MC-051); runs on the Nexys A7 at 75 MHz |
| rhyolite | PARE-MS | DDR2 | `mc_dfi_2p1_plane` | Planned (memory-controllers MC-052): no RTL |

: Table 9.2: The controllers

The state of each built controller on the tree after 2026-12-27, with the
measured results, is in its class book: the
[research class HAS](../../research_has/research_has_index.md) for pumice,
scoria and andesite, and the
[perf-efficient class HAS](../../perf_efficient_has/perf_efficient_has_index.md)
for granite, gabbro and diorite. What each controller builds and sets is
in its MAS: [granite](../../granite_mas/granite_mas_index.md),
[gabbro](../../gabbro_mas/gabbro_mas_index.md),
[pumice](../../pumice_mas/pumice_mas_index.md),
[scoria](../../scoria_mas/scoria_mas_index.md),
[andesite](../../andesite_mas/andesite_mas_index.md).

The 2026-12-27 change to the single axi4-plane was run on the boards that
exist. On granite, 285 cells at 75 MHz and 285 at 100 MHz, old to new:
total throughput 619.2 to 619.2 MB/s and 830.1 to 830.1 MB/s, 0 mismatched
beats, no cell moved by 2% or more; mean read latency 61.4 to 67.3 and
61.2 to 67.3 cycles (memory-controllers MC-062).

## What a controller is

A controller that is not a research controller is a configuration of the
common stack, not a new RTL tree. Its own RTL is the composition core, its
package of defaults, its register block and its top. Its documentation is
this book, its class book and its MAS.

What no controller may leave out: a storage-plane with its write data
buffer, the DFI boundary FIFOs (`mc_dfi_cdc`, synchronous when the two
clocks are one net), and the maintenance request and grant path. A
controller that cannot refresh correctly is not a smaller controller; it
is a broken one.

What the perf-efficient controllers leave out, by flavor:

| | granite | gabbro |
|---|---|---|
| A searchable store | Not built: per-bank queues, head and head2 exposed, only those issue (doctrine 13) | The same |
| RAS plane | Not instantiated | Not instantiated |
| Read-your-writes forwarding, combining | Not built by the axi4-plane; asking for it is an elaboration error (`granite_core.sv:488`) | The same (`gabbro_core.sv:582`) |
| Record lock, streak cap | Not needed: one queue entry is one DRAM burst | The same |

: Table 9.3: What the perf-efficient controllers leave out

## The role of each flavor

- **research** proves an idea. A change to storage, arbitration or
  scheduling is priced in the model, built on pumice first, then carried
  to scoria and andesite. Measured numbers come from here.
- **perf-efficient** takes what pays. granite and gabbro keep the per-bank
  queues and the read return ring by ruling (doctrines 10 and 13); they do
  not pioneer on the stack.
- **budget** and **PARE-MS** are named and planned on DDR2 only. Each is
  modelled before it gets RTL, and gets a directory when it has its own
  core, register block and tests (`budget-ip/README.md`,
  `pare-ms-ip/README.md`).

## Open questions

- The top-level `README.md` family table still lists "gabbro" as a future
  DDR6 research codename and marks scoria "not board-validated" and
  andesite "structure only"; the "Layout" table in the same file and the
  RTL are what this chapter follows.
- gabbro's directory is `gabbro-ddr3-lpddr3` and its RTL builds DDR3 only.
- Whether the budget and PARE-MS flavors extend past DDR2 is not decided.
