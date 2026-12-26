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

## What granite is

granite is the DDR2 / LPDDR2 memory controller of the perf-efficient line:
high performance at modest area. It takes AXI4 bursts from a host, holds
them in per-bank queues, schedules DRAM commands one per DFI word (plus a
second row command on the row lane), and drives a DFI 2.1 PHY. On the
Nexys A7 board it runs at 75 MHz and 100 MHz and matches the research
controller pumice to within 1 % on the characterization suite (0.995x
pumice's board geomean,
[comparison](../../../../../fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/compare_three_way_2026-12-22.md))
in 0.30x pumice's LUTs (7,982 routed against 26,836). Those board figures
predate the pool age (memory-controllers MC-058), which this book documents;
the pool age's board pass is still to run (Chapter 16).

granite has no RTL tree of its own beyond its composition core, top, package
and register block. Every functional block is common-ip RTL, configured by
granite's parameters (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv`).
The four controller flavors of the family are:

| Flavor | DDR2 controller | Folder |
|---|---|---|
| budget | aplite (planned, MC-051) | `budget-ip/` |
| PARE-MS | rhyolite (planned, MC-052) | `pare-ms-ip/` |
| perf-efficient | **granite** | `perf-efficient-ip/` |
| research | pumice | `research-ip/` |

: Table 3.1: The DDR2 controller flavors

## Block diagram

### Figure 3.1: granite as the board SKU builds it

![granite as the board SKU builds it](../assets/graphviz/01_granite_top.png)

**Source:** [01_granite_top.dot](../assets/graphviz/01_granite_top.dot)

A request enters on the host AXI4 port. The AXI4 plane splits each burst
into DRAM-burst-sized commands, maps the address to bank, row and column,
and pushes each command into the per-bank FIFO store, write beats with it.
The store keeps one read queue and one write queue per bank and shows the
scheduler the front two entries of each (head and head2). Each bank FIFO
holds an age beside every entry, set at the push from one youngest register
and stepped toward 0 on every retirement, so each head shows, straight out
of its FIFO, whether it is among the oldest of all 16 queues. The scheduler picks one command per DFI word among the
16 queues, first ready, then row hits, and inside that the oldest heads
first, round-robin among equals; it honors every JEDEC timing through its
bank and global timers. A column command pops its
queue: a read is issued, a write commits and its beats are sent with the
command. The DFI 2.1 plane carries commands and write data to the PHY and
aligns the read data coming back, which returns through the AXI4 plane's
read return ring to R. The init plane owns the command bus until the DRAM is
initialized; the CSR block sets policy, timings and mode registers.

## Every block granite builds

The table lists every module instance under `granite_top_geared` in the
board SKU, with its synthesized area at 75 MHz (Vivado 2025.1, Nexys A7
xc7a100t, the documented tree: commit acdf31cdd with the memory-controllers
MC-058 change set applied). Chapter 16 has the full sub-block breakdown.

| Block | Instance | Module | LUT | FF | Chapter |
|---|---|---|---|---|---|
| Controller top | `u_ctrl` | `granite_top_geared` | 11,218 | 7,588 | 4 |
| CSR block | `u_csr` | `granite_csr` | 764 | 825 | 4, 14 |
| Core | `u_core` | `granite_core` | 10,500 | 6,763 | 5 |
| AXI4 plane | `u_axi_plane` | `mc_axi4_plane` | 1,105 | 1,128 | 6 |
| Store | `g_fifo_store.u_fifo_store` | `mc_bank_fifo_store` | 5,854 | 3,849 | 7 |
| Scheduler plane | `u_sched_plane` | `mc_scheduler_plane` | 2,954 | 1,355 | 8 |
| Init plane | `u_init_plane` | `mc_init_plane` | 167 | 28 | 9 |
| Training plane | `u_train_plane` | `mc_training_plane` | 2 | 200 | 10 |
| DFI 2.1 plane | `u_dfi_plane` | `mc_dfi_2p1_plane` | 418 | 203 | 11 |
| Perf counters | `g_perf.u_perf` | `mc_perf_counters` | not built | | 12 |
| Ocelus plane | `u_ocelus_plane` | `mc_ocelus_plane` | not built | | 13 |

: Table 3.2: Blocks granite builds, with synthesized area

The store and the scheduler are 84 % of the core's LUTs; the store's share
grew with the pool age (memory-controllers MC-058), which takes 2,879 LUT
there, mostly the age held in every FIFO entry, and 269 in the pick core. The training plane
is two LUTs because the board SKU builds DDR2 only (`HAS_LPDDR2 = 0`): what
remains is its configuration synchronizer. The AXI width gearing is not
built on the board, where the host width equals the DFI width.

## What granite leaves out

- **No storage plane CAMs.** granite never builds a record store or a CAM
  (the Micro Architect, 2026-12-18, "option A": the bank queues hold the
  requests, each bank shows head and head2, and only those two issue).
- **No RAS plane.** No ECC transform, no scrub; only reserved CSR decode.
- **No DDR3-and-later features**: no bank groups, no fine-granularity
  refresh, no DBI, no CA parity.
