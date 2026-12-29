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

# gabbro (DDR3 perf-efficient) Micro-Architecture Specification Index

**Version:** 0.1
**Date:** 2026-12-26
**Status:** First edition. gabbro is the DDR3 controller of the
perf-efficient line, granite's composition moved onto the DDR3 blocks. This
book names every block gabbro builds, the settings gabbro gives it, the
sub-blocks inside it and the registers that drive it, so that no block has
to be guessed at. The internals of a shared block (how `mc_bank_fifo_store`
keeps its queues, how `mc_cmd_arb_bank` picks) are the common MAS's
(`docs/common_mas/`); this book says what gabbro builds of it and
points to the section.

> **Read this first.** Every claim is read from the RTL at commit ae51a748f
> with the fixes and the single axi4-plane of 2026-12-27 applied
> (cited `file:line`), from a measured gabbro
> result (cited to its results file or tracker item), or marked as an open
> question. No measurement in this book is borrowed from granite; where
> something has not been measured on gabbro the book says so.

---

## Document Organization

**Note:** All chapters linked below for automated document generation.

Chapters marked "shared" live under `../shared_mas/` and are included by every book whose controller builds that block with the same parameter values (the Micro Architect, 2026-12-27).

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 1: Overview

- [What gabbro is, the block diagram, every block it builds](ch01_overview/01_overview.md)

### Chapter 2: The Top, `gabbro_top_geared`

- [AXI width gearing, the CSR block, the core](ch02_top/01_gabbro_top_geared.md)

### Chapter 3: The Core, `gabbro_core`

- [Composition, every parameter and its value, the build-time options](ch03_core/01_gabbro_core.md)

### Chapter 4: Host Side and Store

- [`mc_axi4_plane` as gabbro builds it](ch04_host_and_store/01_axi4_plane.md)
- [The axi4-plane: `mc_axi4_plane` (shared with the granite and pumice books)](../shared_mas/ch_axi4_plane/01_axi4_plane.md)
- [The storage-plane: `mc_store_bank_fifo` (shared with the granite book)](../shared_mas/ch_store_bank_fifo/01_store.md)

### Chapter 5: The Scheduler

- [`mc_scheduler_plane` as gabbro builds it](ch05_scheduler/01_scheduler_plane.md)

### Chapter 6: Init, Refresh, Training and DFI

- [`mc_xddr3_init_sequencer` and `mc_xddr3_mode_register`](ch06_init_refresh_training_dfi/01_init_and_mode_register.md)
- [`mc_xddr3_refresh_ctrl`](ch06_init_refresh_training_dfi/02_refresh_ctrl.md)
- [`mc_xddr3_training_plane`](ch06_init_refresh_training_dfi/03_training_plane.md)
- [`mc_dfi_3p1_plane` and the core's DFI-side stages](ch06_init_refresh_training_dfi/04_dfi_3p1_plane.md)

### Chapter 7: Observability

- [`mc_perf_counters` and `mc_age_perf_counters` (shared with the granite book)](../shared_mas/ch_perf_counters/01_perf_counters.md)
- [`mc_ocelus_plane` (shared with the granite and pumice books)](../shared_mas/ch_ocelus_plane/01_ocelus_plane.md)

### Chapter 8: Registers

- [The `gabbro_csr` block: every register, its fields and the block it drives](ch08_registers/01_csr_map.md)

### Chapter 9: Configuration

- [`gabbro_pkg`, the parameters, the Genesys2 board build](ch09_configuration/01_builds.md)

### Chapter 10: Area, Timing and Status

- [Area, timing closure, tests and board status](ch10_area_timing/01_area_timing.md)

### Chapter 11: The Scheduler Register Block (shared)

- [The scheduler register block: one definition for every controller with a register map](../shared_mas/ch_sched_registers/01_sched_registers.md)
