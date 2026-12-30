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


# diorite (DDR4 perf-efficient) Micro-Architecture Specification Index

**Version:** 0.1
**Date:** 2026-12-30
**Status:** First edition. diorite is the DDR4 controller of the
perf-efficient line, gabbro's composition moved onto the DDR4 blocks. It is a
simulation design point: built, linted and simulated, not synthesized, timed
or run on a board. This book names every block diorite builds, the settings
diorite gives it, the sub-blocks inside it and the registers that drive it, so
that no block has to be guessed at. The internals of a shared block (how
`mc_store_bank_fifo` keeps its queues, how `mc_cmd_arb_bank` picks, how the
DDR4 init sequencer walks its states) are the shared chapters' and the common
MAS's (`docs/shared_mas/`, `docs/common_mas/`); this book says what diorite
builds of them and points to the section.

> **Read this first.** Every claim is read from the RTL of commit bf9c051ca
> with the working-tree changes of 2026-12-30 (cited `file:line`), from a
> diorite simulation result (cited to its test), or marked as an open
> question. diorite has no area, timing or bandwidth measurement, and this
> book borrows none from gabbro, granite, scoria or andesite. What is not
> built or not verified is stated in Chapter 1 and collected in Chapter 24.

---

## Document Organization

**Note:** All chapters linked below for automated document generation.

Chapters marked "shared" live under `../shared_mas/` and are included by every book whose controller builds that block with the same parameter values (the Micro Architect, 2026-12-27).

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 1: Overview

- [What diorite is, the block diagram, every block it builds](ch01_overview/01_overview.md)

### Chapter 2: The Top, `diorite_top_geared`

- [AXI width gearing, reset synchronizers, the CSR block, the core](ch02_top/01_diorite_top_geared.md)

### Chapter 3: The Core, `diorite_core`

- [Composition, every parameter and its value, the glue logic, the bank-group fold](ch03_core/01_diorite_core.md)

### Chapter 4: Host Side and Store

- [`mc_axi4_plane` and `mc_store_bank_fifo` as diorite builds them](ch04_host_and_store/01_axi4_plane.md)
- [The axi4-plane: `mc_axi4_plane` (shared)](../shared_mas/ch_axi4_plane/01_axi4_plane.md)
- [The storage-plane: `mc_store_bank_fifo` (shared)](../shared_mas/ch_store_bank_fifo/01_store.md)

### Chapter 5: The Scheduler

- [`mc_scheduler_plane` as diorite builds it](ch05_scheduler/01_scheduler_plane.md)

### Chapter 6: Init, Refresh, ZQ, Training and DFI

- [`mc_xddr4_init_sequencer` and `mc_xddr4_mode_register` as diorite wires them](ch06_init_refresh_training_dfi/01_init_and_mode_register.md)
- [`mc_xddr4_refresh_ctrl` and `mc_xddr4_zq_ctrl` as diorite wires them](ch06_init_refresh_training_dfi/02_refresh_and_zq.md)
- [`mc_xddr4_training_plane` as diorite wires it](ch06_init_refresh_training_dfi/03_training_plane.md)
- [`mc_dfi_4p0_plane` and the core's DFI-side stages as diorite wires them](ch06_init_refresh_training_dfi/04_dfi_4p0_plane.md)
- [The DDR4 init, mode-register, refresh and ZQ blocks (shared, part 1)](../shared_mas/ch_xddr4_init_refresh/01_xddr4_init_mode.md)
- [The DDR4 refresh and ZQ blocks (shared, part 2)](../shared_mas/ch_xddr4_init_refresh/02_xddr4_refresh_zq.md)
- [`mc_dfi_4p0_plane`: the DFI 4.0 plane (shared)](../shared_mas/ch_dfi_4p0_plane/01_dfi_4p0_plane.md)
- [`mc_xddr4_training_plane` (shared)](../shared_mas/ch_xddr4_training_plane/01_xddr4_training_plane.md)

### Chapter 7: Observability

- [The performance counters and the Ocelus plane as diorite builds them](ch07_observability/01_perf_ocelus_instances.md)
- [`mc_perf_counters` and `mc_age_perf_counters` (shared)](../shared_mas/ch_perf_counters/01_perf_counters.md)
- [`mc_ocelus_plane` (shared)](../shared_mas/ch_ocelus_plane/01_ocelus_plane.md)

### Chapter 8: Registers

- [The `diorite_csr` block: every register, its fields and reset values, and how the map differs from gabbro's and andesite's](ch08_registers/01_csr_map.md)

### Chapter 9: Configuration

- [`diorite_pkg`, the parameters, the scheduler settings, the reset-equals-core table, verification](ch09_configuration/01_configuration.md)

### Chapter 10: Area, Timing and Status

- [What exists, what has not been run, what is needed](ch10_area_timing/01_area_timing.md)

### Chapter 11: Open Questions

- [Open items with tracker ids, and what diorite does not build](ch11_open_questions/01_open_questions.md)

### Chapter 12: The Scheduler Register Block (shared)

- [The scheduler register block: one definition for every controller with a register map](../shared_mas/ch_sched_registers/01_sched_registers.md)
