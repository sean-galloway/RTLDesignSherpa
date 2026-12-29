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


# scoria (DDR3 research) Micro-Architecture Specification Index

**Version:** 0.1
**Date:** 2026-12-27
**Status:** First edition. scoria is the DDR3 controller of the research
line, built for the Genesys2 board. This book names every block scoria
builds, the settings scoria gives it, the sub-blocks inside it, and what is
present in the RTL but has no effect in this build.

> **Read this first.** Every claim is read from the RTL in the working tree
> of 2026-12-27 (cited `file:line`), from a simulation result (cited to its
> suite), or listed as an open question in the last chapter. The board,
> timing and area numbers of the single-plane build (Genesys2, 100 MHz,
> 2026-12-27) are in the area and timing chapter and nowhere else.

---

## Document Organization

**Note:** All chapters linked below for automated document generation.

Chapters marked "shared" live under `../shared_mas/` and are included by every book whose controller builds that block with the same parameter values (the Micro Architect, 2026-12-27).

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 1: Overview

- [What scoria is, the block diagram, every block it builds](ch01_overview/01_overview.md)

### Chapter 2: The Tops, `scoria_top` and `scoria_top_geared`

- [The CSR wrapper and the host-width wrapper](ch02_top/01_scoria_top.md)

### Chapter 3: The Core, `scoria_core`

- [Composition, parameters, ports, the record interface, restart quiesce, clocks and resets](ch03_core/01_scoria_core.md)

### Chapter 4: Host Side and Store

- [`mc_axi4_plane` as scoria builds it](ch04_host_and_store/01_axi4_plane.md)
- [The axi4-plane: `mc_axi4_plane` (shared)](../shared_mas/ch_axi4_plane/01_axi4_plane.md)
- [`mc_store_cam` as scoria builds it](ch04_host_and_store/02_store_cam.md)
- [The storage-plane: `mc_store_cam` (shared)](../shared_mas/ch_store_cam/01_store_cam.md)

### Chapter 5: The Scheduler

- [The scheduler plane as scoria builds it, `mc_scheduler_plane`](ch05_scheduler/01_scheduler_plane.md)

### Chapter 6: Init, Refresh, Training and DFI

- [The init sequencer and the mode register](ch06_init_refresh_training_dfi/01_init_and_mode_register.md)
- [Refresh control, `mc_xddr3_refresh_ctrl`](ch06_init_refresh_training_dfi/02_refresh_ctrl.md)
- [The training plane, `mc_xddr3_training_plane`](ch06_init_refresh_training_dfi/03_training_plane.md)
- [The DFI 3.1 plane, `mc_dfi_3p1_plane`](ch06_init_refresh_training_dfi/04_dfi_3p1_plane.md)

### Chapter 7: Observability

- [The Ocelus plane as scoria connects it](ch07_observability/01_ocelus_plane.md)
- [The Ocelus plane: `mc_ocelus_plane` (shared)](../shared_mas/ch_ocelus_plane/01_ocelus_plane.md)

### Chapter 8: Registers

- [The CSR map, `scoria_csr`: live and inert fields](ch08_registers/01_csr_map.md)

### Chapter 9: Configuration, Builds and Verification

- [Parameters, filelists, the board rig, the suites and what they cover](ch09_configuration/01_builds.md)

### Chapter 10: Area and Timing

- [Area, timing and board results](ch10_area_timing/01_area_timing.md)

### Chapter 11: Open Questions

- [Open questions and known gaps](ch11_open_questions/01_open_questions.md)

### Chapter 12: The Scheduler Register Block (shared)

- [The scheduler register block: one definition for every controller with a register map](../shared_mas/ch_sched_registers/01_sched_registers.md)
