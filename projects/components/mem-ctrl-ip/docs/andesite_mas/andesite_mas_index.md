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


# andesite (DDR4 research) Micro-Architecture Specification Index

**Version:** 0.1
**Date:** 2026-12-29
**Status:** First edition. andesite is the DDR4 controller of the research
line. It runs in simulation only: there is no board build, no synthesized
build and no DDR4 board target. This book names every block andesite builds,
the top that carries its register block and its host-width converter, the
settings andesite gives it, and what is not yet connected. The DDR4 blocks
(command formatter, init sequencer, mode register, refresh, ZQ, training)
are common-ip modules and are described in the shared chapters.

> **Read this first.** Every claim is read from the RTL in the working tree
> of 2026-12-29 (cited `file:line`), from a simulation result (cited to its
> suite), or listed as an open question in the last chapter.

---

## Document Organization

**Note:** All chapters linked below for automated document generation.

Chapters marked "shared" live under `../shared_mas/` and are included by every book whose controller builds that block with the same parameter values (the Micro Architect, 2026-12-27).

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 1: Overview

- [What andesite is, the block diagram, every block it builds](ch01_overview/01_overview.md)

### Chapter 2: The Top

- [`andesite_top_geared`, `andesite_top`, the register block and the reset synchronizer](ch02_top/01_andesite_top.md)

### Chapter 3: The Core, `andesite_core`

- [Composition, parameters, ports, the record interface, clocks and resets](ch03_core/01_andesite_core.md)

### Chapter 4: Host Side and Store

- [`mc_axi4_plane` as andesite builds it](ch04_host_and_store/01_axi4_plane.md)
- [The axi4-plane: `mc_axi4_plane` (shared)](../shared_mas/ch_axi4_plane/01_axi4_plane.md)
- [`mc_store_cam` as andesite builds it](ch04_host_and_store/02_store_cam.md)
- [The storage-plane: `mc_store_cam` (shared)](../shared_mas/ch_store_cam/01_store_cam.md)

### Chapter 5: The Scheduler

- [`andesite_scheduler_plane`: the wiring of the common-ip DDR4 blocks, page policy and the common core with its bank-group stand-in](ch05_scheduler/01_scheduler_plane.md)
- [The scheduler plane: `mc_scheduler_plane` (shared)](../shared_mas/ch_scheduler_plane/01_scheduler_plane.md)
- [DDR4 init sequencer and mode register (shared)](../shared_mas/ch_xddr4_init_refresh/01_xddr4_init_mode.md)
- [DDR4 refresh and ZQ (shared)](../shared_mas/ch_xddr4_init_refresh/02_xddr4_refresh_zq.md)

### Chapter 6: Training and DFI

- [`mc_xddr4_training_plane` as andesite builds it](ch06_training_dfi/01_training_plane.md)
- [The DDR4 training plane (shared)](../shared_mas/ch_xddr4_training_plane/01_xddr4_training_plane.md)
- [`mc_dfi_4p0_plane` as andesite builds it, and the DDR4 command encoding](ch06_training_dfi/02_dfi_4p0_plane.md)
- [The DFI 4.0 plane: `mc_dfi_4p0_plane` (shared)](../shared_mas/ch_dfi_4p0_plane/01_dfi_4p0_plane.md)

### Chapter 8: Registers

- [The CSR map: `andesite_csr`, differences from scoria, resets](ch08_registers/01_registers.md)
- [The scheduler register block (shared)](../shared_mas/ch_sched_registers/01_sched_registers.md)

### Chapter 9: Configuration and Verification

- [Parameters, filelists, the suites, what is and is not covered](ch09_configuration/01_configuration_verification.md)

### Chapter 10: Area and Timing

- [Area and timing](ch10_area_timing/01_area_timing.md)

### Chapter 11: Open Questions

- [Open questions and known gaps](ch11_open_questions/01_open_questions.md)
