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

# mem-ctrl-ip Common IP Micro-Architecture Specification Index

**Version:** 0.1
**Date:** 2026-12-30
**Status:** First edition of the rebuilt book. It replaces the common-ip MAS
0.76 of 2026-12-20, which described the planes as they were before the single
axi4-plane. This book covers the RTL under `common-ip/rtl/` that every
controller shares: one chapter per plane, with every sub-block and its block
diagram. Since 2026-12-29 it also covers the shared DDR4 blocks
(`mc_xddr4_*`) that andesite and diorite build.

> **Read this first.** Every claim is read from the RTL (cited `file:line`),
> from a measured result (cited to its tracker item or results file), or
> listed as an open question. Every plane chapter is the same Markdown file
> the controller books include, under `../shared_mas/`: a plane is described
> once (the Micro Architect, 2026-12-27). What one controller sets on a plane
> is in that controller's book.

---

## Document Organization

**Note:** All chapters linked below for automated document generation.

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Overview

- [What common-ip is, the plane stack, which controller builds which plane, the module inventory](ch01_overview/01_overview.md)

### The Family Package

- [`mc_common_pkg`: types, records, configuration structures](ch02_package/01_mc_common_pkg.md)

### The axi4-plane

- [`mc_axi4_plane`: record intakes, page split, write padder, read return](../shared_mas/ch_axi4_plane/01_axi4_plane.md)

### The Storage-Planes

- [`mc_store_cam`: the record CAM store](../shared_mas/ch_store_cam/01_store_cam.md)
- [`mc_store_bank_fifo`: the per-bank FIFO store](../shared_mas/ch_store_bank_fifo/01_store.md)

### The Scheduler Plane

- [`mc_scheduler_plane`: the pick core, timers, row lane, fairness](../shared_mas/ch_scheduler_plane/01_scheduler_plane.md)

### Init and Training

- [`mc_init_plane`](../shared_mas/ch_init_plane/01_init_plane.md)
- [`mc_xddr4_*`: DDR4 init, mode register, refresh and ZQ](../shared_mas/ch_xddr4_init_refresh/01_xddr4_init_mode.md)
- [`mc_training_plane` for DDR2 and LPDDR2](../shared_mas/ch_training_plane_ddr2/01_training_plane.md)
- [The training shell and the DDR3 clients](../shared_mas/ch_training_plane_shell/01_training_plane_shell.md)

### RAS

- [`mc_ras_plane`](../shared_mas/ch_ras_plane/01_ras_plane.md)

### The DFI Planes

- [`mc_dfi_2p1_plane` and the shared DFI pipeline](../shared_mas/ch_dfi_2p1_plane/01_dfi_2p1_plane.md)
- [`mc_dfi_3p1_plane`](../shared_mas/ch_dfi_3p1_plane/01_dfi_3p1_plane.md)
- [`mc_dfi_4p0_plane`](../shared_mas/ch_dfi_4p0_plane/01_dfi_4p0_plane.md)

### Observability

- [`mc_perf_counters` and `mc_age_perf_counters`](../shared_mas/ch_perf_counters/01_perf_counters.md)
- [`mc_ocelus_plane`](../shared_mas/ch_ocelus_plane/01_ocelus_plane.md)

### Registers

- [The scheduler register block: one definition for every controller with a register map](../shared_mas/ch_sched_registers/01_sched_registers.md)

### The Scheduler Convergence

- [One binding, one register block, one verification shape (memory-controllers MC-063)](../shared_mas/ch_scheduler_plane/02_convergence_proposed.md)
