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

# granite (DDR2 perf-efficient) Micro-Architecture Specification Index

**Version:** 0.1
**Date:** 2026-12-24
**Status:** First edition. granite is the DDR2 / LPDDR2 controller of the
perf-efficient line. This book names every block granite builds, the
settings granite gives it, the sub-blocks inside it and the registers that
drive it, so that no block has to be guessed at. The internals of a shared
block (how `mc_bank_fifo_store` keeps its queues, how `mc_cmd_arb_bank`
picks) are the common MAS's
(`common-ip/docs/common_mas/`); this
book says what granite builds of it and points to the section.

> **Read this first.** Every claim is read from the RTL at commit acdf31cdd
> with the memory-controllers MC-058 change set applied
> (cited `file:line`), from a measured result (cited to its tracker item or
> results file), or marked as an open question.

---

## Document Organization

**Note:** All chapters linked below for automated document generation.

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 1: Overview

- [What granite is, the block diagram, every block it builds](ch01_overview/01_overview.md)

### Chapter 2: The Top, `granite_top_geared`

- [AXI width gearing, the CSR block, the core](ch02_top/01_granite_top_geared.md)

### Chapter 3: The Core, `granite_core`

- [Composition, every parameter and its value, the build-time options](ch03_core/01_granite_core.md)

### Chapter 4: Host Side and Store

- [`mc_axi4_plane` as granite builds it](ch04_host_and_store/01_axi4_plane.md)
- [The store: `mc_bank_fifo_store` and the alternative backends](ch04_host_and_store/02_store.md)

### Chapter 5: The Scheduler

- [`mc_scheduler_plane` as granite builds it](ch05_scheduler/01_scheduler_plane.md)

### Chapter 6: Init, Training and DFI

- [`mc_init_plane`](ch06_init_training_dfi/01_init_plane.md)
- [`mc_training_plane`](ch06_init_training_dfi/02_training_plane.md)
- [`mc_dfi_2p1_plane`](ch06_init_training_dfi/03_dfi_2p1_plane.md)

### Chapter 7: Observability

- [`mc_perf_counters` and `mc_age_perf_counters`](ch07_observability/01_perf_counters.md)
- [`mc_ocelus_plane`](ch07_observability/02_ocelus_plane.md)

### Chapter 8: Registers

- [The `granite_csr` block: every register, its fields and the block it drives](ch08_registers/01_csr_map.md)

### Chapter 9: Configuration

- [`granite_pkg`, the FPGA SKU and the research build, the rig knobs](ch09_configuration/01_builds.md)

### Chapter 10: Area, Timing and Status

- [Per-block area, timing closure, tests and board status](ch10_area_timing/01_area_timing.md)
