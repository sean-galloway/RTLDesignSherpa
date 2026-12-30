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

# Perf-Efficient Class Memory Controllers Hardware Architecture Specification Index

**Version:** 0.1
**Date:** 2026-12-29
**Status:** Version 0.1, read from the tree at commit ae51a748f with the fixes of 2026-12-27 applied. The perf-efficient class is the line of memory
controllers built for high performance at modest area: granite (DDR2 /
LPDDR2), gabbro (DDR3) and diorite (DDR4; RTL since 2026-12-29, simulation
only, no board; LPDDR4 not implemented). This book states
the ideas that define the class, how the major parts fit together, the
interfaces a member presents and what each DRAM technology changes. The
parameters, registers and sub-blocks of a member are that member's MAS
(`granite_mas/`, `gabbro_mas/`, with their shared chapters in `shared_mas/`);
this book points to them and does not repeat them.

> **Read this first.** Every claim is read from the RTL at commit ae51a748f
> with the fixes of 2026-12-27 applied
> (cited `file:line`), from a measured result (cited to its tracker item or
> results file, with its date), from a recorded ruling of the Micro
> Architect, or listed as an open question. A feature is called built only
> where RTL exists, and board-proven only where a board result is on record.

---

## Document Organization

**Note:** All chapters linked below for automated document generation.

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 1: Overview

- [What the class is for, the defining ideas, the block diagram of a member](ch01_overview/01_overview.md)

### Chapter 2: The Storage Idea

- [Per-bank FIFO queues: records in queues, the front exposed](ch02_storage/01_storage.md)

### Chapter 3: The Pool Age

- [Age out of the FIFO: order across the bank queues without a search](ch03_pool_age/01_pool_age.md)

### Chapter 4: Arbitration and Scheduling

- [Head records, FR-FCFS, BANK_PICK, direction, page policy, refresh](ch04_scheduling/01_scheduling.md)

### Chapter 5: The Read Return Ring

- [What the ring does and why it is kept](ch05_read_return/01_read_return_ring.md)

### Chapter 6: The Settled Planes and Interfaces

- [AXI4 host edge, register edge, DFI, counters and the monitor plane](ch06_planes/01_planes_interfaces.md)

### Chapter 7: DDR2 and LPDDR2

- [granite: how the class lands on DDR2 / LPDDR2, status and results](ch07_ddr2/01_ddr2_lpddr2.md)

### Chapter 8: DDR3 and LPDDR3

- [gabbro: how the class lands on DDR3, status and results](ch08_ddr3/01_ddr3_lpddr3.md)

### Chapter 9: DDR4 and LPDDR4

- [diorite: what it builds, its design point, simulation status and open items](ch09_ddr4/01_ddr4_lpddr4.md)

### Chapter 10: Sizing Ranges and Configuration

- [Build-time ranges with each member's board value; runtime settings](ch10_sizing/01_sizing_configuration.md)

### Chapter 11: Method and Verification Status

- [Model, RTL and simulation, board, formal; what is proven](ch11_method/01_method_verification.md)

### Chapter 12: Open Questions

- [Open questions and where documents and RTL disagree](ch12_open/01_open_questions.md)
