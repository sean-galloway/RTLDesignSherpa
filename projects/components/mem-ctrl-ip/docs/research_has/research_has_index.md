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

# Research Class Memory Controllers Hardware Architecture Specification Index

**Version:** 0.1
**Date:** 2026-12-30
**Status:** Revision 0.1. The research class is the proving ground of the
mem-ctrl-ip family: pumice (DDR2 / LPDDR2), scoria (DDR3 / LPDDR3) and
andesite (DDR4 / LPDDR4; simulated since 2026-12-29, no board). This book gives the ideas that define the class
(records in a CAM store, per-bank head records, one FR-FCFS pick with a
row lane, a read return in issue order, settings as registers), the frame
they sit in, and a chapter per technology saying what that technology
changes and what is built, simulated and not yet built there. The parameters and
ports of each block are the per-controller MAS books'.

> **Read this first.** Every claim is read from the RTL at commit ae51a748f
> with the fixes of 2026-12-27 applied
> (cited `file:line`), from a measured result (cited to its results file or
> tracker item, with its date), from a recorded ruling, or listed in the
> open-questions chapter. The class ideas are drawn from pumice, the member
> they were proven on. Since 2026-12-27 scoria and andesite build the same
> structure (the single axi4-plane and the record store); the technology
> chapters say plainly what each lost in the move and what is still open. The chapter numbers below are the
> numbers the built book prints.

---

## Document Organization

**Note:** All chapters linked below for automated document generation.

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 3: Overview

- [What the class is for, the class block diagram, the defining ideas, where the members stand](ch01_overview/01_overview.md)

### Chapter 4: The Storage Idea

- [Records, the record store, write data, aggregation, address hashing](ch02_storage/01_record_store.md)

### Chapter 5: Arbitration and Scheduling

- [Head records, FR-FCFS, BANK_PICK, the row lane, direction, refresh, fairness](ch03_scheduling/01_scheduling.md)

### Chapter 6: The Read Return and the Ordering Rules

- [The R contract, ring against FIFO, the same-id issue gate](ch04_read_return/01_read_return.md)

### Chapter 7: The Settled Planes and the Interfaces

- [AXI4 host edge, DFI, the register block, performance counters and Ocelus](ch05_planes_interfaces/01_planes_interfaces.md)

### Chapter 8: DDR2 and LPDDR2

- [pumice: what the technology asks, status, the board build, measured results](ch06_ddr2/01_ddr2_lpddr2.md)

### Chapter 9: DDR3 and LPDDR3

- [scoria: what the technology asks, status, the board build, measured results](ch07_ddr3/01_ddr3_lpddr3.md)

### Chapter 10: DDR4 and LPDDR4

- [andesite: what the technology asks, status, bank groups, what is absent](ch08_ddr4/01_ddr4_lpddr4.md)

### Chapter 11: Sizing Ranges and Configuration

- [Build parameters as ranges with each member's value, runtime settings](ch09_sizing/01_sizing.md)

### Chapter 12: Method and Verification Status

- [Model first, simulation, board, formal last; what is verified](ch10_method/01_method.md)

### Chapter 13: Open Questions

- [Decisions not made, things not verified, documents against the RTL](ch11_open_questions/01_open_questions.md)
