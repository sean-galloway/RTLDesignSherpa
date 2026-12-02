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

# basalt MAS Index

**Version:** 0.1
**Date:** 2026-12-01
**Purpose:** Micro-architecture specification for basalt, the cache-ip family's shared memory-side L2
**Scope:** Cycle-level behaviour, per-block micro-architecture and signal contracts for `basalt_top` and the blocks under it. The binding architecture is the [basalt HAS](../basalt_has/basalt_has_index.md); the decisions are the recommended candidates of the [basalt PRD](../../PRD.md) v0.3.

**Status:** written before the RTL, as the jet MAS 0.1 was: a contract for an implementation not yet written. Signal names are proposals the RTL should keep; where the RTL, once written, has to differ, the RTL is right and this book is updated with it.

## Document Organization

**Note:** All chapters linked below for automated document generation.

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 1: Overview

- [Architecture and the Pipeline](ch01_overview/01_architecture.md)
- [Top-Level Port List](ch01_overview/02_port_list.md)
- [Clocks and Reset](ch01_overview/03_clocks_and_reset.md)

### Chapter 2: Functional Blocks

- [Front End: Skids, Line Pieces and the ID-Order Stall](ch02_blocks/01_front_end.md)
- [Lookup and the Verdict](ch02_blocks/02_lookup.md)
- [Arrays and Their Ports](ch02_blocks/03_arrays.md)
- [Miss File](ch02_blocks/04_mshr.md)
- [Fills, Forwarding and the Upstream R Pick](ch02_blocks/05_fill_return.md)
- [Write Path](ch02_blocks/06_write_path.md)
- [Victim Buffer and the Master Write Sequencer](ch02_blocks/07_victim_master_write.md)
- [Forward Progress](ch02_blocks/08_forward_progress.md)
- [basalt_top](ch02_blocks/09_basalt_top.md)

### Chapter 3: Interfaces

- [Slave Port Timing](ch03_interfaces/01_slave_timing.md)
- [Master Port Timing](ch03_interfaces/02_master_timing.md)

### Chapter 4: MonBus Observation

- [Event Classes and Payloads](ch04_monbus_observation/01_event_map.md)
- [basalt_counters](ch04_monbus_observation/02_counters.md)

### Chapter 5: Verification

- [Simulation](ch05_verification/01_simulation.md)
- [Formal Properties](ch05_verification/02_formal.md)

### Chapter 6: Configuration

- [Parameters and Derived Constants](ch06_configuration/01_parameters.md)

## Figures

| Figure | Source | Subject |
|---|---|---|
| 1.1 | `assets/graphviz/01_pipeline.dot` | the lookup pipeline and the actions it starts ([Chapter 1.1](ch01_overview/01_architecture.md)) |

: Table 0.0: Figures and their sources
