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

# basalt — Shared Memory-Side L2 — Hardware Architecture Specification

**Version:** 0.1
**Date:** 2026-12-01
**Status:** 0.1: written against [PRD v0.4](../../PRD.md), whose D1-D12 were decided on 2026-12-01 (Sean) on the candidates this book was drafted from; no RTL yet. Each chapter names the rows it rests on. Unreleased: the book stays at 0.1 while the design is being settled.

**Scope:** The architecture of `basalt`, the cache-ip family's shared last-level cache: a write-back, set-associative, non-inclusive cache on onyx's memory side, one AXI4 slave port toward onyx and one AXI4 master toward the house memory path. This book records the port contracts, the request flows, the invariants that make basalt transparent, and the parameters. The cycle-level design is in the [basalt MAS](../basalt_mas/basalt_mas_index.md).

**How this book relates to its sources.** The [basalt PRD](../../PRD.md) is the binding requirements document. The [onyx HAS](../../../onyx-ace-ccu/docs/onyx_has/onyx_has_index.md) memory-side chapter defines the traffic basalt receives. The [cache-ip README](../../../README.md) gives the family context. Chinnakonda, *Designing a Multiprocessor Cache Subsystem*, ch. 10, is the design manual cited where it applies; its model is an inclusive cluster L2, so this book says where basalt departs from it. The [GLOBAL_REQUIREMENTS.md](../../../../../../GLOBAL_REQUIREMENTS.md) reset-macro, array-syntax, no-bespoke-SRAM and filelist rules apply throughout.

---

## Document Organization

**Note:** All chapters linked below for automated document generation.

### Front Matter

- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 1: Introduction

- [Purpose](ch01_introduction/01_purpose.md)
- [Scope and Non-Goals](ch01_introduction/02_scope.md)

### Chapter 2: System Overview

- [Use Cases](ch02_overview/01_use_cases.md)
- [Key Features](ch02_overview/02_key_features.md)
- [System Context](ch02_overview/03_system_context.md)
- [Block Diagram](ch02_overview/04_block_diagram.md)

### Chapter 3: Architecture

- [Request Classes and Flows](ch03_architecture/01_request_flows.md)
- [Lookup, Hazards and the One-Owner Rule](ch03_architecture/02_lookup_hazards.md)
- [Miss File](ch03_architecture/03_miss_file.md)
- [Write Path, Victims and Completion](ch03_architecture/04_write_path.md)
- [Replacement](ch03_architecture/05_replacement.md)
- [Transparency Invariants](ch03_architecture/06_invariants.md)

### Chapter 4: Interfaces

- [Slave Port (from onyx)](ch04_interfaces/01_slave_port.md)
- [Master Port (to memory)](ch04_interfaces/02_master_port.md)
- [Observation: MonBus and Counters](ch04_interfaces/03_observation.md)

### Chapter 5: Parameters

- [Build-Time Parameters](ch05_parameters/01_parameters.md)

### Chapter 6: Integration

- [Verification Strategy](ch06_integration/01_verification.md)
- [Rigs and Characterization](ch06_integration/02_characterization.md)
- [Future Hooks](ch06_integration/03_future_hooks.md)
- [Conformance to Chinnakonda](ch06_integration/04_book_conformance.md) — every applicable guideline of the book, followed, not adopted, or not applicable

---

## Figures

| Figure | Source | Subject |
|---|---|---|
| 2.1 | `assets/graphviz/01_block_diagram.dot` | the whole unit as planned ([Chapter 2.4](ch02_overview/04_block_diagram.md)) |

: Table 0.0: Figures and their sources

---

## Related Documentation

| Document | Where | Relationship |
|---|---|---|
| basalt PRD | [../../PRD.md](../../PRD.md) | **binding requirements**: the D rows, invariants and success criteria |
| basalt MAS | [../basalt_mas/basalt_mas_index.md](../basalt_mas/basalt_mas_index.md) | the cycle-level design this architecture is built from |
| onyx HAS | [../../../onyx-ace-ccu/docs/onyx_has/onyx_has_index.md](../../../onyx-ace-ccu/docs/onyx_has/onyx_has_index.md) | the manager above basalt; its memory-side chapter is basalt's slave-port contract |
| onyx MAS | [../../../onyx-ace-ccu/docs/onyx_mas/onyx_mas_index.md](../../../onyx-ace-ccu/docs/onyx_mas/onyx_mas_index.md) | the write port's one-burst rule and the hybrid slot pick basalt reuses |
| jet PRD | [../../../jet-mesi-l1/PRD.md](../../../jet-mesi-l1/PRD.md) | J1 (MSHR CAM), J2, J5 (victim capture), J6 (stall rules) |
| amber PRD | [../../../amber-mesi-l1/PRD.md](../../../amber-mesi-l1/PRD.md) | D7 (replacement set), D8 (monlite), D11 (arrays) |
| cache-ip README | [../../../README.md](../../../README.md) | family context |
| cache simulator | [../../../../../../vault/handbook/tools/apps/cache-sim.md](../../../../../../vault/handbook/tools/apps/cache-sim.md) | parity model for hit and miss counts |
| Global Requirements | [../../../../../../GLOBAL_REQUIREMENTS.md](../../../../../../GLOBAL_REQUIREMENTS.md) | reset macros, array syntax, no bespoke SRAM, filelist registry |

: Table 0.1: Related documentation

---

**Last Updated:** 2026-12-01
**Maintained By:** basalt architecture
