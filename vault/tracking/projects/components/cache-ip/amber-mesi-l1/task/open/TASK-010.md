# TASK-010: state the CPU interface's memory-type contract; book citations to print numbering

> Source: the Chinnakonda conformance review of the cache-ip HAS/MAS (external review, 2026-12-10), each finding verified against the book (print section numbers) and the docs/RTL by the cache-ip session the same day.

**Priority:** P2
**Status:** open
**Owner:** cache-ip

## Why

The GAXI CPU interface carries `{addr, we, be, wdata}` and no memory type (`amber_has/ch04_interfaces/01_cpu_gaxi.md` around :39-44). `docs/amber-jet-improvement-plan.md:149` proposes stating that every request is normal write-back cacheable; the HAS and PRD still do not say so. So the docs do not establish who implements Chinnakonda §6.9 and §9.10.6-9.10.7 (non-cacheable and Device semantics). jet inherits the interface.

Also: amber's docs cite the converted files' section numbers (e.g. "§7.7" for print §7.8); the family convention (basalt's conformance chapter) is the book's print headings.

## Done when

amber's HAS (and jet's inherited-contract chapter) state that the attached core/LSU owns non-cacheable and Device semantics and amber accepts only normal write-back cacheable requests; every Chinnakonda citation in amber's docs uses print numbering.

Validated in a small batch by a fresh reviewer given the book sections and the changed files, not this item's conclusions; the verdict is recorded here.
