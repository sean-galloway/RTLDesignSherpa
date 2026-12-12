# TASK-010: state the CPU interface's memory-type contract; book citations to print numbering

> Source: the Chinnakonda conformance review of the cache-ip HAS/MAS (external review, 2026-12-10), each finding verified against the book (print section numbers) and the docs/RTL by the cache-ip session the same day.

**Priority:** P2
**Status:** closed 2026-12-12 (the Micro Architect's word)
**Owner:** cache-ip

## Why

The GAXI CPU interface carries `{addr, we, be, wdata}` and no memory type (`amber_has/ch04_interfaces/01_cpu_gaxi.md` around :39-44). `docs/amber-jet-improvement-plan.md:149` proposes stating that every request is normal write-back cacheable; the HAS and PRD still do not say so. So the docs do not establish who implements Chinnakonda §6.9 and §9.10.6-9.10.7 (non-cacheable and Device semantics). jet inherits the interface.

Also: amber's docs cite the converted files' section numbers (e.g. "§7.7" for print §7.8); the family convention (basalt's conformance chapter) is the book's print headings.

## Progress (2026-12-10)

- amber HAS 4.1 states the contract (proposed, awaiting a PRD D2 ruling), and jet HAS 4.1 points at it.
- Re-cited to print numbers:
  - amber HAS 3.4, 4.3 and 4.4, and the alignment memo.
  - jet HAS 3.2 and 4.1; jet MAS 0, 1.1, 2.1 and the index.
  - Improvement-plan A8.
- Validated in two review rounds.
- Still open: `docs/amber-jet-improvement-plan.md` keeps about 20 file-numbered citations. These are at lines 43, 44, 47, 49, 75, 87, 111, 123, 165, 177, 213 and 252; the three §7.9-7.10 uses are ambiguous.
- PRD D2 ruled 2026-12-11 by the Micro Architect: the contract is decided (PRD v0.9); amber HAS 4.1, jet HAS 4.1 and improvement-plan A8 marked decided.

## Progress (2026-12-12)

- `docs/amber-jet-improvement-plan.md` re-cited to print numbering: the method section now states the convention (a converted file named 7.7 holds print 7.8; check the heading inside the file). File-numbered citations corrected: §7.4 -> 7.5, §7.7 -> 7.8, §7.20 -> 7.22, §10.6 -> 10.8, §10.7 -> 10.9, §13.3-13.4 -> 13.4-13.5, §9.12-9.14 -> 9.13-9.14, §10.3-10.4 -> 10.4-10.5, §11.6-11.7 -> 11.7, §6.8-6.9 -> 6.9. The three §7.9-7.10 uses are correct under print numbering (7.9 competing CleanUniques, 7.10 the store-exclusive case).
- Fresh-reviewer round (given the book and the plan only): 66 citations, 61 OK, 5 wrong and 2 partly wrong, all of which were wrong under either numbering (citing the wrong topic) and are now fixed: clean-victim Evict §10.5 -> §10.6 (10.6.3); snoops carry no ID §7.1 -> §7.2 and §14.18 -> §14.24 (14.18 keeps channel dependencies); mem-copy detection §11.1-11.3 -> §11.1 + §11.4.1 (twice); DVM / barrier propagation §6.6-6.7 -> §6.5 (with §7.18). Each fix checked against the heading in the book.

Every Done-when item is met; ready to close on the Micro Architect's word.

## Done when

amber's HAS (and jet's inherited-contract chapter) state that the attached core/LSU owns non-cacheable and Device semantics and amber accepts only normal write-back cacheable requests; every Chinnakonda citation in amber's docs uses print numbering.

Validated in a small batch by a fresh reviewer given the book sections and the changed files, not this item's conclusions; the verdict is recorded here.
