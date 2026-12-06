# TASK-002: gyrfalcon HAS and MAS v0.1 (the full PRD machine as the plan, stage 1 as built) and its signal-contracts workbook, before TASK-001 stage 2

**Priority:** P2
**Status:** closed (filed and closed 2026-11-29)
**Owner:** Claude (owner, 2026-11-29: "before proceeding on gyrfalcon, get all of the has/mas in sync with the RTL. Create kmaps also.")

## What

PRD §7 item 4, brought forward: the Micro Architect reviews the plan before more
RTL (Micro Architect 2026-11-29: "Do all of these for gyrfalcon before proceeding so
I can see the plans before coding too much").  TASK-001 stage 2 waits on
this.  The books describe the whole PRD machine, each part marked built
(stage 1) or planned (its stage); the workbook covers the stage-1 RTL.

- A signal-contracts / decision-table workbook per the handbook note
  `vault/handbook/design/signal-contracts-and-kmaps.md`: the generator
  `docs/gen_gyrfalcon_contracts_kmaps.py` (imports `bin/kmaps`, a `CITES` registry
  through `verify_citations`, byte-stable on a second run) emitting
  `docs/gyrfalcon_signal_contracts.xlsx`; a contract sheet per interface and a
  decision table per key combinational decision, every expression quoted
  verbatim with file:line.

## Done when

- Every HAS/MAS statement checks against the RTL as it is (module and
  port names, parameters, widths, behavior, figures); drift found is fixed
  in the book, or filed as a bug when the RTL is the one that is wrong.
- The plan is marked: each structure says which stage builds it.
- Blocks that live in common-rv32i are described in the common-rv32i MAS
  (common-rv32i TASK-005) and referenced from here, not restated.
- The books rebuild through their generate scripts at their current
  revision (no bump), and `bin/check_broken_links.py` passes.
- The workbook generator runs clean twice with identical output.

## Result

- HAS (63 pages) and MAS (115) at 0.1: each structure marked built (stage
  1) or planned (its stage); port and parameter tables generated from the
  RTL (`docs/gyrfalcon_mas/gen_port_tables.py --check` in both builds);
  the machine and system-context diagrams. Shared blocks link to the
  common-rv32i MAS.
- Plan chapters (MAS 4.7-4.11) per stage, with the open questions for the
  Micro Architect: per-port stalls instead of peregrine's global hold at stage 5;
  store access faults after a post-commit drain (imprecise, interrupt 16
  proposed); a registered restore for CKPT_RESTORE; a second insert port
  on the ALU stations; slot-0-only traps / serializing / mispredict commit
  at dual commit.
- Workbook `docs/gyrfalcon_signal_contracts.xlsx`: 2 contract sheets, 5
  decision sheets (dispatch, commit, LSU, stations, ALU), 57 verified
  citations, every invariant checked to bite, 11 K-maps IDENTICAL,
  byte-stable.
