<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/riscv-ip/gyrfalcon-rv32ima — tasks

**Next ID: TASK-008** — never recycle a number, even when its item closed.

Planned work we have decided to do: a feature, a refactor, a migration, a cleanup. It starts from intent, not from a failure.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 1 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 6 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **TASK-007** — core formal runs with M and predictor off, x0-x3 only, cacheless, one restore variant; no cached-top environment

## Active

(none)

## Closed
- **TASK-001** — build gyrfalcon in the PRD §7 stages (scalar OoO, M unit, dual issue, predictor + CKPT_RESTORE, caches, gyrfalcon-A); all six done 2026-11-29 to 2026-12-01
- **TASK-002** — gyrfalcon HAS and MAS v0.1 (the whole PRD machine, stage 1 as built, stages 2-6 as plan with open questions) and the stage-1 workbook; for Micro Architect review before TASK-001 stage 2
- **TASK-003** — targeted formal (PRD §5): ROB in-order commit by k-induction (unbounded, 4 and 8 entries); rename, precision, liveness and the SC reservation by BMC from reset, both modes; 25 mutants killed; closed 2026-12-01
- **TASK-004** — FPGA measurement (G22): the finished design OOC on xc7a100t-1, 31 to 32 MHz core and cached top, both modes; the stage-5 LS path limits all; default core routes only with the spreading placer; closed 2026-12-02
- **TASK-005** — the book *Simplified RV32IMA: gyrfalcon* 0.1 (PRD §7 item 5) and the head-to-head against peregrine: 0.52-0.73 of its cycles on every kernel, slower per second at 31-32 MHz vs 75; closed 2026-12-02
- **TASK-006** — core_drills mode 4, the ROB Viewer (PRD §7 item 6): five programs replayed from the RTL under both recovery modes, fixture kept by the gyrfalcon regression; closed 2026-12-02
