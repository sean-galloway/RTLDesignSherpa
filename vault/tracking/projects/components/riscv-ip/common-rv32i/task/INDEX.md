<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/riscv-ip/common-rv32i — tasks

**Next ID: TASK-005** — never recycle a number, even when its item closed.

Planned work we have decided to do: a feature, a refactor, a migration, a cleanup. It starts from intent, not from a failure.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 1 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 3 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **TASK-004** — move peregrine's CSR, M unit, CLINT, AXI arbiter, uncached port, predictor and I$ into common-rv32i (`FETCH_W` on the last two); gate: peregrine unchanged (gyrfalcon PRD G16)

## Active

(none)

## Closed

- **TASK-001** — rv32i_alu: one adder and one shifter (ISSUE-001 row 1); -205..-306 LUT per core, suites and riscv-formal green
- **TASK-002** — riscv-arch-test 3.10.0 rv32i_m/I signatures against spike on kestrel, merlin and gatling (39/39, 39/39, 156/156); shared harness in dv/arch_test
- **TASK-003** — `bin/apps/core_drills`: merlin stage viewer + hazard quiz, peregrine predictor drill; models match the merlin RTL and bpred_model.py exactly via generated fixtures
