<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# scoria-ddr3-lpddr3 — tasks

**Next ID: TASK-014** — never recycle a number, even when its item closed.

Planned work we have decided to do: a feature, a refactor, a migration, a cleanup. It starts from intent, not from a failure.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 6 | accepted, not started |
| [active/](active/) | 1 | in progress right now |
| [closed/](closed/) | 5 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 1 | parked pending a named condition |

## Active

- **TASK-013** -- scoria on a head-record CAM store (Micro Architect 2026-12-06):
  per-bank head / head2 / count straight off flops, exact (no lag), pool size
  4 / 8 / 16; basic scheduling from the records, the CAM for row-hit lookups.
  Design written; waiting on the go (100 MHz already closed by TASK-010).

## Open

- **TASK-012** -- scoria settings as config bits (Micro Architect 2026-12-06):
  every behavioural pick-core knob a CSR (SCHED_KNOBS / SCHED_FR_DIR /
  SCHED_BANK_DIR, reset = the old build values), MC-037's cfg bit
  (SCHED_FAIR_CFG), the quiescing restart (CTRL.restart_quiesce_en), and
  `ID.module_id` 0xD4. Built 2026-12-06, uncommitted; common side is
  memory-controllers MC-041.

- **TASK-010** — scoria onto the common planes, the DDR3 pumice: pumice's plane
  stack (CAM store, FR-FCFS default) with gabbro's `mc_xddr3_*` blocks; the
  scoria-only scheduler RTL retired; Genesys2 sim gate (Micro Architect 2026-12-05).

- **TASK-011** — scoria HAS / MAS rebuilt from pumice's books for DDR3, with a
  chapter on the four DDR3 modes (memory-controllers MC-037..MC-040); supersedes
  TASK-008.

- **TASK-006** — two formal/scoria proofs are weak and the 9-block tally hides
  it: dfi_cdc has 2 live assertions of 7 and wr_data_cam's data-integrity
  property is guarded off. 81 live / 6 disabled area-wide.

- **TASK-007** — four runtime assertions sit inside functional scoria RTL,
  against the standing no-assertions rule; three now have a mutation-verified
  formal proof to move to, the fourth (rd_aligner) needs a proof or a
  documented exception. BLOCKED on the Micro Architect's (a)/(b) decision recorded in
  the item.

- **TASK-008** — reconcile the HAS to a 1.0: choose `tWLMRD`'s maximum policy
  value, confirm-or-correct every INHERITED / MODIFIED / NEW marking against
  the landed RTL, finalize the CSR map from the RDL. Filed at TASK-002's
  close-out.

## Closed

- **TASK-001** — advanced scheduling / refresh modes survey and bounded tranche
  landed (Modes A-C: elastic refresh, TCR, ZQCS placement); remaining seeds
  (RAIDR, ChargeCache, PARA, SALP, power-down) deferred to TASK-009 with spec
  §6 unblock conditions.

- **TASK-005** — the three DFI v3.1 surface names presented (`dfi_reset_n`
  rename + the two data-phase selects driven); HAS text landed in v0.8 Ch 4.1.
  Multi-rank drive-from-granted-rank requirement stated for a future build.

- **TASK-002** — the scoria HAS authored and reconciled (v0.8), and the PRD
  stub replaced by PRD v1.0. D1-D3 settled, Q1-Q5 resolved; the remaining
  1.0 items are filed as TASK-008.

- **TASK-004** — `RD_EN_CYC` PLUMBED (not deleted): scoria_core passes
  ceil(DRAM_BL/DFI_RATE), the same expression scoria_top floors tRTW on. No
  change at the shipping point; the narrow case is now correct.

- **TASK-003** — the two uninstantiated FUBs stay dormant, on measured parity
  with LiteDRAM's working Genesys 2 core; each header now says so and why, and
  that the parity argument is DDR3-only.

## Deferred

- **TASK-009** — deferred advanced modes (RAIDR, ChargeCache, PARA, SALP,
  power-down scheduling), each parked behind the unblock condition recorded in
  `docs/superpowers/specs/2026-10-03-scoria-advanced-modes-design.md` §6.
