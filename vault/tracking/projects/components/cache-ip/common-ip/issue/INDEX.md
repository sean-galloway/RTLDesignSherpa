<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/cache-ip/common-ip — issues

**Next ID: ISSUE-004** — never recycle a number, even when its item closed.

An anomaly, risk, or open question not yet diagnosed: it resolves INTO a bug, a task, or a recorded no-action.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 0 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 3 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

(none)

## Active

(none)

## Closed

- **ISSUE-001** ([page](closed/ISSUE-001.md)) -- the Vivado flow defines no `XILINX` macro; every `ifdef XILINX (* ram_style *)` was dead on the board. Filed 2026-11-08. **Closed 2026-11-10:** the guards are gone and the attributes are unconditional in all 25 files repo-wide; measured on four rigs and both cache-ip boards.
- **ISSUE-002** ([page](closed/ISSUE-002.md)) -- Table 3.0 answered CleanInvalid on a Modified line with IsShared set while the next state is I (and never WasUnique on M). Filed 2026-12-12. **Closed 2026-12-19** on the Micro Architect's ruling: M x CleanInvalid = DT+PD+WU, WU on every answering M row; pkg, oracle, TBs, BFM, formal spec copies, HAS/MAS and the kmap workbook changed together; all five cache-ip FUNC suites green.
- **ISSUE-003** ([page](closed/ISSUE-003.md)) -- no harness checked the snoop next-state table independently, and the flat check skipped secondary flats. Filed 2026-12-21. **Closed 2026-12-21** on the Micro Architect's ruling: `exp_next` table and `ap_next_*` checks in the three control harnesses, a READ_FILL_E=1 amber build for the E rows, and `check-flat` covers variant flats.
