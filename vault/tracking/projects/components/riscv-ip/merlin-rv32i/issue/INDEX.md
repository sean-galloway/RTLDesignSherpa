<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# vault/tracking/projects/components/riscv-ip/merlin-rv32i — issues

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

- **ISSUE-003** — gate rv32ui passed a stale fetch; golden diff and spike now run at every level, plus mem_wait and regread cells, mutation-checked
- **ISSUE-002** — the kestrel book's merlin teaser now names the load-to-branch interlock (2 bubbles at distance 0, 1 at distance 1) and the decoded-source load-use rule; book rebuilt at v0.1
- **ISSUE-001** — the load-use stall compared the raw rs1/rs2 fields; fixed 2026-11-28: the compare is qualified by decoded reads-rs1/rs2 bits (+2 LUT), RVFI reports unread fields as 0; 10 false stalls in 225k rv32ui instructions removed
