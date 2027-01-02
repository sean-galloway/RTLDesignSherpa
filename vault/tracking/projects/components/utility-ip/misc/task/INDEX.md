<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# projects/components/utility-ip/misc — tasks

**Next ID: TASK-009** — never recycle a number, even when its item closed.

Planned work we have decided to do: a feature, a refactor, a migration, a cleanup. It starts from intent, not from a failure.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.
Moving an item between states is `git mv`, so an item is in exactly one state
by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 0 | accepted, not started |
| [active/](active/) | 1 | in progress right now |
| [closed/](closed/) | 7 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

## Active

- **TASK-008** — revert the full-observer/FPGA campaign while retaining shared
  AW/B correctness; add standing Ocelus FPGA optimization guidance.

## Closed

- **TASK-007** — CLOSED 2026-11-23: passive full-monitor observers, exact order-loss accounting, corrected filtered/refused AW/B attribution, and measured FPGA cost; final source `508234595`
- **TASK-006** — CLOSED 2026-10-16: cxs_intf_observer (cxs_link_snoop + cxs_monitor_lite per port, CXS-mapped meter); 3/3
- **TASK-003** — CLOSED 2026-10-08: axis4_intf_observer on per-port
  axis_monitor_lite; board packet-class matrix ACCEPT via the reed-solomon
  Genesys 2 route (commit a4d9affa0) — per-port class counts identical
  old-tap vs monitor_lite, tap_dropped 0<=0 (RS harness runs
  ENABLE_MON_TAPS=0; drop-elimination evidence is the 12/12 sim suite).
- **TASK-005** — single-port arbiter padding: width guards landed in all
  three arbiters (CLIENTS=1 elaborates), observer padding deleted, suite
  12/12 green, arbiter formal PASS (closed 2026-10-04 as measurement-
  disproven scope: the "wasted grant" was the documented single-requester
  ACK dead cycle — removing it fails the monbus formal proof; OUT_DEPTH 16
  stays for the err-FIFO burst)
- **TASK-001** — all RDL lives in the rdl directory -- CLOSED 2026-09-29: obs/tally/dma_address_gen RDL under rdl/<block>/; 9 referrers updated; check_rdl_regen PASS from the new paths
- **TASK-004** — misc placement pass: FUTURE.md is a work list at the component root -- CLOSED 2026-09-29: FUTURE.md deleted; its TASK-101 pointer moved to the CLAUDE.md module table
- **TASK-002** — scrub the tests for completeness (misc)
