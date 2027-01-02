<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# projects/components/cache-ip/jet-mesi-l1 — tasks

**Next ID: TASK-007** — never recycle a number, even when its item closed.

Planned work we have decided to do: a feature, a refactor, a migration, a
cleanup. It starts from intent, not from a failure.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.

| State | Count | What |
|---|---|---|
| [open/](open/) | 0 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 6 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open


## Active

(none)

## Closed

- **TASK-003** ([page](closed/TASK-003.md)) — give jet its hit latency back. Filed 2026-11-08 from the FPGA review sweeps (lat_min 6 vs v2's 3). Closed 2026-11-10: step 1 (data-array address lead under the BRAM sync-read array, bins 11-15) 6 -> 5; steps 2+3 (transparent empty request skid in `jet_cpu_plane`, head-deposit bypass in `jet_rsp_seq`, bin 16) 5 -> 3 == v2, `jet_control` untouched. Every CRC identical, jet FULL 149/149, formal prove/prove-live/cover PASS, WNS +0.468 at 100 MHz. Found on the way: BUG-001/002/003.
- **TASK-001** — implement jet per the 2026-10-28 design spec (J1–J7 ruled):
  jet_pkg + jet_mshr + jet_wb_buffer + jet_rsp_seq + jet_control, DV ladder,
  formal liveness at tiny geometry, FULL soak grids, Genesys2 pair-rig
  measurement sweep. Closed 2026-11-03: all seven phases done; J7 measured on
  silicon (−16.6% thrash / −31.5% write-storm run cycles vs amber, hit 3 vs 4
  cycles, fill BW +18–37.5%; MSHR grid flat — the rig tops out at 2
  outstanding misses). Follow-ups: ISSUE-001 (90 MHz cone, jet v2), ISSUE-002
  (jet_monlite drop limit).
- **TASK-002** — restructure jet RTL into planes (mem-ctrl doctrine): CPU / coherence-core / fabric planes, ACE swappable for a future CHI plane. Coordinate with amber TASK-002.  Closed 2026-11-01: planes landed (with `jet_ace_top` carrying the J7 `jet_monlite` / MSHR stream), fabric contract doc + CHI stub in place; full regression is the restructure plan's Task 6.
- **TASK-005** ([page](closed/TASK-005.md)) — require positive ACE compliance-check counts in the jet pair rig. Filed 2026-12-30. Closed 2026-12-30.
- **TASK-004** ([page](closed/TASK-004.md)) — remove 32 embedded SVA statements and convert five raw asynchronous reset blocks in jet RTL. Filed 2026-12-30. Closed 2027-01-01.
- **TASK-006** ([page](closed/TASK-006.md)) — close jet control safety/liveness proof gaps on current flat `9dc119f3`; fresh covers pass, deep verdicts remain. Filed 2026-12-30. Closed 2027-01-01.
