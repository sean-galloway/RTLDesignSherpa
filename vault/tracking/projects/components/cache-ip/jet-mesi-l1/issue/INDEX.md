<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# projects/components/cache-ip/jet-mesi-l1 — issues

**Next ID: ISSUE-008** — never recycle a number, even when its item closed.

An observed problem that is not yet a diagnosed defect or a decided piece of
work: an anomaly, a risk, an open question. It RESOLVES INTO a bug, a task,
or a recorded no-action.

Each item is **its own file**, `<ID>.md`, inside the directory for its state.

| State | Count | What |
|---|---|---|
| [open/](open/) | 0 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 7 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

(none)

## Active

(none)

## Closed

- **ISSUE-006** ([page](closed/ISSUE-006.md)) — source-derived AR/W/B/AC handshake hazards in `jet_pair_fabric` under independent backpressure; copied from the amber fabric and needing directed/formal reproduction. Filed 2026-12-30.
- **ISSUE-007** ([page](closed/ISSUE-007.md)) — eleven FULL core cells failed: TB model ended a write-back entry on a DVM snoop. Closed 2026-12-30: model fixed, directed scenario, FULL 155/155.
- **ISSUE-005** ([page](closed/ISSUE-005.md)) — jet's core observer (GROUP_QUEUE=0) saturates on the Genesys2 jet rig: every dual cell drops events, so the rig's MonBus counts are lower bounds. Filed 2026-12-14 from the BUG-014 board A/B; ruled 2026-12-14: port GROUP_QUEUE=1 (jet-prime delta 07). **Closed 2026-12-15** on the Micro Architect's word: GROUP_QUEUE=1 observers + jet_mon_merge, rig drain on monbus_tally_lanes_axil; board bin27 110/110 identical to bin26, drops to 0.
- **ISSUE-004** ([page](closed/ISSUE-004.md)) — pending-fill snoop answer: post-fill state without data, and an invalidate applied after the fill installs. Filed 2026-12-11 from the Chinnakonda review; resolved into BUG-010 and the zero-beat rule (`ap_zero_beat_i`, mutation-checked). Closed 2026-12-14 on the Micro Architect's word.
- **ISSUE-003** ([page](closed/ISSUE-003.md)) — two jet cores sharing nothing lose every pipelining gain: board `disjoint64k_we64` dual is flat at ~480,000 cycles from depth 1 to 16 (single 349k -> 215k); 2.1-2.3x single-core where jet-prime / onyx are 1.4-1.7x. **Closed 2026-11-27, explained:** traced in the harness sim -- the serial fabric (17 cycles a miss, 96 % busy dual) plus every snoop landing in the peer's commit window (+6.1 cycles a miss); structural, jet frozen, jet-prime / onyx remove it.
- **ISSUE-002** ([page](closed/ISSUE-002.md)) — jet_monlite commits only 2
  events/cycle and drops the rest under thrash (up to ~1.5% of J7 events on
  64 KB configs); drops are counted (profile bin 17) but MSHR bins undercount.
  **Closed 2026-11-10:** Micro Architect decision, leave it; bin 17 is the error bar. Monitor-family FPGA cost question -> rtl/amba/monitors TASK-007.
- **ISSUE-001** ([page](closed/ISSUE-001.md)) — cpu_req→snoop-accept
  combinational chain (31 levels) fails 90 MHz timing on Kintex-7; jet rig
  reclocks to 60 MHz; pipelining the snoop-accept path is jet v2 work.
  Active 2026-11-03: cone mapped on the routed checkpoint (35 levels, the
  entire top-20 critical list), `coh_req` sideband registered at the
  jet_coh_core boundary.
  **Closed 2026-11-08:** superseded by jet v3 + the FPGA review; bin 10 closes 100 MHz at WNS +0.517, 21.7k LUT. Residual latency cost is TASK-003.
