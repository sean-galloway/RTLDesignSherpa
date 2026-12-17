<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# pumice — issues

**Next ID: ISSUE-031** — never recycle a number, even when its item closed.

An anomaly, risk, or open question not yet diagnosed. It RESOLVES INTO a bug, a task, or a recorded no-action.

Each item is **its own file**, `<ID>.md`, inside the directory for its
state. Moving an item between states is `git mv`, so an item is in
exactly one state by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 0 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 27 | done (kept for history) |
| [dropped/](dropped/) | 3 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

None.

## Closed

- **ISSUE-030** — CLOSED 2026-12-16 (does not reproduce): seen on the retired head-record CAM store; on the record store (MC-043) 64 records elaborate and run windows mixed clean in all three configs (union 693.0 vs 695.1 MB/s at 16). Latent `g_agg` backlog-compare truncation at 64 fixed in `mc_axi4_rec_plane`. [closed/ISSUE-030.md](closed/ISSUE-030.md).
- **ISSUE-029** — CLOSED 2026-12-09 (fixed): BANK_PICK on the head-record CAM store missed three core perf floors (write ceiling, read in-flight, paging sweep) because it closed every drained bank with the page policy off; `mc_cmd_arb_bank` `DRAIN_CLOSE_ARMED` (pumice with the store; granite/gabbro/scoria 0, equivalence proven) gates that close on `drain_close_ok_i`. Cells un-pinned, original floors met; board i29 1.000 vs bpdef. [closed/ISSUE-029.md](closed/ISSUE-029.md).

- **ISSUE-028** — CLOSED 2026-12-04 (test fixed): `test_pumice_core_refresh_credit` arm B's demand batches now overlap (next batch issued before the previous one's Bs return, disjoint id halves), and the arm fails if the refresh controller confirms idle inside the stretch; the zero-REF assertion is kept. Passes with `PP_OPEN_DRAIN_ARM` at both geometries; a removed postpone gate fails it at both. [closed/ISSUE-028.md](closed/ISSUE-028.md).

- **ISSUE-027** — CLOSED 2026-11-03: HEAD missed the 50 MHz shipping point by 2.84 ns. The arbiter's QoS max was a 16-stage serial ripple at the end of the classify cone; a balanced tree (SAT-proven equal) closes 50 MHz at +0.057 ns, +0.134 with the TASK-047 lane; ASAP7 arbiter 3.27 -> 1.83 ns.

- **ISSUE-026** — CLOSED 2026-11-02: an RTL sizing defect on CDC builds, not the TB. Across the crossing (dfi_clk = 2 x aclk) the no-back-pressure read-return FIFO at depth 4 lost a beat on two back-to-back reads; `granite_core` now uses `DFI_RD_FIFO_DEPTH` only when `DFI_CDC_EN = 0` and the whole window (`RD_RET_DEPTH x BURST_WORDS`) otherwise. Board (same-clock) builds unchanged; TB pins removed.
- **ISSUE-021** — CLOSED 2026-10-29 (option 1): `mc_training_plane` gained
  `demand_i`, driven in both cores from the store's scheduler request
  vectors, so the ZQ block's defer / ZQCL / overdue policy is reachable and
  its three CSRs are live; the plane test pins deferral, release-as-ZQCL,
  the overdue cut and the defer-off state. [closed/ISSUE-021.md](closed/ISSUE-021.md).
- **ISSUE-023** — CLOSED 2026-10-29 (fixed): the perf proxy's DRAM checker
  anchors write recovery at the controller's programmed WR -> PRE field
  (`_McAnchoredDram`), the slave's CL / CWL / BL untouched; the proxy asserts
  an empty violation dict. Pumice and granite proxies clean; the mutation
  (anchor off) reproduces the 256 phantoms and fails. [closed/ISSUE-023.md](closed/ISSUE-023.md).
- **ISSUE-025** — CLOSED 2026-10-29 (bug, fixed): the engine block's latency
  histograms sat on the merged port behind NUM_GEN x GEN_MAX_OUTSTANDING
  admitted reads with a 32-deep timestamp FIFO, dropping 7 to 42 samples per
  cell at >= 2 threads; sized to the product (and the array kept in LUT RAM),
  `ok` follows integrity with the gap as its own CSV column. Board: 32/32
  cells exact, bandwidth unchanged. [closed/ISSUE-025.md](closed/ISSUE-025.md).
- **ISSUE-024** — CLOSED 2026-10-29 (fixed): `wait_engine` bounds the time
  WITHOUT PROGRESS (bus-meter productive count sampled each second, deadline
  extended on advance, 60 extensions max); board behaviour unchanged, a slow
  sim is waited for. Both proxies clean. [closed/ISSUE-024.md](closed/ISSUE-024.md).
- **ISSUE-022** — CLOSED 2026-10-22 (bug, fixed): the BANK_PICK core pulsed
  the refresh grant for the init sequence's two REFs, the refresh controller
  banked them as pull-in credits, and the credits consumed the first two
  tREFI ticks of every run. Grant gated on `init_done_i`; the perf proxy
  reports no `tREFI` violation on the Phase 3 text.

- **ISSUE-020** — CLOSED 2026-10-08 (option 1, re-pin): the exact-100%
  write-utilization and W-run-length claims now exempt static_close behind
  measured floors (0.80 / 0.15 at default geometry), and the sched_cross
  pref_row_first board floor is re-pinned 0.40 -> 0.30 (measured 33.57%
  with tFAW/tRRD enforced at the fire stage since BUG-021 — that IS the
  compliant number; default side unchanged, green at 76.34%). Every floor
  mutation-proven per the ISSUE-002 discipline; nothing green weakened.
  The skid/bypass stays declined (75 MHz WNS path; ISSUE-001 flop-stage
  ruling). Close-out also root-caused two masked fub reds to the cocotb
  2.1.0 pin flip (`8fb596b57`): unanchored COCOTB_TEST_FILTER made
  prefix-named TBs select each other; 4 call sites anchored with '$'. No
  RTL defect. Full run-all-gate green, both geometries.

- **ISSUE-019** — CLOSED: `pumice_cmd_history_checker` now carries GLOBAL tRRD
  and tFAW checks on a per-rank ACT history, armed from the live config in both
  macro suites (171 passed at tRRD=2; proved live by inflating the window to 30,
  which fires and reports the real 10-cycle tightest spacing). The checking gap
  is filled; unreachability is evidence, not proof — see TASK-035 tier 1. The two
  RTL comments that claimed the check was at the fire stage are corrected.

- **ISSUE-018** — FIXED: `global_timers` derives its next state once and feeds
  both the counter flops and the readiness flops from it, so the outputs are no
  longer a cycle stale; the formal proof now assumes only what they publish and
  every JEDEC window holds. Board gates green, WNS +0.031 (was +0.029)

- **ISSUE-015** — measured: both read-path tuples give an IDENTICAL 10-tap eye
  (same bitslip, same tap), so the choice costs no margin; the real hazard,
  drifting off the `rddata_delay = t_rddata_en + 1` diagonal, is now guarded

- **ISSUE-017** — `PUMICE_SYS_75` defaults ON, so `make bitstream` builds the
  board's 75 MHz design point; the frequency is announced in a banner and the
  board's own clock is checked before any sequence runs

- **ISSUE-014** — row hits now come from `OBS_ROW_HIT[8]`; the old `col_ops - ACT`
  derivation undercounts by 2.06% on silicon (239,084 vs 234,257)
- **ISSUE-016** — `program_geometry()` reads geometry from the hardware
  (`BUILD_CONFIG`) instead of `BOARD_*` env constants; needed no decision

- **ISSUE-005** (was `PUMICE-017`) — CAM->arbiter pick cone does not close timing: CLOSED (stale)
- **ISSUE-006** (was `PUMICE-021`) — paging_sched_cross in_order floor: MISCALIBRATED FLOOR, not an RTL stall
- **ISSUE-007** (was `PUMICE-024`) — ORDER_MODE overlays miss 75 MHz: CLOSED by shortening the pre-pick stage
- **ISSUE-008** (was `PUMICE-028`) — the pumice sim has never run the board's DRAM geometry
- **ISSUE-009** (was `PUMICE-032`) — three coverage gaps behind green runs
- **ISSUE-011** (was `PUMICE-036`) — every published board number predates the 2026-09-13/14 harness rewrite
- **ISSUE-012** (was `PUMICE-040`) — read alignment wastes 5 cycles of latency

- **ISSUE-002** — close-page modes reach only ~63% of their own command-bus ceiling
- **ISSUE-003** — SCHED_WR_WM.wr_batch_max may clobber the whole register on write
- **ISSUE-004** — the +25-30% batching gain was measured with the broken drain

## Dropped

- **ISSUE-010** (was `PUMICE-033`) — one extra AXI ID bit doubles the arbiter's pick cone
- **ISSUE-013** (was `PUMICE-044`) — read eye is 10 taps: IDELAY is the only read knob

- **ISSUE-001** — read latency is ~2x LiteDRAM's, and it caps small-burst reads
