<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# pumice — bugs

**Next ID: BUG-039** — never recycle a number, even when its item closed.

A DEFECT with a reproduction: something behaves wrongly and we can say what correct looks like. If you cannot state the expected behaviour, it is an ISSUE, not a bug.

Each item is **its own file**, `<ID>.md`, inside the directory for its
state. Moving an item between states is `git mv`, so an item is in
exactly one state by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 0 | accepted, not started |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 35 | done (kept for history) |
| [dropped/](dropped/) | 2 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

None.

## Active

None.

## Closed

- **BUG-038** -- `pumice_top` reads `w_memtype` (line 331) before its declaration (line 359);
  yosys-slang rejects it. CLOSED 2026-12-17 (fix c0d1128fd; yosys-slang 0 errors). [closed/BUG-038.md](closed/BUG-038.md).
- **BUG-037** -- `pumice_top_csr_tb_top` never passes `DRAM_DEVICE_WIDTH`, so the
  `bl4x16` "board geometry" cells elaborate a x32 device (2 AXI beats per
  burst), not the board's x16 (1 beat). Found in MC-044; fixed 22241ac13, closed 12-16. [closed/BUG-037.md](closed/BUG-037.md).
- **BUG-036** — CLOSED 2026-12-13: board-geometry W stalls on the record store
  were refused inserts -- the write CAM's B release queue (`B_Q_DEPTH` =
  NUM_ENTRIES) filled, a B entry outliving its record by the DFI write latency
  and the B channel; default now 2 x NUM_ENTRIES. Both tests pass, perf 12
  cells up and none down. [closed/BUG-036.md](closed/BUG-036.md).
- **BUG-035** — CLOSED 2026-12-03: the DFI DRAM model checked tRP after an
  auto-precharge in whole MC cycles and reported pumice's phase-exact
  `tRP_AP_RD = 1`; the model now checks tRP in CK on a `CkGrid` (DV repo), the
  perf proxy installs it, and the three cells run clean.
  [closed/BUG-035.md](closed/BUG-035.md).
- **BUG-034** — CLOSED 2026-12-02: same-id write Bs left in commit order,
  and the FR-FCFS pick commits across banks out of AW order (granite
  BUG-001's shape). Reproduced 12 / 12 with JEDEC timings. Fixed by an
  AW-order B release queue in `mc_wr_data_cam` (`B_AW_ORDER`, on via
  `pumice_core`'s `WR_B_AW_ORDER`); `prove_f3` BMC d22 with a killed mutant;
  75 MHz WNS +0.023; board 141 cells within 0.7 % of cut 1.
  [closed/BUG-034.md](closed/BUG-034.md).
- **BUG-033** — CLOSED 2026-11-07: board reads corrupted ~1 run in 3 with
  `FAST_RD_RELEASE` on. Root cause `e91fb524e`: the scheduler plane's
  fast-release token accounting ORed two token sources that can mature in
  one cycle; the lost token left a command in the output FIFO with no token
  and every command then left only on the next push, so a REF waited for the
  ACT behind it (REF/ACT 1 apart at the DRAM, tRFC 7). Found with the
  arbiter's and the plane's registers on the board ILA. Fixed sys50
  bitstream: 16 / 16 interleaved runs clean (8 bit on, 8 off) where every
  earlier build failed by bit-on run 5. Two hazards closed on the way
  (arbiter tRFC seam `f2f7b15ff`, CDC command depth) were not the cause.
  [closed/BUG-033.md](closed/BUG-033.md).
- **BUG-030** — CLOSED 2026-11-02: the idle-timeout close that collapsed
  multi-thread streaming to 307 / 354 MB/s. Fixed 488a9654c (mistake
  predictor, open-row-demand veto, fire-side policy feed, exported timeout
  branch); TASK-048 reset `tr_init` to 0. Re-measured on today's RTL, FR-FCFS
  row_major: 4 threads 566.8 / 567.9, 8 threads 555.9 / 561.3 (539.0 / 561.6
  with the timer armed at 2), 0 mismatches.
- **BUG-024** — CLOSED 2026-11-02: TEST defect, not RTL. The ZQ soak compared
  `total() == grants` the clock the loop ended, but `obs_zqcs_total_o` is
  registered, so every seed whose final cycle granted read one low (82 of
  2 002 seeds, all final-cycle grants; 0 after a two-clock settle; SEED 58170
  = 36 vs 37 exactly). Soak restored in common-ip
  `test_mc_lpddr2_zq_ctrl.py` with the settle and a pinned seed58170 cell
  (`PIN_SEED`: the conftest overwrites SEED); mutation-checked.
- **BUG-031** — CLOSED 2026-10-24: granite read none on the Nexys A7 since TASK-054: two continuous drivers on `mc_rd_intake.map_req_o`; Verilator silent, Vivado `Synth 8-6859` and the AR valid tied to GND. One driver per branch; `make bitstream` fails on the message now; verified by leveled init + write_read + 128 MB memtest. Board LUT/FF since TASK-054 corrected (report 5.18).
- **BUG-029** — the scheduler plane fed the refresh controller's REFpb
  rotor mirror from the command FIFO HEAD (`cmd_op_o == OP_REFPB`) instead of
  the command being granted; the mirror advanced only when the FIFO contents
  lined up (they did on FRFCFS, never on mc_bank_pick), so the controller
  precharged bank 0 ahead of every device refresh of banks 1..7 and the
  readback through the REFpb stream returned zeros. Fixed 2026-10-22:
  `grant_was_pb_i` is the push-side op. Found by the recovery Phase 2
  regression.

- **BUG-028** — FRFCFS refresh drain deadlocked behind a demand-PRE
  pre-pick to the same bank (col_major writer wedge at board timings,
  exposed by the BUG-027 CLOSE_ON_DRAIN flip). Fixed 2026-10-21:
  `w_guarded_drain` in `mc_cmd_arbiter`; verified by the pumice-CAM perf
  proxy and run-all-func 216/1 at both geometries. Found by the mem-ctrl
  recovery Phase 0 proxy.

- **BUG-027** (2026-10-20) — six perf-shape cells red; root cause
  CLOSE_ON_DRAIN auto-precharge in mc_cmd_arbiter; fixed by pumice
  CLOSE_ON_DRAIN=0 + skip-gated probe. See the item.
- **BUG-025** (2026-10-20) — OBS_ROW_HIT counters read zero; collateral of
  BUG-027 (all misses under AP-on-drain). See the item.
- **BUG-023** — the reset-parity manifest was re-based at BUG-020 (73 -> 65
  FIELDS, correctly) but the test's `>= 70` floor was never moved, so the
  floor test was red 2026-09-28 -> 2026-10-07 — FIXED 2026-10-08: it went
  green by accident when the training block added 10 CAL fields (65 -> 75);
  fixed properly per the bug's option 2 — the manifest now carries
  `DOCUMENTED_FIELD_COUNT` (75) directly above FIELDS with a truthful
  composition docstring, and the test asserts equality against it; the sweep
  found no other population-pinned count asserts

- **BUG-022** — the `ADDR_MAP.bank_lsb` documented lower bound was
  `log2(BL/DFI_RATE)` where the correct bound is `log2(DRAM_BL)`, a trap
  for the first bank-interleaving user — FIXED 2026-10-03: every written
  copy corrected (RDL with derivation, module header, TB docstring, MAS +
  HAS books), and scoria's measuring test ported as
  `test_addr_mapper.py::minimum_bank_lsb_is_measured` so the formula is
  guarded where it is cited.

- **BUG-021** — the arbiter issued two ACTs to different banks one cycle
  apart, violating tRRD (proved against the real global_timers) — FIXED
  2026-10-03: `w_out_safe` re-checks the rank-global windows at the fire,
  hold-not-drop; formal armed in the default suite and mutation-checked.
  Perf-assertion consequence (the exact-100% claim and the pref_row_first
  floor encode pre-compliant window behavior) is tracked in ISSUE-020.

- **BUG-019** — DV wrappers had no depth axis; one profile now drives gate/func/full
  and the regression goes 376 -> 580 passed

- **BUG-020** — 35 undriven `OBS_*` registers: `OBS_ROW_HIT[8]` wired (the only
  sound row-hit count), the other 27 removed with their addresses left as holes
  (0 registers moved); docs synced

- **BUG-004** (was `PUMICE-001`) — Runtime-config axes corrupt data (board + sim)
- **BUG-005** (was `PUMICE-002`) — test_pumice_top_csr wr_rd roundtrip returns zero read beats
- **BUG-006** (was `PUMICE-003`) — test_ddr2_char_char_families integrity fail (bank_interleave/incremental_bl8)
- **BUG-007** (was `PUMICE-004`) — Refresh collides with an open row (arbiter registered-feedback hazard)
- **BUG-008** (was `PUMICE-012`) — LPDDR2 write-auto-precharge dropped writes
- **BUG-009** (was `PUMICE-019`) — top-tier shared sim_build races under clean parallel runs
- **BUG-010** (was `PUMICE-020`) — multiid read-return accounting: hist total != txn_count (data clean)
- **BUG-011** (was `PUMICE-025`) — read bandwidth was pinned at 48.7% of peak (FIXED: now 95%, write parity)
- **BUG-012** (was `PUMICE-027`) — write responses leave pumice out of AW order; the char write bridge routes B by position
- **BUG-013** (was `PUMICE-031`) — REG_LEVEL never reached pumice's TBs; the medium tier had never run
- **BUG-014** (was `PUMICE-037`) — concurrent read+write with reader gap >= 8 returns bad data AND corrupts cells
- **BUG-016** (was `PUMICE-041`) — the char sim never BUILT BL4 (title was wrong; one-line harness bug)
- **BUG-017** (was `PUMICE-042`) — mc_clk timing is not preserved across the CDC to the DFI
- **BUG-018** (was `PUMICE-043`) — batching residue at the aggressive watermark

- **BUG-003** — an arbiter pick rejected by its own final safety gate
  (`w_out_safe==0`) was pushed to the cmd FIFO and executed by the DRAM, while
  `w_fire_out` withheld `evt_*` so the bank timers never saw it — FIXED
  2026-09-27, one line in `pumice_cmd_arbiter.sv`
- **BUG-001** — one unattributed mismatched beat, seen once in 1008 matrix cells
- **BUG-002** — close-page below its command-bus ceiling — FIXED 2026-09-25,
  62.8% -> 85.7% via bank-timer lookahead + final-stage timing authority
  (silicon-confirmed +32.8%); residual is the in-order pick pipeline, the
  documented design point

## Dropped

- **BUG-032** — DROPPED 2026-10-25: misfiled as a pre-existing 75 MHz miss; HEAD + harness-only closes at +0.123 ns / 0 failing. The miss is the TASK-060 `mc_wr_data_cam` rewrite (tracked in TASK-060).

- **BUG-015** (was `PUMICE-038`) — the reader's ADDR_HASH compare is inert in the char sim build
