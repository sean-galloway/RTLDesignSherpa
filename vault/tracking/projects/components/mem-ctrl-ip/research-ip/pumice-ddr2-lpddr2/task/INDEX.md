<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# pumice — tasks

**Next ID: TASK-064** — never recycle a number, even when its item closed.

Planned work we decided to do: a feature, a refactor, a migration, a cleanup. It starts from INTENT -- nothing is wrong, we want something different.

Each item is **its own file**, `<ID>.md`, inside the directory for its
state. Moving an item between states is `git mv`, so an item is in
exactly one state by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 0 | accepted, not started |
| [active/](active/) | 1 | in progress right now |
| [closed/](closed/) | 53 | done (kept for history) |
| [dropped/](dropped/) | 4 | ended without completing |
| [deferred/](deferred/) | 3 | parked pending a named condition |

## Open

None.

## Deferred

- **TASK-043** — DEFERRED 2026-11-02 (Micro Architect; eight engines per direction
  run in sim but cost 91 percent of the xc7a100t and miss 75 MHz on
  congestion; wakes for a larger part). ddr2_char harness: eight injectors per direction. The RDL,
  engine block and host already carry eight (`CHAR_NUM_GEN` build knob);
  what is missing is a board point, and the shipped harness stays at four.

- **TASK-042** — DEFERRED 2026-11-02 (Micro Architect: LPDDR on every technology waits
  for summer 2027 and test boards built following Antmicro's methods). LPDDR2 board enablement: from "vaguely supported" to fully
  enabled for the incoming LPDDR2 board -- runtime ZQ calibration (first
  content of `pumice_training_layer` per the Micro Architect's MC-001 ruling), board
  timing/CSR definition, BFM/DV gap check, bring-up harness, and REFpb
  runtime exercise.

- **TASK-033** — the v2/v3 power and mode-register deferrals (6 RTL TODO markers).
  Parked pending the DDR3/LPDDR3 (`scoria`) project, where several are likely to
  be taken up instead. The `dfi_init_complete` interlock inside it does NOT
  depend on scoria and is a test, not a feature

## Active

- **TASK-063** — head-record CAM store on pumice behind `HEAD_REC_STORE` (default 0), BANK_PICK with `CAM_LOOKUP` lanes and the adaptive direction switch (`SCHED_DIR_ADAPT` / `SCHED_DIR_STARVE` CSRs); origin scoria TASK-013. Board 75 MHz vs fr38: 0.995 all cells, 189/189 clean; windows mixed / random still under FR-FCFS.

## Closed

- **TASK-047** — CLOSED 2026-11-27: the DFI 1:2 row lane (a demand ACT / PRE beside a column, on `DFI_PHASE.row_phase`) is pumice's default; the lane serves only its column's direction. Board at 75 MHz: 0 mismatched, `every` +19 / +25 percent, `mixed_bl8` union +9 / +40 percent.
- **TASK-062** — CLOSED 2026-11-02: Ocelus on both controllers, delivered as granite TASK-008 (`mc_ocelus_plane`, common-ip): lite AXI monitors, `mc_monlite` internal events, one AXI-Lite packet writer; granite on the board at 100 MHz, pumice sim-verified (6 cells). The TASK-061 age invariant and a write-merge fallback have no RTL source and were not built.
- **TASK-060** — CLOSED 2026-11-02: half-burst injectors (`cfg_idx1_bit`, `gap_sweep`), pumice write and read combiners (`WR_MERGE_EN` / `RD_MERGE_EN`, counted), the half families and profiles, the one-thread knee and the thread sweep; granite and LiteDRAM merge nothing. The combiner text misses 75 MHz by 5.6 ns (ships at 50 MHz); the arbiter / CAM restructure is the Micro Architect's call.
- **TASK-061** — CLOSED 2026-10-29: the age-carrying per-bank FIFO, delivered as `gaxi_age_fifo_sync` (PEEK, pool age, `age_dec`, per-head OLDEST/thresh flop) and installed as granite's sixteen bank queues under granite TASK-002; the flag's place in the select is granite TASK-003 item 5.
- **TASK-059** — CLOSED 2026-10-24: ASAP7 per-plane baseline on the fixed intake (granite 21 220 / pumice 46 227 cells); `HAS_AGE=0` granite default (-1 443 ASAP7 cells, board 5 631 -> 5 140 LUT / 3 532 -> 3 196 FF, cycle-identical, smoked + charred); `PP_TIMEOUT_CLOSE=0` measured and REJECTED (-8 % column streams: the idle-timeout close is the engine's live function in granite, tr_init 1); `make smoke`. Report 5.19 / 5.20.
- **TASK-058** — CLOSED 2026-10-24: the store's per-bank cap made conditional
  on the other direction holding entries (`BANK_CAP_MIXED`, granite 6): every
  stream cell cycle-identical, mixed 98.1 -> 106.5 MB/s, no area; pick-core
  tRFC / tZQCS counters 8 bits (`RFC_W`); board smoke + memtest + char of the
  day's text on the Nexys A7 through granite's regmap. Report 5.18.
- **TASK-057** — CLOSED 2026-10-24: the harness host selects the controller's
  regmap (`DDR2CharDriver(controller="granite")`, `Device.has`, the REF_CTRL
  guard); bank-queue depths 4 and 6 measured against pool-deep on the
  linked-list store (no area in it since TASK-054). Report 5.17.
- **TASK-056** — CLOSED 2026-10-24: pick-core payload by array index (a flat
  `+:` part-select was a barrel shifter, 1 538 of 5 407 cells), stall counters
  a generate (granite off), bank timers 5 bits (`BANK_TW`, saturating), granite
  CSR 59 -> 35 registers at unchanged addresses. Cycle-identical everywhere.
  Report 5.16.
- **TASK-055** — CLOSED 2026-10-24: granite DFI FIFO depths 4 / 16 / 4 (from
  8 / 32 / 32; cycle-identical on every cell, board 4 171 -> 4 107 LUT); the
  runtime page-policy engine measured without (`HAS_PAGE_POLICY = 0`: -207
  LUT, -8 percent on 8-thread streams) and kept. Report 5.15.
- **TASK-054** — CLOSED 2026-10-24: the six storage / AXI reductions. Store:
  circular fill-order FIFO, per-bank queues as linked lists through the slots
  (6 872 / 1 203 -> 6 644 / 806 cells / flops, cycle-identical). AXI plane
  knobs, granite lean: no snarf, no intake data FIFOs, R/W skids 2, one
  shared address mapper (4 958 / 1 298 -> 3 906 / 933). Report 5.14.
- **TASK-053** — CLOSED 2026-10-24: `DFI_CDC_EN` generate on `mc_dfi_cdc`; the
  DDR2 boards tie dfi_clk to mc_clk, so the granite macro builds the same-clock
  form (sync FIFOs, no pointer synchronizers). Board 6 105 -> 6 090 LUT,
  4 572 -> 4 417 FF, +0.367 ns; reads 6 cycles shorter. The storage, not the
  crossing, is the LUT cost -- depths are the next DFI lever. Report 5.13.
- **TASK-052** — CLOSED 2026-10-24: the FIFO store's second record takes
  its hit from the stored same-row bit (the pick core reads head2 only under
  its pop shadow, where that bit IS the compare); granite_core 6 634 ->
  6 105 LUT, store 3 096 -> 2 627, +0.268 ns, every perf cell cycle-identical.
  One head record per bank (`HEAD2_EN = 0`) measured: -281 LUT for -25 to
  -50 percent bandwidth at BL4 x16 -- a knob, default on. Report 5.12.
- **TASK-051** — CLOSED 2026-10-24: the pick core reads the command's row
  and column by slot from the backend's slot fields; the FIFO store's
  records carry no row / column. granite_core 7 403 -> 6 634 LUT, store
  3 894 -> 3 096, +0.194 ns, every perf cell cycle-identical. Report 5.11.
- **TASK-050** — CLOSED 2026-10-23: the report 5.10 granite area list.
  `mc_bank_fifo_store` is granite's storage backend (`STORE_BACKEND=1`;
  bank queues pool-deep after a cap of 4 cost 23 percent at eight threads
  and hung the mixed family; same-row-behind is a stored bit, no match
  matrix), `HAS_LPDDR2=0` on both DDR2 board tops, `FIXED_TIMINGS` with
  the 75 MHz `T_*` constants, window knobs on the harness and proxy, one
  seed source for the three proxies. FIFO store == entry store to the
  decimal on every grid cell measured, row_thrash reads +14 percent.
  Contract battery entry/fifo cells 12 / 3 xfailed. Report 5.11.
- **TASK-049** — CLOSED 2026-10-23: injector address modes. `AXI_ATTR.
  idx1_shift` makes the address generator's second dimension live (one
  thread alternating two rows of one bank: `row_thrash`), `addr_lfsr`
  walks an LFSR index inside the wrap region (`random`). FR-FCFS vs
  BANK_PICK one thread: row_thrash 269 / 303 vs 129 / 143 MB/s (2.1x),
  random a tie; eight threads random +6-8 percent, row_thrash equal. Read
  engine's error-bit popcount pipelined for the eight-injector board.

- **TASK-048** — CLOSED 2026-10-23: `PAGE_TIMEOUT_CFG.tr_init` resets to 0
  (was 2): the idle timer closed banks whose generator had nothing in the
  window from two threads up (eight threads: 539 -> 555 MB/s streaming
  writes, +8 on `mixed`, never more than 8 MB/s the other way in any cell);
  the armed close-on-drain carries the one-thread row walk. Mode 3 keeps the
  arming, so this is not open page.

- **TASK-046** — CLOSED 2026-10-23: perf-proxy family `mixed` where the
  scheduling window matters (bank-paired threads one row apart, reads and
  writes concurrent, read region pre-written; one module shared by the
  pumice and granite proxies). Eight generators, same harness: FR-FCFS
  311 MB/s total, BANK_PICK 82 -- the per-bank head record alternates the
  two rows every column.

- **TASK-045** — CLOSED 2026-10-23: FR-FCFS core bank preparation. The
  default class priority alternates like the per-bank core (a ready row
  command after a column, inside its tCCD; columns after a row command),
  and the fire stage owns the close-on-drain (promote as well as demote,
  from the live window). col_interleave 12 -> 9 slots per row both
  directions; proxy one thread 383 / 457 -> 458 / 501, eight threads
  reads at or above BANK_PICK on every family, writes within 3-4 percent
  (the idle timer at eight threads, a policy default). Column-first kept
  as `access_pref` 1 and added to the TASK-002 cross gate.

- **TASK-044** — CLOSED 2026-10-23: the FR-FCFS core's dependent hops land
  on the JEDEC floor. col_major one thread 24 -> 13 / 15 cycles per row
  (195 / 194 -> 309 / 351 MB/s, BANK_PICK 311 / 358): exact close-on-drain
  (pending same-row writes count), forward paths (column classifies against
  the ACT being picked / in the output register / fired last cycle, early
  ACT behind a PRE, ACT-only guard, fire stage = live row match + bounded
  holds), and the close armed per bank by the page policy's predictor
  (short-row evidence in fixed_open only). CLOSE_ON_DRAIN default 1 again.
  217 / 217 both geometries, board 75 MHz +0.001. Report 5.5; handbook
  dependent-hops-forward-the-pick. Left: col_interleave writes (class
  priority) and the multi-thread BUG-030 residual.
- **TASK-035** — CLOSED 2026-10-08: tier 1 proven, all four done-criteria on
  every tier-1 block; area at 21/21 sby tasks. `dfi_cdc` finished (token/data
  pairing, no-beat-lost/duplicated, init semantics; 13/13 covers, 8/8
  mutations) and `wr_data_cam` finished (commit data integrity via a
  drain-queue attribution model, framing/lifecycle; 9/9 covers, 3/3
  mutations; the old readback counterexample refuted as a wrapper bug). The
  campaign's load-bearing discovery: yosys 0.62 resolves dotted `dut.*`
  refs to FREE INPUTS — the injected-probe-port pattern (dfi_cdc's
  inject_probes.py) replaces them; the rest of the area audits clean. No RTL
  defects. Tier 2/3 explicitly out of scope per the item's own definition of
  done.

- **TASK-038** — CLOSED 2026-10-04: both ddr2-char harnesses rebuilt on the
  post-sdpram-fix tree (pumice `61d35ff7` +0.132 ns, LiteDRAM `44a1b836`
  +0.321 ns, one commit, all smokes green) and every board-measured figure
  repinned. Fix is off the char datapath: LiteDRAM within 25 read-cycles of
  09-10 on 13/14 points (worst row 0.22%), pumice streaming within +0.2%; the
  A/B headline moves anyway
  (pumice reads at LiteDRAM parity page-friendly; 1.6-2.5x behind same-bank
  thrash; concurrent 2.00x/1.80x re-measured BOTH sides 2026-10-04). Knee
  (PUMICE-036) spot-checked 48 pts post-fix — did not move (4+4 to the digit).
  Cosim needs no re-baseline (no windows exist); uart suite 12/12 post-fix.
  Docs: post-fix numbers or dated pre-fix notes across AT-A-GLANCE, HAS/MAS,
  design-requirements, the A/B findings chain, the char guide; dated records
  (closed tasks, generated CSR docs) left as-is by ruling

- **TASK-039** — CLOSED 2026-10-03: the 13 post-rearchitecture testplans
  authored (63 scenarios: cmd_arbiter, bank_timers, rd/wr intakes,
  wr_data_cam, rd_return_ring, wr_splitter, axi4_ifc, the DFI stack) +
  SCHED-24 sched_matrix scenario; README inventory 11 -> 24 plans,
  rollup 100 -> 164 scenarios, no-plan rationale for the exceptions.
  Also fixed scheduler_testplan's stale test_file path (fub -> macro;
  ratchet baseline re-lowered 43 -> 42) and its four phantom parameters

- **TASK-037** — CLOSED 2026-10-03: the 16 stale `dv/testplans/` reconciled
  with the modules that exist — 3 renamed in place (scheduler ->
  pumice_mem_cmd_scheduler, rd_cmd_cam -> pumice_rd_cmd_cam, page_predictor ->
  pumice_page_policy), 13 deleted as dissolved (axi_intake split, wr_cmd_cam,
  xbank_timers, the six macro wrappers, ...), 25 -> 12 plans, README rewritten
  to the same truth. The parser check the task was really about now exists:
  `filelist_registry.py --check` gates every `*_testplan.yaml` ref repo-wide,
  ratcheted (43 pre-existing refs outside pumice are tooling TASK-027). Filed
  pumice TASK-039 for the coverage gap the reconcile exposed

- **TASK-036** — CLOSED: both questions answered. At the PHY layer the FPGA's DQ
  drive never coincides with a read window at tRTW=3 and stays **28 cycles
  clear** (instrument proven: each probe fires alone, only the conjunction is
  silent), and the predicted danger point at tRTW≈12 shows no contention either.
  The model is conservative in shape; `rtw_guard` guards against nothing. Taking
  the +76% (246 → 435 MB/s total at gap 14) is now a decision with the evidence
  in hand, not an investigation

- **TASK-034** — CLOSED: option 1, document and keep. The N+1 convention is
  documented (RDL + regen, MAS, HAS, `a_*_bound_n1` properties). The board
  campaign showed this design's turnaround can be cut by 17 cycles with no
  observable effect, so one cycle on each of ten windows does not justify an RTL
  change; the real bandwidth question became [[TASK-036]]

- **TASK-032** — placement pass: 2 loose filelists into `rtl/filelists/` (baseline
  8 -> 6, no pumice entries) and 8 markdown files re-homed, 43 references repointed

- **TASK-015** — the 4-layer config-coverage plan: reset-parity gate (L0),
  pairwise covering array 39 vectors / 105 of 105 pairs at each of 4 gaps,
  312 cells (L1), telemetry invariants (L2b), seeded random soak (L3).
  L2a dropped: no assertions in RTL

- **TASK-029** — all 17 signal-contract maps carry a sufficiency argument and
  the 14 two-valued ones an RTL verdict: 12 IDENTICAL, 2 DIFFERS (both redundant
  terms the bank timer already implies, justified and kept)

- **TASK-031** — ddr2_char's clean target uses the marker-aware cleaner (the last
  raw `rm -rf local_sim_build` in the repo)

- **TASK-030** — repointed 162 of 171 legacy tracker-id citations
  against MIGRATION_MAP.md (59 files; lint clean, comment-only in RTL). 9 left
  with no migration target (`PUMICE-018` x7, `PUMICE-PERF` x2) — needs a
  disposition, not a sweep
- **TASK-028** (was `PUMICE-KMAP`) — real K-maps for the scheduler, CAMs and DFI layer
- **TASK-017** (was `PUMICE-005`) — Board reads WORK: validated tuple + honest measurement
- **TASK-018** (was `PUMICE-007`) — Retire the deskew RTL + PHY_TIMING.deskew_lo/hi CSR
- **TASK-020** (was `PUMICE-009`) — Generic AXI data-width gearing
- **TASK-021** (was `PUMICE-010`) — Single-register AXI-address -> {bank,row,col} mapping
- **TASK-022** (was `PUMICE-011`) — Full LPDDR2 mode-register init
- **TASK-023** (was `PUMICE-014`) — retire ALL hand-poking of valid/ready interfaces in pumice DV
- **TASK-024** (was `PUMICE-015`) — greppable structure trackers (CAMs / page policy / refresh / scheduler)
- **TASK-026** (was `PUMICE-022`) — board validation: WRITE TARGET MET (570 MB/s), READ CEILING FOUND
- **TASK-027** (was `PUMICE-026`) — finish the LiteDRAM same-harness A/B (it is already ~80% built)

- **TASK-016** — nothing checks the DDR2 init sequence for JEDEC legality;
  the matrix excludes it because the init waits are shortened for sim, so
  init command order/content is unverified at every level

- **TASK-014** — the adaptive page modes need a disposition: retire mode 4
  (it IS fixed_open(tr_min)), re-plumb mode 5's verdict to the background
  precharge, and add predictor observability first

- **TASK-013** — page-policy campaign: closing pages early is worth up to +41.2%
  and the mechanism is the background precharge, not a predictor. Mode 4 is
  fixed_open(tr_min); mode 5 mis-plumbed. Default change blocked on BUG-003
- **TASK-005** — the paging predictors are built unconditionally and the board never uses them
- **TASK-006** — no stall-cause attribution, so the overhead breakdown cannot be published
- **TASK-008** — no test bounds the write drain, and the cap is unreachable at the shipped watermarks
- **TASK-001** — QoS + advanced scheduling: mechanisms complete, all three
  reported gaps dispositioned (P1+P3 fixed, P2 re-filed as TASK-012)
- **TASK-007** — write batching: corruption fixed (3 defects, 210 clean board
  runs, +12.2% bus); wire-level JEDEC audit now gates the spacing
- **TASK-012** — axis 3 is MEASURED now: REF_STATS_REF_BUSY counts refreshes
  that fired with work pending, so host idle time cannot contaminate it
- **TASK-010** — per-generator Scenario override in measure_concurrent; the
  hardware always allowed it, only the host collapsed N generators to N copies
- **TASK-011** — RBL measured on the workload built for it: mode 6 is strictly
  worse than mode 7, mode 7 is bit-identical to no predictor; 5,578 LUT unearned
- **TASK-002** — all three axes on silicon: reordering is worth 3.9x, every
  predictor is inert, refresh costs 4.7% and tREFI is the only tunable that pays
- **TASK-009** — tb filelists moved to dv/filelists/; doc placement was already
  compliant, and the gate it was deferred behind no longer applied

## Dropped

- **TASK-019** (was `PUMICE-008`) — Per-beat DFI read deskew
- **TASK-025** (was `PUMICE-016`) — adopt axi4_intf_master_observer (APB-configured) for perf observation

- **TASK-003** — was a RULE filed as a task; moved to
  `vault/handbook/dv/running-regressions.md`
- **TASK-004** — was the AT REST handover filed as a task; moved to
  `projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/CLAUDE.md`
