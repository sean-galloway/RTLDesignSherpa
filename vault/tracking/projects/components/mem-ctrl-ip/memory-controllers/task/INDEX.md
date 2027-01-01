# memory-controllers — task lane

**Next ID: MC-067** — never recycle a number.

| State | Count | What |
|---|---|---|
| [open/](open/) | 11 | accepted, not started |
| [active/](active/) | 9 | in progress right now |
| [closed/](closed/) | 37 | done (kept for history) |
| [dropped/](dropped/) | 4 | ended without completing |
| [deferred/](deferred/) | 5 | parked pending a named condition |

## Active

- **MC-052** -- rhyolite, the DDR2 PARE-MS research build (record FIFO + MS-PARE guard).
  Step 0 proposal done 2026-12-18 (dbaa76035, `docs/rhyolite_uarch_proposal.md`);
  awaiting the Micro Architect's ruling, which now also covers overlap with granite's
  option A queues. [active/MC-052.md](active/MC-052.md).
- **MC-053** -- a Ramulator2 model per controller flavor (granite, rhyolite, aplite, pumice) from
  one shared core, to settle the storage, arbitration and scheduling planes before RTL.
  Step 1, the `GraniteSKU` split, done 2026-12-21; rhyolite next. [active/MC-053.md](active/MC-053.md).
- **MC-054** -- settle `ADDR_MAP.hash_en`: the characterization suite has no eviction traffic
  and hand-places its threads for the unhashed map; add stimulus that can show the hash, then
  model and both boards. Steps 1-2 (model) started 2026-12-21. [active/MC-054.md](active/MC-054.md).

- **MC-057** -- one MAS per controller in `mem-ctrl-ip/docs` (`MAS_ddr2-perf-efficient-granite_v0.1`
  drafted 2026-12-24; gabbro, pumice, scoria, aplite, rhyolite to follow). [active/MC-057.md](active/MC-057.md).
- **MC-066** -- the DFI 4.0 plane (DDR4 / LPDDR4) brought to the level of the 3.1 plane; proposal
  written 2026-12-29, no RTL yet. [active/MC-066.md](active/MC-066.md).
- **MC-063** -- converge the scheduler plane binding, the scheduler register block and the DV
  suite shape across all controllers. Proposal written 2026-12-28. [active/MC-063.md](active/MC-063.md).
- **MC-062** -- one axi4-plane for every controller, two storage-planes (`mc_store_bank_fifo`,
  `mc_store_cam`). Built, simulated, run on every board 2026-12-27; awaiting review.
  [active/MC-062.md](active/MC-062.md).
- **MC-060** -- move scoria and andesite off the archived pooled CAM store onto `mc_store_cam`.
  Both cores ported 2026-12-27; the archive's last test and proof users are left.
  [active/MC-060.md](active/MC-060.md).
- **MC-058** -- granite oldest-first across the bank queues (the pool age, age-0 mask). Model and
  RTL A/B 2026-12-25: the aged flag also lifts the PRE courtesy, which costs the multi-master
  cells; arm C (tie-break only) running. [active/MC-058.md](active/MC-058.md).

## Open

- **MC-055** -- explore row reuse: log PRE-to-ACT interval and activations per row in the
  model; feeds MC-039 and MC-040. [open/MC-055.md](open/MC-055.md).
- **MC-064** -- port andesite's wrapper-level scheduler cases (archived by MC-063) to the
  shared bench, when andesite is taken up. [open/MC-064.md](open/MC-064.md).
- **MC-061** -- run the per-bank FIFO store with its queues 8 deep (16 today) and measure the
  full effect: sim, area, timing, both boards. A future task. [open/MC-061.md](open/MC-061.md).
- **MC-056** -- explore an Impulse-style gather window in front of the controller; consumer
  and price first, no RTL. [open/MC-056.md](open/MC-056.md).
- **MC-050** -- carry the rank through the record store (pumice), the per-bank FIFO
  store path (granite, gabbro) and BANK_PICK (ISSUE-022 ruling: keep rank, no guard).
  Not started. [open/MC-050.md](open/MC-050.md).
- **MC-041** -- quiescing runtime restart on the FR-FCFS core and in
  `mc_xddr2_init_sequencer` (pumice parity, default off), plus the default-off
  runtime pick-core knobs (`RUNTIME_POLICY_KNOBS`) and the MC-037 plane hook.
  Built and committed 2026-12-06 (b2de11ea8); default builds proven equivalent
  to HEAD. Awaiting review; stays with scoria (ruled 2026-12-16).
  [open/MC-041.md](open/MC-041.md).
- **MC-037** -- redefined 2026-12-06 (Micro Architect): one cfg bit, reset =
  row-hit streak cap + AXI-id batch fairness (built in `mc_scheduler_plane
  HAS_STREAK_CAP`, both cores; scoria `SCHED_FAIR_CFG`), 1 = BC4 on the fly
  (not built: reserved, cap off, BL8). [open/MC-037.md](open/MC-037.md).
- **MC-038** -- elastic refresh with write drain into the refresh shadow: a
  `ref_soon` hint from `mc_xddr3_refresh_ctrl`, both pick cores prefer writes and
  stop opening idle banks. [open/MC-038.md](open/MC-038.md).
- **MC-039** -- per-bank row-close predictor in `mc_page_policy`, out through the
  `ap_close` vector both cores consume. [open/MC-039.md](open/MC-039.md).
- **MC-040** -- rowhammer guard: `mc_rowhammer_guard` (PARA or a counter table)
  on the ACT event stream, neighbour refresh through the maintenance slot.
  [open/MC-040.md](open/MC-040.md).

  All four: the common-core rule (hook at a scheduler-plane interface both
  FR-FCFS and BANK_PICK consume; default off; pumice and granite bit-identical
  with it off); scoria first consumer, gabbro second (Micro Architect 2026-12-05).

- **MC-030** -- bank address hashing on DDR3 / DDR4 (scoria, andesite):
  A/B the existing `ADDR_MAP.hash_en` fold, then a Rau-style XOR matrix over
  the row bits (Rau, ISCA 1991), against the current `bank_lsb` mapping.
  Characterization option; DDR2 out of scope.

## Deferred

- **MC-065** -- the bank FIFO store at 8 entries per direction. DEFERRED 2026-12-31 until the RTL
  of every controller is ready (Micro Architect). [deferred/MC-065.md](deferred/MC-065.md).
- **MC-047** -- record store on scoria. Deferred 2026-12-21 (Micro Architect) until the
  scoria hold lifts. [deferred/MC-047.md](deferred/MC-047.md).
- **MC-044** -- AXI4-plane aggregation CAM in front of the record store: gathers
  consecutive same-id sub-burst AXI reads and writes into one DRAM burst
  (depth 4 per direction, a PRD range 2-8). Ruled 2026-12-14: gate = a BL8 pumice
  board build, BL4 SKU unchanged. Design: common-ip/docs/mc_agg_cam.md.
  Deferred 2026-12-15 by the Micro Architect
  (BL8+AGG depth 4 misses 75 MHz). [deferred/MC-044.md](deferred/MC-044.md).
- **MC-026** -- the bank_interleave write levels: the model reaches the RTL's
  ~518 level only with `ref_drain_pb`, in the wrong proportion (26 / 40 against
  6 / 16). Filed out of MC-023 item 3 and deferred 2026-11-26 (Micro Architect).
  [deferred/MC-026.md](deferred/MC-026.md).

- **MC-027** -- re-run the SKU board set on a bitstream with the tREFI period
  fix (d36ee4882). Board re-run done 2026-11-27 (0 mismatched); the model
  compare re-read stays deferred.
  [deferred/MC-027.md](deferred/MC-027.md).

## Dropped

- **MC-046** -- record store on gabbro: DROPPED 2026-12-21 (Micro Architect), not taken;
  gabbro stays on the per-bank FIFO store. [dropped/MC-046.md](dropped/MC-046.md).
- **MC-059** -- remove the read return ring from granite and gabbro: DROPPED 2026-12-27 (Micro Architect),
  the ring stays; modelled only, no RTL. [dropped/MC-059.md](dropped/MC-059.md).
- **MC-036** -- granite pops head-1 of a bank queue: DROPPED 2026-12-05 (Micro Architect),
  below the cost-benefit line -- granite's FIFO store already has ~95% of the per-bank CAM
  store's benefit; revisit only if gabbro shows same-bank head blocking on the board.
  [dropped/MC-036.md](dropped/MC-036.md).

- **MC-019** -- the row lane carries ACT only: the SKU model prices a PRE on
  the lane at 0.0 on all 29 MC-018 patterns (PRE-only = lane off, ACT-only =
  the SKU); drop the PRE class from the lane for logic out of the 100 MHz
  cone, gated by `TEST_DUAL` both ways, formal and the no-knob sys100 build.
  Filed 2026-11-17 from MC-018.
  DROPPED 2026-11-20 on the measurement -- the lane carries ~420 demand PREs
  per `col_ilv` run the model never issues (its stand-in auto-precharges);
  removing them costs that read side 1.3 percent for 277 LUT and no timing.
  Micro Architect's call: take or drop (`char_results/rtl_mc019_lane_act_only_2026-11-20.md`).
  Dropped: no timing gain, 277 LUT against a measured loss.

## Closed

- **MC-051** -- aplite, the DDR2 budget product: granite's RTL with its build options
  fixed in one wrapper, and build-time DRAM timings for granite, gabbro and diorite.
  CLOSED 2027-01-01: aplite 3,927 LUT / 3,209 FF routed at 75 MHz (budget 4,300 to
  5,000), realistic one- and two-thread cells 0.4 % under granite on average; board 0 mismatches on aplite,
  granite (75 and 100 MHz) and gabbro. [closed/MC-051.md](closed/MC-051.md).

- **MC-045** -- record store on granite (Nexys A7). CLOSED 2026-12-16: sim
  285 cells 0 below -1%, board 289 / 285 cells 0 mismatched, formal
  (adaptive switch bound); timing +0.022 / +0.163 / +0.036 ns after MC-049
  and ISSUE-018; area 7,908 -> 26,848 LUT accepted. REVERTED on granite 2026-12-18
  (959490acf, Micro Architect): granite is back on the per-bank FIFO store; pumice keeps
  the record store. [closed/MC-045.md](closed/MC-045.md).

- **MC-049** -- stages inside head-record formation (`HR_ISS_OH`,
  `HR_GS_REG`, `HR_INS_TOT`, default on). CLOSED 2026-12-15: pumice and
  granite close 75 MHz with 0.2 ns uncertainty on all three directives, 0
  cycles, board 0 mismatches on both. [closed/MC-049.md](closed/MC-049.md).
- **MC-048** -- registered read issue (`RD_ISS_PIPE`, default off). CLOSED
  2026-12-15: 0 cycles, no BL4 gain; the fix for MC-044 if it resumes.
  [closed/MC-048.md](closed/MC-048.md).
- **MC-043** -- record store: one CAM record per AR and per AW. CLOSED
  2026-12-15: pumice c31 within 1% of i29 on all 285 sim cells and 193 board
  cells, 0 mismatches; migrations carried to MC-045..047.
  [closed/MC-043.md](closed/MC-043.md).
- **MC-042** -- performance counters: `mc_perf_counters` (common-ip fub),
  `PERF_*` at 0x300 in gabbro / granite / pumice, default off behind
  `<PRODUCT>_PERF_CNT`; row outcome at the pick; snap-and-clear from
  `PERF_CTRL.snap`. CLOSED 2026-12-09: gabbro board run clean, counters exact
  against the traffic in 360 windows. [closed/MC-042.md](closed/MC-042.md).
- **MC-034** -- pumice's per-bank CAM store (`BANK_CAM_DEPTH`, BANK_PICK). CLOSED 2026-12-05, built and
  not taken (default 0, identical to the pooled CAM store): depth 4 / 6 lose, 8-16 level; the cells left are
  row-switch / DRAM bound. [closed/MC-034.md](closed/MC-034.md).

- **MC-035** -- pumice page mode 0 closes on drain (`OPEN_DRAIN_ARM`, pumice on). CLOSED 2026-12-05:
  board fr37 1.47x granite at 75 MHz, 1.001x fr36. [closed/MC-035.md](closed/MC-035.md).

- **MC-033** -- the FR-FCFS classify cone's two FPGA cuts. CLOSED 2026-12-02: cut 1, the store-held row-hit bit
  (`mc_row_hit_track`, `ROW_HIT_HELD`), taken: controller -1,330 LUT, WNS +0.030 -> +0.292, proven equal. Cut 2,
  the same-cycle pick feedback, not taken: the filed cut cost `col_major` 7-12 % on the proxy, and the page-mode
  variant was a board net loss (open-page `col_major` -5 to -7 %, defaults `mixed_bl8` 531 -> 417 write).
  [closed/MC-033.md](closed/MC-033.md).
- **MC-032** -- pumice's FR-FCFS read row turn behind an RDA at the JEDEC floor. CLOSED 2026-12-01:
  `AP_NEXT_ROW_EARLY` (the early read ACT, gated on an empty column snapshot, and the new row's speculative
  column exempt from the AP guard); board `col_major_bl8` read 353 -> 383 (granite 390). The classify fold
  rides along: arbiter 6,705 -> 6,004 LUT, proven equal (`make equiv`). [closed/MC-032.md](closed/MC-032.md).
- **MC-031** -- pumice took granite's two measured wins. CLOSED 2026-11-30: the 16-entry pool (the FR-FCFS select
  restructured to close 75 MHz: `PREPICK_AP_LAST` 0 on pumice, one-hot field select; +0.092 ns) and `TIMINGS_RP_AP`.
  Board: four threads 147 / 185 -> 212 / 237, the mixed window 188 / 230 -> 530 / 280, controller 9,508 -> 13,467 LUT.
  [closed/MC-031.md](closed/MC-031.md).
- **MC-029** -- the row lane in the diagrams and the common MAS. CLOSED 2026-11-29: the scheduler-plane figure shows
  both lanes out of the pick core and the timers, page policy and FIFO word they share; the DFI 2.1 figure shows the
  row-lane formatter and the phase merge; a new lane off / on slot waveform (9 vs 8 slots per row) sits in ch04 8.1;
  ch04 section 3 lists both cores; the stale "row lane alone, main op NOP" claim is gone from ch04, ch07 and two RTL
  comments; the pumice module-hierarchy PNG renders again (the directory lacked the no-sandbox regenerate script).
  Books regenerated at their current revs. [closed/MC-029.md](closed/MC-029.md).

- **MC-028** -- one row lane for both pick cores. CLOSED 2026-11-28: `mc_row_lane` (common-ip) is the DUAL_ISSUE
  lane for both cores; every rule the two copies disagreed on was settled on measurement, and only `ACT_SAME_DIR` stays
  per core. The first board pass caught a hold rule that cost granite 10-17 % on close-page `bank_interleave`, which the
  proxy's default config never builds; the hold now carries `core_ok_i`, and the core is step A's to the cycle on both
  proxies and at refresh offset 0 on the board. Formal 13 / 13, regressions as before, WNS +0.032 / +0.153, both rigs
  0 mismatched. [closed/MC-028.md](closed/MC-028.md).

- **MC-023** -- the SKU model's open fidelity terms. CLOSED 2026-11-26: items 1 (`ap_row_lag`), 2 (the
  self-close lookahead guard) and 4 (the hybrid: `ref_drain_pb` + `behind_lag` 1, now the SKU defaults; the
  model leaves the slow mode at the RTL's rate, 63 / 62.5 percent) done; on the way, the RTL's tREFI + 1
  period (d36ee4882) and the proxy's wall-clock pre-pass (9dc43c4ae) fixed. Item 3 is MC-026 (deferred);
  board compare 53 in / 4 out, the four are MC-026's. [closed/MC-023.md](closed/MC-023.md).

- **MC-009** -- pumice arbiter: steps (a) and (c) done (the STAGE-1b
  selection out of the classify cone; build-time pick modes). Step (b), hit /
  sibling flags in the CAM, parked until the research configuration has to
  close 75 MHz on the board. Deferred 2026-11-08.
  CLOSED 2026-11-25 (Micro Architect: complete for now); step (b) refiles only if the
  research configuration must close. [closed/MC-009.md](closed/MC-009.md).

- **MC-022** -- the granite fire cone had no margin at 100 MHz. Closed
  2026-11-25 by two exact restructurings of `mc_bank_pick` (`rr_onehot` in
  parallel; the winner's index and hint-class check per source), proven
  against the unchanged golden copy: the sys100 SKU closes at +0.039 /
  +0.136 ns on two placements (MC-025 RTL: -0.255 / +0.001), and the board
  reads MC-025's aligned cycles (`board_mc022_pick_cone_sku100_2026-11-25.md`).
  [closed/MC-022.md](closed/MC-022.md).

- **MC-025** -- refresh alignment in the char harness: `chargen_regs.REF_ALIGN`
  makes every launch reload the controller's tREFI countdown a set offset
  later (`granite_top_geared.refi_reload_i`, tied 0 in a product). Board runs
  at one offset repeat to the cycle; the offset sweeps the refresh phase.
  Closed 2026-11-25 (`board_mc025_ref_align_sku100_2026-11-24.md`).
  [closed/MC-025.md](closed/MC-025.md).

- **MC-024** -- the read-priority direction register: a runtime mode of
  the pick core's register (no read cap, write holds capped at `wr_burst`,
  a write turn after `wr_starve` starved cycles). Micro Architect's decisions
  2026-11-24: knobs reset 512 / 128 (mixed cell 299 / 454, union 599
  against 555; 140 MB/s of writes while reads hold the bus), `dir_mode`
  resets 0 (power-up is the most generic setting); benchmarks report each
  cell at the defaults and at its optimized settings. CLOSED 2026-11-24: built and proved, closes at 100 MHz (+0.003); on the
  board the open-page mixed cells are 297 / 455 x3 (union 594 against
  553 / 559), one mode on every run, the model 56 in / 1 out; ISSUE-005
  closed into it. [closed/MC-024.md](closed/MC-024.md).

- **MC-020** -- a row command into the idle main slot or the column's own
  bank: the one-slot rule still costs `col_major` +14.6 / +9.5 / +5.3 percent
  (bl4 / 8 / 16) and the two-bank interleave +4 .. +6 in the model, nothing
  elsewhere; MC-014 cut the alone-firing lane for the 100 MHz cone, so the
  task is a form that does not re-enter it, priced in the model first.
  Filed 2026-11-17 from MC-018. Step 1 (2026-11-21): both forms 0.0; the
  tax was the host JEDEC derivation's one-CK phase margin. Decision 1
  (2026-11-22): the phase-exact derivation is the host default after a
  60-minute soak; the board re-baselined. Decision 2 (2026-11-22, later):
  the per-path auto-precharge tRP field built, proved and board-measured
  (+21 close_page mixed, +17 bank_interleave col_major_bl4 read, +1 .. +3
  else; the model's sequenced self-close first, 55 / 2 with no RTL change)
  -- and the sys100 build misses the 0.2 ns budget by 52 / 54 ps on two
  placements, on the fire cone. Open, decision 3: a structural item on the
  fire cone, or ship without the field.
  ACTIVE 2026-11-21, step 1 landed: the slot forms price at 0.0; the tax was the
  host derivation's one-CK phase margin; phase-exact counters board-validated
  (col_major writes +10 / +7 / +4.5, close-page presets +35 .. +50, 0 mismatched
  in 81 cells) behind `JEDEC_PHASE_EXACT=1`. Micro Architect: the default, and the
  auto-precharge tRP field (`char_results/board_mc020_phase_exact_sku100_2026-11-21.md`).
  CLOSED 2026-11-22: decision 2 built (`TIMINGS_RP_AP`; the model's
  sequenced self-close first, 55 / 2 with no RTL change; board +21 on
  close_page mixed, +17 on bank_interleave col_major_bl4 read, +1 .. +3 on
  the other close-page reads where the pick pipeline spends the cycle), the
  sys100 build closed on build C at +0.002 after the bank timers' CSR-derived
  registers were false-pathed (builds A / B -0.052 / -0.054: MC-022), the
  board on C 95 cells 0 mismatched, the model 54 / 3
  (`char_results/board_mc020_t_rp_ap_sku100_2026-11-22.md`).

- **MC-021** -- the un-hinted hop, which turned out to be the pick PIPELINE
  and then seven more terms of the granite SKU model, each measured on the
  proxy cycle for cycle before it was written: the pick core's registers
  (step 1), the ACT spacing count (BUG-004, step 2), the lane at its slot
  (3), the record's hit lag (4), the fired auto-precharge pair masked in the
  RTL -- the one RTL change, priced first, board-confirmed, +10 .. +25 percent
  on the close-page read sides (5), the write record's fill gate (6), the
  admission's three registers (7) and the hit flag on the way down with a
  GO-phase knob (8), which gave the model the board's two modes on the
  open-page mixed cell. Compare 56 / 1 against the step-5 board set, read by
  mode at close-out; the one out is `defaults mixed_bl8`, the hybrid page
  predictor never entering the fast mode, filed as ISSUE-006; the slow
  attractor filed as ISSUE-005; `ap_stale` re-priced no-action; ISSUE-002 /
  003 re-read, every cell in. Closed 2026-11-19.
- **MC-018** -- the granite FPGA SKU as a Ramulator configuration:
  `granite_sku100` (the overlay's `GraniteSKU` controller -- bank-FIFO store
  with the per-burst `BANK_CAP_MIXED`, the pick core's select and MC-017
  direction register, the row lane on the odd CK, close-on-drain, one slot
  per MC cycle -- on the host's MC-cycle timings with the PHY-window tRTW as
  `nRTW`). Every open-page cell of the SKU preset inside the stated tolerance
  (row-hit +0.4 .. +1.2 %, `col_major` within 0.6, `random` +3 .. +4, `mixed`
  +9 on the union); `bank_interleave`, `close_page` and the `mixed` turn
  structure filed as ISSUE-002 / 003 / 004. The 644-cell pattern x variant
  sweep filed MC-019 and MC-020 and recorded the rest (pool 24 / 32, pool 8,
  refresh burst, peek, caps, hold, batch, the JEDEC tRTW). Closed 2026-11-17.

- **MC-011** -- timing is predictable or it is not closed: the 0.2 ns
  clock-uncertainty budget in both board XDCs, config CSRs as false paths, and
  a three-directive placement sweep as the gate. Worst-of-three under the
  budget: pumice sys75 +0.028, granite sys75 +1.338, granite sys100 +0.002
  (2026-11-09); every sys100 rebuild since (MC-014 / 015 / 017) closed under
  it. Plan step 2 (pumice fire-stage lookahead) was margin beyond the gate and
  is not re-filed. Closed 2026-11-16.
- **MC-004** -- two-register `gaxi_skid_buffer`, no data reset, no shift
  (ISSUE-001 row 1): `DATA_RST` parameter (default 0 = the new form), skid
  suite FULL 61/61, formal prove + cover, routed same-tree A/B pumice -2,198 /
  granite -2,042 LUT with MC-005. Landed 2026-11-07 (429ccc5cf); closed
  2026-11-16.
- **MC-017** -- the `mixed` window's direction register: every cap flip
  handed the register to the waiting direction for five cycles and no
  columns (136 of 143 read turns; a write column, hinted ungated after the
  owner's PRE / ACT on the shared bank, took it back with a fresh 255). The
  cap sweep (16-255) was not the lever. Four register-only terms in
  `mc_bank_pick` (hint direction gate, drain flip under the idle hold and
  not while a row request / row winner is live, the lane counts only
  gate-allowed columns) make every turn carry its batch: `mixed` 272 / 272
  on the board at both presets (was 318 / 649 and 473 / 286), worst read
  wait 52 000 -> 520 cycles, single-direction cells unchanged, +0.012 ns
  under budget. Union -5..-14 % lane on, +1..+6 % lane off on this window.
  Formal x5, granite / pumice / common-ip / char fw suites pass. Closed
  2026-11-15.
- **MC-016** -- "model the two-head store first": the second head is not a
  scheduling peek (read only in the pop shadow; its hit is the stored
  same-row bit), and a real one would buy nothing at AxLEN 8 -- a
  `peek_depth` on the overlay's `BankFIFO-RR` is bit-identical to the strict
  FIFO at depths 2 / 4 / 8 on `mixed` at pool 8 / 16 / 32 (the entries behind
  a head are its own burst). Granite's `mixed` gap is the direction rule, not
  the queue shape (-> MC-017). No RTL. Closed 2026-11-15.
- **MC-015** -- "one command slot per AXI write burst" was the FIFO store's
  8-entry write pool: eight slots at a nine-cycle turnaround = 8/9 of a command
  per cycle (686 of 781). A per-hop valid/ready probe (`PERF_W_HOPS`) named it
  in one run. Pool 16 in sim: granite 686 -> 766-769 writes on
  `col_major_interleaved` / `row_thrash`, pumice 682 -> 768 (same pool);
  board sys100 `GRANITE_NUM_ENTRIES=16` +0.034 ns / 0 EP, +913 LUT, writes
  688 -> 768-770 level with reads, `mixed` swaps shape between presets
  (-> MC-016). SKU default stays 8, the Micro Architect's call. Closed 2026-11-13.
- **MC-014** -- a row lane on granite's bank-pick core (dual issue):
  `mc_bank_pick` DUAL_ISSUE, the plane's `a2_*`, granite_core / top / CSR
  plumbing, `GRANITE_DUAL_ISSUE=1` board builds. Sim reads 686 -> 774 / 687
  -> 773 / 656 -> 721 on col_major_interleaved / row_thrash / random (within
  1 % of the model's best policy); five sys100 builds to +0.059 ns under the
  budget (four register-only cuts, one hold-mask liveness fix the board
  confirmed); board cells with the lane on in
  `char_results/board_mc014_granite_row_lane_sku100_2026-11-12.md`. Writes
  unchanged (MC-015). Closed 2026-11-12.
- **MC-013** -- model-driven policy exploration on the Ramulator 2 DDR2 model,
  five items: the command slot (-> MC-014, built), write drain (granite is at
  the deep end already), refresh placement (0.6 % recoverable, the rest is
  tRFC), per-bank vs pooled queues (`BankFIFO-RR` in the overlay; `mixed`
  -11 % -> MC-016), a cocotb AXI trace exporter (the rebuilt streams
  confirmed, `mixed` switched to captured). Closed 2026-11-12.

- **MC-012** -- Ramulator 2 pinned and built from `references/ramulator2/fetch.sh`;
  DDR2 / DDR2_BL8 device classes checked against JESD79-2F (found BUG-003);
  the board's char streams replayed through the ideal controller beside the
  measured sku100 cells: granite at the refresh ceiling on row hits, the
  `col_major` gap is the 2 CK timer granularity exactly, the bank-parallel
  miss families sit 12-21 % under the ideal (single command slot per MC
  cycle the candidate). Closed 2026-11-11.

- **MC-005** -- storage arrays out of `ALWAYS_FF_RST` into reset-free
  `always_ff` (ISSUE-001 row 2b): phases 1-2 (common-ip + harness, -2,042 /
  -2,198 routed LUT with MC-004) 2026-11-06/07, phase 3 (the bridge generator,
  bridge TASK-024) 2026-11-10 -- Synth 8-4767 bridge arrays 17 -> 0 on both
  controllers. Closed 2026-11-10.

- **MC-006** -- pumice FPGA SKU build knobs (merge, snarf, narrow pack off;
  mapper one-hot; CAM default 8). Closed 2026-11-08: the SKU closes sys75 at
  +0.230 / 38,970 LUT and runs `windows` on the board at 75 MHz 4 / 4.
- **MC-007** -- timer / plane mechanical rows: `S_MAX` serial scan, timeout
  request registered, timer CSR loads hoisted. Closed 2026-11-08; row 7 (SRL
  delay lines) deferred on measurement.
- **MC-008** -- ring shadow readiness at fetch, `r_src` reset-free; the ring
  proof's undriven merge ports fixed. Closed 2026-11-08; row 10 closed on the
  SKU (age logic has no reader), row 5 deferred (area only).
- **MC-010** -- granite bank queues as `mc_bank_queue` (shift-register head,
  LUTRAM tail) when HAS_AGE = 0, proved equivalent to the age FIFO. Closed
  2026-11-08; row 15 (pick rotor) deferred on measurement.
- **MC-003** — granite's per-bank in-order scheduler core: shipped as
  `mc_bank_pick` over the age-FIFO store (granite TASK-002), BANK_PICK the
  granite default; pumice closes at 75 MHz and granite at 100 MHz with the
  DDR2-400 board point measured (granite TASK-003). CLOSED 2026-10-29.
- **MC-002** — GTKWave debug views for every mem-ctrl fub/macro + top
  wr/rd DFI paths. Landed 2026-10-12: generator
  (`common-ip/dv/tools/gen_gtkw.py`, fst->vcd, house format, every emitted
  path validated 0-missing against a real dump) + curated specs
  (`gtkw_curated_{fubs,macros,tops}.py`). 24 views: 14 fub (22-50 signals),
  2 macro (dfi_plane, axi4_plane), 9 top (granite_core, granite_top_geared,
  pumice_core x {wr_engine_path, rd_engine_path, planes_axi_to_dfi}).
  16 test files gained WAVES/--trace support (7 pumice fubs, 3 pumice macro,
  3 tops incl. granite's two). Skips, documented: test_pumice_config_array +
  test_pumice_telemetry_invariants (multi-DUT, no wave support),
  pumice_scheduler_plane macro (filelist absent), scoria/andesite macros (out
  of scope). Commits 8f30b80b6, a3d52c706, 270fb791f, ae1c0c9a1.

- **MC-001** — macro names to the `*_layer` convention on every memory
  controller: pumice_axi4_ifc → pumice_axi4_layer, mem_cmd_scheduler →
  scheduler_layer on all three trees; *_dfi_layer already conforms; FUB
  training `*_ifc` blocks stay. Landed on andesite as the four
  `andesite_*_layer` macros (scheduler/training/dfi/axi4) + `andesite_core`
  top under TASK-016 (closed 2026-10-05), completing the convention on all
  three trees.
