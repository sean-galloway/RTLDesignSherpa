<!-- Managed by the `tasks` convention: see /vault/tracking/INDEX.md. -->

# memory-controllers — issues

**Next ID: ISSUE-045** — never recycle a number, even when its item closed.

An anomaly, risk, or open question not yet diagnosed, spanning more than one
controller (the shared `common-ip` RTL, or pumice and granite together). It
RESOLVES INTO a bug, a task, or a recorded no-action. A problem confined to one
controller is filed in that controller's own lane.

Each item is **its own file**, `<ID>.md`, inside the directory for its
state. Moving an item between states is `git mv`, so an item is in
exactly one state by construction rather than by discipline.

| State | Count | What |
|---|---|---|
| [open/](open/) | 20 | accepted, not started (the ISSUE-000 template is not counted) |
| [active/](active/) | 0 | in progress right now |
| [closed/](closed/) | 24 | done (kept for history) |
| [dropped/](dropped/) | 0 | ended without completing |
| [deferred/](deferred/) | 0 | parked pending a named condition |

## Open

- **ISSUE-039** -- pumice run-board-geom leaves 18 plain top cells at the default geometry. Reported by the 2026-12-29 external audit, not fixed.
  [open/ISSUE-039.md](open/ISSUE-039.md).
- **ISSUE-040** -- granite top: the cell with more outstanding traffic than the store pool is still an xfail. Reported by the 2026-12-29 external audit, not fixed.
  [open/ISSUE-040.md](open/ISSUE-040.md).
- **ISSUE-041** -- scoria: no full traffic test through scoria_top, and scoria_top_geared has no test. Reported by the 2026-12-29 external audit, not fixed.
  [open/ISSUE-041.md](open/ISSUE-041.md).
- **ISSUE-042** -- formal/mc_common: five proof targets and two cover targets are broken in the dispatch. Reported by the 2026-12-29 external audit, not fixed.
  [open/ISSUE-042.md](open/ISSUE-042.md).
- **ISSUE-043** -- formal/mc_common: six proofs do not converge. Reported by the 2026-12-29 external audit, not fixed.
  [open/ISSUE-043.md](open/ISSUE-043.md).
- **ISSUE-044** -- documentation errors found by the audit: pumice command-word widths and stale status pages. Reported by the 2026-12-29 external audit, not fixed.
  [open/ISSUE-044.md](open/ISSUE-044.md).
- **ISSUE-038** -- diorite: ZQCS is starved under open-page (hybrid) paging, 2 ZQCS in 2,553
  traffic cycles at an interval of 150. Not diagnosed. [open/ISSUE-038.md](open/ISSUE-038.md).
- **ISSUE-037** -- andesite's fub suite has 15 standing failures (bank_timer port rename 9,
  archived burst_chopper 2 and wr_splitter 1, cmd_arbiter 3). [open/ISSUE-037.md](open/ISSUE-037.md).
- **ISSUE-036** -- `mc_xddr4_training_plane` feeds a combinational case-mux into
  `cdc_synchronizer` (andesite, diorite). [open/ISSUE-036.md](open/ISSUE-036.md).
- **ISSUE-035** -- the DDR4 DFI plane and tops: CKE on one flop, `dfi_reset_n` from an aclk flop,
  quasi-static controls read raw in `dfi_clk`; needs an XDC statement or synchronisers.
  [open/ISSUE-035.md](open/ISSUE-035.md).
- **ISSUE-034** -- pumice and granite read the same `ID.module_id`, 0xD2; deliberate or a
  leftover? [open/ISSUE-034.md](open/ISSUE-034.md).
- **ISSUE-029** -- the model's AR-order column gate (`argate`) livelocks at 6 or more tag-bound
  queues per direction (bi `mixed_bl8` 2 MB/s at 7); not buildable today, explain before GATED_ROW on a
  lagged store. [open/ISSUE-029.md](open/ISSUE-029.md).
- **ISSUE-030** -- andesite on the BANK_PICK core has no bank-group view: every pair is
  spaced at tCCD_L / tRRD_L, and the bank-group address bits are dropped by the record
  intakes. Needs a ruling. [open/ISSUE-030.md](open/ISSUE-030.md).
- **ISSUE-031** -- scoria on the single axi4-plane and `mc_store_cam`: 33 of 189 board
  cells slower than the 2026-12-06 pass (column-major under open_page, single-burst
  cells under close_page); not root-caused. [open/ISSUE-031.md](open/ISSUE-031.md).
- **ISSUE-032** -- DDR3 ZQCS deferral is dead: `mc_xddr3_training_plane` ties the ZQ
  client's demand to 0 while `mc_xddr3_zq_ctrl` reads it (gabbro, scoria).
  [open/ISSUE-032.md](open/ISSUE-032.md).
- **ISSUE-028** -- `mc_cmd_arb_bank`'s speculation chain can starve the fresh pick when tRCD / tRP / tWR
  fit in LA_SHORT; fixed for aplite (GATED_ROW), latent for the GATED_ROW = 0 builds at 50 MHz.
  [open/ISSUE-028.md](open/ISSUE-028.md).
- **ISSUE-021** -- `mc_bank_head_records` exceeds slang's 4,000 unroll limit (`f_therm`); head records
  are the record store's largest ASAP7 block (pumice; granite's FIFO store does not build them).
  [open/ISSUE-021.md](open/ISSUE-021.md).
- **ISSUE-019** -- board cells swing up to +-16% between runs of one bitstream
  (granite bank_interleave reads, gabbro every/windows/half_burst8).
  [open/ISSUE-019.md](open/ISSUE-019.md).
- **ISSUE-015** -- mc_cmd_arb_bank `restart` formal: `a_rq_no_dmd` fails at basecase, a timeout PRE fires
  while `init_done` is low (RESTART_QUIESCE, gabbro's). Predates MC-043; ruling needed on which side moves.
  [open/ISSUE-015.md](open/ISSUE-015.md).
- **ISSUE-016** -- mc_rec_pick formal `noap` / `noap_hr` do not reach depth 20 inside 3 h (clean
  through steps 14 / 15, 12-22); `exact` does since 12-21. [open/ISSUE-016.md](open/ISSUE-016.md).

## Active

None.

## Closed

- **ISSUE-033** -- scheduler register fields that were false paths and could be written under
  traffic. CLOSED 2026-12-28: the two fast-release bits (all four boards) and the knob latch
  inputs (pumice, scoria) are timed paths. [closed/ISSUE-033.md](closed/ISSUE-033.md).
- **ISSUE-027** -- the DDR2 comparison doc tells no story. CLOSED 2026-12-22: seventh edition
  restructured headline-first, one section per knob with a "why", tables to appendices.
  [closed/ISSUE-027.md](closed/ISSUE-027.md).
- **ISSUE-026** -- the comparison doc's ASAP7 area needs a flops / combinational / SRAM / total
  table. CLOSED 2026-12-22: section 5.3 table and per-block table from a rerun synthesis; script
  committed. [closed/ISSUE-026.md](closed/ISSUE-026.md).
- **ISSUE-023** -- LPDDR2 maintenance: ruled 12-21. Nothing issues inside a ZQ hold and a maintenance request
  closes the rows itself. CLOSED 2026-12-22 (1dd9527ec; tests, boards clean, formal pass after MC-054).
  [closed/ISSUE-023.md](closed/ISSUE-023.md).
- **ISSUE-025** -- should pumice's read priority be a runtime mode, reset 0? CLOSED 2026-12-21, no change
  (Micro Architect): re-measured, it gains nothing. [closed/ISSUE-025.md](closed/ISSUE-025.md).
- **ISSUE-024** -- record store: loaded read latency 1.9 to 5.3x granite's at the same bandwidth. CLOSED
  2026-12-21: documented in the characterization guide v1.01. [closed/ISSUE-024.md](closed/ISSUE-024.md).
- **ISSUE-014** -- proposal: reset `ADDR_MAP.hash_en` to 1. CLOSED 2026-12-21, stays 0 (Micro Architect):
  only basalt's rig uses it, and sets the CSR itself. [closed/ISSUE-014.md](closed/ISSUE-014.md).
- **ISSUE-020** -- DIR_ADAPT: the write-drain term of `w_adapt_go` can undo a starvation turn the next
  cycle (fresh, not stale). Off at reset (`dir_wr_hi` 0); not covered by SERVE. Design question: does the
  drain outrank the starvation bound? CLOSED 2026-12-17 (fix bf0cfbf27; boards, serve_drain to step 34). [closed/ISSUE-020.md](closed/ISSUE-020.md).
- **ISSUE-022** -- the record store drops the rank: resolved into MC-050 (carry the rank;
  no guard), Micro Architect 2026-12-17. [closed/ISSUE-022.md](closed/ISSUE-022.md).

- **ISSUE-017** -- read-chain slow hops: record store 3.35% vs i29 1.39% on the board-geometry sid_chain
  cell. CLOSED 2026-12-16, no action (Micro Architect): the known fixes cost multi-id bank_interleave up
  to -4.3%; the strict xfail stays, citing it. [closed/ISSUE-017.md](closed/ISSUE-017.md).
- **ISSUE-018** -- DIR_ADAPT (and the read-priority `r_wr_starved`) undid a turn the next cycle: switch
  flags registered from counters the turn had cleared. CLOSED 2026-12-16: the flags load the compare on the
  cleared counter (a9345fa62); formal SERVE / SERVE_RP with a DRAM-side model fail at step 31 on the
  unfixed RTL; granite windows mixed_bl8 reads 251 -> 579 MB/s on the board; pumice, granite, gabbro
  0 mismatched. [closed/ISSUE-018.md](closed/ISSUE-018.md).
- **ISSUE-013** -- multi-generator char cells checked only reader 0 (4,186 board rows), and 1w+2r regions
  overlapped the writer (220 rows). CLOSED 2026-12-05: the host checks every launched reader and keeps regions
  inside the device; pumice fr38 is clean across every reader; the Micro Architect waived the granite and gabbro re-runs (DDR3
  focus). [closed/ISSUE-013.md](closed/ISSUE-013.md).
- **ISSUE-012** -- FR-FCFS writes 10 % behind BANK_PICK on bank_interleave col_major AxLEN 16. CLOSED
  2026-12-05: `PRE_HOLD_HIT` (a demand PRE no longer closes a row with a live same-row sibling); board
  fr38 write 475.9 -> 577.1 MB/s on the cell, no cell below fr37. [closed/ISSUE-012.md](closed/ISSUE-012.md).
- **ISSUE-011** -- the char read CRC was blind to the data and ERR_BITS never cleared. CLOSED 2026-12-05:
  CRC over received rdata, counters clear on start; no board pass rested on the CRC alone.
  [closed/ISSUE-011.md](closed/ISSUE-011.md).
- **ISSUE-010** -- a timing CSR above a narrow timer's range was enforced shorter. CLOSED 2026-12-05:
  out-of-range guard holds banks for 2x the largest CSR, tRFC/tZQCS full 16-bit, granite tRC/tRAS reset
  values 31. [closed/ISSUE-010.md](closed/ISSUE-010.md).
- **ISSUE-009** -- three pumice board cells bimodal per programming. CLOSED 2026-12-05, no action
  (Micro Architect): compare them within one programming. [closed/ISSUE-009.md](closed/ISSUE-009.md).

- **ISSUE-008** -- a rare one-cycle draw survives refresh alignment: one
  board row in 263 differed by a cycle at the same `REF_ALIGN` offset
  (`defaults row_major_bl4`, 269,754 vs 269,753). Filed 2026-11-25 from
  MC-022's board check. 
  CLOSED 2026-11-25, no action (Micro Architect): repeat a lone one-cycle row
  before believing it. [closed/ISSUE-008.md](closed/ISSUE-008.md).

- **ISSUE-007** -- the `bank_interleave` row-hit cells at the phase-exact
  counters sit at the 583 MB/s ceiling with a per-pass draw a step below it
  (566 on five to seven of eighteen cells, ~520 on one, the cells differing
  run to run; single-direction passes, so not the direction register); the
  model is 585 flat. Filed 2026-11-22 from MC-020 decision 1.
  CLOSED 2026-11-25 as understood: the level is the refresh phase at launch
  re-launching a pick-pipeline orbit, pinned per offset by `REF_ALIGN`
  (MC-025); the model term is MC-023 item 3, deferred.
  [closed/ISSUE-007.md](closed/ISSUE-007.md).

- **ISSUE-005** -- the open-page mixed cell's slow attractor: the direction
  register's 255 / 255 cap alternation (272 / 272) where the fast mode, taken
  on the refresh phase at GO, runs 311 / 522; whether the pick core should
  take the fast mode deterministically. Filed 2026-11-19 from MC-021 step 8.
  2026-11-22, at the phase-exact counters: the model's preference inverted
  (fast at both GO phases on `defaults` and `open_page`) where the board stays
  slow (three of three, two of three).
  Closed 2026-11-24 into MC-024: read priority is one mode on every run
  (297 / 455 x3 on both open-page presets); the power-on register keeps the
  race by decision. [closed/ISSUE-005.md](closed/ISSUE-005.md).

- **ISSUE-006** -- the SKU model ran `defaults` (the hybrid page policy) as plain
  open page. Closed 2026-11-20 into a model term: the RTL's page policy
  (`page_mode` 4 the hybrid, 0 the flat close-on-drain the board's open_page
  writes), with which `defaults mixed_bl8` is one mode at all 40 GO phases as
  the board's five runs were, the by-mode compare 57 / 0, every `defaults` cell
  within 1.2 percent, and the demand PREs MC-019 found on the lane are in the
  model. [closed/ISSUE-006.md](closed/ISSUE-006.md).
- **ISSUE-002** -- the board's `bank_interleave` map at 233-258 MB/s against the
  SKU model's 778. Closed 2026-11-17: a model configuration error -- the host's
  preset is the interleaved map AND close page (PAGE_POLICY_CLOSE), the model
  ran it open; corrected, the model is 389 against 232-238 and the proxy
  reproduces the board exactly. The remaining gap is ISSUE-003's hop cost on
  eight banks (ACT -> ACT 3 cycles against t_rrd 2, two empty slots per column
  pair), resolved into MC-021.
- **ISSUE-003** -- `close_page` pays ~2.5 MC cycles per dependent hop above the
  SKU model. Closed 2026-11-17, measured: the ACT after an auto-precharge fires
  two cycles after `bank_act_ready_i` rises (the decode's registered request
  plus the winner register), the hinted ACT -> column lands at tRCD exactly;
  ACT -> ACT 10 / 9 against the model's 7.7 / 6.7. Resolved into MC-021 (a
  `hop_lag` model term, then the RTL question).

- **ISSUE-004** -- the SKU model's `mixed` read turns ran four times the batch
  cap. Closed 2026-11-17: the RTL's rotor rule was the model's; the store in
  front of it was not (the mixed cap at every push keeps each direction at six
  beats, a pushed beat is a head four cycles later), so the waiting direction's
  ACT rides unopposed. Three admission terms added to the model; `mixed`
  286 / 286 against the board's 272 / 272, every other SKU cell unchanged.
- **ISSUE-001** -- the pumice/granite microarchitecture was ASIC-shaped for an
  FPGA target. Closed 2026-11-08: 12 of 17 resolution rows done (MC-004..MC-010,
  e1ebaacf7 .. a4e9c03f1), 4 deferred with the measurement that says why
  (5, 7, 14b, 15). pumice closes 75 MHz on the FPGA SKU (38,970 LUT, +0.230)
  and runs the board at 75 MHz; granite closes its 75 MHz board point and sits
  on the noise floor at the 100 MHz push profile.
