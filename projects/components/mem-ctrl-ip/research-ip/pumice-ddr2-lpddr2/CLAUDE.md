# pumice DDR2/LPDDR2 — area facts

Area facts for this component. **Method lives in `vault/handbook/`** — this
file links to it rather than restating it.

Was `vault/tracking/projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/task/open/TASK-004.md`, a "task" marked *informational;
do not close*. A work item that cannot be closed is not a work item, and a
handover parked in the task tracker is read by nobody who is not already
reading the tracker. Sean, 2026-09-25: *"if a task can't be closed, that means
it is a rule that should be elsewhere."*

## Where it landed

Nexys A7, 75 MHz / DDR2-300 / BL4 on x16, **peak 600 MB/s**. Current figures
are the record-store build (MC-043 c31 + MC-049 stages + the ISSUE-018 fix),
board pass `sku75iss018`, 2026-12-16, txn-scale 4000, 285 cells, 0 mismatched
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/csv/char_pumice_sku75iss018_*_2026-12-16.csv`):

| workload (`every` / `concurrent`, BL8 unless noted) | measured | of peak |
|---|---|---|
| streaming read, row_major, defaults | 580.5 MB/s | 96.7% |
| streaming write, row_major, defaults | 578.5 MB/s | 96.4% |
| concurrent 1 writer + 1 reader, row_major, bus total | 567.6 MB/s (283.8 + 283.8) | 94.6% |
| close_page, row_major (rd / wr) | 580.5 / 578.4 MB/s | 96.7 / 96.4% |
| close_page, col_major (rd / wr) | 388.4 / 332.9 MB/s | 64.7 / 55.5% |

`defaults` (power-on, nothing programmed) and `open_page` agree within 0.1%
on these cells (`PAGE_POLICY_CFG.policy_mode` resets to 3, fixed_open).

Superseded (pre-record-store, per-entry FR-FCFS on the CAM store, recorded
here by 2026-10-09): streaming read 572.3 MB/s (95.4%), write 570.3 MB/s,
concurrent ~570 MB/s bus total (2.00x LiteDRAM on the identical harness),
the `close_page` reference corner 45.0 MB/s. Do not quote those as today's.

Board build: `PUMICE_SYS_75=1 make bitstream` in `build-perf`. **Without that
define you get 66.67 MHz and every number is wrong.**

Area (as of 2026-10-09, the pre-record-store build): `pumice_top` was
12 224 LUT / 7 878 FF, ~5x LiteDRAM's controller+PHY for equal streaming
bandwidth. That is the deliberate research-controller trade. Current
whole-bitstream figure (ddr2_char harness + pumice, ExtraTimingOpt,
2026-12-16, ISSUE-018): 53,664 slice LUT; no fresh `pumice_top`-only number
is recorded.

## Traps that have cost real sessions here

1. **The default sim geometry is not the board's.** The core suite defaults to
   BL8 / 64-bit beat / device == beat, so one DRAM burst is FOUR bus beats and
   a per-sub-command rate limit is divided by four before an assertion sees it
   — that is how a 2x read throttle once shipped green. Board geometry is
   `TEST_DRAM_BEAT=32 TEST_DRAM_BL=4 TEST_DRAM_DEVICE_W=16`. If a board number
   and a sim number disagree, suspect this FIRST. Two sweeps in one session on
   2026-09-25 were invalidated by comparing across geometries.

2. **The host does not measure the clock; it is TOLD.** `--clk-mhz` defaults to
   66.667 while the shipping bitstream is 75 MHz, and
   `_bw_mb_s = (bytes/cycles) * clk_mhz` — so the default silently scales every
   MB/s by 0.889 and mis-states the peak as 533. `pumice_char.resolve_clk_mhz()`
   reads `clk_hz` from the bitstream's own BUILD_CLK_HZ; pass `--clk-mhz 75`
   or let it resolve. Same class of error in the other direction once reported
   open_page reads at 123% of what the port can physically carry.

3. **`baseline` is now `close_page`.** The old name read as "the shipping
   default", which it never was — it is the deliberately pessimal reference
   corner, and its ~45 MB/s was repeatedly quoted as pumice's default
   performance. The shipping default is `defaults` / `open_page` at 95.4%.

4. **Check a parameter is actually PASSED before believing the flow sets it.**
   `ddr2_char_macro` did not thread `RD_RET_DEPTH` (board default is now 64 via
   `PUMICE_RD_RET_DEPTH`), and `ddr2_char.num_gen` defaulted to 1 while the
   board carries 2+ per direction — call `sync_gen_config()`, never trust a
   hardcoded count.

5. **Stall attribution is priority-ordered and has no category for pipeline
   serialisation.** A high `actlimit` share proves tFAW/tRRD was UNSATISFIED,
   not that relieving it would help: on `static_close` it reads 70.4%, yet
   relaxing tFAW/tRRD 6/2 -> 1/1 leaves throughput and the counter
   bit-identical. Confirm every stall verdict by moving the knob.

6. **The page policy's idle-timeout close WAS on at reset (policy_mode 3,
   tr_init 2 until 2026-10-23; tr_init now resets to 0 and the armed
   close-on-drain carries the row walk, TASK-048) and, until BUG-030's veto, closed rows that queued bursts still
   needed: one ACT per 8-column burst from three interleaved threads up,
   307 / 354 MB/s on FR-FCFS instead of 554 / 553, on every address family.
   Two knobs mislead here: the perf proxy's `TEST_PAGE_POLICY` writes the
   LEGACY `REFRESH_TUNING.page_policy_or` (the engine is `PAGE_POLICY_CFG.
   policy_mode`; use `TEST_PAGE_MODE` / `TEST_TR_INIT`), and the page stats
   counted those closes as conflict MISSES. Any "the policy is not it" claim
   needs the ACT count with `TEST_TR_INIT=0` beside it.

7. **R interleaves across ids (record store, MC-043).** R leaves through
   `mc_rec_rd_return` (`u_axi_plane.g_fifo.u_rd_ret`, the axi4-plane built
   with `RD_RETURN_RING = 0`), a plain FIFO in DRAM issue
   order: no per-id ring and no forced-shadow merge. Same-id order comes from
   the read CAM's same-id issue gate (a read issues only after every older
   same-id record finished issuing), so R is in AR order within an id, but
   bursts of DIFFERENT ids interleave (AXI4-legal). Anything that assumes
   AR-order, uninterleaved R from pumice is wrong: use an id-matched reader
   (the char harness's hash mode, the golden `_wr_rd_check`). The per-id
   return ring of TASK-063 round 7 (`u_rd_ring.g_per_id.u_id`) is not built
   by any controller, and the AR-order ring (`mc_rd_return_ring`,
   `RD_RETURN_RING = 1`) is granite's and gabbro's, not pumice's.

## Scheduler shape

**memory-controllers MC-043 package 5 (2026-12-10): pumice is on the RECORD
STORE, outright.** Since 2026-12-27 (memory-controllers MC-062)
`pumice_core` builds the single axi4-plane, `mc_axi4_plane` (common-ip, the
same module in every controller; here with `RD_RETURN_RING = 0`), and the
record CAM storage-plane `mc_store_cam`. The two are the halves of the
former `mc_axi4_rec_plane`, which is archived together with the per-burst
axi4 plane and `mc_storage_plane`. One CAM record per page chunk
of an AR / AW (16 per direction), the pooled exact head records, BANK_PICK
with the record lock (`REC_LOCK`) and the MC-037 streak cap
(`SCHED_FAIR_CFG`, reset on / 32), an issue-order read return with entries
taken at issue; partial DRAM bursts are padded in the axi4-plane
(`mc_rec_wr_pad`). The parameters that selected the per-entry arbiter, the lagged /
per-bank stores, combining, snarf and narrow are kept only so instantiations
elaborate; a value that asks for the retired path is an elaboration
`$error` (`test_pumice_core_elab_guards.py`). The text below describes the
pre-record cores and is history until the record store is written up here:
the FR-FCFS core (`mc_cmd_arb_frfcfs`) it describes is not built by pumice,
and `mc_wr_data_cam` is archived (B order per id is `mc_rec_wr_cam`'s,
always on).
The live structure is `u_core.u_axi_plane.{u_wr_intake, u_wr_pad,
u_rd_intake, g_fifo.u_rd_ret}` and `u_core.u_store.{u_wr_cam, u_rd_cam,
u_wr_heads, u_rd_heads}`; `u_rec_plane` and `u_store_plane` (and the
curated GTKW views naming them) are gone.

Two pick cores behind `pumice_core`'s `SCHED_CORE` parameter (mc_common_pkg
`MC_SCHED_*`; the tb tops, `pumice_top_geared` and the ddr2_char harness
forward it; the perf proxy takes `TEST_SCHED_CORE`). **Micro Architect ruling,
2026-12-08: pumice's default is BANK_PICK on the head-record CAM store**
(`SCHED_CORE = 1`; `HEAD_REC_STORE` defaults to `SCHED_CORE == 1`; lagged
records, `HEAD_REC_EXACT = 0`; the row-hit lookup lane; the pooled store --
the `hrcam13` board configuration). The per-entry FR-FCFS arbiter, pumice's
default from 2026-10-22 to 12-08, stays selectable as the A/B reference:
`SCHED_CORE = 0` alone builds it (the store follows to 0). Every harness /
tb / proxy default followed the flip; a test that needs the per-entry
arbiter or plain BANK_PICK without the store PINS it (`SCHED_CORE = 0`,
or `SCHED_CORE = 1, HEAD_REC_STORE = 0`).

- **BANK_PICK (`SCHED_CORE=1`; pumice's and granite's default):**
  `mc_cmd_arb_bank` on the storage plane's REGISTERED per-bank head records.
  Decode (per bank) -> round-robin arbiter -> fire, every stage fed by flops;
  `BANK_LA` = 2 = the pipe depth, so a request reaches the fire stage the
  cycle its timer opens. A one-cycle pop shadow, a next-op hint (hop ==
  pipe depth) and register-only speculation on the held winner (hop <
  pipe depth) land the dependent hops of a row walk on the JEDEC floor
  (col_major inter-row gap 6 rd / 8 wr at the board timings). The pick
  register loads every cycle; a winner waiting on a timer holds through a
  registered mux in front of the fire stage, bounded by its bank's
  lookahead bit, and its own stale request is masked out of the pick for
  the TWO cycles the request register still describes a fired entry
  (Phase 3, 2026-10-22: no fire-cone arc reaches a register's load enable;
  the record carries its hit, classified at the storage edge. The second
  mask cycle, same day: without it a free slot per burst went to the
  idle-timeout close of another generator's row, 461 vs 567 MB/s with four
  generators per direction).
  The order modes / row-col selectors / QoS CSRs are no-ops on this core.
- **FRFCFS (`SCHED_CORE=0`, the per-entry arbiter; pumice's default until 2026-12-08):** flat FR-FCFS arbiter with a
  3-stage pick pipeline (STAGE-1a snapshot -> STAGE-1b arg_sel -> pre-pick
  -> output); select-to-fire is 4 registered stages. The pre-pick is in-order
  (speculative issue blocks the command behind it, [[BUG-002]]). Dependent
  hops (column behind its ACT, ACT behind its PRE) classify against the
  command being PICKED this cycle, not the registered bank image, and the
  fire stage is the only JEDEC authority (live row match for columns,
  bounded holds for tRCD / tRP / tRC / an AP drain) -- TASK-044, which
  took col_major from 24 to 13 / 15 cycles per row (the floor). The class
  priority PREPARES BANKS (TASK-045, `access_pref` 0): after a column a
  ready row command takes the slot, inside that column's tCCD, after a row
  command columns -- the next bank's ACT rides inside the current run
  (col_interleave 12 -> 9 slots per row; `access_pref` 1 is the old
  column-first, 2 row_first, 3 precharge_first). Close-on-drain
  (`CLOSE_ON_DRAIN`, default 1 again) is decided AT THE FIRE STAGE from the
  live window (`w_ap_last`: no same-row entry anywhere, valid or pending,
  either direction -- promote as well as demote; the pre-pick's
  age-youngest candidate is only a hint, and was wrong whenever a row
  command interposed) and ARMED PER BANK by the page policy's predictor
  (`drain_close_ok_o`): a bank whose ACTs change rows after a short row or
  after a demand precharge closes on its last visible column, a bank whose
  closed row gets reopened stays open; nothing arms outside the fixed_open
  timer mode, and a bank's first ACT is no evidence. The
  sched_order / paging_sched_cross / close_drain cells pin this core
  explicitly (redundant with the default, kept as the statement of the
  dependency). Perf of the two cores on the same harness: Phase 3 report
  §5.1 / §5.5 (pumice FR-FCFS vs granite BANK_PICK vs LiteDRAM, 1/2/4/8
  threads); section 5.6 has TASK-045 and the `mixed` family where the
  window matters (FR-FCFS 311 MB/s vs BANK_PICK 82 at eight generators).
  Isolated bench for the pick core: `dv/tests/top/test_pumice_core_bankprep.py`
  (40 s; cycles per row, explicit PREs, per-cycle arbiter trace with the
  fire-stage siblings). Design note: `vault/handbook/design/dependent-hops-forward-the-pick.md`.

**Pool size is bounded by the FR-FCFS select** (memory-controllers MC-031,
2026-11-30). `NUM_ENTRIES` is 16 per direction (8 until 11-30). The FR-FCFS
core selects across the whole 2N pool in one cycle, so its depth and area
grow with the pool: the first 16-entry build missed 75 MHz by 1.49 ns. It
closes (+0.092 ns) with `PREPICK_AP_LAST = 0` (pumice's default: the
fire stage decides close-on-drain alone) and the one-hot field select in
STAGE 1b. The FR-FCFS arbiter is 6,705 LUT at 16 against 3,851 at 8. Before
growing the pool again, re-time the select.

**MC-032 (2026-12-01)** took the read row turn behind an RDA to the JEDEC
floor: `AP_NEXT_ROW_EARLY = 1` in `pumice_core` (0, the old core, for every
other user of `mc_cmd_arb_frfcfs`). Board `col_major_bl8` read 353 -> 383
(granite 390). The early ACT is gated on an empty STAGE-1a column snapshot
(`w_col_pend`); ungated it cost the bank-interleaved BL16 stream 574 -> 542.
The same item folded the classify terms once per bank: the arbiter is 6,004
LUT, the controller 12,714, and `make equiv` in
`formal/mc_common/mc_cmd_arb_frfcfs` proves the fold against a golden copy.
75 MHz closed at +0.030 ns with the 0.2 ns budget, the column classify
(`r_rfc_cnt` -> `r_*_col_q`) the critical cone. **MC-033 cut 1 (2026-12-01)**
took the row compares out of that cone: `ROW_HIT_HELD = 1` in `pumice_core`
reads a row-hit bit held per CAM slot (`mc_row_hit_track` in
`mc_scheduler_plane`; proven equal to the compare in
`formal/mc_common/mc_row_hit_track`), and the plane's open-row demand reads
its next state. Controller 12,714 -> 11,384 LUT, arbiter 5,459, WNS +0.292;
the worst path is now the tracker into `r_open_row_demand`. It needs
`WR_MERGE_EN = 0` (combining's fill-time allocation loads a row the push
never carried), so `pumice_core` builds it only then. Never call a function
that reads ports with loop-constant arguments in this core: yosys folds it
to undef (that is what `f_ap` did to `r_ap_snap` in every SBY model).

**Auto-precharge columns go back to back** (memory-controllers BUG-007,
2026-12-03): `AP_GUARD_SAME_ROW = 1` in `pumice_core`. The FR-FCFS AP
column guard refused a column while another column to its bank was in the
pick pipeline, so under static close a row's columns went 4 cycles apart
(close_page `col_major` at half its floor). It now applies only to a
different-row candidate; a same-row one is the in-flight column's live
sibling, so that column cannot auto-precharge. The guard was never the
correctness mechanism: `mc_bank_timer` drops `safe_rd_o` under
`r_ap_pending` and the fire stage needs it. Trap for any A/B in page mode 0
(`TEST_PAGE_POLICY` without `TEST_PAGE_MODE`): BANK_PICK's build
close-on-drain auto-precharges there and FR-FCFS's (armed by
`drain_close_ok_i`) does not, so "open_page" compares an AP close with a
demand PRE.

**Write B order is AW order per id** ([[BUG-034]], 2026-12-02):
`WR_B_AW_ORDER = 1` in `pumice_core` releases Bs from an AW-order queue in
`mc_wr_data_cam`; commit order is not AXI order, because the FR-FCFS pick
commits across banks with no id term. Reproducing it needs the JEDEC
timings (`test_pumice_core_b_order.py` drives them from the CSR resets):
with the core suite's idle timings of 2 a bank turns too fast to invert.

One plane-level trap both cores share: a signal that must mean "the command
being granted" (the REFpb rotor mirror's `grant_was_pb_i`) has to come from
the core's output in the grant cycle, not from the command FIFO head
([[BUG-029]]).

## Method — do not restate it here

- Running regressions, clean-all discipline, levels: `vault/handbook/dv/running-regressions.md`
- **The char-framework sim is the board gate before any pumice RTL commit:**
  `vault/handbook/dv/running-regressions.md` (was TASK-003)
- PeakRDL regeneration: `vault/handbook/design/regenerating-peakrdl-blocks.md`
- Reset/clock naming: `vault/handbook/design/reset-and-clocking.md`

## Work items

`vault/tracking/projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/` — task/bug/issue lanes. Bug and issue lanes are empty as
of 2026-09-25.
