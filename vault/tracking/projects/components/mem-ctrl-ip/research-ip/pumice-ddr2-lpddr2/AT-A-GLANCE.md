# pumice — at a glance

A DDR2/LPDDR2 memory controller. One index page: every feature area, 1-3
bullets each, so you can find the right file without reading the tree.

Depth lives elsewhere and is linked per section — this page is a map, not a
second copy. Authority order: `/GLOBAL_REQUIREMENTS.md` > the handbook
(`vault/handbook/INDEX.md`) > the uarch specs in `rtl/*.md` > this page.

---

## Read this first: pumice is a RESEARCH controller, deliberately

**pumice is over-engineered on purpose.** It is not a minimal DDR2 controller
and should not be read as one, or copied as a template for a product part
where area matters.

It exists to make memory-scheduling research *runnable on silicon*: to take a
policy out of a paper, put it behind a CSR, and measure it on a real DRAM with
the same generators, the same meters and the same host program as every other
policy. That is why there are three orthogonal runtime axes with twenty-odd
selectable modes, per-entry reorder CAMs, an AR-order return ring, a command
history scoreboard, and a characterization harness that can be pointed at a
*different vendor's controller* for a like-for-like comparison. A product part
would pick one policy and delete the rest.

The cost is measurable and is the honest counterpart to the flexibility:

| | pumice | LiteDRAM (same board, same PHY, same harness) |
|---|---|---|
| controller + PHY | **12 981 LUT / 9 667 FF** | 2 411 LUT / 2 046 FF |
| streaming read | 572.3 MB/s | 579.5 MB/s |
| streaming write | 570.3 MB/s | 569.3 MB/s |
| concurrent read+write, one window | **571.1 MB/s total** | 285.8 MB/s |

Measurement vintage: streaming rows re-measured 2026-10-03 on post-sdpram-fix
images built from one commit (pumice `char_postfix_2026-10-03.csv`, LiteDRAM
`litedram_2026-10-03_matrix.csv`, both fully integrity-clean; pumice read was
571.3 pre-fix — `docs/char_results/FINDINGS_litedram_ab_2026-10-03.md`). The
concurrent row is the 2026-10-04 re-verification on the same 2026-10-03 images
(`reports/concurrent_postfix_2026-10-04.csv`,
`char_results/csv/litedram_concurrent_2026-10-04.csv`; 570.1 / 285.6 pre-fix) —
the full A/B table is the addendum in FINDINGS_litedram_ab_2026-10-03.md.

Roughly **five times the logic for equal streaming bandwidth** — and 2.0x
LiteDRAM once both directions run at once, which is the workload the reorder
window exists for. If you want a small controller, that table is the argument
against this one. If you want to ask "what does adaptive page closing actually
buy on hardware", it is the argument for it.

> **Pre-sdpram-fix figures on this page.** Anything here dated 2026-09-xx (the
> runtime-axes tables, the 2026-09-14 knee) predates the sdpram burst-boundary
> fix (`amba 71d48b6f7`, 2026-10-02). The fix is on the harness UART/debug SRAM,
> off the characterization datapath, and the 2026-10-03/04 post-fix board runs
> reproduced the overlapping figures (close_page `col_major` bl8 read 195.2 MB/s
> on both the 2026-09-26 and 2026-10-03 images; streaming within +0.2%).

Everything below follows from that intent. Modes default to
**encoding 0 = build default and bit-identical**, so the research surface costs
nothing until it is switched on, and every claim on this page is measured
rather than asserted.

---

## The shape of it

`pumice_top` -> `pumice_core` -> **three layers**, host side to DRAM side:

    AXI4 host ──> pumice_axi4_ifc ──> pumice_mem_cmd_scheduler ──> pumice_dfi_layer ──> PHY
                  (intakes + CAMs)     (arbiter + timers + refresh)   (the ONE CDC)

* **One clock crossing in the whole controller**, inside `pumice_dfi_layer`.
  Everything host-side runs on `aclk`, everything PHY-side on `dfi_clk`.
* **FSM-free by design.** The split/aggregate path carries `agg`/`last` in
  the CAM rather than a state machine; the arbiter is a combinational picker
  with registered feedback.
* One burst length per instance, decoded from the mode register at init —
  the same RTL does DDR2 BL4 and DDR3/DDR4 BL8.

---

## Layer 1 — AXI4 front end (`rtl/macro/pumice_axi4_ifc.sv`)

Spec: `docs/uarch/PUMICE_AXI4_IFC_UARCH.md`

* **`pumice_wr_intake` / `pumice_rd_intake`** — dumb 1:1 AXI intakes. Decode
  AW/AR into `{rank,bank,row,col}`, pass W beats through unchanged, and own
  the B and R channels back to the host. The read intake carries a two-stage
  AR pipeline: the skid head is the AR being PROBED against the write CAM (the
  snarf/RAW lookup is registered inside that CAM), the stage behind it is the
  AR being ADMITTED, and the two advance together so a sub-command admits
  every cycle. Doing this with a single arm bit instead capped admits at one
  every TWO cycles and halved board read bandwidth — see *Status*.
* **`pumice_wr_data_cam` / `pumice_rd_cmd_cam`** — where a transaction lives
  between its address handshake and retirement. The write CAM holds data in
  an SRAM and gates B on `agg && last` (one response per *original* burst);
  the read CAM reorders returns into AR order and collapses `RLAST`.
* **`pumice_axi_burst_chopper` + `pumice_wr_splitter`** — split a host burst
  into fixed-BL sub-commands with no FSM, and pad a short or ragged one out
  to a whole DRAM burst with zero-strobe filler beats (see *Legal AXI
  transaction shapes*). The splitter carries no B channel by design;
  aggregation is the CAM's job.
  NOTE the ragged-burst `$error` + SLVERR still present in
  `pumice_wr_intake` is now UNREACHABLE: the splitter guarantees a full
  chunk, so `w_aw_err` can no longer assert. It is dead code kept for
  history, not a live guard.
* **`addr_mapper`** — flat AXI address to `{rank,bank,row,col}` under ONE
  knob, `ADDR_MAP.bank_lsb`. Row/rank positions are invariant; only the bank
  field slides (ROW_MAJOR / INTERLEAVE / XOR-hash are settings, not schemes).

## Legal AXI transaction shapes

**Every legal AXI4 write and read is accepted.** There is no burst length,
strobe pattern or alignment the host has to avoid. A compliant master issues
`AxLEN=0` routinely (a CPU storing one word), and silently losing that write
was a real failure mode here, so the rule is deliberately unconditional.

| dimension | accepted |
|---|---|
| `AxLEN` | 1-256 beats (INCR). `AxLEN=0` is a normal single-beat burst |
| burst type | INCR any length; WRAP 2/4/8/16; FIXED 1-16 |
| `AxSIZE` | 1 byte up to the full bus width |
| `WSTRB` | any pattern, including sparse and all-zero (a legal no-op) |
| start address | any, including part-way into a DRAM burst |

### Names — one concept, several spellings

The tree grew multiple names per quantity. They are the SAME number; this is
the mapping so nobody invents a sixth:

| concept | canonical | also spelled |
|---|---|---|
| JEDEC burst length, in DEVICE beats | `DRAM_BL` | `BL` (core/ifc/intake), `dram_bl` (TB), `DFI_PHASE.bl` (CSR), `BEATS_PER_BURST` (char suite) |
| the same, scaled to pumice beats | `BL_PUMICE` | — |
| AXI beats in one DRAM burst | `BURST_LEN_MULTIPLE` | `CHUNK_BEATS` (chopper/splitter), `BURST_WORDS` (core), `EXP_AXI_BEATS` (wr_intake) |
| DFI phases per controller clock | `DFI_RATE` | `gear_ratio` is its LOG2, not the rate |

`gear_ratio` is the trap in that list: it is `log2(DFI_RATE)`, so rate-2 is 1
and rate-4 is 2. Writing the rate where the log belongs makes
`(RATEW'(1) << gear_i)` overflow to zero, every DFI phase goes inactive and
writes vanish with `B=OKAY`.

### How a burst maps to DRAM

One DRAM burst is `BURST_WORDS` AXI beats, derived from the build parameters:

    BL_SHIFT    = clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH)   // 0 if beat <= device
    BL_PUMICE   = BL >> BL_SHIFT
    BURST_WORDS = (BL_PUMICE >= DFI_RATE) ? BL_PUMICE / DFI_RATE : 1

A host burst is reconciled to that in three ways, none of which the host sees:

* **Longer** — `pumice_axi_burst_chopper` splits it into `BURST_WORDS`-sized
  sub-commands, each on its own DRAM-burst boundary.
* **Shorter or ragged** — `pumice_wr_splitter` completes the DRAM burst with
  zero-strobe FILLER beats. `strb=0` becomes `DM=1` in
  `pumice_dfi_wr_serializer` (`dfi_wrdata_mask_o = ~wd_strb_i`), so the device
  clocks the beat and writes nothing. That is what DDR2's data mask is for.
  Reads need no padding: the DRAM returns the whole burst and
  `pumice_rd_intake`'s per-sub beat budget forwards only the beats the host
  asked for, dropping the rest before the R channel.
* **Unaligned** — the address handed to `addr_mapper` is aligned down to the
  AXI beat and `WSTRB` selects the bytes, exactly as AXI4 specifies. Applying
  BOTH the column offset and the strobes counted the offset twice and landed
  the write a beat further on.

### Performance caveat (this is the one that bites)

Accepted is not the same as free. **A partial DRAM burst still costs the
device a full ACT/CAS cycle**, because the DRAM always transfers `BL` beats.
A workload issuing half-bursts reports roughly half the throughput the
controller can actually sustain.

So the two sides have different rules, and the distinction matters:

* **The controller accepts any legal AxLEN.** That is a hard requirement --
  a compliant master may issue `AxLEN=0` at any time.
* **A half burst is ILLEGAL in the characterization generators.** Not
  discouraged, illegal: `_check_full_burst()` in
  `dv/tests/test_ddr2_char_macro.py` rejects any `burst_len` that is not a
  whole multiple of one DFI BL8 transaction. Behaviour observed under a
  sub-burst generator shape is void -- an illegal stimulus, not a defect to
  investigate.

Short-burst CORRECTNESS is proven by the controller-level suites below, not
by the perf shapes.

Covered by, all mutation-verified:
`test_pumice_top_partial_strb` (8 strobe patterns x 3 lengths, byte-exact
against the golden model AND through an AXI read-back),
`test_pumice_top_partial_rd` (4 lengths x 4 offsets, counting R beats on the
bus -- surplus beats carry the burst's own RID and are invisible to a data
check), `test_pumice_top_burst_len` (AxLEN 1,2,3,4,5,7,8,16) and
`test_pumice_top_geared_short_burst` (down-gear, where the 64->128 converter
manufactures a half-strobed beat).

## Layer 2 — command scheduler (`rtl/macro/pumice_mem_cmd_scheduler.sv`)

Spec: `docs/uarch/PUMICE_MEM_CMD_SCHEDULER_UARCH.md`

* **`pumice_cmd_arbiter`** — the pick core. Bank-parallel activate, open-page
  bank timers, and per-cycle selection of ACT / column / PRE / REF, emitting
  an abstract command stream to a FIFO.
* **`pumice_bank_timers` + `global_timers` + `bank_timer`** — JEDEC "safe"
  tracking per (rank,bank) and controller-wide (tFAW, tRRD, bus turnaround).
  No state machines; each is a countdown that answers "legal now?".
* **`refresh_ctrl`** — tREFI accounting with JEDEC +-8 postpone/pull-in
  credits, drain bursts, and a REFpb bank rotor mirroring the device's
  internal counter. `refi_reload_i` forces an immediate counter reload (DV).
* **`init_sequencer` + `mode_register` + `powerdown_ctrl`** — full JEDEC
  post-reset bring-up, per-rank MR shadow with live decode, and idle-detect
  power-down.
* **`pumice_cmd_history_checker`** — a scoreboard, not datapath: audits the
  issued command stream against JEDEC same-bank sequencing.

## Layer 3 — DFI layer (`rtl/macro/pumice_dfi_layer.sv`)

Spec: `docs/uarch/PUMICE_DFI_LAYER_UARCH.md`

* **`pumice_dfi_cdc`** — the single controller<->PHY crossing. Async FIFOs
  for command, write data and read data; everything else is same-domain.
* **`pumice_dfi_cmd_path` + `dfi_cmd_formatter` + `dfi_signal_pack`** — turn
  an abstract `dram_op_e` into the multi-phase DFI v2.1 bus, including
  runtime `rd_phase`/`wr_phase` placement to match the PHY's contract.
* **`pumice_dfi_wr_serializer` + `pumice_dfi_rd_aligner`** — drive write data
  at `t_phy_wrlat`, and place each read's `rddata_en` window at its OWN
  fire + `t_rddata_en` (a stateless delay line, so tCCD-paced reads do not
  collapse — that collapse was a real silicon read failure).

---

## Runtime modes — three independent axes

All CSR-selectable, all **encoding 0 = build default and bit-identical**, each
mutation-proven. Catalogued in `docs/design-requirements.md`.

### Axis 1 — scheduling policy (`pumice_cmd_arbiter`)

**The default policy is FR-FCFS** — First-Ready, First-Come-First-Served, the
standard DRAM scheduling policy — with read-over-write priority. That is what
the per-cycle pick ladder implements:

    1 init  2 refresh  3 COLUMN (row-hit RD/WR to an open, tRCD-met row)
    4 ACTIVATE (oldest pending op on an idle bank)  5 PRECHARGE

"First-Ready" is stage 3 outranking 4: a row hit issues ahead of an older
access that would need an ACT. "FCFS" is the oldest-first tie-break inside
each stage.

`order_mode` selects the policy; everything else is an **overlay that narrows
which entries are candidates** — the ladder above is untouched:

| `order_mode` | policy |
|---|---|
| 0 (default) | **FR-FCFS** — reorder for row hits, oldest-first within a class |
| 1 `in_order` | **strict FCFS** — only the oldest reference may pick, so no lookahead and no row-hit reordering. In the BASE build this is per-channel (each CAM issues its own head and the arbiter's read/write preference picks the side); the global read-vs-write age compare is an extra cone and is built only under `+define+PUMICE_ENHANCED` |
| 3 `age_threshold` | **FR-FCFS with a starvation bound** — once any entry passes an age threshold, only aged entries may pick until they drain |

The overlays are independent and none of them is required:

* `access_pref` — reorders the CLASSES, not the entries. `0 bank_prep` is
  the default since TASK-045 (after a column a ready row command, after a row
  command columns: the next bank's ACT rides inside the current run);
  `1 column_first` is the legacy order; `2 row_first` puts
  activates ahead of row hits (buys bank parallelism at the cost of row-hit
  throughput); `3 precharge_first` closes wrong rows eagerly.
* `row_sel` / `col_sel` — change the pick *within* a stage from oldest to
  `most_pending` / `fewest_pending`. `row_sel` steers ACTIVATE, `col_sel`
  steers COLUMN.
* **write batching** (`SCHED_WR_WM` high/low watermarks) — once the write CAM
  crosses `high_wm`, writes outrank reads until it falls to `low_wm`, so the
  tWTR/tRTW bus turnaround is amortized over a batch instead of paid per
  write.
* `prio_sub`, `qos_en` — AXI QoS admitted as a priority class.

### Axis 2 — page policy (`pumice_page_policy`)

Decides **when an open row closes**. Mode 0 keeps the flat build-time
`page_policy_i` (OPEN/CLOSE); any nonzero mode takes over. **The reset is still
mode 0**: mode 3 `fixed_open` TR=2 is the measured best default and is
RECOMMENDED, but shipping it is blocked on [[BUG-003]].

> **THE DEFAULT DOES NOT SHIP YET — [[BUG-003]].** The RDL resets were changed
> to mode 3 / TR=2 on 2026-09-26 and **REVERTED the same day**: the component
> gate caught a read-return-ring assertion ("DFI return beat with NO ticket in
> flight") on `gen_replica` at `rd_gap >= 8`, proven by controlled A/B to be
> caused by the new reset. A short timeout appears to fire inside a read's DFI
> return latency and precharge under an in-flight read. The MEASUREMENT below
> stands and the recommendation stands; the reset value does not change until
> BUG-003 closes. Note the board returned correct data at gap=8 under
> `fixed_open_tr2` -- but the assertion is `ifndef SYNTHESIS`, so that is "did
> not corrupt in that run", not "cannot corrupt".


| mode | policy | close mechanism |
|---|---|---|
| 1 `static_open` | never close early — streaming/row-major | none |
| 2 `static_close` | always close on the access | **auto-precharge** |
| 3 `fixed_open` | **THE RECOMMENDED DEFAULT** (blocked, BUG-003). open, rows close on an idle timeout | background PRE |
| 4 `adapt_time` | timeout that adapts from a mistake counter | background PRE |
| 5 `adapt_access` | per-row 2-bit close predictor | **auto-precharge** |

**Closing pages early is the single biggest runtime win on this controller, and
the mechanism that matters is the background precharge — not a predictor.**
Board, txn_scale=1000, peak 600 MB/s, `fixed_open` TR=2 vs open page:

| scenario | open page | fixed_open TR=2 | Δ |
|---|---|---|---|
| `col_major_interleaved` bl4 / bl8 / bl16 | 249.5 / 262.1 / 364.5 | 352.2 / 354.2 / 438.2 | **+41.2% / +35.2% / +20.2%** |
| `col_major` bl4 / bl8 / bl16 | 114.7 / 195.2 / 286.7 | 128.0 / 213.0 / 311.3 | +11.6% / +9.1% / +8.6% |
| `incremental`, `row_major` (all BL) | 561.6 / 572.2 | 561.6 / 572.2 | **exactly flat** |
| hot/cold 2-bank contrived | 327.7 | 436.8 | **+33.3%** |

Strictly dominant: **no scenario regresses**, worst case −0.0% (rounding), zero
integrity failures. It costs no area — mode 3 is the timeout path mode 4 already
needs — and TR=2 is a measured sweet spot, not a lucky point: TR=1 is identical
everywhere, and TR=4 already falls back to open-page numbers on plain
`col_major`. Page-friendly families are flat rather than merely close because
the idle gate never fires when the next request is already queued for the open
row.

> **Why background PRE and not auto-precharge.** Same stimulus, same
> close-on-sight policy, differing only in mechanism:
>
> | mechanism | rd MB/s | ACT | latency |
> |---|---|---|---|
> | auto-precharge (mode 2, and the legacy `page_policy=CLOSE`) | 144.1 | **160,006** | 192.0 |
> | background PRE (mode 3, TR=1) | **436.8** | **32,400** | 96.0 |
>
> **AP costs 4.9× the activations and doubles latency**, confirmed independently
> on both AP paths. AP is *uncancellable*: it commits to closing at the column
> op, before it is known whether more requests to that row are coming. A
> background PRE fires only once the bank goes **idle** — and if more same-row
> requests are pending the bank is not idle, so the row survives and serves
> them. That idle gate is an implicit cancellation. On a controller whose value
> is FR-FCFS reordering to batch same-row columns, AP destroys the row before
> the batching can happen.

> **6/7 (`rbl_static` / `rbl_dyn`) were RETIRED 2026-09-26.** The mechanism
> worked — thrash fell 100% -> 57.8% — and it still lost: mode 6 gave up 26% of
> bandwidth by paying +22,827 ACTs, and mode 7's hill-climb landed
> bit-identical to open page. Removal returned **702 LUT / 1,521 FF** with
> streaming unchanged at 572.3 MB/s. See
> `vault/tracking/pumice-ddr2-lpddr2/task/closed/TASK-011.md`.
>
> **Mode 4 is SUBSUMED by mode 3** (2026-09-26). Its adaptation earns nothing:
> the mistake counter is dominated by "held too long", so TR decays monotonically
> to `tr_min` and stays. Proven by moving only the floor —
> `adapt_time(tr_min=2/8/16)` lands **exactly** on `fixed_open_tr2/tr8/tr16`
> (436.8 / 338.5 / 327.7). `r_mc` is also a single *global* counter driving all
> eight `r_tr[b]` identically, so `policy_scope=0`'s "per-bank TR" cannot
> diverge. Retiring it costs nothing functional — mode 3 *is* its close path.
>
> **Mode 5 is UNPROVEN and mis-plumbed, not disproven.** `close_pred_o` does not
> assert on hardware (`PRE ≈ ACT`, thrash 100% -> 97% at best) while
> `ap_close_o` itself is proven good — mode 2 driving that same port returns
> ACT=160,002 / PRE=2. And even fixed, it would drive *auto-precharge*, the
> mechanism that costs 4.9× the activations. The fix worth making is routing its
> per-row verdict to `timeout_pre_req_o` instead. Open as TASK-013.

The block never drives a PRE itself: it raises a request and the arbiter
issues it as its lowest-priority pick, so demand traffic, refresh drain and
JEDEC timing still gate it.

### Axis 3 — refresh policy (`refresh_ctrl`)

JEDEC allows a refresh to be deferred or run early by up to 8. The default is
strict (issue on tREFI expiry); the credits trade latency against bandwidth:

* `postpone_limit` — while demand is present, hold the refresh back, up to the
  JEDEC 8-deep ceiling, so a burst is not interrupted mid-stream.
* `pullin_limit` — while idle, run refreshes **ahead** so they are not owed
  later when traffic returns.
* `refresh_burst` (drain) — issue several queued refreshes back to back.
* `refpb_mode` — REFab (all banks) vs **REFpb** (per-bank, LPDDR2), with a
  rotor mirroring the device's internal bank counter.

---

## Verification (`dv/`)

Practice: `vault/handbook/dv/` — especially [[structure-trackers]].

* **Tiers** — `dv/tests/fub` (24 files), `dv/tests/macro` (4),
  `dv/tests/top` (6), plus PHY-facing checks at the root of `dv/tests`.
  23 TB classes in `dv/tbclasses/`. 219 tests at FULL
  (`make clean-all && make run-all-full-parallel`); a bare `pytest` runs the
  FUNC subset only and under-reports.
* **Everything is BFM-driven.** No test hand-pokes a standard
  interface or valid/ready handshake. `pumice_axi_bfm.py` owns every
  `s_axi_*`; `pumice_fub_bfm.py` wraps GAXI for fub-internal handshakes.
  Timing profiles come from `TBClasses.amba.amba_random_configs`.
* **Structure trackers** (`dv/tbclasses/trackers/`) — passive per-FUB
  monitors emitting one greppable markdown table each, so a paging/refresh/
  scheduling decision can be followed ACROSS structures after the fact.
  Off by default; `PUMICE_TRACKERS=1`.
* **Golden model** — `DFISlavePHY` from the RDS-DV CocoTBFramework plus a
  `MemoryModel`, so top tests check real data, not just handshakes.

## Performance measurement

* **Utilization = beats / cycles VALID was high** (not per wall-clock
  cycle) — cycles where the master offered nothing are the testbench's, not
  the DUT's. 100% means the DUT accepted every beat it was offered.
* **Clean-room ceiling** — `perf_write_ceiling` parks every maintenance
  source (refresh off, page policy OPEN, page-hit stream, writes only, AW+W
  back-to-back) so the only thing that can stall `wready` is the datapath.
  Result: 100.00%, zero backpressure cycles.
* **Refresh cost** — `perf_refresh_bubbles` reruns the identical stream with
  tREFI cranked up. It is the ceiling test's POSITIVE CONTROL as much as a
  measurement: with maintenance parked the DUT never stalls, so `bp == 0`
  passing proves nothing until you show the accounting can SEE a stall.
  Measured: every refresh costs exactly 5 cycles, no scatter.
* **Mode sweeps** — `perf_paging_sweep` (8 modes x 8-bank and 1-bank
  spreads) and `perf_paging_sched_cross` (8 paging x 10 scheduling = 80
  combinations). Outputs land as `*.out` tables beside the sim build.
  The 1-bank column is the discriminator: with 8-way rotation every paging
  mode reads 100%, so that column alone cannot fail.
* **Intake admit rate** — `perf_intake_admit_rate` asks "of the cycles this
  intake COULD have admitted, how often did it?", with the write intake as the
  control. Conditioning on ready is what makes it geometry-independent: a raw
  duty measures whatever the bottleneck happens to be, and at this testbench's
  geometry that hides a half-rate intake completely.
* **On the board, the three sweeps** (all in `build-perf/bin/`, all run
  2026-09-14) — `axlen_sweep.py` walks burst length at a fixed outstanding
  budget; `outstanding_sweep.py` walks the budget at a fixed burst length and
  is the direct test of the Little's-law claim; `bank_gap_sweep.py` runs N
  writers and N readers concurrently on separate banks across gap 0..15 and
  three address orders, and `plot_bank_gap.py` draws it. Two things the gap
  sweep learned the hard way and now enforces: it re-fills the whole device
  before EVERY point, because a point that corrupts cells is otherwise
  inherited by every later point and reported as theirs; and it sums the
  mismatch counter across the ACTIVE readers, because that counter is per
  reader and the default argument silently verified one of four.
* **On the board** — `build-perf/host/pumice_master.py --char` drives the
  characterization harness over UART and writes a CSV. `--char-profile
  concurrent` and `multigen` run both directions in ONE window, which is the
  only way read/write turnaround is paid at all; every other profile runs a
  write phase then a read phase. Results and the LiteDRAM A/B live in
  `docs/char_results/`.

---

## Registers, docs and collateral

* **`regs/`** — PeakRDL-generated CSRs (RTL + docs + `pumice_csr_regmap.py`
  in lockstep). Regenerate ONLY via `bin/peakrdl_generate.py`; DV accesses
  registers BY NAME, never by hardcoded offset.
* **`docs/`** — the HAS and MAS specs (v0.5, docx+pdf, generated by
  `generate_has_pdf.sh` / `generate_mas_pdf.sh`), `design-requirements.md`
  (the mode catalogue), `char_results/` (board CSVs and the LiteDRAM A/B
  findings), and `pumice_signal_contracts.xlsx` — ONE workbook holding the
  spec decision tables and the computed K-maps, with axis equations,
  invariants, don't-cares and derived implicants. `check_kmap_rtl_sync.py`
  fails if a map's mirror drifts from the RTL and the generator refuses to
  write on drift.
* **`design/`** — spec-first collateral: WaveJSON timing diagrams for the
  ideal cadence, five bad-but-correct shapes and the pathological ones, each
  captioned with the board number it produced. `check_waves.py` validates them
  (WaveDrom renders a malformed diagram silently) and `render_waves.py`
  produces the PNGs that MAS Chapter 7 embeds.
* **`rtl/*.md`** — per-layer uarch specs, the authority for how a layer
  works. `LPDDR2_CA_ENCODING.md` carries the JESD209-2 Table 60 CA truth
  table.

## Status

**Working, on silicon, at target.** Board-validated on the Nexys A7 at
75 MHz / DDR2-300 / BL4 on the x16 MT47H64M16. Peak is 600 MB/s (8 B per
controller cycle).

| | MB/s | share of peak |
|---|---|---|
| streaming write (row_major bl8) | **570.3** | 95.0% |
| streaming read (row_major bl8) | **571.3** | 95.2% |
| concurrent read+write, one window | **570.1 total** | 95.0% |

Timing closes at WNS **+0.060 ns**, 0 failing of 97 353 endpoints
(2026-09-26, after the RBL removal returned 702 LUT / 1 521 FF; the build
before it closed at exactly 0.000 — met, but with no headroom). Simulation is
green: **187** controller tests at BOTH geometries plus the DDR2
characterization harness (**216 passed, 2 xfailed**). The board campaign behind
the tables below is **169 points across 11 profiles, all integrity-clean**.

> Timing on this part slides run to run and each figure above is a single
> sample of a single netlist, so treat a few tens of picoseconds between builds
> as noise rather than as a trend. What matters is the sign: a thin POSITIVE
> WNS is the intended operating point (see `vault/handbook`), and 0.000 was the
> last value before negative.

**Re-validated 2026-09-14 after the harness rewrite (pumice ISSUE-011 (was PUMICE-036)).** The figures
above were taken before the data bridges were removed, the generator data
function was replaced, the array went 2+2 -> 4+4 and the AXI id scheme moved
inside 8 bits. All of that touches the measured path, so none of it could be
assumed free. Re-measured on the board: **no regression** — reads still ~95% of
peak, and the Little's-law fit still holds (see the AxLEN table below). The
4+4 bitstream closes at WNS +0.016 ns, 0 failing of 101 116 endpoints.

That run also found a P0 correctness defect, **pumice BUG-014 (was PUMICE-037)** — see *What is NOT
done*. It does not touch the numbers on this page (gap 0..7 is clean, including
the full 4+4 concurrent case), but it is open and it is a data-integrity bug,
so the "correctness backlog is empty" line that stood here since 2026-08-25 is
no longer true.

**How it got here (2026-09-10).** Reads sat at 291.7 MB/s — 48.6% of peak,
against a 570 write — for weeks, and two separate throttles were responsible:

* `pumice_rd_intake` admitted one sub-command every TWO cycles. A single arm
  bit marking "the registered snarf probe belongs to this AR" was cleared by
  its own admit and could only re-set the following cycle. One sub-command is
  one DRAM burst, and at this geometry one burst is one bus beat, so the gate
  *was* the bandwidth. Fixed by staging the AR; read 291.7 -> 470.9.
* The read return ring ran 32 tickets because the characterization macro never
  passed `RD_RET_DEPTH` down, so every board build used the default regardless.
  At ~49 cycles of read latency, 32 tickets cap reads near 78% of the DRAM
  rate. Board default is now 64; read 470.9 -> **571.3**, write parity.

Neither was visible in simulation, because the core suite runs a geometry where
one DRAM burst is FOUR bus beats and a half-rate intake still supplies two
beats per cycle. That gap is filed (see below) and is the single most valuable
thing to fix next.

**What is known to be true, and measured:**

* Every legal AXI burst length works, including `AxLEN=0`, and any `WSTRB`
  pattern including all-zero. Proven byte-exact against a golden memory model,
  each check mutation-verified.
* Reads and writes both reach ~95% of peak, and hold it with one, two or three
  concurrent generators.
* Under concurrent read+write pumice sustains 2.00x LiteDRAM through the
  identical harness. That is the first workload where the reorder window pays
  for its area: it batches same-direction columns and amortises the tWTR/tRTW
  turnaround that a per-bank round-robin machine pays on every switch.
* Refresh costs exactly 5 cycles per event, deterministically.

**What is NOT done — read this before trusting a number:**

* **KNOWN BUG (P0, pumice BUG-014 (was PUMICE-037)): concurrent read+write with the READER's gap at
  8 or above returns wrong data, and corrupts cells when the two address ranges
  overlap.** Found on the board 2026-09-14. Narrowed by elimination, each line
  its own run from a verified-clean 128 MiB prefill: the reader ALONE is clean
  at every gap 0..15; the writer ALONE is clean at every gap; the writer's gap
  swept 0..15 against a reader gap of 0 is clean; **reader gap 0..7 with a
  concurrent writer is clean**; reader gap >= 8 with a concurrent writer
  mismatches 1.5k-7k of 32000 beats. With disjoint banks the error is transient
  (the eight-bank audit afterwards is clean, so the cells were always right and
  the returned data was not); with overlapping ranges it leaves real damage that
  re-reads identically. Not yet attributed to pumice or to the harness read
  engine — but `o_stray_beats` is 0 on all 22 failing points of 192, which rules
  out the read engine's stray-drain path and points at the data itself. The
  sim has never run this: both gap-bearing suites already cover rd_gap 8 and 15
  and BOTH drain the writer before starting the reader, so concurrency with a
  gap has never been simulated. **Nothing on this page is affected** — every
  figure here is at gap 0..7 — but do not quote a gap >= 8 concurrent point.
* **Simulation cannot run the board's DRAM geometry.** The core suite is BL8 /
  64-bit beat / device == beat, so one burst is four bus beats. Any
  per-sub-command rate limit is divided by four before a bandwidth assertion
  can see it, which is exactly how a 2x read throttle shipped with the suite
  green. The geometry is now env-overridable but the board point does not run
  clean (a read checker trips; the write ceiling stalls where the real board
  reaches 95%), so it is not yet in the regression.
* ~~Two writers is unsafe in the characterization harness.~~ **RESOLVED
  2026-09-11**, by the bridge generator rather than by pumice. Master-unique
  fabric IDs (bridge TASK-005, was BRIDGE-016) plus a slave-side CAM that deallocates on the
  returning BID replaced the AW-order FIFO, so response ownership no longer
  depends on return order. The two-writer `bank_parallel` test passes.
* **KNOWN BUG: read latency is ~49 cycles against LiteDRAM's 24.7 on the same
  board and PHY.** Roughly 24 cycles of extra pipeline for the same DRAM
  access. The two 2026-09-10 fixes bought bandwidth and not latency, and this
  is now the largest identified defect in the controller. It is also what
  caps small-burst reads — see below.
* **Small-burst reads are latency-bound, and it is Little's law, not a
  scheduling bug.** Reads at AxLEN 1/2/4 reach 16%/31%/60% of peak while
  writes hold 95%. Measured against the model
  `min(8 x AxLEN / (read_latency + AxLEN), 0.95)` -- the read generator allows
  8 bursts in flight:

  | AxLEN | predicted | measured (2026-09-10) | measured (2026-09-14) | rd latency |
  |---|---|---|---|---|
  | 1 | 90.7 | 96.2 | 98.3 | 51.9 |
  | 2 | 192.0 | 188.1 | 196.3 | 48.0 |
  | 4 | 351.8 | 359.9 | 368.2 | 50.6 |
  | 8 | 570.0 | 570.5 | 570.5 | 50.2 |
  | 16 | 570.0 | 570.7 | 570.8 | 96.0 |

  Five points inside a few percent, and the 2026-09-14 column re-takes the
  whole curve on the rewritten harness at the same 8 outstanding — the fit
  survives the rewrite. (`axlen_sweep.py` had to be fixed first: it was missing
  `import sys` and had never been runnable since its original commit
  f02a4b569.)

  The proximate cause is a HARNESS parameter (the read engine's outstanding
  budget), but it only binds because pumice's read latency is ~49 cycles: at
  LiteDRAM's 24.7 the same 8-burst budget would cover AxLEN 4 and the shortfall
  would vanish. Writes do not show it because pumice returns B at CAM commit
  rather than after a DRAM round trip, so a write burst retires in a fraction
  of the time and 8 in flight is ample. **Fix the latency and this closes with
  it.**

  **Confirmed directly 2026-09-14 by sweeping the outstanding budget itself**,
  which is what the runtime dial and the 32-deep ceiling were built for. Two
  predictions, both held. First, the knee must sit near `latency/AxLEN` and move
  as `1/AxLEN`: no knee inside 32 at AxLEN 1 (model 47.7), 24 at AxLEN 2 (model
  24.1, 0.99x), 12 at AxLEN 4 (model 12.7, 0.95x), 8 at AxLEN 8 (model 6.9,
  1.17x — the grid steps 4 then 8, so 8 is the first point available). Scaling
  AND constant both hold. The per-point fit runs -0.1% to +4.4% at AxLEN 4,
  with measured slightly ABOVE prediction throughout.

  Second and decisive, **the shortfall recovers completely when the budget is
  raised** — which it could not do if small bursts were paying a
  per-transaction penalty:

  | AxLEN | at 8 outstanding | best reached | at |
  |---|---|---|---|
  | 1 | 98.7 (16.4%) | 390.6 (65.1%) | 32, still climbing |
  | 2 | 196.6 (32.8%) | **573.1 (95.5%)** | 24 |
  | 4 | 367.9 (61.3%) | **574.6 (95.8%)** | 16 |
  | 8 | 575.0 (95.8%) | 575.6 (95.9%) | 12 |

  AxLEN 2 and 4 reach the same ~95.8% ceiling as AxLEN 8 once enough reads are
  in flight, so **nothing in pumice's datapath limits small bursts** — the
  latency and the requester's budget are the whole story. AxLEN 1 needs ~49 in
  flight against a harness ceiling of 32, which is why it alone is still
  climbing. Records: `reports/axlen_sweep.json`, `reports/outstanding_sweep.json`.
* **No observer is instantiated on the pumice AXI interface** — the bridge slot
  exists and is tied off.
* **The advanced modes are characterized but not tuned.** All three axes run on
  the board and the sweep exists; nobody has gone through the results and
  picked defaults per workload class.

Detailed work items live in `vault/tracking/pumice-ddr2-lpddr2/`. (The `nexysa7` area was retired 2026-09-27; its board-campaign items were misfiled and are in git history.)

---

## The traffic generators — 1 to 8 streams per direction

The characterization harness does not drive pumice with one address stream. It
drives an ARRAY of independently programmed AXI4 masters, split by direction,
and that array is the reason a board number can distinguish "the controller
will not go bank-parallel" from "the stimulus never asked it to".

`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/` —
`char_engine_block.sv` (the DUT-agnostic spine) and `chargen_regs.rdl` (config).

### How many streams

`NUM_GEN` is the count PER DIRECTION, so a build has `NUM_GEN` writers and
`NUM_GEN` readers. **The design range is 1 to 8.** The register map reserves
all eight slots either way — `WR_GEN[0..7]` at 0x000 on a 0x40 stride,
`RD_GEN[0..7]` at 0x200 — so growing the array is a parameter and a bridge
regen, never an address-map migration.

What is actually built is smaller than the ceiling, and for a boring reason:

| `NUM_GEN` | fits the XC7A100T? |
|---|---|
| 8 + 8 | **no** — 66 470 LUTs against 63 400 available |
| 4 + 4 | yes, at 77% LUTs / 47% DSPs |
| **2 + 2** | **what the board builds** — proves multi-master behaviour with routing and timing headroom |

The invariant is `NUM_GEN <= NUM_BANKS`, not equality. Each generator is
expected to SPAN `NUM_BANKS/NUM_GEN` banks, so two generators still keep all
eight banks busy; the host gives each one a wrap window covering that span.
Nothing in hardware can enforce that, because the bank field's position is
pumice's runtime `ADDR_MAP.bank_lsb`, so the host asserts the mapping and reads
the compiled count back from `GEN_CONFIG` rather than assuming it.

**Launch is global on purpose.** Every generator is staged first — write its
config in any order, over as many bus transactions as it takes — and then all
of them start on one cycle from a single write to `GO`. A per-generator start
bit means the first generator has been running for however many microseconds
the host needed to program the last one; on the RAPIDS characterization that
skew alone produced 0%-utilization windows and a meaningless number.

### How an address is generated

Each generator walks a strided, optionally wrapped sequence
(`projects/components/utility-ip/misc/rtl/dma_address_gen.sv`):

    addr[i] = start_addr + ((i * stride_0) & wrap_mask_0)

`stride_0` is SIGNED, so a negative stride walks backwards; `wrap_mask_0` turns
the walk into a circular window of `mask+1` bytes; a mask of zero disables
wrapping and the walk marches linearly. The second dimension (`stride_1`,
`wrap_mask_1`) exists in the generator but is inert in this harness — one
(stride, wrap) pair fully defines the pattern.

That single pair is what makes the access FAMILIES, all defined in
`build-perf/host/pumice_char.py::strides_for`:

| family | stride_0 | wrap_mask_0 | what it exercises |
|---|---|---|---|
| `incremental` | one burst | none | contiguous march across the device |
| `row_major` | one burst | `page_bytes-1` | wrapped inside ONE page — every burst a page HIT |
| `col_major` | `row_stride_same_bank` | `device_bytes-1` | next row, SAME bank — a page MISS every burst |
| `col_major_interleaved` | `bank_stride` | `device_bytes-1` | next BANK every burst — activates pipeline across banks |

Per generator the host also programs burst length, transaction count, an
inter-burst gap, AXI size and burst type, and `id_mode` (a fixed AXI ID, or an
LFSR that issues multi-ID traffic so the controller's reordering is actually
exercised).

**Data is an address hash, not a counter.** In `data_mode` each beat carries
`f(byte_address, seeds)`, which is what makes the check order-independent: two
generators whose windows overlap write identical values to a shared address,
and a read verifies against the address alone regardless of the order writes
landed or returns arrived. A sequence counter would have made multi-ID and
multi-stream traffic unverifiable.

### What the stream count does and does not model

**Eight is the intended maximum, and the documented reason is one stream per
DRAM bank** — `NUM_GEN` is sized against `NUM_BANKS` on the 8-bank
MT47H64M16, and the harness asserts the two agree rather than trusting them to.
It came from a specific failure: the flat ~12.7 MB/s board result was the
arbiter falling back to a single oldest bank, and a harness driving ONE address
stream cannot tell that apart from a controller that refuses to go
bank-parallel. Eight independently addressed generators make bank concurrency a
property of the STIMULUS rather than of a hand-built address pattern.

So the "eight streams" target is a **bank-concurrency** argument, not a
server-workload model, and nothing in the tree claims otherwise. The distinction
matters because the two want different things:

* Bank concurrency wants N streams on DISJOINT, neighbouring banks, which is
  what the current profiles do.
* A server-like workload wants concurrent agents with DIFFERENT working-set
  sizes, burst lengths, read/write mixes and QoS classes, contending for the
  same banks — including the pathological case where two agents ping-pong rows
  in one bank set.

The generators can express all of that today: every one is independently
programmed, the directions are on separate bridges so the mix is a knob, and
pumice takes AXI QoS as a priority class. What does not exist is a PROFILE that
sets it up. The closest is `--char-profile multigen` (one writer, two readers,
disjoint regions), and the one heterogeneous case measured so far was an
accident — spacing two readers a device/4 region apart put them in the same
banks on different rows and collapsed row_major from 570 to 224 MB/s.

**On whether an OS would hand different applications different banks:**
generally no, and that is worth being clear about before anyone reads the
8-streams-on-8-banks arrangement as a model of real system software. Stock
Linux and Windows allocators are bank-unaware; they place physical pages by
availability and NUMA node, not by DRAM geometry. Worse for the idea, the usual
memory-controller address map *deliberately* interleaves consecutive cache
lines across banks to extract parallelism from a single stream, so even a
contiguous allocation is scattered across all banks by the time it reaches the
device — the OS could not keep two applications bank-disjoint without the
controller cooperating. Bank-aware and bank-partitioned allocation is a real
research line (page-colouring extended from caches to DRAM banks, for
predictability and isolation on mixed-criticality systems) rather than
something a general-purpose OS does today. So the per-bank stream arrangement
here is a STIMULUS construct for making bank concurrency observable, not a
claim about what software does. Pointing the generators at the same banks on
different rows is arguably the more realistic contention case, and it is the
one measured at 224 MB/s.

Two caveats before anyone scales the array up:

* **Two writers was unsafe until 2026-09-11, and the fix is instructive.** The
  crossbar always queued B and steered it per generator -- each master's
  `bready` gated so only the owner's ready reaches the slave. The bug was never
  the steering; it was the KEY the ownership lookup indexed on, the head of an
  AW-order FIFO, which asks "who issued the oldest outstanding AW" rather than
  "who issued the AW whose ID this B carries". pumice returns B in FR-FCFS
  order, which is legal AXI4, so the head named the wrong generator.
  bridge TASK-005 (was BRIDGE-016) fixed it at the fabric: master-unique IDs (`{BRIDGE_ID, id}`) make
  every in-flight ID unambiguous, and the slave-side adapter now deallocates a
  `bridge_cam` on the returning BID. Nothing in pumice changed.
* **Region placement IS the measurement.** Generators placed adjacently land in
  neighbouring banks and measure arbitration; placed far apart they land in
  different ROWS of the same banks and measure page thrash instead. The
  difference was 570 against 224 MB/s on identical traffic.

---

## Measured on silicon — bandwidth and % of peak under load

Every number below is from the Nexys A7, not simulation: 75 MHz controller
clock, DDR2-300, BL4 on the x16 MT47H64M16. **Peak is 600 MB/s** (8 B per
controller cycle). Raw CSVs in `docs/char_results/`; reproduce with
`build-perf/host/pumice_master.py --char`.

### Single stream, one direction at a time (`open_page`) — measured 2026-09-10/14, pre-sdpram-fix

> **Vintage + post-fix cross-check.** This table is the 2026-09-10/14
> single-stream campaign (`docs/char_results/csv/board_2026-09-10_burstlen.csv`),
> pre-sdpram-fix (2026-10-02). The page-friendly rows re-measured essentially
> unchanged 2026-10-03 (row_major bl8 rd 572.2, incremental bl8 rd 561.6,
> `char_postfix_2026-10-03.csv`). The `col_major` rows moved between the
> campaigns from controller scheduling work, not the sdpram fix: bl4
> 102.4 -> 114.7, bl8 172.0 -> 195.2, bl16 262.1 -> 286.7 MB/s. The
> Little's-law and bank-interleave findings below are unaffected.

| access pattern | AxLEN | write MB/s | % peak | read MB/s | % peak | rd latency |
|---|---|---|---|---|---|---|
| row_major (page hit) | 8 | **570.2** | **95.0%** | **571.2** | **95.2%** | 48.9 |
| row_major | 16 | 570.3 | 95.0% | 571.3 | 95.2% | 48.9 |
| row_major | 4 | 570.3 | 95.0% | 360.4 | 60.1% | 48.0 |
| incremental | 8 | 551.3 | 91.9% | 556.9 | 92.8% | 49.4 |
| incremental | 16 | 551.3 | 91.9% | 557.0 | 92.8% | 49.4 |
| incremental | 4 | 551.3 | 91.9% | 357.4 | 59.6% | 48.4 |
| col_major_interleaved (bank walk) | 16 | 311.3 | 51.9% | 331.7 | 55.3% | 49.8 |
| col_major_interleaved | 8 | 208.9 | 34.8% | 229.3 | 38.2% | 85.7 |
| col_major_interleaved | 4 | 196.6 | 32.8% | 213.8 | 35.6% | 70.6 |
| col_major (page thrash) | 16 | 262.1 | 43.7% | 262.1 | 43.7% | 96.0 |
| col_major | 8 | 163.8 | 27.3% | 172.0 | 28.7% | 96.0 |
| col_major | 4 | 98.3 | 16.4% | 102.4 | 17.1% | 96.0 |
| col_major, multi-ID (LFSR) | 8 | 163.8 | 27.3% | 172.0 | 28.7% | 96.0 |
| col_major, 8-cycle inter-burst gap | 8 | 163.8 | 27.3% | 172.0 | 28.7% | 96.0 |

All 14 points integrity-clean. Reading this table:

* **Page locality is the dominant term, not the controller.** The same silicon
  and the same settings give 95% on a page-hit stream and 17% on a page-miss
  one. A 5.6x spread from the ADDRESS PATTERN alone is the single most useful
  fact on this page: tune the address map before tuning the controller.
* **Bank interleaving recovers roughly half of the thrash penalty** (col_major
  17% -> col_major_interleaved 36% at AxLEN 4) because activates pipeline
  across banks instead of serialising in one.
* **Small-burst reads are LATENCY-bound, and that is a known bug.** AxLEN 4
  reads reach 60% against a 95% write on identical addresses. This is Little's
  law on the read generator's 8-outstanding-burst budget against pumice's
  ~49-cycle read latency, confirmed twice: a five-point AxLEN sweep that fits
  the model, and an outstanding sweep in which **AxLEN 2 and 4 both reach the
  same ~95.8% ceiling as AxLEN 8 once enough reads are in flight** (tables in
  *Status*). That recovery is what rules out a per-transaction penalty: nothing
  in the datapath limits small bursts. The generator budget is the proximate
  cause; the latency is the defect, and halving it to LiteDRAM's 24.7 cycles
  would make the shortfall disappear from AxLEN 4 up. Writes are immune because
  B returns at CAM commit, not after a DRAM round trip.
* **Multi-ID traffic and inter-burst gaps cost nothing** here; both land
  bit-identical to the fixed-ID back-to-back case, which says the reordering
  machinery is not the limiter at this operating point. That single-stream
  result is now generalised by the gap sweep below, which says WHY: one
  generator at gap 8 is still asking for more than the controller can deliver.

### How much idle the controller absorbs — the gap knee (2026-09-14; post-fix spot-check 2026-10-04)

192 points: N writers and N readers running CONCURRENTLY, one bank apiece,
inter-burst gap 0..15, three address orders, at 4+4 / 3+3 / 2+2 / 1+1 engines.
`bin/bank_gap_sweep.py`, plotted by `bin/plot_bank_gap.py`. The knee is the
largest gap whose read bandwidth is still within 3% of the gap-0 value:

| order | 4+4 | 3+3 | 2+2 | 1+1 |
|---|---|---|---|---|
| cacheline | 15 | 15 | 9 | 0 |
| row_major | 15 | 15 | 9 | 0 |
| col_major | 15 | 15 | 15 | 15 |

Read MB/s from gap 0 to gap 15: 1+1 row_major 574 -> 206 (36% retained), 2+2
575 -> 417 (73%), 3+3 565 -> 565, 4+4 559 -> 559.

> **Post-sdpram-fix spot-check (2026-10-04, `reports/bank_gap_sweep_postfix_2026-10-04.json`,
> 48 points at gaps 0/4/8/15, all integrity-clean): the knee did not move.**
> 4+4 reproduces the committed pre-fix record to the digit (bus 549.94 vs
> 549.86 MB/s — both round to 549.9 — wr 275.0 vs 274.9, knee 15). The
> incremental and row_major cells all match the published knees within the
> spot's gap resolution (4+4 = 15, 3+3 = 15, 2+2 bends between gap 8 and 15,
> 1+1 bends immediately — spot knee 0), and the post-fix col_major cells are
> flat at every generator count (knee 15), consistent with the table. Two
> caveats: per-direction rd/wr at 2+2/3+3 are not comparable to the committed
> 2026-09-14 `bank_gap_sweep.json` (the concurrent window measurement went
> through three versions — `3d6ad0093`, `6cac8cb83`, `326fab277`, the last two
> after the sweep — the old 2+2/3+3 rows measured the directions serially,
> which is why they sit at ~282 MB/s); and the committed pre-fix col_major rows
> read page-friendly-shaped (the 09-14 tool never applied the col_major order),
> so the col_major knee rests on the post-fix data plus the published table,
> not the old raw rows. Finally, 1+1 reads at gap 8 land on 299.6 MB/s in BOTH
> eras (both decline afterward) — the signature of tRTW=20 no longer colliding
> once the gap spaces the turns. The knee conclusion rests on the
> controller-side behavior, which the 2026-10-03 char matrix independently
> reproduced to the digit (close_page `col_major` bl8 read 195.2 MB/s on both
> the 2026-09-26 and 2026-10-03 images).

* **The knee rises with generator count, and that is the expected shape.** A
  gap only bends the curve once aggregate demand falls BELOW what the
  controller can deliver. At 4+4 even gap 15 leaves each generator at a ~52%
  duty cycle across four engines, so demand still exceeds the ceiling and
  nothing moves. **A flat curve at high generator counts is a result, not a
  broken axis** — and it means the 4-bit gap field cannot inject enough idle to
  starve four generators. To bend the curve there, the lever is the outstanding
  dial, not the gap.
* **col_major is flat at EVERY generator count** because it is page-miss bound
  at ~150 MB/s, 25% of peak: the DRAM is the limit, so generator pacing never
  becomes the binding constraint. Its flatness is the expected result, not a
  missing measurement.
* 22 of the 192 points carry mismatches and must not be read as clean operating
  points; they are the pumice BUG-014 (was PUMICE-037) configuration above. The plotter rings them.
  The bandwidth numbers themselves are real — those bytes did move.

### Both directions at once, in ONE measurement window

Every row above runs a write phase and then a read phase, so read/write
turnaround is never paid. These run both together, which is the workload the
reorder window exists for (re-measured 2026-10-04 on the 2026-10-03 post-fix
pumice image, `reports/concurrent_postfix_2026-10-04.csv` /
`multigen_postfix_2026-10-04.csv`; the 2026-09-10 values it reproduces are in
parentheses):

| load | write MB/s | read MB/s | **total** | % peak |
|---|---|---|---|---|
| 1 writer + 1 reader, row_major bl8 | 285.5 | 285.5 | **571.1** | **95.2%** (570.1) |
| 1 writer + 1 reader, incremental bl8 | 276.2 | 276.2 | 552.4 | 92.1% (552.6) |
| 1 writer + 2 readers, row_major bl8 | 189.9 | 379.9 | **569.8** | **95.0%** (570.2) |

**pumice holds ~95% of peak with one, two or three concurrent generators**, and
the split follows the generator mix rather than collapsing. For contrast, the
same harness driving LiteDRAM on the same board and PHY reaches 285.8 MB/s
total on the 1+1 case (re-measured 2026-10-04 on the post-fix LiteDRAM image;
285.6 on 2026-09-10) — pumice is **2.00x** there, which is the one place the
extra area pays for itself.

The `col_major` rows are deliberately absent from the concurrent table: those
families walk the whole device, so concurrent generators cannot be placed on
disjoint regions and the integrity check does not hold. They are reported as
not-measurable rather than quoted.

### What the three runtime axes are actually worth (2026-09-26)

The whole point of the research surface is that a policy can be switched on and
measured. It has now been measured, on silicon, 169 points at txn_scale=1000.
**Reordering is the only thing in this controller that pays; everything layered
on top of it is inert or harmful.**

**Axis 1 — scheduling.** `order_mode` at EQUAL page policy, which is the
comparison that had never been made (the `inorder` preset pins CLOSE page, so
the axis used to read as a ~16x deficit that was mostly page policy):

| config | incremental | col_major |
|---|---|---|
| `open_page` (FR-FCFS) | **561.3** | **195.2** |
| `inorder_open` | 143.0 | 102.4 |

**FR-FCFS is worth 3.9x on streaming, 1.9x page-hostile.** That is the reorder
window earning its CAMs, and it is the single biggest number on this page.

The axis-1 *sub*-policies are a different story: measured single-direction so
turnaround is not the limiter, **eight of ten land within ±0.3% of the
default**. `row_most_pending` is the only lever with real effect and it is a
net loss — +1.1% sequential, **−19.4% page-hostile**, +7,300 ACTs, 2.4x read
latency. It picks the bank with the most queued work rather than the one whose
row is already open, so it fights the page policy. Default oldest-first wins.

**Axis 2 — paging.** Every predictor within ±0.1% of plain open page. RBL was
retired on this evidence plus a workload built to suit it (see the Axis 2
table above); modes 4/5 are kept pending TASK-013.

**Axis 3 — refresh**, measured on OPEN page because the stock `refresh` profile
pins CLOSE (~46 MB/s) and measures refresh where it matters least:

| config | row_major | vs default |
|---|---|---|
| default tREFI | 572.0 | — |
| `refresh_credit_open` | 575.3 | +0.6% |
| `fast_refresh_open` | 536.6 | **−6.2%** |
| `slow_refresh_open` | **599.0** | **+4.7%** |

**Refresh costs 4.7% of streaming bandwidth**, and relaxing tREFI reaches
**599.0 MB/s = 99.8% of the 600 ceiling**. This is the ONE tunable on any axis
that pays — and it is a JEDEC timing parameter, not a predictor.

**Multi-ID traffic is bit-identical to single-ID** on every config. FR-FCFS
already reorders across the whole CAM regardless of ID, so ID diversity exposes
no new opportunity.

For a research controller this is a useful negative result, not an empty one:
the predictors' mechanisms demonstrably WORK — RBL moved thrash 100% -> 57.8% —
and still do not pay, because the precharge they save costs more in activates
than it returns.

> **One methodological warning, learned the expensive way.** RBL's area was
> recorded as 5,578 LUT from a standalone OOC synthesis of the table. Removing
> it from the integrated design returned **702 LUT** — the isolated figure
> over-stated the in-design cost by ~8x, because integrated logic shares and
> optimises across boundaries. Registers told the truer story (−1,521 FF, real
> state that cannot be shared away). Do not size a block from OOC synthesis and
> expect the design to give that back.

---

### What this establishes

The controller has seen silicon under a real DRAM at a real operating point,
across page-hit, page-miss, bank-interleaved, multi-ID, gapped, single-stream
and multi-stream loads, with data integrity checked byte-by-byte on every
point. The headline is not the 95% — it is that the 17% and the 95% come from
the same bitstream, and the table says which lever moved between them.
