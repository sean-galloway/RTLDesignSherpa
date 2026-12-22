# ISSUE-025: pumice's read priority is built on -- should it be the runtime `SCHED_POLICY.dir_mode`, reset 0?

> Retitled 2026-12-21 (Micro Architect). Filed as "windows mixed_bl8 -- pumice
> reads 418 MB/s where granite reads 579 on the same record store"; that
> comparison is gone (see "Status 2026-12-20"). What is left is pumice only:
> re-measure read priority off and `wr_batch_max` 0 on today's build, then rule.

> Filed 2026-12-17, found writing the 2026-12-17 three-way comparison.

**Priority:** P3 -- one cell, deterministic; no integrity effect.
**Status:** closed (no change, 2026-12-21)
**Owner:** Micro Architect (decision)

## Observation

`windows` / `mixed_bl8` (four threads, writers and readers on paired banks one
row apart, at the same time), shipped defaults, Nexys A7 75 MHz:

| build | granite W / R | pumice W / R |
|---|---|---|
| `sku75iss018` (2026-12-16) | 270.9 / 579.4 | 272.1 / 418.4 |
| `sku75fin` (2026-12-17) | 270.9 / 579.1 | 272.1 / 418.5 |

The two are within 1% of each other on every other cell of the eight profiles.
Granite reached 579 with ISSUE-018's fix (DIR_ADAPT with no batch cap and
rd_prio off: a turn to the reads now stands). Pumice read 418 / wrote 272
before that fix too (pumice c31, noted in MC-045's board record), so it is not
an ISSUE-018 effect, and the repeat to 0.1 MB/s across two days and two
bitstreams says it is not a per-programming bimodal (ISSUE-009 class).

## Question

Which default differs (direction policy, read priority, batch cap, or a
pick-core difference that survived the record-store merge), and whether
pumice should take granite's setting. Start: diff the two controllers'
direction-control CSR resets and the `windows` mixed cell in the char-perf
proxy with granite's resets loaded into pumice.

## Diagnosis (2026-12-17)

**Cause: pumice runs read priority; granite does not.** Pumice ties it on at
build time (`pumice_core.sv` `localparam bit BP_RD_PRIO = 1'b1`, into
`sched_rd_prio_en_i`). Granite reads it from `SCHED_POLICY.dir_mode`, reset 0.
In read-priority mode a write head that waits `wr_starve` (512) cycles gets a
write hold of up to `wr_burst` (128) columns, landing inside the read stream:
on `mixed_bl8` the reads' span stretches from 9,049 to 11,658 cycles and the
writes still finish later (18,773 against 18,251). The symmetric adaptive
switch (DIR_ADAPT) lets the reads run through.

Not the cause: the batch cap. Pumice's `SCHED_WR_WM.wr_batch_max` (reset 16;
granite's cap is a build constant 0) is not read in read-priority mode
(`r_batch_done` takes `wr_burst_i` there), and pumice reads 422.9 MB/s at caps
0 / 16 / 64 / 255 alike.

Evidence: the char-perf proxy reproduces the board (pumice 272.2 / 422.9,
granite 269.3 / 543.2). Host knob added for the A/B: `TEST_WR_BATCH_MAX`
(`pumice_char.py`, `Pumice.set_sched_wr_batch_max`; unset = not written).

| proxy, 285 cells, union MB/s | mean | worst | best | cells < -1% | cells > +1% | mismatches |
|---|---|---|---|---|---|---|
| granite, read priority ON (`TEST_READ_PRIORITY=1`) vs granite | -0.24% | -16.13% | +0.14% | 13 | 0 | 0 |
| pumice, read priority OFF, cap 16 (its reset) vs pumice | (defaults) -0.26% | -27.66% | +21.16% | 2 | 3 | 0 |
| pumice, read priority OFF, cap 0 vs pumice | +0.28% | -0.18% | +19.28% | 0 | 13 | 0 |
| pumice, read priority OFF, cap 0 vs granite | +0.00% | -0.25% | +2.03% | 0 | 1 | 0 |

(Pumice read priority off was a scratch-worktree build, `BP_RD_PRIO = 0`;
the cap-16 row ran the 92 `defaults` cells' comparison shown, the others all
285.) The cap-16 losses are `multigen` / `concurrent` col_major_bl8 (-27.7 /
-21.6%): with read priority gone the cap becomes live, the same loss
MC-045 measured for small caps on granite. Read priority off with no cap
loses nothing anywhere, gains the mixed window +19% (reads 423 -> 544) and
`multigen` / `concurrent` 1.4-3.1%, and makes pumice granite's figures.

## Recommendation (for the Micro Architect)

Make pumice's read priority the runtime CSR granite already has
(`SCHED_POLICY.dir_mode`, with `SCHED_DIR_RP` wr_starve / wr_burst), reset 0,
and reset `SCHED_WR_WM.wr_batch_max` to 0 -- both settings as config bits,
defaulting to the measured best. Then the full cycle: regenerate the CSRs,
clean-all FULL regressions, the proxy, the Nexys A7 board, formal
(`mc_cmd_arb_bank` rdprio stays exercised through the CSR).

## Starvation bound at 64 or less (2026-12-17)

The Micro Architect: 512 cycles of writes held is far too long; it should
never exceed 64. Measured on the proxy (285 cells each, 0 mismatches; host
knobs `TEST_WR_STARVE` / `TEST_WR_BURST` for `SCHED_DIR_RP`,
`TEST_DIR_STARVE` for `SCHED_DIR_STARVE`, all unset = not written).

Read priority, against granite's default (read priority off):

| wr_starve / wr_burst | mean | worst | mixed_bl8 reads MB/s | cells < -1% |
|---|---|---|---|---|
| (off) | 0 | 0 | 543 | 0 |
| 512 / 128 (reset) | -0.24% | -16.1% | 422 | 13 |
| 64 / 128 | -0.64% | -35.8% | 232 | 19 |
| 32 / 128 | -0.59% | -30.6% | 233 | 19 |
| 16 / 128 | -0.55% | -27.7% | 232 | 19 |
| 64 / 32 | -1.20% | -40.2% | 271 | 19 |
| 64 / 16 | -1.17% | -32.3% | 328 | 19 |

Pumice built with `BANK_WR_STARVE` 64 matches the granite 64 / 128 row
(-0.64%, -35.9%). No cell gains in any row: a shorter bound starts more forced
write runs, and each pays two bus turnarounds.

DIR_ADAPT (the default mode), `SCHED_DIR_STARVE.starve`, against its 512 reset:

| starve | mean | worst | best | cells < -1% / > +1% |
|---|---|---|---|---|
| 128 | -0.09% | -5.8% (concurrent row_major_bl8) | +3.2% | 8 / 3 |
| 64 | -0.26% | -12.4% (concurrent row_major_bl8; multigen row_major -11.7%) | +3.7% (mixed_bl8 reads 543 -> 572) | 8 / 3 |
| 32 | -0.67% | -29.3% (multigen row_major_bl8) | +3.9% | 8 / 3 |

Pumice with read priority off, no batch cap, starve 64: -0.25% / -12.4% /
+3.7% against the same at 512 (and the same eight losing cells).

The proxy reports bandwidth only, so what the bound buys in worst-case write
wait is not measured here; the board's histogram is read-latency only.
Open for the Micro Architect: what the 64-cycle limit protects (write latency
for a client, a forwarding / ordering window, fairness), which sets whether
the eight cells' loss is the price or the bound should be measured another way.

## Write-starvation bound sweep, 8 to 512 in steps of 8 (2026-12-17)

The Micro Architect's guide: at a high reads:writes ratio (128:1) a 512 bound is
fine; at 2:1 the writes should wait 32 / 64 at most, so they do not sink deep in
the queues and stall the engines writing. Measured: granite at its power-on
settings (DIR_ADAPT), `SCHED_DIR_STARVE.starve` = 8, 16, ..., 512 (configs
`dstarve<N>`), profiles `wrbound_r1/r2/r4/r8` = one writer at its built
outstanding (32; the store holds 16 records, reads and writes together)
against 1 / 2 / 4 / 8 readers (r8 on a NUM_GEN 8 build), the four bl8
families. 1,024 cells, 0 mismatches; `dstarve512` reproduces `concurrent` /
`multigen` defaults to the 0.1 MB/s. New proxy columns: AW->B (and AR->R)
exact mean / max and log2-bin p99, the writer's W backpressure share.
CSVs `dv/tests/perf/csv/granite_char_perf_wb_r124.csv`, `..._wb_r8.csv`.

1. **No step; a slope that steepens below 48.** Union against the 512 reset,
   row_major 1:1 / 2:1: 256 -2.1 / -1.4%, 128 -5.8 / -4.8%, 64 -12.4 /
   -11.7%, 32 -23.0 / -29.3%, 16 -33.0 / -40.0%. Incremental 2:1: 128 -2.4%,
   64 -6.3%, 32 -27.7%.
2. **The worst write wait is lowest near 128, not 64.** row_major 1:1: 621
   cycles at 512, 252 at 128, 275 at 64, 431 at 32, ~4,400 at 16 (2:1 the
   same shape, ~8,800 at 16). Under ~32 the bus turns so often that the
   writes get less service, not more.
3. **The worst starvation is out of the bound's reach.** col_major at every
   ratio and row_major at 8:1 are identical from 8 to 512: worst write wait
   3,318 / 6,509 / 12,890 / 25,620 cycles (col_major 1:1..8:1), 17,232
   (row_major 8:1); writer W backpressure 73-89%. The bound is a gap between
   write COLUMNS (`r_oth_wait` clears on any column of the waiting side) over
   writes that hold a store record (`w_oth_live`); hypothesis, not yet seen in
   waves: there the 16 records fill with reads and the writes wait at the
   intake, invisible to the counter.

Recommendation: if the bound is tightened, 128 (the worst-wait minimum, -2 to
-6% union on the cells it touches). Item 3 is the engines-stall case and needs
a store-side remedy (intake writes counted live, or a write slot reservation),
which is shared record-store RTL (granite, pumice, gabbro): for the Micro
Architect's ruling.

## Status 2026-12-20

The title's comparison no longer exists. Everything above is granite on the
record store with DIR_ADAPT (12-15 to 12-18). Since then:

- **12-17, 4c7edbe19:** `SCHED_DIR_STARVE` reset 512 -> 128 on granite and
  pumice (the sweep's recommendation, approved). **12-18, b1a0f1b84:**
  BUG-020 fixed sweep item 3 (the starvation bound could not turn the bus
  for a row-only direction): worst write wait 25,620 -> 628 cycles. On that
  build record-store granite fell to pumice's mixed_bl8 figures (reads
  579 -> 425), so the 579 / 418 gap closed by moving granite, not pumice.
- **12-18, 959490acf:** granite back on the per-bank FIFO store; DIR_ADAPT,
  `SCHED_DIR_STARVE` and `SCHED_FAIR_CFG` are gone from granite.
  `DIR_BATCH_MAX` is 255. Item 3's "shared record-store RTL" is now pumice
  only.
- **12-20, d553caf7a:** granite's `SCHED_POLICY.dir_mode` stays at reset 0
  (symmetric; the 11-24 rule), and the characterization host programs read
  priority (`SCHED_DIR_RP` wr_burst 32, wr_starve 512 / 1,024) per cell from
  `build-perf/host/cell_tuning.py` (14 entries after the board prune).
  Board `sku75celltune`, `windows` / `mixed_bl8` W / R: granite 201 / 201 at
  power-on, 232 / 416 tuned; pumice (`sku75b20`) 276 / 424.

What is left, pumice only: pumice still builds read priority on
(`pumice_core.sv` `BP_RD_PRIO = 1'b1`) with `BP_DIR_ADAPT = 1'b1`. The
recommendation above (make pumice's read priority the runtime
`SCHED_POLICY.dir_mode`, reset 0, `wr_batch_max` reset 0) has no ruling and
was measured before the BUG-020 fix and the 128 reset, so it needs
re-measuring first. Granite's remaining mixed_bl8 gap to pumice (0.926 on
the board) is a FIFO-store question, tracked in the comparison doc, not
this issue.

## Re-measured 2026-12-21

RTL perf proxy, 285 cells each, 0 mismatches. Baseline: today's pumice
(identical to the 12-18 CSV in all 285 cells). Read priority off = the same
sources with only `BP_RD_PRIO = 0`. CSVs `pumice_char_perf_i25_{base,rp0c0,rp0c16}.csv`.
No Ramulator2 run: there is no pumice model yet (MC-053 step 4).

| read priority off, with | mean | worst | best | cells < -1% / > +1% | worst write wait, cycles |
|---|---|---|---|---|---|
| `wr_batch_max` 0 | 0.00% | -0.16% | +0.36% | 0 / 0 | 630 -> 628 |
| `wr_batch_max` 16 (its reset) | -0.13% | -26.10% (multigen col_major_bl8) | +20.57% (windows mixed_bl8) | 8 / 3 | 630 -> 2,923 |

- **The 12-17 recommendation no longer holds.** Read priority off with no cap
  gained up to 19.28% then and gains nothing now. BUG-020's fix and the
  starve reset of 128 both landed in between; which one did it is not isolated.
- **The lever left is the batch cap, not read priority.** A cap of 16 takes
  windows / mixed_bl8 from 698.5 to 842.2 MB/s union (W 274.7 -> 286.6,
  R 423.8 -> 555.6) and costs concurrent / multigen col_major_bl8 20 to 26%,
  with write waits up to 4.6x longer.
- Write waits at one writer against 1 / 2 / 4 readers (12 cells, cap 0): within
  2 cycles of the baseline. 1:8 not run: the harness has four generators.

**Recommendation (for the Micro Architect):** leave pumice's RTL and resets as
they are. Take the batch cap to the model first (MC-053 step 4): is there a cap,
or a condition for applying it, that keeps the mixed_bl8 gain without the
col_major loss? Only that would justify a runtime mode.

## Ruling 2026-12-21 (Micro Architect): no change

Pumice's RTL and resets stay as they are. The batch-cap question belongs to the
pumice model (MC-053 step 4).
