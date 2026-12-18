# ISSUE-025: windows mixed_bl8 -- pumice reads 418 MB/s where granite reads 579 on the same record store

> Filed 2026-12-17, found writing the 2026-12-17 three-way comparison.

**Priority:** P3 -- one cell, deterministic; no integrity effect.
**Status:** open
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
