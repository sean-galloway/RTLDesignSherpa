<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/sean-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/sean-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

> **Common-ip block.** The RTL is `mc_global_timers` (`common-ip/rtl/fub/mc_global_timers.sv`), built as `u_global_timers` inside `mc_scheduler_plane` (`mc_scheduler_plane.sv:1002-1008`). Its general description is owned by [common_mas Chapter 4 — Scheduler Plane and Pick Machinery](../../../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md); [ch02/10](10_xbank_timers.md) covers the counter mechanics in more detail. This chapter keeps the pumice provenance and measured history.

# Global Timers (`mc_global_timers`)

**Module:** `mc_global_timers.sv`
**Location:** `common-ip/rtl/fub/`
**Category:** FUB
**Parent macro:** `mc_scheduler_plane`
**Status:** implemented (v2 H)

## Purpose

Controller-wide constraint trackers that span banks. Where
`mc_bank_timers` holds per-(rank, bank) JEDEC "safe" countdowns,
`mc_global_timers` holds the **windows that apply across banks** — some
per-rank (device-local limits), some truly global (shared DQ bus):

| Constraint | Meaning                                              | Tracked as                                            |
|------------|------------------------------------------------------|-------------------------------------------------------|
| **tFAW**   | At most 4 ACT commands within `t_faw_i` cycles       | Per-rank: a 4-deep sliding window of countdown timers |
| **tRRD**   | Minimum cycles between any two ACT commands          | Per-rank: single countdown, reloaded on each ACT      |
| **tWTR**   | Cycles after a WR before any RD                      | Global: single countdown, reloaded on each WR         |
| **tRTW**   | Cycles after a RD before any WR                      | Global: single countdown, reloaded on each RD         |
| **tCCD**   | Cycles between back-to-back column (RD/WR) commands  | Global: single countdown, reloaded on each RD *and* WR |

tFAW and tRRD are **per-rank** because they enforce device-local
thermal/power limits — each rank has its own 4-deep tFAW slot array and its
own tRRD countdown, so multi-rank silicon meters each device
independently. tWTR, tRTW, and tCCD are **global** because they gate the
shared DQ bus, which every rank contends for.

The FUB exposes `_window_ok` flags to the scheduler:

```
tfaw_window_ok_o [NUM_RANKS]   // per-rank: 1 = at least one tFAW slot is at 0
trrd_window_ok_o [NUM_RANKS]   // per-rank: 1 = tRRD has elapsed
twtr_global_ok_o               // global : 1 = tWTR has elapsed
trtw_window_ok_o               // global : 1 = tRTW has elapsed
tccd_window_ok_o               // global : 1 = tCCD has elapsed
```

All five `_window_ok` outputs are strict-flop registered, and they are
registered from the **next** state of their counters, not the current one. That
distinction is the block's contract: a consumer may gate on these outputs alone
and every JEDEC window is satisfied. Nothing further is required of it.

It was not always so. The outputs used to be flopped from `r_*_cnt == 0`, the
state they were about to replace, which left every gate open for exactly one
cycle after the command that should have closed it -- a tCCD of 2 and a tRTW of
1 both honoured as 1. Both consumers had grown compensating logic for it
(`mc_cmd_arb_frfcfs` stopped using `tccd_ok_i` for gating altogether, and added
fire-history terms to the turnarounds after a board ILA capture showed a tRTW of
20 honoured as 1), while tFAW and tRRD had no compensation and were simply
exposed. The counters and the readiness flags are now derived from one
next-state function, so there is no second derivation to fall out of step. See
pumice ISSUE-018 and `formal/mc_common/mc_global_timers`, whose proof assumes only
what these outputs publish.

Default after reset is `'1` / `1'b1` (all windows open), which is correct given
no ACTs/WRs/RDs have been issued.

## Timer mechanics

All timers are 8-bit down-counters that saturate at 0 (they decrement each
`mc_clk` while non-zero). Reload values come in on the `t_*_i` ports:

- **`evt_act_i`** (with `evt_act_rank_i`): installs `t_faw_i` into the
  targeted rank's tFAW slot named by the registered pick `r_slot_pick` (the
  slot with the smallest remaining count, chosen a cycle ahead), and reloads that rank's tRRD with `t_rrd_i`.
- **`evt_wr_i`**: reloads the global tWTR (`t_wtr_global_i`) *and* tCCD
  (`t_ccd_i`).
- **`evt_rd_i`**: reloads the global tRTW (`t_rtw_i`) *and* tCCD
  (`t_ccd_i`).

`tfaw_window_ok_o[r]` is high when rank `r` will have at least one tFAW slot at
0 next cycle (i.e. fewer than 4 ACTs will still be inside the window when a
command issued now would land). On an ACT the slot being reloaded does not count
as free, since it is about to hold `t_faw_i`.

Every `_ok` flag tests the next count against 1, not 0 (`event ? (reload <= 1) : (count <= 2)`), so a window loaded with N on the command at cycle E opens at E + N: a programmed N is enforced as N, not N + 1 (memory-controllers BUG-004, 2026-11-18; `mc_global_timers.sv:242-290`).

## Observability

Combinational `obs_*` "non-zero" flags mirror each counter for CSR/debug
observation. They read the current counter state, and because the `_window_ok`
outputs are now registered from the next state, the two views are **aligned in
the same cycle** -- `*_window_ok` equals `!obs_*_nz` throughout. They used to be
one cycle apart, which is the same lag that was the bug; a debug read that
disagreed with the gate would misdirect any investigation of a spacing
violation. Asserted in `formal/mc_common/mc_global_timers`.

```
obs_faw_nz_o  [NUM_RANKS]   obs_trrd_nz_o [NUM_RANKS]
obs_twtr_nz_o               obs_trtw_nz_o               obs_tccd_nz_o
```

## Parameters

| Parameter   | Default | Purpose                        |
|-------------|---------|--------------------------------|
| `NUM_RANKS` | 1       | Per-rank tFAW/tRRD array depth |
| `NUM_BANKS` | 8       | (`BKW` derivation)             |
| `NUM_BG`, `BGW`, `HAS_LS_PAIRS` | 4, 2, 0 | DDR4 long/short and bank-group windows; not built at `HAS_LS_PAIRS = 0` (pumice), outputs constant 1 |

## Scope

- **Per-rank tFAW / tRRD** are implemented (v2 H). Multi-rank silicon may
  still need the per-rank windows tightened against rank-level scheduler
  coordination.
- **tCCD is tracked here** now (it was previously baked into burst-length
  pacing in the scheduler).

## Tests

The pumice-area `test_global_timers.py` was removed from the pumice area 2026-10-13 (pumice tests target only pumice DUTs); no common-ip replacement exists yet (scoria and andesite each keep an `mc_global_timers` FUB test). It covered `smoke`, `tfaw_4_acts`,
`trrd_spacing`, `twtr_after_wr`, `trtw_after_rd` (plus tCCD coverage as the
suite is extended for the v2 H additions).
