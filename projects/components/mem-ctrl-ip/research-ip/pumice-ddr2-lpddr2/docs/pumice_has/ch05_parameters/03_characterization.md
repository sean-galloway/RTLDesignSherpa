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

# Characterization Knobs

The controller exposes the algorithmic choices that have research-backed alternatives as runtime CSR fields wherever that is safe, so one bitstream can be swept on representative traffic and defaults chosen from data. A few choices remain build parameters because they change the hardware. This chapter lists the knobs that exist in the 2026-12-17 RTL; the knobs earlier revisions proposed (`LOOKAHEAD_DEPTH`, `HAPPY_HYBRID`, `PAGE_PREDICTOR_TABLE_BITS`, `REFPB_POLICY`, `REFRESH_DEFER_MAX`, `TXN_QUEUE_DEPTH`, `AGE_MAX`) were never built or have been retired.

## Runtime Knobs

| Knob | Choices | Reset | Notes |
|---|---|---|---|
| `PAGE_POLICY_CFG.policy_mode` | 0 build default, 1 static_open, 2 static_close, 3 fixed_open, 4 drain-timeout | 3 | 5 to 7 retired (2026-09-26/27); mode 4 is in the RTL but not characterized on the record store (§5.4). |
| `PAGE_TIMEOUT_CFG.tr_init` | 0 to 255 idle cycles | 0 | 0 = no idle timer; the armed close-on-drain closes the row walk (pumice TASK-048). |
| `REFRESH_TUNING.page_policy_or` | 0/3 build default (OPEN), 1 OPEN, 2 CLOSE | 0 | Static override (§5.1). |
| `SCHED_FAIR_CFG.streak_en`, `streak_cap` | on / off, 0 to 255 columns | on, 32 | Row-hit streak cap with AXI-ID batch fairness (MC-037). |
| `SCHED_DIR_ADAPT.*`, `SCHED_DIR_STARVE.starve` | see §3.2 | en 1, idle 32, wr_hi 0, wr_lo 4, close 0, starve 512 | Read / write direction policy. |
| `SCHED_POLICY.dual_issue` | on / off | 1 (since 2026-12-17; was 0) | The row lane (needs `DUAL_ISSUE = 1`, DDR2, and a distinct `DFI_PHASE.row_phase`). |
| `SCHED_POLICY.fast_rd_release`, `fast_rearm_span` | on / off | 1, 1 | Fast command release and its span re-arm. |
| `REF_CTRL.mode` | build default / REFab / REFpb (LPDDR2) | 0 (REFab) | |
| `REF_CTRL.postpone_limit`, `pullin_limit` | 0 to 8 | 0, 0 | Refresh credits; 0 = strict. |
| `PHY_TIMING.refresh_burst` | 1 to 8 | 1 | REFs issued back to back per drain. |
| `ADDR_MAP.bank_lsb` (+ `hash_en`, `hash_seed`) | `log2(DRAM_BL)` .. `COL_WIDTH`, hash off / on | `0x0A` (row-major), off | `bank_lsb = COL_WIDTH` is row-major (best for streaming); lower values interleave banks and also shorten the record page chunk; `hash_en` defeats power-of-two strides. Keep `bank_lsb >= log2(DRAM_BL)` (pumice BUG-022). |
| `AGG.enable`, `age`, `bypass_thresh`, `idle` | see §6.3 | 1, 16, 0, 2 | Read only when `AGG_DEPTH > 0`. |

: Runtime characterization knobs

## Build-Time Knobs

| Parameter | Default | Notes |
|---|---|---|
| `NUM_ENTRIES` | 16 | Records per direction. |
| `RD_RET_DEPTH` | 32 (board 64) | Read bursts in flight. |
| `AGG_DEPTH` | 0 | Aggregation CAM depth (MC-044, deferred). |
| `RD_ISS_PIPE` | 0 | Registered read issue (MC-048). |
| `DFI_RATE` | 2 | DFI gear; set by the PHY. |

## Sweep Method

Characterization runs the same host program against the cocotb simulation and the Nexys A7 board (DDR2-300, BL4 on a x16 device, 75 MHz controller clock, `--txn-scale 4000`), over eight traffic profiles (including `windows`, `multigen`, `concurrent`, `half_burst`, `half_gap`, `half_threads`) in three page configurations (`defaults`, `open_page`, `close_page`). The method is in the handbook (the char-framework and UART-harness notes); the per-component suite is `make perf` in `dv/tests` (`dv/tests/perf/test_pumice_char_perf.py`).

## Measured Results for the Current Design

These are the record-store measurements recorded in the tracker. They compare builds; they are not absolute bandwidth figures, and each holds for the build and date shown:

| Date | Build | Result | Source |
|---|---|---|---|
| 2026-12-13 | c31 (record store + pumice BUG-036 fix), Nexys A7, 75 MHz | 193 board cells, 0 data mismatches; against i29 (BANK_PICK on the per-burst head-record CAM store, the 2026-12-08 default) mean +0.40%, worst -0.89%, none below -1%. Sim: 285 cells within 1% of i29 (worst -0.87%) | memory-controllers MC-043 |
| 2026-12-15 | MC-049 head-record formation stages, Nexys A7, 75 MHz | 289 board rows, 0 mismatches; every cell within -0.82% .. +0.99% of the previous board run | memory-controllers MC-049 |

At the board's 16-entry depth the record store measured level with i29 overall (within 1% per cell); MC-043's closing gate was exactly that. Absolute bandwidth numbers quoted elsewhere for pumice (for example in the component's `CLAUDE.md`) predate the record store and have not been re-stated for it here.

## Observability for Sweeps

The CSR exposes these counters (§6.3):

- `OBS_ROW_HIT0..7`: per-bank row hits, free-running (subtract two reads).
- `PAGE_STATS_HIT` / `PAGE_STATS_MISS` / `PAGE_STATS_EMPTY`: page-outcome counters.
- `SCHED_STATS_ACT` / `SCHED_STATS_PRE`: activations and closes.
- `REF_STATS_REF` / `REF_STATS_REF_BUSY`: refreshes, and those that fired with work pending.
- `STALL_*`: stall-cause attribution, priority-ordered (a high share shows a constraint was unsatisfied, not that relieving it would help).
- `SCHED_BANK_CNT_RD0..3` / `SCHED_BANK_CNT_WR0..3`: records per bank.
- `STORE_STATS_MERGE` / `STORE_STATS_RD_MERGE`: aggregation joins (`AGG_DEPTH > 0`; 0 otherwise).
- With `PUMICE_PERF_CNT = 1`, the PERF_* block: command counts by type, row hit / empty / conflict, AR stall cycles, read-queue occupancy (sum and max) and AR-to-first-R latency (sum and count), all snapped together by `PERF_CTRL.snap`.

The characterization harness also measures AXI latency and occupancy outside the controller (`rtl/amba/shared/axi_bus_meter.sv`, `axi_perf_latency_hist.sv`).

> **27 `OBS_*` registers were removed on 2026-09-28 (pumice BUG-020).** They were declared and readable but nothing drove them. `OBS_ROW_HIT0..7` was kept and is driven.
