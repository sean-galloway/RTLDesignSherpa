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

# Runtime Configuration Reference

> Per §4.2 for the full CSR map and §4.3 for the config-drive model (fields drive the core live; no apply/commit step). This chapter is the **driver author's** cookbook for runtime tunables: what to tune, when, and what to watch for. Register access is the PeakRDL cpuif (`csr_write`/`csr_read`).

---

## Recommended Defaults

The Micro Architect's rule: a mode defaults to the recommended one. Every
policy field of pumice resets to its recommended value, so a controller that
software has given only its part timings runs the recommended configuration.

| Field(s) | Reset = recommended | What it selects |
|---|---|---|
| `PAGE_POLICY_CFG.policy_mode`, `PAGE_TIMEOUT_CFG.tr_init` | 3, 0 | fixed_open with no idle timer: open page plus the predictor-armed drain close |
| `REFRESH_TUNING.page_policy_or` | 0 | No static override (build default OPEN) |
| `SCHED_DIR_ADAPT` | en 1, idle 32, wr_lo 4, wr_hi 0, close 0, close_excl 0 | The adaptive read / write switch, no write-depth drain |
| `SCHED_DIR_STARVE.starve` | 128 | Starvation bound on the waiting direction |
| `SCHED_FAIR_CFG` | streak_en 1, streak_cap 32 | Row-hit streak cap |
| `SCHED_POLICY.fast_rd_release`, `.fast_rearm_span` | 1, 1 | Fast read release with the span re-arm |
| `SCHED_POLICY.dual_issue` | 1 | The row lane (CSR reset ruling, 2026-12-17; was 0). Inert until `DFI_PHASE.row_phase` is moved off both column phases |
| `AGG` | enable 1, age 16, bypass_thresh 0, idle 2 | Aggregation on, if built |
| `REF_CTRL` | mode 0, credits 0 | REFab at the programmed tREFI, strict |
| `ADDR_MAP` | bank_lsb = `COL_WIDTH`, hash off | Row-major |

: Table 6.2.1: Policy resets (recommended values)

Two fields are not policy but configuration (Micro Architect CSR reset
ruling, 2026-12-17):

- **`DFI_PHASE.row_phase`** resets 0, the column phases' value, so the row
  lane that `SCHED_POLICY.dual_issue` enables at reset stays inert until
  software moves it. Placing it off both column phases is a PHY decision;
  the board host writes `row_phase` 1.
- **`DFI_PHASE.gear_ratio`** is read-only, driven by the build:
  log2(`DFI_RATE`), the same constant the DFI plane runs. It reads 1 on a
  `DFI_RATE` = 2 build and 2 on a `DFI_RATE` = 4 build; a write is ignored,
  so there is nothing to program. `DFI_PHASE.bl` resets 8 and must match the
  MR0 burst length.

The JEDEC timing, init-wait and MR resets are placeholders, not a part: derive
them from the datasheet and the MC clock ([§5.1](../ch05_programming/01_initialization.md)).

## Bring-Up Configuration Order

1. **Family, PHY tuple and address map**: `PHY_TIMING`, `DFI_PHASE`,
   `ADDR_MAP`. Change the address map only before traffic.
2. **JEDEC timings**: the `TIMINGS_*` registers, `INIT_TIMING0/1`.
3. **Mode registers**: `MR0`..`MR3` (DDR2) or `LP_MR*_OP` (LPDDR2).
4. **Restart init** with a `CTRL.init_force_restart` edge and wait for
   `STATUS.init_done`.
5. **Optional**: `DFI_PHASE.row_phase` (arms the row lane, `dual_issue`
   resets 1), refresh credits (`REF_CTRL`), page mode.

Each write is live at the core boundary at once; there is no apply step
([§4.3](../ch04_apb_config/03_runtime_overrides.md)).

## Address-Map Tuning (single knob)

Address mapping is `ADDR_MAP.bank_lsb` plus the optional XOR hash:

```c
// Row-major: bank field above the whole column
csr_write(ADDR_MAP, BANK_LSB(COL_WIDTH));

// Bank interleave: bank field just above one DRAM burst's columns
csr_write(ADDR_MAP, BANK_LSB(log2(DRAM_BL)));

// XOR hash on top of any placement
csr_write(ADDR_MAP, BANK_LSB(COL_WIDTH) | HASH_EN | HASH_SEED(seed));
```

The mapper clamps `bank_lsb` to [0, `COL_WIDTH`]. Keep
`log2(DRAM_BL) <= bank_lsb` so a DRAM burst stays in one bank and one record's
page chunk: the mapper indexes device words, so a burst spans `DRAM_BL` columns
(pumice BUG-022). `bank_lsb` also sets the page chunk the intakes cut records
at, so a smaller value means more, shorter records per transfer.

## Page Policy

| `policy_mode` | Name | Behaviour |
|---|---|---|
| 0 | build default | OPEN |
| 1 | static_open | Rows stay open until a conflict or refresh |
| 2 | static_close | Every column auto-precharges |
| 3 | fixed_open (reset) | Open page; `tr_init` > 0 adds an idle-close timer; the predictor arms close-on-drain per bank |
| 4 | drain_timeout | Auto-precharge on a known conflict plus a history-gated drain close |
| 5..7 | retired | Fall through to the build default |

: Table 6.2.2: Page-policy modes

`REFRESH_TUNING.page_policy_or` (1 OPEN, 2 CLOSE) is the older static
override. The adaptive modes adapt_time / adapt_access (old 4 / 5) and
rbl_static / rbl_dyn (6 / 7) are retired, with their table-shape fields.

## Scheduler Knobs That Exist on BANK_PICK

| Knob | Field | Effect |
|---|---|---|
| Direction switch | `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE` | When the bus turns between reads and writes; `wr_hi` / `wr_lo` add a write-depth drain, which a starvation turn outranks (ISSUE-020) |
| Streak cap | `SCHED_FAIR_CFG` | Bounds one row's column run while other ids wait |
| Fast read release | `SCHED_POLICY.fast_rd_release`, `.fast_rearm_span` | Reads skip the write-data lead after a write phase |
| Row lane | `SCHED_POLICY.dual_issue` | ACT / PRE beside a column |

: Table 6.2.3: Live scheduler knobs

`SCHED_POLICY.order_mode`, `prio_sub`, `row_sel`, `col_sel`, `access_pref`,
`qos_en`, `age_thresh` and all of `SCHED_WR_WM` are inert: they belonged to the
per-entry FR-FCFS core, which pumice no longer builds. In-order scheduling,
age-threshold boosting and QoS priority are not available.

## Characterization Sweep Order

| Order | Knob | Why |
|---|---|---|
| 1 | `ADDR_MAP.bank_lsb` | Largest effect on row hits and bank parallelism |
| 2 | `ADDR_MAP.hash_en` / `.hash_seed` | Breaks power-of-two stride hot-banking |
| 3 | `PAGE_POLICY_CFG.policy_mode`, `PAGE_TIMEOUT_CFG.tr_init` | Paging for the workload mix |
| 4 | `SCHED_DIR_ADAPT` / `SCHED_DIR_STARVE` | Turnaround count against read latency |
| 5 | `SCHED_FAIR_CFG.streak_cap` | Fairness across ids against row hits |
| 6 | `REF_CTRL.postpone_limit` / `.pullin_limit` | Refresh latency against sustained bandwidth |

: Table 6.2.4: Characterization sweep order

## Telemetry to Watch

All free-running: read twice and subtract for a window. The `PERF_*` block
(`PUMICE_PERF_CNT` builds) gives a coherent snapped window instead.

| Telemetry | What it tells you | Tune |
|---|---|---|
| `OBS_ROW_HIT[bank]` | Per-bank row hits | Address map, page policy |
| `PAGE_STATS_{HIT,MISS,EMPTY}`, `SCHED_STATS_{ACT,PRE}` | Column count, cause of each ACT, closes | Page policy, `tr_init` |
| `REF_STATS_REF_BUSY` | Refreshes issued with work pending | `tREFI`, refresh credits |
| `STALL_*` | Stall-cause attribution | Whichever cause dominates (confirm by moving the knob) |
| `SCHED_BANK_CNT_*` | Records waiting per bank | Address map |
| `PERF_ROW_{HIT,EMPTY,CONFLICT}`, `PERF_RD_LAT_*`, `PERF_RDQ_OCC_*` | Read row outcome, AR-to-R latency, read occupancy | Page policy, `RD_RET_DEPTH` at build |

: Table 6.2.5: Telemetry

AXI-side latency and queue occupancy outside the controller are measured by
`axi_bus_meter` and `axi_perf_latency_hist` in the characterization harness.

## Workload Recipes

### Streaming (DMA, video)

```c
csr_write(ADDR_MAP, BANK_LSB(COL_WIDTH));                  // row-major, before traffic
csr_write(REF_CTRL, POSTPONE_LIMIT(6) | PULLIN_LIMIT(8));  // refresh into idle time
// page mode, direction switch, streak cap and fast release: leave at reset
```

### Many Concurrent Masters

```c
csr_write(ADDR_MAP, BANK_LSB(COL_WIDTH) | HASH_EN | HASH_SEED(seed));
// keep SCHED_FAIR_CFG on; lower streak_cap if one stream starves the others
```

### Latency-Bounded

```c
csr_write(SCHED_DIR_STARVE, STARVE(128));                  // tighter turn bound
csr_write(REF_CTRL, POSTPONE_LIMIT(0) | PULLIN_LIMIT(0));  // strict refresh
```

There is no in-order mode on BANK_PICK; ordering is AXI's (per id, per
direction).

## Open Questions / Future Work

- **QoS priority.** `AxQOS` reaches the records but not the pick.
- **Profile select.** One field that switches all knobs at once would simplify
  firmware; not built.
