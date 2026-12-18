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

# Build-Time vs. Runtime Configuration

This controller distinguishes between **build-time parameters** that set the silicon footprint and **runtime CSR registers** that select behavior within that footprint. The two planes serve different purposes and should not be confused. This chapter applies the principle to every configurable knob in the design.

## Principle

| Plane | What it controls | Frozen at | Cost of changing |
|---|---|---|---|
| **Build-time parameter** | Synthesized silicon footprint: signal widths, table depths, queue sizes, instantiation counts, encoder selection, MAX bounds of runtime values | Elaboration time | Full RTL rebuild + place-and-route + tape-out (silicon) or bitstream rebuild (FPGA) |
| **Runtime CSR register** | Behavior selection *within* the synthesized footprint: policy choices, threshold values, on/off toggles | Programmable while the controller is quiet (see Configuration Quiet Points) | One CSR write |

The architectural rule is straightforward: **if a knob is changing silicon area, it must be build-time. If a knob is only changing behavior of already-synthesized hardware, it must be runtime.**

## Why This Distinction Matters

A controller designed without this distinction tends to collapse one of two ways:

- **Too much build-time** — every algorithmic choice is a parameter that requires a new bitstream / silicon revision to evaluate. Characterization becomes impossibly slow; post-silicon debug becomes impossible. Most academic prototype controllers fall here.
- **Too much runtime** — every option is always synthesized, including ones that will rarely be used. Area balloons; timing closure suffers; the design becomes harder to verify because every code path is live. This is the failure mode of "ultra-configurable" commercial IP.

This controller targets the middle: **build-time picks what's physically present; runtime picks what's active.**

## The "Build-Time Enable + Runtime Select" Pattern

Many of this controller's knobs pair a build-time parameter that decides whether a piece of hardware exists with a runtime CSR field that decides whether it is used. A build with the parameter at 0 has no such hardware and the CSR field is inert. The pairs in the current RTL:

| Build-time parameter (default) | Runtime CSR field (reset) | What it gates |
|---|---|---|
| `DUAL_ISSUE` (1) | `SCHED_POLICY.dual_issue` (1 since the 2026-12-17 CSR reset ruling; was 0) | the row lane, a second command slot for ACT / PRE; runs only on DDR2 with `DFI_PHASE.row_phase` distinct from `rd_phase` and `wr_phase`, so it is inert at the `row_phase` reset (0) |
| `FAST_RD_RELEASE` (1) | `SCHED_POLICY.fast_rd_release` (1) | commands skip the `CMD_DELAY` write-data lead while no write is in the release line |
| `FAST_REARM_SPAN` (1) | `SCHED_POLICY.fast_rearm_span` (1) | the span re-arm of the fast release (memory-controllers BUG-009) |
| `RESTART_QUIESCE` (0) | `CTRL.restart_quiesce_en` (0) | quiescing before a runtime re-init |
| `AGG_DEPTH` (0) | `AGG.enable` (1), `AGG.age`, `bypass_thresh`, `idle` | the aggregation CAM (MC-044) |
| `PUMICE_PERF_CNT` (0) | `PERF_CTRL.snap` | the PERF_* counter block; `PERF_INFO.built` reads the parameter |
| `HAS_MON` (0) | `MON_*` | the Ocelus monitor bus |
| `HAS_LPDDR2` (1) | `CAL_CTRL`, `CAL_*` | the LPDDR2 ZQ and DQ calibration clients |

: Build-time enables with runtime selects

## The "Runtime Override of a Build Default" Pattern

The page policy has no build parameter; the engine is always present. `REFRESH_TUNING.page_policy_or` overrides the build default, which is OPEN (`PAGE_POLICY_BUILD_DEFAULT` in `pumice_top`):

```
Runtime CSR:   REFRESH_TUNING.page_policy_or [3:2]
               0 = build default (OPEN)
               1 = force OPEN
               2 = force CLOSE
               3 = build default (OPEN); the HAPPY_HYBRID encoding is retired
```

The runtime page-policy engine is selected separately by `PAGE_POLICY_CFG.policy_mode` (Ch 5.4).

Note that address mapping is **not** an example of this pattern. Earlier revisions exposed an `ADDR_MAP_SCHEME` build-time set plus an `ADDR_MAP_TUNING.scheme_or` runtime mux; both have been retired. Address mapping is now a single runtime placement knob — see "The 'Runtime Placement' Pattern" below.

## The "Runtime Placement" Pattern

Some knobs neither gate synthesized alternatives nor cap a synthesized MAX — they simply reposition a field within already-present combinational logic. There is no mux and no area choice; the same decode hardware produces different behavior depending on a runtime value.

Address mapping is the canonical case. `mc_addr_mapper.sv` decodes a flat AXI address into `{rank, bank, row, col}` from **one** runtime CSR field, `ADDR_MAP.bank_lsb`, which selects where the bank field sits in the byte-offset-stripped word address. The column fills below (`col_lo`) and above (`col_hi`) the bank; row/rank stack above at invariant positions. The classic "schemes" are just settings of `bank_lsb`:

```
Runtime CSR:   ADDR_MAP.bank_lsb [4:0]   (reset = 0x0A = COL_WIDTH = ROW_MAJOR)
               = COL_WIDTH               -> bank above whole column = ROW_MAJOR
               = log2(DRAM_BL)           -> minimal col_lo          = BANK_INTERLEAVE
               in between                -> partial interleave

Runtime CSR:   ADDR_MAP.hash_en [8], ADDR_MAP.hash_seed [23:16]
               folds row bits + seed into the bank index (= XOR_HASH),
               defeating power-of-two-stride hot-banking.
```

There is no build-time parameter and no scheme selector: `ROW_MAJOR`, `BANK_INTERLEAVE`, and `XOR_HASH` are all reachable by writing `bank_lsb` (and optionally `hash_en`/`hash_seed`) at runtime. The address-decode logic is combinational and always present.

`MEMTYPE` is likewise a runtime knob in this generation, not a build-time string. The core decodes `memtype_e` from the CSR field `PHY_TIMING.memtype` (`0 = DDR2`, `1 = LPDDR2`) — see `pumice_top.sv` `w_memtype`. There is no `MEMTYPE` build parameter that gates an encoder or step table; the DDR2 vs LPDDR2 behavior is selected at runtime within the synthesized datapath.

## The "Runtime Only" Pattern

Many knobs have no build-time presence at all: the JEDEC timings (`TIMINGS_*`, `INIT_TIMING*`), the MR values, the DFI phase and PHY latency fields, the refresh mode and credits (`REF_CTRL`, `REF_TIMING_PB`), the page policy (`PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG`), the streak cap (`SCHED_FAIR_CFG`), the direction policy (`SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`) and the ZQ / calibration timings (`CAL_*`). The hardware behind each is always built.

Some fields exist in the CSR map but are not read by the BANK_PICK core: `SCHED_POLICY.order_mode`, `prio_sub`, `row_sel`, `col_sel`, `access_pref`, `qos_en`, `age_thresh`, and `SCHED_WR_WM`. They were the per-entry arbiter's knobs (retired on pumice, MC-043) and are kept so the register map does not move.

## Configuration Quiet Points

The configuration fields are read by the core directly from the register block; there is no shadow copy and no `config_apply` strobe, so a write reaches the logic at once. The configuration registers are timed as false paths in the board XDCs (the Micro Architect's rule, 2026-11-08), so a change is safe only while the logic that reads it is quiet. Software owns the drain: change scheduler, page-policy, refresh, timing or address-map fields only when host traffic is stopped and the controller is idle. The MR values and `PHY_TIMING.memtype` take effect at the next init run (cold, or `CTRL.init_force_restart`).

Command and observation fields (`CTRL.init_force_restart`, `CAL_CTRL.cal_start` / `cal_abort` (single-pulse), `PERF_CTRL.snap`, the status and counter registers) have no quiet-point requirement.

## Summary

The following two chapters document this controller's complete configuration interface:

- **§5.2 Top-Level Parameter Table** — every build-time parameter, with its type, range, governing section, and (where applicable) the paired runtime CSR field.
- **§5.3 Characterization Knobs** — the subset of build-time + runtime knobs intentionally exposed for performance sweeping during silicon / FPGA characterization.

The full runtime CSR register map is in §6.3.
