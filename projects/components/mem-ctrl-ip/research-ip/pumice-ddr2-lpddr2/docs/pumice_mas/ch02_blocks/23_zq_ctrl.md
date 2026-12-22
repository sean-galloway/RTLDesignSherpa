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

> **Status (2026-10-11): this block lives in common-ip now.** The RTL is `mc_lpddr2_zq_ctrl`, slot 0 of `mc_training_plane`; the plane that composes it is documented in [common_mas Chapter 5 — mc_training_plane](../../../../../common-ip/docs/common_mas/ch05_training_plane/01_mc_training_plane.md). This chapter keeps pumice's provenance and measured history.

# ZQ Calibration Controller (`mc_lpddr2_zq_ctrl`)

**Module:** `mc_lpddr2_zq_ctrl.sv`
**Location:** `common-ip/rtl/fub/`
**Category:** FUB
**Parent macro:** `mc_training_plane`
**Status:** implemented and FUB-tested (LPDDR2); inert for DDR2 builds — no ZQ pin

> This FUB never emits a DRAM command. It raises a request, and on grant the
> arbiter issues the command from the FUB's payload verbatim. LPDDR2 has no
> ZQCS/ZQCL opcode, so both calibrations are MRW writes to MR10
> (OP = `8'h56` for ZQCS, `8'hAB` for ZQCL) — the FUB packs the MR index and
> OP into its row output and stops there.

---

## Purpose

Periodic ZQ calibration for LPDDR2, as maintenance traffic. JESD209-2F
§5.13.3 expects ZQCS (short) at regular intervals and ZQCL (long) to
re-establish the ±15% RON window after calibration has been deferred too
long. The block is a port of `scoria_zq_ctrl` to LPDDR2 semantics: wait the
programmed interval, ask for the bus, hold the post-grant quiet window,
start the next interval. It is deliberately small.

The run condition is `zq_en_i && init_done_i && (memtype_i ==
MEMTYPE_LPDDR2) && interval != 0`, so the block is completely inert for DDR2
builds. LPDDR2-S4 wants all banks precharged for ZQ and LPDDR2-N allows
Idle-or-Active; the conservative all-banks-idle grant contract the arbiter
enforces satisfies both.

## Parameters

| Parameter    | Default | Meaning                    |
|--------------|---------|----------------------------|
| `MR10_INDEX` | 10      | MR index for ZQ calibration; lands in `zq_row_o[13:8]`. |

## The Four FSM States

`r_state` is 2 bits. Unlike the FSM-free `mc_xddr2_refresh_ctrl`, this block has a
genuinely sequential lifecycle — wait, ask, hold, and a deferred-wait state
for the placement policy:

```text
ZQ_IDLE  — counting down r_interval to the next calibration
ZQ_REQ   — requesting the arbiter, waiting for grant
ZQ_HOLD  — granted; holding the post-grant quiet window before reload
ZQ_DEFER — interval expired but demand is high, holding off (Mode C)
```

- **`ZQ_IDLE`** decrements `r_interval`. On zero: if `zq_defer_en_i &&
  demand_i`, enter `ZQ_DEFER`; otherwise `ZQ_REQ`. The counter seeds from
  `t_zqcs_interval_i` at reset (not zero) so the first interval is full
  length even if enable comes up late — same latent-coupling removal
  scoria made.
- **`ZQ_REQ`** holds `zq_req_o` until `zq_grant_i`, then loads `r_hold`
  with `t_zqcs_i` or `t_zqcl_i` (selected by `r_is_zqcl`), bumps
  `r_total`, and enters `ZQ_HOLD`. While waiting with `demand_i` high,
  `r_overdue` sets — a request that withdrew itself under load would
  starve silently, so the starvation is made visible.
- **`ZQ_HOLD`** counts `r_hold` to zero, then returns to `ZQ_IDLE` and
  reloads `r_interval`. The hold itself does not block traffic; the block
  just declines to start the next interval early. The actual bus-quiet
  enforcement is the arbiter's job (below).

Every output (`zq_req_o`, `cal_busy_o`, the payload and the telemetry) is a
flop loaded from the state of the previous cycle (`mc_lpddr2_zq_ctrl.sv:175-196`),
so `zq_req_o` rises one cycle after the FSM enters `ZQ_REQ` and falls one
cycle after the grant, and `cal_busy_o` covers `ZQ_HOLD` one cycle late.
- **`ZQ_DEFER`** exits to `ZQ_REQ` when demand drops, when
  `zq_defer_en_i` is cleared, or when `overdue_max_i != 0 && r_defer_cnt
  >= overdue_max_i`. Any exit with `r_defer_cnt != 0` requests **ZQCL**
  instead of ZQCS — that is the escalation path. `r_overdue` is set the
  whole time the block sits deferred.

## Interface

### Run gating and configuration (from `CAL_*` CSRs via the training plane)

| Signal              | Direction | Width | Description                                           |
|---------------------|-----------|-------|-------------------------------------------------------|
| `mc_clk`            | in        | 1     | controller clock                                       |
| `mc_rst_n`          | in        | 1     | active-low reset                                       |
| `zq_en_i`           | in        | 1     | periodic ZQ enable (`CAL_CTRL.zq_en`)                  |
| `init_done_i`       | in        | 1     | scheduler init complete                                 |
| `memtype_i`         | in        | `memtype_e` | `MEMTYPE_LPDDR2` required                         |
| `t_zqcs_interval_i` | in        | 32    | MC cycles between calibrations; 0 disables              |
| `t_zqcs_i`          | in        | 16    | post-grant hold, ZQCS                                   |
| `t_zqcl_i`          | in        | 16    | post-grant hold, ZQCL                                   |
| `zq_defer_en_i`     | in        | 1     | Mode-C deferral under sustained demand                  |
| `overdue_max_i`     | in        | 13    | max deferral cycles; 0 = no cap                         |
| `demand_i`          | in        | 1     | read/write work queued; in pumice any schedulable record in either record CAM, the OR of `wr_sch_valid` and `rd_sch_valid` (`pumice_core.sv:1309`) |

### Arbiter handshake and telemetry

| Signal            | Direction | Width | Description                                           |
|-------------------|-----------|-------|-------------------------------------------------------|
| `zq_req_o`        | out       | 1     | request; high in `ZQ_REQ`                               |
| `zq_grant_i`      | in        | 1     | arbiter grant (single cycle)                            |
| `zq_op_o`         | out       | —     | always `OP_MRS` — LPDDR2 ZQ is pure MRW                 |
| `zq_bank_o`       | out       | 3     | 0; the MR index lives in the row field                  |
| `zq_row_o`        | out       | 18    | `{4'd0, MR10_INDEX[5:0], OP[7:0]}` — MRW row packing    |
| `zq_is_zqcl_o`    | out       | 1     | 1 = the current request is a ZQCL                       |
| `cal_busy_o`      | out       | 1     | high in `ZQ_HOLD`; the bus-quiet window                 |
| `obs_zqcs_total_o`| out       | 16    | calibrations issued since reset (`CAL_STATUS.zqcs_total`) |
| `obs_overdue_o`   | out       | 1     | interval expired without grant, or deferred (`CAL_STATUS.zq_overdue`) |

## Timing / Behavior

One grant per calibration. The interval reloads at the end of `ZQ_HOLD`, so
grant-to-next-request spacing is `t_zqcs_interval_i + hold` cycles.
`t_zqcs_interval_i` counts mc_clk cycles; convert from the JEDEC tZQCS
interval at the MC frequency.

Traffic blocking is the arbiter's job, not this FUB's. The training plane's
`cal_busy_o` (this block's `cal_busy_o` OR the DQ-cal FUB's busy) reaches the
scheduler plane as `maint_busy_i`. Pumice's pick core, `mc_cmd_arb_bank`,
blocks demand ACTs while it is high (`common-ip/rtl/fub/mc_cmd_arb_bank.sv:896`,
`:1850`); since memory-controllers BUG-015 (2026-12-17) it is not a term of
the maintenance grant (`:1612-1619`). Keeping a DQ-calibration MRR out of
this FUB's hold is the training plane's port ownership instead: a DQ-cal
request may take the port only while `zq_busy_o` is low, and a ZQ request
only outside a DQ calibration
([ch02/05](../ch02_macros/05_training_plane_macro.md)). The ZQ request
reaches the arbiter through the generic `maint_*` slot; the arbiter's
dedicated `zq_req_i` is tied 0 in pumice (`pumice_core.sv:1276`). The hold (`zq_busy_o`,
wired to the arbiter's `maint_hold_i`) blocks every command, refresh included
(memory-controllers ISSUE-023, 2026-12-21), and the command release line does not
re-arm its zero-delay path until `CMD_DELAY` cycles after the hold, so the hold is
not shortened between the pick and the DFI.

MR10 writes are transient commands: they flow through the arbiter
maintenance path and are never shadowed into the `mc_xddr2_mode_register` FUB, same
rule `mc_xddr2_init_sequencer`'s ZQ step follows today.

## Verification Notes (cocotb test plan)

`common-ip/dv/tests/fub/test_mc_lpddr2_zq_ctrl.py` tests the FUB, and
`common-ip/dv/tests/macro/test_mc_training_plane.py` tests it inside the
plane: ZQCS at the interval with the `{MR10, 0x56}` row and its hold window,
the Mode-C deferral through `demand_i` with the ZQCL (`0xAB`) release on loss
of demand and at `zq_overdue_max`, `zqcs_total_o` accounting, and the run
gating (no request before `init_done`, for DDR2, or with `zq_en` clear). The
pumice-area `test_pumice_zq_ctrl.py` was removed on 2026-10-13. The pumice
top-level `dv/tests/top/test_pumice_lpddr2_dq_cal.py` (2026-12-17) enables
periodic ZQ in its `cal_zq` cell, beside repeated DQ calibrations and
traffic, and checks the maintenance-port contract every cycle.

## Notes

- **ZQ never preempts.** It raises `zq_req_o` and waits, matching the
  family doctrine that maintenance is request-and-wait traffic.
- **`demand_i` is live.** Until 2026-10-29 the training plane grounded
  `demand_i`, which made Mode-C and the ZQCL escalation unreachable (pumice
  ISSUE-021). `pumice_core` now drives it from the record CAMs' valid
  vectors (`pumice_core.sv:1309`), so with `CAL_CTRL.zq_defer_en` set an
  interval that expires under load defers, and a deferral that ends with
  `r_defer_cnt != 0` issues ZQCL.
- **Overdue is a starvation indicator, not an error.** High `obs_overdue_o`
  under load says calibration is losing arbitration; it should be bounded
  by `overdue_max_i` or the workload starves ZQ entirely.

## Open Questions / Future Work

- **Multi-rank.** Single-rank today; the rank loop for a shared ZQ resistor
  is a documented `generate` hook.
