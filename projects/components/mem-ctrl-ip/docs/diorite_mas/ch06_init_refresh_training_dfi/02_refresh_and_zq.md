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

# Refresh and ZQ: `mc_xddr4_refresh_ctrl` and `mc_xddr4_zq_ctrl` as diorite wires them

## Purpose

The refresh controller counts tREFI, keeps the backlog of pending refreshes and
the pull-in credit, and asks the scheduler for an all-bank refresh with a drain
window. The ZQ controller counts the ZQCS interval and asks the scheduler for a
short ZQ calibration. Both are common-ip blocks shared with andesite; their
behaviour, states, parameters and ports are in the shared chapter
[the DDR4 refresh and ZQ blocks](../../shared_mas/ch_xddr4_init_refresh/02_xddr4_refresh_zq.md).
Both are instantiated in `diorite_core`, outside the scheduler plane, which is
built with `HAS_REFRESH_CTRL` 0 so that its own refresh block is off
(`diorite_core.sv:906-974`).

## The refresh controller in diorite

### Figure 11.1: mc_xddr4_refresh_ctrl as diorite wires it (aclk): the tREFI countdown, the backlog, the request rule and the drain burst

![mc_xddr4_refresh_ctrl as diorite wires it](../assets/graphviz/63_diorite_refresh_ctrl.png)

**Source:** [63_diorite_refresh_ctrl.dot](../assets/graphviz/63_diorite_refresh_ctrl.dot)

Read it top to bottom. The interval and tRFC values, the demand flag and the
credit limits come in across the top. The reload value, shifted by the fine
granularity and derate factors, loads the tREFI countdown, whose expiry adds to
the backlog. The request rule combines the backlog, the credit and the demand
tracker into a request, and the drain quota gates the drain window. The request,
the drain window, the kind and the tRFC go to the scheduler; its grant comes
back.

`u_refresh` is at `diorite_core.sv:906-950`:

| Port | Connection in diorite |
|---|---|
| `t_refi_i` | `w_t_refi`: `TIMINGS_RFC_REFI.tREFI` (reset 0x0618 = 1560 cycles), or `T_REFI` under `FIXED_TIMINGS` |
| `t_rfc_1x_i`, `t_rfc_2x_i`, `t_rfc_4x_i` | `TIMINGS_RFC_REFI.tRFC` (reset 0x34 = 52), `TIMINGS_RFC_FGR.tRFC_2x` (0x20), `tRFC_4x` (0x16) |
| `fgr_factor_i` | `REF_FGR_CFG.fgr_factor` (reset 0 = 1x) |
| `trefi_pb_i`, `refpb_mode_i`, `grant_was_pb_i` | 0: REFpb is not DDR4 |
| `enable_i` | `init_done_o`: no refresh before init is done |
| `demand_i` | `w_demand`: any valid head record (Chapter 5) |
| `postpone_limit_i`, `pullin_limit_i`, `elastic_en_i`, `pullin_idle_streak_i`, `postpone_demand_streak_i`, `tcr_en_i`, `trefi_derate_i` | `REF_CTRL` fields (reset: limits 0, elastic off, idle streak 16, demand streak 1) |
| `refresh_burst_i` | `PHY_TIMING.refresh_burst` (reset 1) |
| `refi_reload_i` | the top-level port `refi_reload_i` |
| `refresh_req_o`, `refresh_drain_active_o`, `refresh_kind_o`, `refresh_bank_o` | to the scheduler plane's `refresh_*_i`; `refresh_grant_i` comes back from `refresh_grant_o` |
| `refresh_trfc_o` | `w_ref_trfc`, the plane's REF recovery time `t_rfc_i` |
| `pending_refreshes_o`, `obs_*` | `ref_pending_o`, `REF_STATUS`, `REF_STATS_REF`, `REF_STATS_POSTPONE`, `REF_STATS_PULLIN` and the Ocelus event |

: Table 11.1: `u_refresh` connections

With every credit field at its reset value 0 the controller is strict: one
refresh per tREFI, issued as soon as it is pending, with no postponing and no
pull-in. The postpone and pull-in limits, the elastic mode and the temperature
derate are run-time features; none is exercised at reset.

## The ZQ controller in diorite

### Figure 11.2: mc_xddr4_zq_ctrl as diorite wires it (aclk): periodic ZQCS request, deferred under demand when placement is 1

![mc_xddr4_zq_ctrl as diorite wires it](../assets/graphviz/64_diorite_zq_ctrl.png)

**Source:** [64_diorite_zq_ctrl.dot](../assets/graphviz/64_diorite_zq_ctrl.dot)

Read it top to bottom. The ZQ registers, the enable and demand, and the
scheduler's grant come in across the top. The ZQ request state machine counts
the interval down, asks for a ZQCS, waits for the grant, holds for tZQCS, then
reloads; with placement 1 and demand high it defers up to `overdue_max` cycles
and then asks anyway. The request goes to the scheduler's ZQ port and the
telemetry to the ZQ status registers. The LPDDR4 MPC latch is parked (dashed)
and its outputs are open on diorite.

`u_zq` is at `diorite_core.sv:952-974`:

| Port | Connection in diorite |
|---|---|
| `enable_i` | `w_zq_run` = `ZQ_CFG.zq_enable` & `init_done_o` & (memory type DDR4 or LPDDR4) (`:947-950`). `zq_enable` resets to 0: **ZQ is off out of reset** |
| `t_zqcs_interval_i` | `ZQ_INTERVAL.zq_interval` (32 bits, reset 0) |
| `t_zqcs_i` | `ZQ_CFG.t_zqcs` (reset 0x20 = 32 cycles); also given to the scheduler plane |
| `demand_i` | `w_demand` |
| `placement_i`, `overdue_max_i` | `ZQ_CFG.placement`, `ZQ_CFG.overdue_max` (both reset 0) |
| `zq_req_o`, `zq_grant_i` | the scheduler plane's ZQ port (`HAS_ZQ` 1) |
| `memtype_i`, `t_zq_i`, `mpc_opcode_i` | memory type; `ZQ_LP4_CFG.t_zq`, `zq_mpc_opcode` (the LPDDR4 MPC path, carried; `mpc_issuing_o` and `mpc_op_o` open) |
| `obs_busy_o`, `obs_zqcs_total_o`, `obs_interval_cnt_o`, `obs_overdue_o` | `ZQ_STATUS` (`zq_busy`, `zqcs_total`, `zq_overdue`), `ZQ_OBS_INTERVAL` |

: Table 11.2: `u_zq` connections

The scheduler plane issues the ZQCS (the plane's own ZQ handling, `HAS_ZQ` 1,
`t_zqcs_i`); the ZQ controller only asks for it. The initial ZQCL of the init
sequence is the sequencer's, not this block's (Chapter 10).

## Verification

`test_diorite_core[zq]` checks the ZQ rate at closed paging, and the top suite
has a ZQ CSR-path cell (Chapter 22). Under open-page (hybrid) paging the ZQCS
request is starved (ISSUE-038, Chapter 24); no committed test holds a ZQCS rate
under open-page paging.

## Open questions and stale comments

- ISSUE-038: in the top suite, with hybrid (open-page) paging and the ZQ
  interval set to 150 controller cycles, 2 ZQCS were issued in 2,553 cycles of
  traffic where the interval asks for about 17. The mechanism is not diagnosed.
  Candidates named in the tracker: the demand deferral (`ZQ_CFG.placement`)
  without an overdue bound taking effect, the maintenance request not forcing
  the rows closed on this plane, or the scheduler's page hold winning over the
  request. Refresh may have the same shape; it has not been checked.
- ZQ is off out of reset (`ZQ_CFG.zq_enable` 0 and `ZQ_INTERVAL` 0): a board
  bring-up has to set the interval and the enable.
