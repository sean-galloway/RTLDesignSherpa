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


# The Ocelus Plane as scoria Connects It

When `HAS_MON` is 1, `scoria_core` builds the family's monitor plane,
`mc_ocelus_plane`, as `u_ocelus_plane`
(`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:1585-1677`). The
module is described once in the shared chapter that follows this one, "The
Ocelus Plane, `u_ocelus_plane` (`mc_ocelus_plane`)". The shared chapter's
per-controller tap tables do not cover scoria; scoria's taps are here.

`HAS_MON` defaults to 0, and the Genesys2 rig builds 0. scoria builds no
`mc_perf_counters` block.

### Figure 15.1: mc_ocelus_plane in scoria_core: the AXI taps and the core event taps scoria connects

![mc_ocelus_plane in scoria_core: the AXI taps and the core event taps scoria connects](../assets/graphviz/83_scoria_ocelus_taps.png)

**Source:** [83_scoria_ocelus_taps.dot](../assets/graphviz/83_scoria_ocelus_taps.dot)

Figure 15.1 shows the taps. The plane observes the host AXI4 port and takes
event pulses from the scheduler plane, the store, the axi4-plane and the
maintenance blocks. Its packets leave on `m_axil_mon_*`; its counts return
to the `MON_*` status registers. The `MON_*` configuration fields arrive
packed as `mon_cfg_i` (`mc_mon_cfg_t`).

## Core event taps

| Plane input | Source in scoria_core | Meaning on scoria | Line |
|---|---|---|---|
| `ev_cal_err_i` | 0 | DDR3 has no DQ calibration block | `:1620` |
| `ev_zq_overdue_i` | `zq_overdue_o` (training plane) | a ZQCS is overdue | `:1621` |
| `ev_ref_pending_i` | `w_ref_pending` (refresh control) | refresh backlog | `:1622` |
| `ev_aw_ragged_i` | `w_ev_aw_ragged` = the axi4-plane's `dbg_aw_slverr_o` (`:752`) | an AW was answered SLVERR | `:1623` |
| `ev_rd_beat_lost_i` | `w_ev_rd_beat_lost` | a read beat was lost | `:1624` |
| `ev_ret_orphan_i` | `w_ev_ret_orphan` = the axi4-plane's `dbg_ret_orphan_o` (`:754`) | a returned beat with no return entry | `:1625` |
| `ev_init_done_i` | `init_done_o` | initialization complete | `:1626` |
| `ev_init_state_i` | 0 | the DDR3 init sequencer exports no state | `:1627` |
| `ev_dir_flip_i`, `ev_dir_i`, `ev_dir_cause_i`, `ev_dir_batch_i` | the scheduler plane's direction debug outputs (`:1366-1369`) | direction flips of the pick | `:1628-1631` |
| `ev_cmd_accept_i`, `ev_cmd_accept_op_i` | `w_ev_accept`, `w_ev_accept_op` | a command accepted at the pick | `:1632-1633` |
| `ev_accept_to_pre_i` | `w_ev_to_pre` | | `:1634` |
| `ev_store_wr_full_i` | `w_ev_aw_stall` (store) | write store full | `:1635` |
| `ev_store_rd_full_i` | `w_ev_ar_stall` (store) | read store full | `:1636` |
| `ev_ring_full_i` | `w_ev_ring_full` (`:751`) | no free return FIFO entry | `:1637` |

: Table 15.1: Core event taps of the Ocelus plane on scoria

Two event names keep their family names but mean something narrower on
scoria. `ev_ring_full` reports the return FIFO, because scoria builds no
ring (`common-ip/rtl/macro/mc_axi4_plane.sv:711`). `ev_aw_ragged` reports
an AW answered SLVERR.

## Identity

`MON_UNIT_ID` is `8'h20`; the agent ids are `16'h0010` (read port),
`16'h0011` (write port) and `16'h0012` (core events); `MON_ACLK_MHZ` is
100 (`scoria_core.sv` parameter list, `:102-218`).

## Open questions

- No scoria suite builds `HAS_MON` = 1 as far as this edition checked; the
  taps above are read from the instance, not from a simulation.
- `ev_init_state_i` is 0, so the init step cannot be observed through the
  monitor, and `STATUS.init_step_dbg` reads 0.
