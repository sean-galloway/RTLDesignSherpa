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

# Observability: the Performance Counters and the Ocelus Plane as diorite builds them

## Purpose

diorite carries two optional observers: the performance counters
(`mc_perf_counters`, `mc_age_perf_counters`) and the Ocelus plane
(`mc_ocelus_plane`). Both are common-ip blocks shared with the other
perf-efficient controllers; their counters, packets and registers are in the
shared chapters
[the performance counters](../../shared_mas/ch_perf_counters/01_perf_counters.md)
and [the Ocelus plane](../../shared_mas/ch_ocelus_plane/01_ocelus_plane.md). Both
are **not built by default** on diorite (`DIORITE_PERF_CNT` 0, `HAS_MON` 0); the
registers that read them exist in the map either way and read 0 when the
observer is absent. This chapter shows the taps diorite gives each.

## The performance counters

### Figure 18.1: performance counters in diorite_core (DIORITE_PERF_CNT, default 0): taps in, PERF_* registers out

![performance counters in diorite_core](../assets/graphviz/71_diorite_perf_counters.png)

**Source:** [71_diorite_perf_counters.dot](../assets/graphviz/71_diorite_perf_counters.dot)

Read the two counter blocks (dashed: built only with `DIORITE_PERF_CNT` 1) and
their inputs. `u_perf` counts commands, row outcomes and read latency from the
command stream, the pick event, the read heads and the AXI read handshakes;
`u_age_perf` counts the pool-age and queue-depth events from the store. Both
end in `perf_stat_o` and `perf_age_stat_o`, which the top maps to the `PERF_*`
registers.

`g_perf` is at `diorite_core.sv:1456-1519`:

| Instance | Parameters | Taps |
|---|---|---|
| `u_perf` (`mc_perf_counters`) | `NUM_BANKS` 16, `ROW_WIDTH` 15, `NUM_ENTRIES` 16, `AXI_ID_WIDTH` 8, `HEAD_LAG` 1, `R_PER_ID` 0 | `cmd_fire_i` = command valid and ready; `cmd_op_i`, `cmd_ap_i`; `cmd2_act_i`, `cmd2_pre_i` tied 0 (no row lane); `pick_i` = the scheduler's pick event; `rd_head_i`, `rd_head2_i`; `rd_slot_row_i`; `rd_issue_i`, `rd_issue_slot_i`; `bank_open_i` = the open-row vector of rank 0; the host AXI AR and R handshakes and `rid` |
| `u_age_perf` (`mc_age_perf_counters`) | none | `evt_i` = the store's `age_evt_o`; `wr_thresh_i`, `rd_thresh_i` = `PERF_QDEPTH_CFG`; `snap_i` |

: Table 18.1: Performance-counter instances

When not built, `perf_stat_o` and `perf_age_stat_o` are 0 (`g_no_perf`,
`:1511`) and `PERF_INFO.built` reads 0. The registers are `PERF_CTRL` (0x300,
the snapshot control), `PERF_INFO` (0x304), `PERF_CYCLES_LO/HI` to
`PERF_RD_LAT_CNT` (0x308 to 0x34C), the pool-age counters `PERF_AGE_*`
(0x350 to 0x370) and the queue-depth counters `PERF_QDEPTH_*` (0x374 to 0x384);
Chapter 21 lists their fields. No counter value is quoted for diorite: none has
been measured.

## The Ocelus plane

### Figure 18.2: Ocelus plane in diorite_core (HAS_MON, default 0): AXI taps and internal events in, AXI4-Lite packet writer out

![Ocelus plane in diorite_core](../assets/graphviz/72_diorite_ocelus_taps.png)

**Source:** [72_diorite_ocelus_taps.dot](../assets/graphviz/72_diorite_ocelus_taps.dot)

Read the four groups across the top: the AXI taps of the host side of the core,
the internal events, the tied-off events (dashed) and the `MON_*` register
configuration. They all end in `u_ocelus_plane`, which packs events into
packets and writes them out through an AXI4-Lite master, with an interrupt and
statistics back to the `MON_*` registers.

`u_ocelus_plane` is at `diorite_core.sv:1521-1614` and is instantiated whether
or not it is built (`HAS_MON` selects inside the plane):

| Group | Connection |
|---|---|
| Parameters | `HAS_MON` 0, `AXI_ID_WIDTH` 8, `AXI_ADDR_WIDTH` 32, `MON_ADDR_WIDTH` 32, `ACLK_MHZ` 200, `UNIT_ID` 0x20, `AGENT_RD` 0x0010, `AGENT_WR` 0x0011, `AGENT_CORE` 0x0012 |
| AXI taps | the core-side host AXI channels: AR, R, AW, W last, B (`tap_*`) |
| Events wired | ZQ overdue, refresh pending, AW answered SLVERR (`dbg_aw_slverr_o` of the axi4-plane, an AW with FIXED or WRAP burst), return-ring orphan, init done, direction flip with direction, cause and batch, command accept and its op, accept-to-PRE, store write full, store read full, ring full |
| Events tied off | `ev_cal_err_i` 1'b0 (no LPDDR2 calibration), `ev_rd_beat_lost_i` 1'b0 (the DFI 4.0 plane has no lost-beat event, MC-066), `ev_init_state_i` 5'd0 (the DDR4 init sequencer exports no state) |
| Configuration | the `MON_*` register fields as `mon_cfg_i`: enables, timeout, frequency select, thresholds, packet mask, core-event enable, error select, base and limit addresses, flush watermarks |
| Outputs | the write-only AXI4-Lite master `m_axil_mon_*` (64-bit data), `irq_o`, and the counts `err_rec_count`, `rd_error_count`, `wr_error_count`, `rd_compl_count`, `wr_compl_count`, `core_error_count`, `dropped_count` to `MON_ERR_STATUS`, `MON_RD_STATS`, `MON_WR_STATS`, `MON_CORE_STATS` |

: Table 18.2: The Ocelus plane instance

The registers are `MON_CTRL` (0x200), `MON_LATENCY_THRESH` (0x204),
`MON_ROUTE` (0x208), `MON_CORE_EV` (0x20C), `MON_BASE_ADDR` (0x210),
`MON_LIMIT_ADDR` (0x214), `MON_ERR_BASE_ADDR` (0x218), `MON_ERR_LIMIT_ADDR`
(0x21C), `MON_WATERMARK` (0x220), `MON_ERR_STATUS` (0x224), `MON_RD_STATS`
(0x228), `MON_WR_STATS` (0x22C) and `MON_CORE_STATS` (0x230). andesite has no
`MON_*` registers; diorite adds them.

## Open questions and stale comments

- With both observers off, the `PERF_*` registers (34) and the `MON_*` registers (13) that they feed read 0; a board
  build that wants them sets `DIORITE_PERF_CNT` and `HAS_MON` to 1 and has
  not been built or timed.
- The three tied-off Ocelus events mean a diorite monitor cannot report a lost
  read beat, a calibration error or the init state (MC-066).
