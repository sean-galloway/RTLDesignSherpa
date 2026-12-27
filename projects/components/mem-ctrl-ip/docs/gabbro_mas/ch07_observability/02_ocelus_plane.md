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


# The Ocelus Plane, `u_ocelus_plane` (`mc_ocelus_plane`)

This chapter covers `u_ocelus_plane`, the one `mc_ocelus_plane` that
`gabbro_core` instantiates. It is gabbro's built-in observer: two lite AXI
monitors on the core's AXI port, an event monitor on the controller's
internal state, an arbiter, and a packet writer that stores every packet to
memory over an AXI-Lite master port. It is built only when `HAS_MON` is 1,
and the default is 0. This chapter lists every child down to the leaf
modules, the taps gabbro wires, the `MON_*` registers, the two memory
windows, `mon_irq_o`, and which builds turn the plane on. How the shared
blocks work inside is in the common MAS
([common MAS chapter 11, the Ocelus plane](../../../common-ip/docs/common_mas/ch11_ocelus_plane/01_mc_ocelus_plane.md)).

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`, read at commit 2d1b29b3e with the
uncommitted working-tree changes applied (the documented tree,
[Document information](../ch00_front_matter/00_document_info.md)). Paths that
start `rtl/` or `projects/` are repository-root paths.

Short path names used in this chapter:

- GC = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv`
- GT = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv`
- RDL = `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl`
- OP = `common-ip/rtl/macro/mc_ocelus_plane.sv`
- ML = `common-ip/rtl/fub/mc_monlite.sv`
- RC = `common-ip/rtl/fub/mc_xddr3_refresh_ctrl.sv`
- PKG = `common-ip/rtl/includes/mc_common_pkg.sv`
- AML = `rtl/amba/ocelus/axi_monitor_lite.sv`
- ARB = `rtl/amba/ocelus/monbus_arbiter.sv`
- GRP = `rtl/amba/ocelus/monbus_axil4_group_1wr.sv`
- GCO = `rtl/amba/ocelus/monbus_group_core_1wr.sv`
- OPKG = `rtl/amba/includes/ocelus_common_pkg.sv`
- CM = `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv`
- CTB = `perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tb/gabbro_core_tb.sv`

## Purpose in gabbro

The Ocelus plane watches gabbro and reports what it sees as 128-bit
monitor packets with a 64-bit timestamp (AML:20-23). It never touches
the traffic it watches. When a packet cannot be delivered, it is dropped and
counted, so the plane cannot stall the controller (OP:20-26).

It has three sources:

- `u_rd_mon` watches the read channels AR and R of the core's AXI slave port;
- `u_wr_mon` watches the write channels AW, W and B;
- `u_core_mon` turns gabbro's internal events into packets: ZQ overdue,
  refresh backlog, AXI and return-path errors, init done, direction flips,
  refresh and ZQ commands, store and ring full (ML:20-43).

The three sources share one monitor bus through `u_arb`. `u_group` writes
every packet to memory over `m_axil_mon_*`. Packets whose type is selected in
`MON_ROUTE.ERR_SELECT` go to an error window; everything else goes to a trace
window (GCO:7-23).

## Instance, build switch and parameters

The instance is `gabbro_core.u_ocelus_plane` (GC:1651-1743). It is always
instantiated, but everything inside sits under
`generate if (HAS_MON) begin : g_mon` (OP:165). With `HAS_MON` 0, `g_no_mon`
ties every output to 0 and `m_axil_bready` to 1, and nothing else is built
(OP:526-564).

| Parameter | Value in gabbro | Default in gabbro | Source |
|---|---|---|---|
| `HAS_MON` | `HAS_MON` | 0 (GC, GT) | GC:1652, GC:124, GT:91 |
| `AXI_ID_WIDTH` | `IW` | 8 | GC:1653, GC:57 |
| `AXI_ADDR_WIDTH` | `AW` | 32 | GC:1654, GC:58 |
| `MON_ADDR_WIDTH` | 32 | - | GC:1655 |
| `ACLK_MHZ` | `MON_ACLK_MHZ` | `GABBRO_ACLK_MHZ` = 100 | GC:1656, GC:125, `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:52` |
| `UNIT_ID` | `MON_UNIT_ID` | `8'h20` | GC:1657, GC:126 |
| `AGENT_RD` | `MON_AGENT_RD` | `16'h0010` | GC:1658, GC:127 |
| `AGENT_WR` | `MON_AGENT_WR` | `16'h0011` | GC:1659, GC:128 |
| `AGENT_CORE` | `MON_AGENT_CORE` | `16'h0012` | GC:1660, GC:129 |
| `MAX_TRANSACTIONS` | not passed, plane default 8 | 8 | OP:65 |
| `REF_BACKLOG_MAX` | not passed, plane default `4'd8` | 8 | OP:66 |

: Table 14.1: Parameters of `u_ocelus_plane`

The top carries the same six parameters with the same defaults and passes
them to the core (GT:91-96, GT:691-696).

### Which builds turn it on

| Build | `HAS_MON` | Source |
|---|---|---|
| `gabbro_core` / `gabbro_top_geared` defaults | 0 | GC:124, GT:91 |
| Core testbench `gabbro_core_tb` | 0: `mon_cfg_i` all zero, writer responses tied off | CTB:26-27, CTB:272-276 |
| Genesys2 board build | 0: the char macro's parameter default; no build file overrides it | CM:51-52, CM:89, CM:682 |

: Table 14.2: Which builds carry the Ocelus plane

No gabbro build in the repository turns the plane on, and no gabbro test
builds `HAS_MON` 1 (open question 1). The plane's own test is the sibling's,
named in the module header (OP:44-45).

On the board, the writer port lands on a tie-off that accepts each write,
answers OKAY and keeps no data, so a later build that turns the plane on
without giving it a memory stays drained (CM:650-660, CM:708-718). The
writer's address and data are left open, and so is `mon_irq_o` (CM:707,
CM:710-715). The macro does not pass `MON_ACLK_MHZ` (CM:670-686), so a board
build with the plane on would use the 100 MHz default.

## Hierarchy

| Instance path | Module | File | Built in gabbro |
|---|---|---|---|
| `u_ocelus_plane` | `mc_ocelus_plane` | OP | Always instantiated (GC:1651-1661) |
| `u_ocelus_plane.g_mon` | event register stage, timeout map | OP | `HAS_MON` = 1 (OP:165-243) |
| `g_mon.u_rd_mon` | `axi_monitor_lite`, `IS_READ` 1 | AML | `HAS_MON` = 1 (OP:254-309) |
| `g_mon.u_rd_mon.u_tick` | `counter_freq_invariant` | `rtl/common/counter_freq_invariant.sv` | Yes (AML:197-212) |
| `g_mon.u_rd_mon.u_out_q` | `gaxi_fifo_sync`, depth `OUT_DEPTH` 4 | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | Yes (AML:993-1007, AML:76) |
| `g_mon.u_rd_mon.gen_addr_check.u_addr_check` | `axi_monitor_addr_check` | `rtl/amba/ocelus/axi_monitor_addr_check.sv` | No: `N_ADDR_RANGES` 0 (AML:1028-1037, AML:94) |
| `g_mon.u_wr_mon` | `axi_monitor_lite`, `IS_READ` 0 | AML | `HAS_MON` = 1 (OP:314-369) |
| `g_mon.u_wr_mon.u_tick` | `counter_freq_invariant` | `rtl/common/counter_freq_invariant.sv` | Yes (AML:197-212) |
| `g_mon.u_wr_mon.u_out_q` | `gaxi_fifo_sync`, depth 4 | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | Yes (AML:993-1007) |
| `g_mon.u_core_mon` | `mc_monlite` | ML | `HAS_MON` = 1 (OP:374-408) |
| `g_mon.u_core_mon.u_out_q` | `gaxi_fifo_sync`, depth `OUT_DEPTH` 4 | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | Yes (ML:83, ML:196-199) |
| `g_mon.u_arb` | `monbus_arbiter`, 3 clients | ARB | `HAS_MON` = 1 (OP:417-440) |
| `g_mon.u_arb.u_input_skid` | `gaxi_skid_buffer` | `rtl/amba/gaxi/gaxi_skid_buffer.sv` | No: `INPUT_SKID_ENABLE` 0 (ARB:125-137, OP:419) |
| `g_mon.u_arb.u_arbiter` | `arbiter_round_robin`, ACK mode | `rtl/common/arbiter_round_robin.sv` | Yes (ARB:198-201) |
| `g_mon.u_arb.u_output_skid` | `gaxi_skid_buffer`, depth 2 | `rtl/amba/gaxi/gaxi_skid_buffer.sv` | Yes (ARB:247-257, OP:420-421) |
| `g_mon.u_group` | `monbus_axil4_group_1wr` | GRP | `HAS_MON` = 1 (OP:442-519) |
| `g_mon.u_group.u_axil_wr` | `axil4_master_wr`, 64-bit data | `rtl/amba/axil4/axil4_master_wr.sv` | Yes (GRP:155-161) |
| `u_group.u_axil_wr.aw_channel`, `.w_channel`, `.b_channel` | `gaxi_skid_buffer` each | `rtl/amba/gaxi/gaxi_skid_buffer.sv` | Yes (`rtl/amba/axil4/axil4_master_wr.sv:117`, `:141`, `:165`) |
| `g_mon.u_group.u_core` | `monbus_group_core_1wr` | GCO | Yes (GRP:195-206) |
| `u_group.u_core.u_err_expander` | `monbus_record_expander` | `rtl/amba/ocelus/monbus_record_expander.sv` | Yes (GCO:342) |
| `u_group.u_core.u_err_fifo` | `gaxi_fifo_sync`, 64 bits x 192 | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | Yes (GCO:354-358, GCO:53) |
| `u_group.u_core.u_trace_expander` | `monbus_record_expander` | `rtl/amba/ocelus/monbus_record_expander.sv` | Yes (GCO:389) |
| `u_group.u_core.gen_compressor` | `monbus_compressor` and its skid | `rtl/amba/ocelus/monbus_compressor.sv` | No: `USE_COMPRESSION` 0 (GCO:402-503, OP:445) |
| `u_group.u_core.u_write_fifo` | `gaxi_fifo_sync`, 64 bits x 96 | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | Yes (GCO:531-535, GCO:54) |
| `u_group.u_core.u_err_writer` | `monbus_burst_writer`, single beat | `rtl/amba/ocelus/monbus_burst_writer.sv` | Yes (GCO:572-577) |
| `u_group.u_core.u_trace_writer` | `monbus_burst_writer`, single beat | `rtl/amba/ocelus/monbus_burst_writer.sv` | Yes (GCO:606-611) |
| `u_err_writer` / `u_trace_writer` `.u_mod3_win`, `.u_mod3_4kb`, `.u_mod3_fifo` | `math_mod_3_compress` | `rtl/math/math_mod_3_compress.sv` | Yes (`rtl/amba/ocelus/monbus_burst_writer.sv:369-377`) |
| `u_group.u_core.u_wr_mux` | `monbus_wr_mux2`, `ORDER_DEPTH` 8 | `rtl/amba/ocelus/monbus_wr_mux2.sv` | Yes (GCO:640-644) |
| `u_ocelus_plane.g_no_mon` | tie-offs | OP | `HAS_MON` = 0 (OP:526-564) |

: Table 14.3: Every instance in gabbro's Ocelus plane

`monbus_record_expander`, `monbus_wr_mux2`, `math_mod_3_compress`,
`counter_freq_invariant`, `arbiter_round_robin`, `gaxi_skid_buffer` and
`gaxi_fifo_sync` are leaves for this book. Their internals are in the
`docs/markdown/rtl-amba` and `rtl-common` module pages.

### The event register stage

`g_mon` registers every internal-event tap once before `mc_monlite` sees it.
All taps move one cycle together, so their order is kept (OP:177-243). The
stage exists to keep the scheduler's pick and the store's full flags off a
long path into the monitor (OP:178-183; the measurement quoted there is the
sibling's, not gabbro's). `MON_CTRL.TIMEOUT_US` = 0 is mapped to `16'hFFFF`,
meaning never (OP:172-175).

### `u_rd_mon` and `u_wr_mon`, the port monitors

Each is an `axi_monitor_lite`: a table of `MAX_TRANSACTIONS` 8 outstanding
transactions, one allocation per command handshake, one lookup per response
by ID (AML:38-54). It emits:

- error packets for response errors, orphan beats and burst-length
  violations;
- completion packets with latency;
- timeout packets when a transaction makes no progress for `TIMEOUT_US`;
- threshold packets for active count and latency (AML:17-23).

It has no performance, debug or ID-filter packets (AML:25-36).

| Monitor port | Read monitor tap | Write monitor tap | Source |
|---|---|---|---|
| command | AR: `araddr`, `arid`, `arlen`, `arvalid && RD_EN`, `arready` | AW: `awaddr`, `awid`, `awlen`, `awvalid && WR_EN`, `awready` | OP:269-273, OP:329-333 |
| data | R: `rid`, `rlast`, `rresp`, `rvalid && RD_EN`, `rready` | W: `awid` (unused), `wlast`, resp 0, `wvalid && WR_EN`, `wready` | OP:274-278, OP:334-338 |
| response | R again, `rvalid && rlast && RD_EN` | B: `bid`, `bresp`, `bvalid && WR_EN`, `bready` | OP:279-282, OP:339-342 |
| clear | `!MON_CTRL.RD_EN` | `!MON_CTRL.WR_EN` | OP:267, OP:327 |

: Table 14.4: Port-monitor taps

The taps are the core's own `s_axi_*` signals (GC:1664-1685), after
`gabbro_top_geared`'s width gearing. They are not the top's host port.

Both monitors use `CFI_MIN_FREQ_MHZ` = `CFI_MAX_FREQ_MHZ` = `ACLK_MHZ`
(OP:262-263, OP:322-323). The microsecond tick table therefore has every
entry at `ACLK_MHZ`, and `MON_CTRL.FREQ_SEL` makes no difference. The tick is
right only if `MON_ACLK_MHZ` matches the real `aclk`. The address checker,
active count, refused count and busy outputs are not used (OP:300-305,
OP:360-365).

### `u_core_mon`, the internal-event monitor

`mc_monlite` keeps one pending bit per event. Each cycle it queues the
lowest-numbered pending event, errors first. An event that fires again while
its bit is still set is lost and counted, and the count goes out as a
`DROPPED` packet when nothing else is pending (ML:45-52, ML:240-243,
ML:279-286). `MON_CTRL.CORE_EN` 0 clears all pending bits;
`MON_CORE_EV.EV_EN` masks events one by one (ML:54-56, ML:183).

| Code | Event | Class | gabbro tap | Fires in gabbro | Source |
|---|---|---|---|---|---|
| 0x00 | `CAL_ERR` | Error | tied `1'b0`: no DQ calibration on DDR3 | Never | GC:1686, ML:167 |
| 0x01 | `ZQ_OVERDUE` | Error | `zq_overdue_o` rising (training plane) | Wired, but never in the documented tree: the ZQ controller sets its overdue flag only under `demand_i`, which the training plane ties to 0 (`common-ip/rtl/macro/mc_xddr3_training_plane.sv:106`, `common-ip/rtl/fub/mc_xddr3_zq_ctrl.sv:152`, `:176-177`; Chapter 11) | GC:1687, GC:1379, ML:168 |
| 0x02 | `REF_BACKLOG` | Error | `w_ref_pending` reaching 8 (`u_refresh.pending_refreshes_o`) | Yes | GC:1688, GC:1129, ML:138, ML:169 |
| 0x03 | `AW_RAGGED` | Error | `w_ev_aw_ragged` (AXI plane `dbg_aw_ragged_o`) | Yes | GC:1689, GC:708, ML:170 |
| 0x04 | `RD_BEAT_LOST` | Error | `w_ev_rd_beat_lost` (DFI plane `rd_beat_lost_o`) | Yes | GC:1690, GC:1466, ML:171 |
| 0x05 | `RET_ORPHAN` | Error | `w_ev_ret_orphan` (AXI plane `dbg_ret_orphan_o`) | Yes | GC:1691, GC:709, ML:172 |
| 0x06 | `DROPPED` | Error | internal drop counter | Yes | ML:240-243 |
| 0x08 | `INIT_DONE` | Debug | `init_done_o` rising; payload (init state) always 0 | Yes | GC:1692, ML:31, ML:173 |
| 0x09 | `INIT_STATE` | Debug | tied `5'd0`: the DDR3 init sequencer exports no state | Never | GC:1693, ML:174 |
| 0x0A | `DIR_FLIP` | Debug | `w_ev_dir_flip`, `_dir`, `_dir_cause`, `_dir_batch` | Yes | GC:1694-1697, GC:1345-1348, ML:175 |
| 0x0B | `REFRESH` | Debug | `w_ev_accept` with a REF op | Yes | GC:1698-1699, GC:1342, GC:1344, ML:176 |
| 0x0C | `ZQ` | Debug | `w_ev_accept` with a ZQCS or ZQCL op | Yes (see below) | GC:1698-1699, ML:177, PKG:478-480 |
| 0x0D | `PAGE_TO_PRE` | Debug | `w_ev_to_pre`, a page-timeout PRE | Yes | GC:1700, GC:1351, ML:178 |
| 0x0E | `STORE_FULL` | Debug | `aw_push_valid && !aw_push_ready`, `ar_push_valid && !ar_push_ready` | Yes | GC:1701-1702, ML:179 |
| 0x0F | `RING_FULL` | Debug | `!rt_alloc_ready` | Yes | GC:1703, ML:180 |

: Table 14.5: Internal events and their gabbro taps

The event codes are `mc_event_e` (PKG:320-336). "Fires in gabbro" means the
tap is a live net; no gabbro test has observed any of them (open question 1).

Notes on the DDR3 taps:

- `REF_BACKLOG`. The backlog comes from `mc_xddr3_refresh_ctrl`, outside the
  scheduler plane (GC:1103-1140). The scheduler plane's own
  `dbg_ref_pending_o` is 0 in gabbro and left open (GC:1349-1350). The
  refresh controller's backlog saturates at `MAX_PENDING` 8 (RC:136), which
  equals the monitor's trip level `REF_BACKLOG_MAX` 8 (OP:66, ML:138), so the
  event marks a saturated backlog.
- `ZQ`. gabbro's periodic calibration is a ZQCS that the pick core issues on
  the scheduler's ZQ port (GC:1353-1355; `common-ip/rtl/fub/mc_cmd_arb_bank.sv:1809`),
  so `is_zq_op` matches it. The init sequence's ZQCL
  (`common-ip/rtl/fub/mc_xddr3_init_sequencer.sv:479`) enters through the
  scheduler plane's external-init port; whether it also passes the accept
  point that `cmd_accept_o` reports was not traced (open question 4).
- `REFRESH`. DDR3 is all-bank refresh (GC:1111), so only REF ops occur; the
  per-bank op the event also accepts never does.

### `u_arb`, the monitor-bus arbiter

A round-robin arbiter in ACK mode over three clients: 0 = read monitor,
1 = write monitor, 2 = `mc_monlite` (OP:28-30, ARB:198-201). The input skids
are off and the output skid is 2 deep (OP:419-421). `block_arb` is tied 0
(OP:425).

### `u_group`, the packet writer

`monbus_axil4_group_1wr` wraps `monbus_group_core_1wr` with a single-beat
AXI-Lite master (GRP:7-17). The core splits each accepted packet by type:

- types selected in `ERR_SELECT` become raw 3-beat records in the 192-beat
  error FIFO, written to the error window, with priority at the write port;
- everything else becomes raw 3-beat records in the 96-beat trace FIFO,
  written to the trace window (GCO:7-23, GCO:53-54, GCO:354-358, GCO:531-535).

Each window has its own burst writer and flush watermark. `monbus_wr_mux2`
merges the two writers onto one port in AW order (GCO:572-644). Compression
is off (`USE_COMPRESSION` 0, `cfg_compress_en` 0; OP:445, OP:475).

The group's per-protocol filters are all open: the AXI and CORE packet masks
are 0, and both protocols route by the same `cfg_err_select` (OP:476-498).
The AXIS slot has no source and is tied to drop nothing and select nothing
(OP:488-495).

Beat layout in both windows: beat 0 = `{4'h0, source_ts[59:0]}`, beat 1 =
`packet[127:64]`, beat 2 = `packet[63:0]` (GCO:38-39).

## The error and trace windows

| Window | Base | Limit | Flush watermark | Packets | Source |
|---|---|---|---|---|---|
| Error | `MON_ERR_BASE_ADDR` | `MON_ERR_LIMIT_ADDR` | `MON_WATERMARK.ERR_FLUSH` (3 = every record) | types with `ERR_SELECT` bit set | RDL:680-681, RDL:687, GCO:11-19 |
| Trace | `MON_BASE_ADDR` | `MON_LIMIT_ADDR` | `MON_WATERMARK.FLUSH` (8 beats) | everything else | RDL:678-679, RDL:686, GCO:21-23 |

: Table 14.6: The two memory windows

The trace writer wraps to its base after the limit (RDL:679). Each writer
also flushes on a timeout: 1024 cycles for trace and 64 for error, the group
defaults (GRP:35-36). All four window registers reset to 0, so software must
program both windows before it enables any source.

`ERR_SELECT` resets to `0x0009`: bit 0 (Error) and bit 3 (Timeout) (RDL:667;
OPKG:58-61). With that reset, error and timeout packets go to the error window
and completion, threshold and debug packets go to the trace window.

## `mon_irq_o`

`mon_irq_o` is the group's `irq_out` (OP:467, GC:1735). It pulses once for
each whole error record whose three write responses have all returned. So
when software sees a pulse, the record is already in memory
(GCO:15-19). `MON_ERR_STATUS.REC_COUNT` counts the same records (GT:576).
`mon_irq_o` leaves `gabbro_top_geared` as a top-level output (GT:153, GT:828)
and is not routed to any CSR. With `HAS_MON` 0 it is 0 (OP:534).

## Interfaces

| Group | Signals | Neighbour | Source |
|---|---|---|---|
| Clock, reset | `aclk`, `aresetn` | core | GC:1662-1663 |
| AXI taps | `tap_ar*`, `tap_r*`, `tap_aw*`, `tap_w*`, `tap_b*` | core `s_axi_*` | GC:1664-1685 |
| Event taps | `ev_*_i`, Table 14.5 | training plane, refresh controller, scheduler, AXI and DFI planes, store, ring | GC:1686-1703 |
| Configuration | `cfg_*` from `mon_cfg_i` (`mc_mon_cfg_t`) | top, `MON_*` CSRs | GC:1704-1723, GC:317, PKG:340-361, GT:487-506, GT:826 |
| Packet writer | `m_axil_aw*`, `m_axil_w*`, `m_axil_b*` -> `m_axil_mon_*` | top output, memory | GC:1724-1734, GC:320-330, GT:154-164, GT:829-839 |
| Interrupt | `irq_o` -> `mon_irq_o` | top output | GC:1735, GC:319, GT:153 |
| Status | `err_rec_count`, `rd_/wr_error_count`, `rd_/wr_compl_count`, `core_error_count`, `dropped_count` -> `mon_stat_o` (`mc_mon_stat_t`) | top, `MON_*` status CSRs | GC:1736-1742, GC:318, PKG:363-371, GT:576-582, GT:827 |

: Table 14.7: Ocelus plane interfaces

`dropped_count` is the saturating sum of the three sources' loss counts
(OP:521-524). The writer port is 32-bit address, 64-bit data, with no read
channels (GC:320-330).

## CSR fields

The `MON_*` block starts at 0x200 (RDL:636-638). The top copies every field
into `mc_mon_cfg_t` (GT:487-506) and returns `mc_mon_stat_t` into the status
registers (GT:576-582).

| Register | Offset | Field | Bits | Reset | Drives | Source |
|---|---|---|---|---|---|---|
| `MON_CTRL` | 0x200 | `RD_EN` | 0 | 0 | read monitor enable; 0 clears its table | RDL:642, GT:487 |
| `MON_CTRL` | 0x200 | `WR_EN` | 1 | 0 | write monitor enable; 0 clears its table | RDL:643, GT:488 |
| `MON_CTRL` | 0x200 | `CORE_EN` | 2 | 0 | `mc_monlite` enable | RDL:644, GT:489 |
| `MON_CTRL` | 0x200 | `ERROR_EN` | 3 | 1 | port monitors' error packets | RDL:645, GT:490 |
| `MON_CTRL` | 0x200 | `COMPL_EN` | 4 | 0 | completion packets | RDL:646, GT:491 |
| `MON_CTRL` | 0x200 | `TIMEOUT_EN` | 5 | 1 | timeout packets | RDL:647, GT:492 |
| `MON_CTRL` | 0x200 | `THRESH_EN` | 6 | 0 | threshold packets | RDL:648, GT:493 |
| `MON_CTRL` | 0x200 | `FREQ_SEL` | 11:8 | 0 | tick table index (no effect, see the port monitors above) | RDL:650, GT:495 |
| `MON_CTRL` | 0x200 | `TIMEOUT_US` | 31:16 | 1000 | no-progress timeout, microseconds; 0 = never | RDL:652, GT:494 |
| `MON_LATENCY_THRESH` | 0x204 | `VAL` | 31:0 | 4096 | latency threshold, cycles | RDL:658, GT:497 |
| `MON_ROUTE` | 0x208 | `PKT_MASK` | 15:0 | 0 | port monitors drop a packet type | RDL:666, GT:498 |
| `MON_ROUTE` | 0x208 | `ERR_SELECT` | 31:16 | `0x0009` | packet types to the error window | RDL:667, GT:500 |
| `MON_CORE_EV` | 0x20C | `EV_EN` | 15:0 | `0x007F` | `mc_monlite` event enables, bit = code | RDL:674, GT:499 |
| `MON_CORE_EV` | 0x20C | `ACTIVE_THRESH` | 31:16 | 8 | port monitors' active-count threshold | RDL:675, GT:496 |
| `MON_BASE_ADDR` | 0x210 | `VAL` | 31:0 | 0 | trace window base | RDL:678, GT:501 |
| `MON_LIMIT_ADDR` | 0x214 | `VAL` | 31:0 | 0 | trace window limit | RDL:679, GT:502 |
| `MON_ERR_BASE_ADDR` | 0x218 | `VAL` | 31:0 | 0 | error window base | RDL:680, GT:504 |
| `MON_ERR_LIMIT_ADDR` | 0x21C | `VAL` | 31:0 | 0 | error window limit | RDL:681, GT:505 |
| `MON_WATERMARK` | 0x220 | `FLUSH` | 15:0 | 8 | trace flush, beats | RDL:686, GT:503 |
| `MON_WATERMARK` | 0x220 | `ERR_FLUSH` | 31:16 | 3 | error flush, beats | RDL:687, GT:506 |
| `MON_ERR_STATUS` | 0x224 | `REC_COUNT` | 15:0 | hw | error records landed (wraps) | RDL:693, GT:576 |
| `MON_ERR_STATUS` | 0x224 | `DROPPED` | 31:16 | hw | events lost at the sources (saturating) | RDL:694, GT:577 |
| `MON_RD_STATS` | 0x228 | `ERRORS`, `COMPLETIONS` | 15:0, 31:16 | hw | read monitor error + timeout, completion packets | RDL:699-700, GT:578-579 |
| `MON_WR_STATS` | 0x22C | `ERRORS`, `COMPLETIONS` | 15:0, 31:16 | hw | write monitor counts | RDL:705-706, GT:580-581 |
| `MON_CORE_STATS` | 0x230 | `ERRORS` | 15:0 | hw | `mc_monlite` error packets | RDL:711, GT:582 |

: Table 14.8: The `MON_*` CSR fields

With every reset value, all three sources are off (`RD_EN`, `WR_EN`, `CORE_EN`
all 0), so a `HAS_MON` 1 build is silent until software enables a source.
`EV_EN` `0x007F` enables the seven error events, including `DROPPED`, and none
of the debug events (RDL:674; PKG:320-336). With `HAS_MON` 0 the registers
still exist and hold what software writes; every status field reads 0
(RDL:636-637, OP:526-541).

## Measured results

Not yet measured on gabbro: no gabbro simulation or board build carries the
plane, so there is no packet capture, area or timing figure for it.

## Open questions and stale comments

Stale comments:

- OP:178-182 quotes a timing result ("the A7's worst 100 MHz path", 17
  levels, -1.4 ns) measured on the sibling's board. It is not a gabbro
  measurement; gabbro's board is a Kintex-7 and has never built the plane.
- OP:44-45 names only the sibling's test as the plane's test. gabbro has
  none.
- CM:650-652 says "HAS_MON = 0 on this build", yet `HAS_MON` is a parameter
  of the macro (CM:89). The statement holds only because no build file
  overrides it.

Open questions:

1. The plane is unverified in gabbro. No gabbro test builds `HAS_MON` 1, and
   the three DDR3-specific taps (`ev_zq_overdue_i` from the DDR3 training
   plane, `ev_ref_pending_i` from `mc_xddr3_refresh_ctrl`, the ZQCS on the
   accept stream) have never been observed producing packets. Should gabbro
   get an Ocelus test before the plane is offered as built?
2. `INIT_STATE` can never fire and `INIT_DONE` always carries state 0,
   because `ev_init_state_i` is tied `5'd0` (GC:1693). The DDR3 init
   sequencer has `init_busy_o`, left open (GC:1058), but no state output.
   Should `mc_xddr3_init_sequencer` export its state so init progress is
   visible, as the event set intends?
3. `CAL_ERR` can never fire (GC:1686). gabbro's training plane reports a
   write-leveling timeout (`wrlvl_timeout_o`, GC:301, GC:1397) that reaches
   only a CSR. Should a write-leveling timeout raise an Ocelus error event?
4. Whether the init sequence's ZQCL and MRS commands pass the scheduler's
   accept point, and so raise `ZQ` events and count in the perf counters'
   command stream, was not traced in `mc_scheduler_plane`.
5. The lite tables hold `MAX_TRANSACTIONS` 8 per direction (OP:65), but
   gabbro allows `RD_RET_DEPTH` 32 reads in flight (GC:71, GT:64). A command
   that finds no free slot is counted as refused, and its beats then surface
   as ORPHAN error packets (AML:29-32). The refused count is left open
   (OP:304, OP:364). Under deep traffic the read monitor could report false
   errors. Should gabbro pass `MAX_TRANSACTIONS` sized to `RD_RET_DEPTH`, or
   wire the refused count to a CSR?
6. `MON_ACLK_MHZ` must match the real `aclk`, because the tick table holds
   only that frequency. The default is 100 MHz and the board macro does not
   pass it (CM:670-686). The 80 MHz board build would therefore time out 25 %
   late if the plane were on. Should the macro derive it from the build
   clock?
7. `mon_irq_o` and the writer's address and data are open on the board
   (CM:707-715). A board build with `HAS_MON` 1 would be checkable only
   through the `MON_*` status registers until the rig gives the writer a
   memory.
