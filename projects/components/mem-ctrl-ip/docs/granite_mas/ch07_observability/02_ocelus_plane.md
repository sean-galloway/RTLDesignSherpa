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
`granite_core` instantiates. It is granite's built-in observer: two lite AXI
monitors on the core's AXI port, an event monitor on the controller's
internal state, an arbiter, and a packet writer that stores every packet to
memory over an AXI-Lite master port. It is built only when `HAS_MON` is 1,
and the default is 0. This chapter lists every child down to the leaf
modules, the taps granite wires, the `MON_*` registers, the two memory
windows, `mon_irq_o`, and which builds turn the plane on. How the shared
blocks work inside is in the common MAS
([common MAS chapter 11, the Ocelus plane](../../../common-ip/docs/common_mas/ch11_ocelus_plane/01_mc_ocelus_plane.md)).

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`, read at commit acdf31cdd with the memory-controllers MC-058 change set applied (the documented tree, [Document information](../ch00_front_matter/00_document_info.md)). For
`granite_core.sv` and `granite_top_geared.sv` the line numbers are those of
the committed file. Paths that start `rtl/` or `projects/` are
repository-root paths.

Short path names used in this chapter:

- GC = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv`
- GT = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv`
- RDL = `perf-efficient-ip/granite-ddr2-lpddr2/regs/granite_csr.rdl`
- OP = `common-ip/rtl/macro/mc_ocelus_plane.sv`
- ML = `common-ip/rtl/fub/mc_monlite.sv`
- PKG = `common-ip/rtl/includes/mc_common_pkg.sv`
- AML = `rtl/amba/ocelus/axi_monitor_lite.sv`
- ARB = `rtl/amba/ocelus/monbus_arbiter.sv`
- GRP = `rtl/amba/ocelus/monbus_axil4_group_1wr.sv`
- GCO = `rtl/amba/ocelus/monbus_group_core_1wr.sv`
- OPKG = `rtl/amba/includes/ocelus_common_pkg.sv`
- CT = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv`
- CM = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_macro.sv`
- CH = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_harness.sv`
- TCL = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/fpga/tcl/create_project.tcl`

## Purpose in granite

The Ocelus plane watches granite and reports what it sees as 128-bit
monitor packets with a 64-bit timestamp (OPKG; AML:20-23). It never touches
the traffic it watches. When a packet cannot be delivered, it is dropped and
counted, so the plane cannot stall the controller (OP:20-26).

It has three sources:

- `u_rd_mon` watches the read channels AR and R of the core's AXI slave port;
- `u_wr_mon` watches the write channels AW, W and B;
- `u_core_mon` turns granite's internal events into packets: calibration
  errors, refresh backlog, AXI and return-path errors, init progress,
  direction flips, refresh and ZQ commands, store and ring full (ML:20-43).

The three sources share one monitor bus through `u_arb`. `u_group` writes
every packet to memory over `m_axil_mon_*`. Packets whose type is selected in
`MON_ROUTE.ERR_SELECT` go to an error window; everything else goes to a trace
window (GCO:7-23).

## Instance, build switch and parameters

The instance is `granite_core.u_ocelus_plane` (GC:1498-1590). It is always
instantiated, but everything inside sits under
`generate if (HAS_MON) begin : g_mon` (OP:165). With `HAS_MON` 0, `g_no_mon`
ties every output to 0 and `m_axil_bready` to 1, and nothing else is built
(OP:526-563).

| Parameter | Value in granite | Default in granite | Source |
|---|---|---|---|
| `HAS_MON` | `HAS_MON` | 0 (GC, GT) | GC:1499, GC:120, GT:65 |
| `AXI_ID_WIDTH` | `IW` | 8 | GC:1500 |
| `AXI_ADDR_WIDTH` | `AW` | 32 | GC:1501 |
| `MON_ADDR_WIDTH` | 32 | - | GC:1502 |
| `ACLK_MHZ` | `MON_ACLK_MHZ` | 100 (rig: `FPGA_CLK_HZ / 1e6`, CH:720) | GC:1503, GC:121 |
| `UNIT_ID` | `MON_UNIT_ID` | `8'h20` | GC:1504, GC:122 |
| `AGENT_RD` | `MON_AGENT_RD` | `16'h0010` | GC:1505, GC:123 |
| `AGENT_WR` | `MON_AGENT_WR` | `16'h0011` | GC:1506, GC:124 |
| `AGENT_CORE` | `MON_AGENT_CORE` | `16'h0012` | GC:1507, GC:125 |
| `MAX_TRANSACTIONS` | not passed, plane default 8 | 8 | OP:66 |
| `REF_BACKLOG_MAX` | not passed, plane default `4'd8` | 8 | OP:67 |

: Table 13.1: Parameters of `u_ocelus_plane`

The top passes `HAS_MON`, `MON_ACLK_MHZ` and the four IDs to the core
(GT:528-533).

### Which builds turn it on

| Build | `HAS_MON` | Source |
|---|---|---|
| `granite_core` / `granite_top_geared` defaults | 0 | GC:120, GT:65 |
| DV test `test_granite_ocelus` | 1, `MON_ACLK_MHZ` 100 | `perf-efficient-ip/granite-ddr2-lpddr2/dv/tests/top/test_granite_ocelus.py:77` |
| Nexys A7 rig, default | 0 | CH:75, CM:66 |
| Nexys A7 rig with env `GRANITE_HAS_MON=1` | 1 | TCL:176, CT:597-599 |

: Table 13.2: Which builds carry the Ocelus plane

The board's light Ocelus check, `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/bin/seq_ocelus.py`,
needs a `GRANITE_HAS_MON=1` bitstream (lines 3-9 of that file). No committed
default build turns the plane on.

On the rig, the plane's AXI-Lite writer lands on a write-acknowledge sink
that accepts each write, answers OKAY, and keeps no data (CM:673-701). The
writer's address and data are left open, and so is `mon_irq_o`
(CM:767-777). The board host checks the plane only through the `MON_*` status
registers.

## Hierarchy

| Instance path | Module | File | Built in granite |
|---|---|---|---|
| `u_ocelus_plane` | `mc_ocelus_plane` | OP | Always instantiated (GC:1498) |
| `u_ocelus_plane.g_mon` | event register stage, timeout map | OP | `HAS_MON` = 1 (OP:165-243) |
| `g_mon.u_rd_mon` | `axi_monitor_lite`, `IS_READ` 1 | AML | `HAS_MON` = 1 (OP:254-309) |
| `g_mon.u_rd_mon.u_tick` | `counter_freq_invariant` | `rtl/common/counter_freq_invariant.sv` | Yes (AML:197-212) |
| `g_mon.u_rd_mon.u_out_q` | `gaxi_fifo_sync`, depth `OUT_DEPTH` 4 | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | Yes (AML:993-1007) |
| `g_mon.u_rd_mon.gen_addr_check.u_addr_check` | `axi_monitor_addr_check` | `rtl/amba/ocelus/axi_monitor_addr_check.sv` | No: `N_ADDR_RANGES` 0 (AML:1028-1037, AML:94) |
| `g_mon.u_wr_mon` | `axi_monitor_lite`, `IS_READ` 0 | AML | `HAS_MON` = 1 (OP:314-369) |
| `g_mon.u_wr_mon.u_tick` | `counter_freq_invariant` | `rtl/common/counter_freq_invariant.sv` | Yes (AML:197-212) |
| `g_mon.u_wr_mon.u_out_q` | `gaxi_fifo_sync`, depth 4 | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | Yes (AML:993-1007) |
| `g_mon.u_core_mon` | `mc_monlite` | ML | `HAS_MON` = 1 (OP:374-408) |
| `g_mon.u_core_mon.u_out_q` | `gaxi_fifo_sync`, depth `OUT_DEPTH` 4 | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | Yes (ML:196-209) |
| `g_mon.u_arb` | `monbus_arbiter`, 3 clients | ARB | `HAS_MON` = 1 (OP:417-440) |
| `g_mon.u_arb.u_input_skid` | `gaxi_skid_buffer` | `rtl/amba/gaxi/gaxi_skid_buffer.sv` | No: `INPUT_SKID_ENABLE` 0 (ARB:125-137, OP:419) |
| `g_mon.u_arb.u_arbiter` | `arbiter_round_robin`, ACK mode | `rtl/common/arbiter_round_robin.sv` | Yes (ARB:198-201) |
| `g_mon.u_arb.u_output_skid` | `gaxi_skid_buffer`, depth 2 | `rtl/amba/gaxi/gaxi_skid_buffer.sv` | Yes (ARB:247-257, OP:420-421) |
| `g_mon.u_group` | `monbus_axil4_group_1wr` | GRP | `HAS_MON` = 1 (OP:442-519) |
| `g_mon.u_group.u_axil_wr` | `axil4_master_wr`, 64-bit data | `rtl/amba/axil4/axil4_master_wr.sv` | Yes (GRP:155-161) |
| `u_group.u_axil_wr.aw_channel`, `.w_channel`, `.b_channel` | `gaxi_skid_buffer`, depth 2 each | `rtl/amba/gaxi/gaxi_skid_buffer.sv` | Yes (`rtl/amba/axil4/axil4_master_wr.sv:114-165`) |
| `g_mon.u_group.u_core` | `monbus_group_core_1wr` | GCO | Yes (GRP:195-206) |
| `u_group.u_core.u_err_expander` | `monbus_record_expander` | `rtl/amba/ocelus/monbus_record_expander.sv` | Yes (GCO:342) |
| `u_group.u_core.u_err_fifo` | `gaxi_fifo_sync`, 64 bits x 192 | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | Yes (GCO:354-358) |
| `u_group.u_core.u_trace_expander` | `monbus_record_expander` | `rtl/amba/ocelus/monbus_record_expander.sv` | Yes (GCO:389) |
| `u_group.u_core.gen_compressor` | `monbus_compressor` and its skid | `rtl/amba/ocelus/monbus_compressor.sv` | No: `USE_COMPRESSION` 0 (GCO:402-503, OP:445) |
| `u_group.u_core.u_write_fifo` | `gaxi_fifo_sync`, 64 bits x 96 | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | Yes (GCO:531-535) |
| `u_group.u_core.u_err_writer` | `monbus_burst_writer`, single beat | `rtl/amba/ocelus/monbus_burst_writer.sv` | Yes (GCO:572-577) |
| `u_group.u_core.u_trace_writer` | `monbus_burst_writer`, single beat | `rtl/amba/ocelus/monbus_burst_writer.sv` | Yes (GCO:606-611) |
| `u_err_writer` / `u_trace_writer` `.u_mod3_win`, `.u_mod3_4kb`, `.u_mod3_fifo` | `math_mod_3_compress` | `rtl/math/math_mod_3_compress.sv` | Yes (`rtl/amba/ocelus/monbus_burst_writer.sv:369-377`) |
| `u_group.u_core.u_wr_mux` | `monbus_wr_mux2`, `ORDER_DEPTH` 8 | `rtl/amba/ocelus/monbus_wr_mux2.sv` | Yes (GCO:640-644) |
| `u_ocelus_plane.g_no_mon` | tie-offs | OP | `HAS_MON` = 0 (OP:526-563) |

: Table 13.3: Every instance in granite's Ocelus plane

`monbus_record_expander`, `monbus_wr_mux2`, `math_mod_3_compress`,
`counter_freq_invariant`, `arbiter_round_robin`, `gaxi_skid_buffer` and
`gaxi_fifo_sync` are leaves for this book. Their internals are in the
`docs/markdown/rtl-amba` and `rtl-common` module pages.

### The event register stage

`g_mon` registers every internal-event tap once before `mc_monlite` sees it.
All taps move one cycle together, so their order is kept (OP:177-243). This
stage took the scheduler's pick and the store's full flags off the A7's worst
100 MHz path (granite TASK-008; OP:178-183). `MON_CTRL.TIMEOUT_US` = 0 is
mapped to `16'hFFFF`, meaning never (OP:173-175).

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

: Table 13.4: Port-monitor taps

The taps are the core's own `s_axi_*` signals (GC:1511-1532), after
`granite_top_geared`'s width gearing. They are not the top's host port.

Both monitors use `CFI_MIN_FREQ_MHZ` = `CFI_MAX_FREQ_MHZ` = `ACLK_MHZ`
(OP:262-263, OP:322-323). The microsecond tick table therefore has every
entry at `ACLK_MHZ`, and `MON_CTRL.FREQ_SEL` makes no difference. The tick is
right only if `MON_ACLK_MHZ` matches the real `aclk`. The address checker,
refused count, active count and busy outputs are not used (OP:300-305, OP:360-365).

### `u_core_mon`, the internal-event monitor

`mc_monlite` keeps one pending bit per event. Each cycle it queues the
lowest-numbered pending event, errors first. An event that fires again while
its bit is still set is lost and counted, and the count goes out as a
`DROPPED` packet when nothing else is pending (ML:45-52, ML:226-288).
`MON_CTRL.CORE_EN` 0 clears all pending bits; `MON_CORE_EV.EV_EN` masks
events one by one (ML:54-56, ML:183).

| Code | Event | Class | granite tap | Source |
|---|---|---|---|---|
| 0x00 | `CAL_ERR` | Error | `cal_err_o` (training plane) | GC:1533, ML:167 |
| 0x01 | `ZQ_OVERDUE` | Error | `zq_overdue_o` (training plane) | GC:1534, ML:168 |
| 0x02 | `REF_BACKLOG` | Error | `w_ev_ref_pending` reaching 8 (scheduler `dbg_ref_pending_o`) | GC:1535, GC:1257, ML:169 |
| 0x03 | `AW_RAGGED` | Error | `w_ev_aw_ragged` (AXI plane `dbg_aw_ragged_o`) | GC:1536, GC:621, ML:170 |
| 0x04 | `RD_BEAT_LOST` | Error | `w_ev_rd_beat_lost` (DFI plane) | GC:1537, GC:1385, ML:171 |
| 0x05 | `RET_ORPHAN` | Error | `w_ev_ret_orphan` (AXI plane `dbg_ret_orphan_o`) | GC:1538, GC:622, ML:172 |
| 0x06 | `DROPPED` | Error | internal drop counter | ML:240-243 |
| 0x08 | `INIT_DONE` | Debug | `init_done_o` rising | GC:1539, ML:173 |
| 0x09 | `INIT_STATE` | Debug | `w_ev_init_state` changed | GC:1540, ML:174 |
| 0x0A | `DIR_FLIP` | Debug | `w_ev_dir_flip`, `_dir`, `_dir_cause`, `_dir_batch` | GC:1541-1544, GC:1253-1256, ML:175 |
| 0x0B | `REFRESH` | Debug | `w_ev_accept` with a REF or REFpb op | GC:1545-1546, GC:1250, GC:1252, ML:176 |
| 0x0C | `ZQ` | Debug | `w_ev_accept` with a ZQCS or ZQCL op | GC:1545-1546, ML:177 |
| 0x0D | `PAGE_TO_PRE` | Debug | `w_ev_to_pre`, a page-timeout PRE | GC:1547, GC:1258, ML:178 |
| 0x0E | `STORE_FULL` | Debug | `aw_push_valid && !aw_push_ready`, `ar_push_valid && !ar_push_ready` | GC:1548-1549, ML:179 |
| 0x0F | `RING_FULL` | Debug | `!rt_alloc_ready` | GC:1550, ML:180 |

: Table 13.5: Internal events and their granite taps

The event codes are `mc_event_e` (PKG:320-336). The `ZQ` event never fires in
granite. granite's ZQ goes through the maintenance channel as an MRW to MR10
(`OP_MRS`), not as a ZQCS or ZQCL op (section 10.4), so
`is_zq_op` never matches (PKG:466-468).

### `u_arb`, the monitor-bus arbiter

A round-robin arbiter in ACK mode over three clients: 0 = read monitor,
1 = write monitor, 2 = `mc_monlite` (OP:28-30, ARB:198-201). The input skids
are off and the output skid is 2 deep (OP:418-421). `block_arb` is tied 0
(OP:425).

### `u_group`, the packet writer

`monbus_axil4_group_1wr` wraps `monbus_group_core_1wr` with a single-beat
AXI-Lite master (GRP:7-17). The core splits each accepted packet by type:

- types selected in `ERR_SELECT` become raw 3-beat records in the 192-beat
  error FIFO, written to the error window, with priority at the write port;
- everything else becomes raw 3-beat records in the 96-beat trace FIFO,
  written to the trace window (GCO:7-23, GCO:51-55, GCO:354-358, GCO:531-535).

Each window has its own burst writer and flush watermark. `monbus_wr_mux2`
merges the two writers onto one port in AW order (GCO:569-644). Compression
is off (`USE_COMPRESSION` 0, `cfg_compress_en` 0; OP:445, OP:475).

The group's per-protocol filters are all open: the AXI and CORE packet masks
are 0, and both protocols route by the same `cfg_err_select` (OP:476-505).
The AXIS slot has no source and is tied to drop nothing and select nothing
(OP:487-495).

Beat layout in both windows: beat 0 = `{4'h0, source_ts[59:0]}`, beat 1 =
`packet[127:64]`, beat 2 = `packet[63:0]` (GCO:38-39).

## The error and trace windows

| Window | Base | Limit | Flush watermark | Packets | Source |
|---|---|---|---|---|---|
| Error | `MON_ERR_BASE_ADDR` | `MON_ERR_LIMIT_ADDR` | `MON_WATERMARK.ERR_FLUSH` (3 = every record) | types with `ERR_SELECT` bit set | RDL:988-989, RDL:995, GCO:11-18 |
| Trace | `MON_BASE_ADDR` | `MON_LIMIT_ADDR` | `MON_WATERMARK.FLUSH` (8 beats) | everything else | RDL:986-987, RDL:994, GCO:20-23 |

: Table 13.6: The two memory windows

Each writer wraps to its base after the limit (RDL:987). Each also flushes on
a timeout: 1024 cycles for trace and 64 for error, the group defaults
(GRP:35-36). All four window registers reset to 0, so software must program
both windows before it enables any source.

`ERR_SELECT` resets to `0x0009`: bit 0 (Error) and bit 3 (Timeout) (RDL:974;
OPKG:58-61). With that reset, error and timeout packets go to the error window
and completion, threshold and debug packets go to the trace window.

## `mon_irq_o`

`mon_irq_o` is the group's `irq_out` (OP:467, GC:1582). It pulses once for
each whole error record whose three write responses have all returned. So
when software sees a pulse, the record is already in memory
(GCO:15-19). `MON_ERR_STATUS.REC_COUNT` counts the same records (GT:440).
`mon_irq_o` leaves `granite_top_geared` as a top-level output (GT:140) and is
not routed to any CSR. With `HAS_MON` 0 it is 0 (OP:534).

## Interfaces

| Group | Signals | Neighbour | Source |
|---|---|---|---|
| Clock, reset | `aclk`, `aresetn` | core | GC:1509-1510 |
| AXI taps | `tap_ar*`, `tap_r*`, `tap_aw*`, `tap_w*`, `tap_b*` | core `s_axi_*` | GC:1511-1532 |
| Event taps | `ev_*_i`, Table 13.5 | training, scheduler, AXI, DFI planes, store, ring | GC:1533-1550 |
| Configuration | `cfg_*` from `mon_cfg_i` (`mc_mon_cfg_t`) | top, `MON_*` CSRs | GC:1551-1570, PKG:340-361, GT:375-396 |
| Packet writer | `m_axil_aw*`, `m_axil_w*`, `m_axil_b*` -> `m_axil_mon_*` | top output, memory | GC:1571-1581, GT:141-151 |
| Interrupt | `irq_o` -> `mon_irq_o` | top output | GC:1582, GT:140 |
| Status | `err_rec_count`, `rd_/wr_error_count`, `rd_/wr_compl_count`, `core_error_count`, `dropped_count` -> `mon_stat_o` (`mc_mon_stat_t`) | top, `MON_*` status CSRs | GC:1583-1589, PKG:363-371, GT:440-446 |

: Table 13.7: Ocelus plane interfaces

`dropped_count` is the saturating sum of the three sources' loss counts
(OP:522-524).

## CSR fields

The `MON_*` block starts at 0x200. The top copies every field into
`mc_mon_cfg_t` (GT:375-396) and returns `mc_mon_stat_t` into the status
registers (GT:440-446).

| Register | Offset | Field | Bits | Reset | Drives | Source |
|---|---|---|---|---|---|---|
| `MON_CTRL` | 0x200 | `RD_EN` | 0 | 0 | read monitor enable; 0 clears its table | RDL:951, GT:376 |
| `MON_CTRL` | 0x200 | `WR_EN` | 1 | 0 | write monitor enable; 0 clears its table | RDL:952, GT:377 |
| `MON_CTRL` | 0x200 | `CORE_EN` | 2 | 0 | `mc_monlite` enable | RDL:953, GT:378 |
| `MON_CTRL` | 0x200 | `ERROR_EN` | 3 | 1 | port monitors' error packets | RDL:954, GT:379 |
| `MON_CTRL` | 0x200 | `COMPL_EN` | 4 | 0 | completion packets | RDL:955, GT:380 |
| `MON_CTRL` | 0x200 | `TIMEOUT_EN` | 5 | 1 | timeout packets | RDL:956, GT:381 |
| `MON_CTRL` | 0x200 | `THRESH_EN` | 6 | 0 | threshold packets | RDL:957, GT:382 |
| `MON_CTRL` | 0x200 | `FREQ_SEL` | 11:8 | 0 | tick table index (no effect, Section 13.3.2) | RDL:958, GT:384 |
| `MON_CTRL` | 0x200 | `TIMEOUT_US` | 31:16 | 1000 | no-progress timeout, us; 0 = never | RDL:959, GT:383 |
| `MON_LATENCY_THRESH` | 0x204 | `VAL` | 31:0 | 4096 | latency threshold, cycles | RDL:965, GT:386 |
| `MON_ROUTE` | 0x208 | `PKT_MASK` | 15:0 | 0 | port monitors drop a packet type | RDL:973, GT:387 |
| `MON_ROUTE` | 0x208 | `ERR_SELECT` | 31:16 | `0x0009` | packet types to the error window | RDL:974, GT:389 |
| `MON_CORE_EV` | 0x20C | `EV_EN` | 15:0 | `0x007F` | `mc_monlite` event enables, bit = code | RDL:982, GT:388 |
| `MON_CORE_EV` | 0x20C | `ACTIVE_THRESH` | 31:16 | 8 | port monitors' active-count threshold | RDL:983, GT:385 |
| `MON_BASE_ADDR` | 0x210 | `VAL` | 31:0 | 0 | trace window base | RDL:986, GT:390 |
| `MON_LIMIT_ADDR` | 0x214 | `VAL` | 31:0 | 0 | trace window limit | RDL:987, GT:391 |
| `MON_ERR_BASE_ADDR` | 0x218 | `VAL` | 31:0 | 0 | error window base | RDL:988, GT:393 |
| `MON_ERR_LIMIT_ADDR` | 0x21C | `VAL` | 31:0 | 0 | error window limit | RDL:989, GT:394 |
| `MON_WATERMARK` | 0x220 | `FLUSH` | 15:0 | 8 | trace flush, beats | RDL:994, GT:392 |
| `MON_WATERMARK` | 0x220 | `ERR_FLUSH` | 31:16 | 3 | error flush, beats | RDL:995, GT:395 |
| `MON_ERR_STATUS` | 0x224 | `REC_COUNT` | 15:0 | hw | error records landed (wraps) | RDL:1002, GT:440 |
| `MON_ERR_STATUS` | 0x224 | `DROPPED` | 31:16 | hw | events lost at the sources (saturating) | RDL:1003, GT:441 |
| `MON_RD_STATS` | 0x228 | `ERRORS`, `COMPLETIONS` | 15:0, 31:16 | hw | read monitor error + timeout, completion packets | RDL:1008-1009, GT:442-443 |
| `MON_WR_STATS` | 0x22C | `ERRORS`, `COMPLETIONS` | 15:0, 31:16 | hw | write monitor counts | RDL:1014-1015, GT:444-445 |
| `MON_CORE_STATS` | 0x230 | `ERRORS` | 15:0 | hw | `mc_monlite` error packets | RDL:1020, GT:446 |

: Table 13.8: The `MON_*` CSR fields

With every reset value, all three sources are off (`RD_EN`, `WR_EN`, `CORE_EN`
all 0), so a `HAS_MON` 1 build is silent until software enables a source.
`EV_EN` `0x007F` enables the seven error events, including `DROPPED`, and none
of the debug events (RDL:982; PKG:320-336).

## Stale comments and open questions

No stale comment was found in the plane's instance or in OP.

Open questions:

1. The lite tables hold `MAX_TRANSACTIONS` 8 per direction (OP:66), but
   granite allows `RD_RET_DEPTH` reads in flight: 32 by default and 64 on the
   rig (GC:40, CT:612-616). A command that finds no free slot is counted as
   refused, and its beats then surface as ORPHAN error packets
   (AML:29-33). The refused count is left open (OP:304, OP:364). Under deep traffic
   the read monitor could report false errors. Should granite pass
   `MAX_TRANSACTIONS` sized to `RD_RET_DEPTH`, or wire the refused count to a
   CSR?
2. `MON_ACLK_MHZ` must match the real `aclk`, because the tick table holds
   only that frequency (Section 13.3.2). The core default is 100 MHz but the
   rig's default clock is 75 MHz (CT:138-144); the harness passes
   `FPGA_CLK_HZ / 1e6` (CH:720), which is right only if `FPGA_CLK_HZ` follows
   the chosen clock plan. That was not checked here.
3. The `ZQ` debug event (0x0C) can never fire in granite (Section 13.3.3). Should
   granite's MRW(MR10) count as a ZQ event?
