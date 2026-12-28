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

The Ocelus plane is the controller's built-in observer: two lite AXI monitors
on the core's AXI port, an event monitor on the controller's internal state,
an arbiter, and a packet writer that stores every packet to memory over an
AXI-Lite master port. It is built only when `HAS_MON` is 1, and the default
is 0. This chapter lists every child down to the leaf modules, the taps, the
`MON_*` registers, the two memory windows, `mon_irq_o`, and which builds turn
the plane on. How the shared blocks work inside is in the common MAS
(`common-ip/docs/common_mas/ch11_ocelus_plane/01_mc_ocelus_plane.md`).

## Block diagram

### Figure OC.1: Ocelus plane packet path: two port monitors and the core event monitor, one arbiter, one AXI-Lite packet writer

![Ocelus plane packet path: two port monitors and the core event monitor, one arbiter, one AXI-Lite packet writer](../assets/graphviz/ocelus_plane_packet_path.png)

**Source:** [ocelus_plane_packet_path.dot](../assets/graphviz/ocelus_plane_packet_path.dot)

Read it top to bottom. The taps at the top are the core's AXI read channels,
its internal event nets, and its AXI write channels. The event nets pass one
register stage; the AXI taps do not. Each of the three monitors turns what it
sees into packets and holds them in its own 4-deep queue. The arbiter takes
one packet at a time, and the packet writer routes it to the error window or
the trace window and writes it out on the AXI-Lite master, the bar at the
bottom.

The dashed box is the timestamp: the writer's free-running counter, sent back
up to all three monitors. Every block in this figure except the event
register has its own figure in the section "Hierarchy". The configuration
and status side of the plane is not drawn here; it is in the figure under
"CSR fields".

## About this chapter

This chapter is shared by the granite, gabbro and pumice books. All three
controllers instantiate the same module, `mc_ocelus_plane`, as
`u_ocelus_plane` and build it with the same parameter values, so the block is
documented once. The parameter comparison is in Table OC.7 for granite and
gabbro and in Table OC.13 for pumice. Everything up to the section "Per
controller" describes the shared module and holds for all three controllers.

Everything that differs between the controllers is in the section "Per
controller": the wiring of the internal-event taps, the builds and tests that
turn the plane on, the board rigs, and the line numbers of the CSR block.
granite and gabbro are set side by side there. pumice has its own subsection,
because its board build runs through one more top level and four of its
event taps come from a plane the other two do not have.

Because the chapter sits at a different chapter number in each book, other
chapters of the book are referred to by title, not by number. In this
Markdown source the chapter's own tables and figures carry the placeholder
prefix OC in place of the chapter number; each book's build writes its own
chapter number there, so the printed book shows ordinary table and figure
numbers.

Citations are `file:line`, read from commit `ae51a748f` with the
fixes of 2026-12-27 applied. Paths
are relative to `projects/components/mem-ctrl-ip/`; paths that start `rtl/`
or `projects/` are repository-root paths.

Short path names for the common files:

- OP = `common-ip/rtl/macro/mc_ocelus_plane.sv`
- ML = `common-ip/rtl/fub/mc_monlite.sv`
- PKG = `common-ip/rtl/includes/mc_common_pkg.sv`
- SP = `common-ip/rtl/macro/mc_scheduler_plane.sv`
- AML = `rtl/amba/ocelus/axi_monitor_lite.sv`
- ARB = `rtl/amba/ocelus/monbus_arbiter.sv`
- GRP = `rtl/amba/ocelus/monbus_axil4_group_1wr.sv`
- GCO = `rtl/amba/ocelus/monbus_group_core_1wr.sv`
- OPKG = `rtl/amba/includes/ocelus_common_pkg.sv`
- CFI = `rtl/common/counter_freq_invariant.sv`
- AXP = `common-ip/rtl/macro/mc_axi4_plane.sv` (the axi4-plane of all three controllers)
- SBF = `common-ip/rtl/macro/mc_store_bank_fifo.sv` (the storage-plane of granite and gabbro)

Short path names for granite:

- GRC = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv`
- GRT = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv`
- GRR = `perf-efficient-ip/granite-ddr2-lpddr2/regs/granite_csr.rdl`
- GRX = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv`
- GRM = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_macro.sv`
- GRH = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_harness.sv`
- GRTCL = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/fpga/tcl/create_project.tcl`
- TP2 = `common-ip/rtl/macro/mc_training_plane.sv` (granite's training plane)

Short path names for gabbro:

- GBC = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv`
- GBT = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv`
- GBR = `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl`
- GBM = `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv`
- GBTB = `perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tb/gabbro_core_tb.sv`
- TP3 = `common-ip/rtl/macro/mc_xddr3_training_plane.sv` (gabbro's training plane)
- ZQ3 = `common-ip/rtl/fub/mc_xddr3_zq_ctrl.sv`
- RC3 = `common-ip/rtl/fub/mc_xddr3_refresh_ctrl.sv`

Short path names for pumice:

- PMC = `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv`
- PMT = `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top.sv`
- PMG = `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top_geared.sv`
- PMR = `research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl`
- PMM = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/rtl/ddr2_char_macro.sv`
- PMX = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/ddr2_char_top.sv`
- SCM = `common-ip/rtl/macro/mc_store_cam.sv` (pumice's storage-plane)

pumice's training plane is the same module as granite's (TP2).

## Purpose

The Ocelus plane watches the controller and reports what it sees as 128-bit
monitor packets with a 64-bit side-band timestamp (OPKG:41-42; AML:20-23). It
never touches the traffic it watches. When a packet cannot be delivered, it is
dropped and counted, so the plane cannot stall the controller: the only
backpressure is at the AXI-Lite master, and a full group FIFO drops at the
monitors, not at the watched port (OP:20-26).

It has three sources:

- `u_rd_mon` watches the read channels AR and R of the core's AXI slave port;
- `u_wr_mon` watches the write channels AW, W and B;
- `u_core_mon` turns the controller's internal events into packets:
  calibration errors, ZQ overdue, refresh backlog, AXI and return-path errors,
  init progress, direction flips, refresh and ZQ commands, store and ring full
  (ML:20-43). Which of these each controller can actually raise is in
  Table OC.8 for granite and gabbro and Table OC.14 for pumice.

The three sources share one monitor bus through `u_arb`. `u_group` writes
every packet to memory over `m_axil_mon_*`. Packets whose type is selected in
`MON_ROUTE.ERR_SELECT` go to an error window; everything else goes to a trace
window (GCO:7-24).

## Instance and build switch

The instance is `u_ocelus_plane` in each core. It is always instantiated, but
everything inside sits under `generate if (HAS_MON) begin : g_mon` (OP:165).
With `HAS_MON` 0, `g_no_mon` ties every output to 0 except `m_axil_bready`,
which is 1, and nothing else is built (OP:526-564). The module's own default
for `HAS_MON` is 1 (OP:56); all three cores override it with their own
`HAS_MON` parameter, whose default is 0 (GRC:114, GBC:129, PMC:41).

The plane has eleven parameters (OP:56-66). All three cores pass the same
nine (GRC:1210-1218, GBC:1482-1490, PMC:1586-1594) and leave
`MAX_TRANSACTIONS` (plane default 8, OP:65) and `REF_BACKLOG_MAX` (plane
default `4'd8`, OP:66) at the plane defaults. The values are in Table OC.7
for granite and gabbro and Table OC.13 for pumice.

## Hierarchy

| Instance path | Module | File | Built |
|---|---|---|---|
| `u_ocelus_plane` | `mc_ocelus_plane` | OP | Always instantiated |
| `u_ocelus_plane.g_mon` | event register stage, timeout map | OP | `HAS_MON` = 1 (OP:165-243) |
| `g_mon.u_rd_mon` | `axi_monitor_lite`, `IS_READ` 1 | AML | `HAS_MON` = 1 (OP:254-309) |
| `g_mon.u_rd_mon.u_tick` | `counter_freq_invariant` | CFI | Yes (AML:197-212) |
| `g_mon.u_rd_mon.u_out_q` | `gaxi_fifo_sync`, depth `OUT_DEPTH` 4 | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | Yes (AML:993-1009, AML:76) |
| `g_mon.u_rd_mon.gen_addr_check.u_addr_check` | `axi_monitor_addr_check` | `rtl/amba/ocelus/axi_monitor_addr_check.sv` | No: `N_ADDR_RANGES` 0 (AML:1028-1037, AML:94) |
| `g_mon.u_wr_mon` | `axi_monitor_lite`, `IS_READ` 0 | AML | `HAS_MON` = 1 (OP:314-369) |
| `g_mon.u_wr_mon.u_tick` | `counter_freq_invariant` | CFI | Yes (AML:197-212) |
| `g_mon.u_wr_mon.u_out_q` | `gaxi_fifo_sync`, depth 4 | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | Yes (AML:993-1009) |
| `g_mon.u_core_mon` | `mc_monlite` | ML | `HAS_MON` = 1 (OP:374-408) |
| `g_mon.u_core_mon.u_out_q` | `gaxi_fifo_sync`, depth `OUT_DEPTH` 4 | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | Yes (ML:83, ML:196-209) |
| `g_mon.u_arb` | `monbus_arbiter`, 3 clients | ARB | `HAS_MON` = 1 (OP:417-440) |
| `g_mon.u_arb.u_input_skid` | `gaxi_skid_buffer` | `rtl/amba/gaxi/gaxi_skid_buffer.sv` | No: `INPUT_SKID_ENABLE` 0 (ARB:125-137, OP:419) |
| `g_mon.u_arb.u_arbiter` | `arbiter_round_robin`, ACK mode | `rtl/common/arbiter_round_robin.sv` | Yes (ARB:198-201) |
| `g_mon.u_arb.u_output_skid` | `gaxi_skid_buffer`, depth 2 | `rtl/amba/gaxi/gaxi_skid_buffer.sv` | Yes (ARB:247-257, OP:420-421) |
| `g_mon.u_group` | `monbus_axil4_group_1wr` | GRP | `HAS_MON` = 1 (OP:442-519) |
| `g_mon.u_group.u_axil_wr` | `axil4_master_wr`, 64-bit data | `rtl/amba/axil4/axil4_master_wr.sv` | Yes (GRP:155-161) |
| `u_group.u_axil_wr.aw_channel`, `.w_channel`, `.b_channel` | `gaxi_skid_buffer`, depth 2 each | `rtl/amba/gaxi/gaxi_skid_buffer.sv` | Yes (`rtl/amba/axil4/axil4_master_wr.sv:114-117`, `:138-141`, `:162-165`; depths `:25-27`) |
| `g_mon.u_group.u_core` | `monbus_group_core_1wr` | GCO | Yes (GRP:195-206) |
| `u_group.u_core.u_err_expander` | `monbus_record_expander` | `rtl/amba/ocelus/monbus_record_expander.sv` | Yes (GCO:342) |
| `u_group.u_core.u_err_fifo` | `gaxi_fifo_sync`, 64 bits x 192 | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | Yes (GCO:354-358, GCO:53) |
| `u_group.u_core.u_trace_expander` | `monbus_record_expander` | `rtl/amba/ocelus/monbus_record_expander.sv` | Yes (GCO:389) |
| `u_group.u_core.gen_compressor` | `monbus_compressor` and its skid | `rtl/amba/ocelus/monbus_compressor.sv` | No: `USE_COMPRESSION` 0 (GCO:403-503, OP:445) |
| `u_group.u_core.u_write_fifo` | `gaxi_fifo_sync`, 64 bits x 96 | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | Yes (GCO:531-535, GCO:54) |
| `u_group.u_core.u_err_writer` | `monbus_burst_writer`, single beat | `rtl/amba/ocelus/monbus_burst_writer.sv` | Yes (GCO:572-577) |
| `u_group.u_core.u_trace_writer` | `monbus_burst_writer`, single beat | `rtl/amba/ocelus/monbus_burst_writer.sv` | Yes (GCO:606-611) |
| `u_err_writer` / `u_trace_writer` `.u_mod3_win`, `.u_mod3_4kb`, `.u_mod3_fifo` | `math_mod_3_compress` | `rtl/math/math_mod_3_compress.sv` | Yes (`rtl/amba/ocelus/monbus_burst_writer.sv:369-380`) |
| `u_group.u_core.u_wr_mux` | `monbus_wr_mux2`, `ORDER_DEPTH` 8 | `rtl/amba/ocelus/monbus_wr_mux2.sv` | Yes (GCO:640-644) |
| `u_ocelus_plane.g_no_mon` | tie-offs | OP | `HAS_MON` = 0 (OP:526-564) |

: Table OC.1: Every instance in the Ocelus plane

The hierarchy is the same in all three controllers, because the parameters
are the same. `monbus_record_expander`, `monbus_wr_mux2`, `math_mod_3_compress`,
`counter_freq_invariant`, `arbiter_round_robin`, `gaxi_skid_buffer` and
`gaxi_fifo_sync` are leaves for this book. Their internals are in the
`docs/markdown/rtl-amba` and `rtl-common` module pages.

### The event register stage

This stage has no figure of its own: it is a single rank of registers with no
enable, drawn as the block "Event register" in the packet-path figure at the
top of the chapter.

`g_mon` registers every internal-event tap once before `mc_monlite` sees it
(OP:184-243). All taps move one cycle together, so their order is kept
(OP:182). The stage exists to keep the scheduler's pick and the store's full
flags off a long path into the monitor's detect and drop count (OP:178-183).
The timing figure quoted in that comment was measured on granite's board and
is reported under "Measured on granite".

In the same block, `MON_CTRL.TIMEOUT_US` = 0 is mapped to `16'hFFFF`, meaning
never: the lite monitor compares its counter against the value, so 0 becomes
the largest (OP:172-175).

### `u_rd_mon` and `u_wr_mon`, the port monitors

#### Figure OC.2: Port monitor axi_monitor_lite (u_rd_mon and u_wr_mon): the transaction table, the registered events, the class-priority pick and the output queue

![Port monitor axi_monitor_lite (u_rd_mon and u_wr_mon): the transaction table, the registered events, the class-priority pick and the output queue](../assets/graphviz/ocelus_port_monitor.png)

**Source:** [ocelus_port_monitor.dot](../assets/graphviz/ocelus_port_monitor.dot)

One figure serves both instances. The dashed block, the AW-order queue,
exists only in the write monitor, and the response tap (B) is used only
there. Read the centre column downward: a handshake is attributed to a table
entry, the entry raises events, the events are registered, one event a cycle
is picked by class, and its compact entry waits in the output queue.

The timeout scan on the right reads one table entry a cycle against the two
shared time counters. The loss counters on the left count what the pick and
the holds could not keep, and the commands that found no free table slot.

Each is an `axi_monitor_lite`: a table of `MAX_TRANSACTIONS` 8 outstanding
transactions (OP:257, OP:317, OP:65), one allocation per command handshake,
one lookup per response by ID (AML:38-54). It emits:

- error packets for response errors, orphan beats and burst-length
  violations;
- completion packets with latency;
- timeout packets when a transaction makes no progress for `TIMEOUT_US`;
- threshold packets for active count and latency (AML:17-23).

It has no performance, debug or ID-filter packets (AML:25-36). A command that
finds no free table slot is counted as refused, and its beats then surface as
ORPHAN error packets (AML:29-32).

| Monitor port | Read monitor tap | Write monitor tap | Source |
|---|---|---|---|
| command | AR: `araddr`, `arid`, `arlen`, `arvalid && RD_EN`, `arready` | AW: `awaddr`, `awid`, `awlen`, `awvalid && WR_EN`, `awready` | OP:269-273, OP:329-333 |
| data | R: `rid`, `rlast`, `rresp`, `rvalid && RD_EN`, `rready` | W: `awid` (W carries no ID, the lite orders it), `wlast`, resp 0, `wvalid && WR_EN`, `wready` | OP:274-278, OP:334-338, OP:312 |
| response | R again, `rvalid && rlast && RD_EN` | B: `bid`, `bresp`, `bvalid && WR_EN`, `bready` | OP:279-282, OP:339-342 |
| clear | `!MON_CTRL.RD_EN` | `!MON_CTRL.WR_EN` | OP:267, OP:327 |

: Table OC.2: Port-monitor taps

The taps are the core's own `s_axi_*` signals (OP:75), after the geared top's
width gearing. They are not the top's host port.

Both monitors use `CFI_MIN_FREQ_MHZ` = `CFI_MAX_FREQ_MHZ` = `ACLK_MHZ`
(OP:262-263, OP:322-323). The microsecond tick table (16 entries, AML:99)
therefore has every entry at `ACLK_MHZ`, and `MON_CTRL.FREQ_SEL` selects among
identical entries; changing it only restarts the tick divider (CFI:209). The
tick is right only if `ACLK_MHZ` matches the real `aclk`. The address checker
inputs are tied off (OP:292-296, OP:352-356), and the active count, busy and
refused count outputs are left open (OP:301-305, OP:361-365).

### `u_core_mon`, the internal-event monitor

#### Figure OC.3: Core event monitor mc_monlite (u_core_mon): event decode, pending bits and payloads, the lowest-code pick, and the output queue

![Core event monitor mc_monlite (u_core_mon): event decode, pending bits and payloads, the lowest-code pick, and the output queue](../assets/graphviz/ocelus_core_mon.png)

**Source:** [ocelus_core_mon.dot](../assets/graphviz/ocelus_core_mon.dot)

The taps at the top are the plane's registered event nets. The decode block
turns them into one bit per event code, using the edge detectors on the left
for the events that fire on a rising edge or a change. An event sets its
pending bit and latches its payload; an event whose bit is still set is added
to the drop counter. The pick takes the lowest pending code each cycle, the
format block builds the packet, and the queue holds it for the arbiter.

Which core net drives each tap is not in this figure, because it differs
between the controllers. It is in the three tap figures: Figure OC.7
(granite), Figure OC.8 (gabbro) and Figure OC.9 (pumice).

`mc_monlite` keeps one pending bit per event. An event sets its bit and
latches its payload. Each cycle the lowest-numbered pending event, errors
first, goes into the 4-deep output queue if it has room (ML:45-48,
ML:226-246). An event that fires again while its bit is still set is lost and
counted, and so is everything while the queue is full and the bit is held
(ML:49-51, ML:248-255). The count goes out as a `DROPPED` packet once nothing
else is pending, and clears to whatever was lost in that same cycle; the
counter saturates at `16'hFFFF` (ML:240-243, ML:279-286).
`MON_CTRL.CORE_EN` 0 clears all pending bits; `MON_CORE_EV.EV_EN` masks
events one by one (ML:54-56, ML:183, ML:271). The edge detectors keep running
either way, so turning the monitor on does not report a level that was
already up (ML:55-56, ML:141-159).

| Code | Event | Class | Fires on | Payload (`event_data`) | Source |
|---|---|---|---|---|---|
| 0x00 | `CAL_ERR` | Error | `ev_cal_err_i` rising | 0 | ML:23, ML:167 |
| 0x01 | `ZQ_OVERDUE` | Error | `ev_zq_overdue_i` rising | 0 | ML:24, ML:168 |
| 0x02 | `REF_BACKLOG` | Error | `ev_ref_pending_i` reaching `REF_BACKLOG_MAX` 8 (rising) | [3:0] pending | ML:25-26, ML:138, ML:169 |
| 0x03 | `AW_RAGGED` | Error | `ev_aw_ragged_i` (level, every cycle it is 1) | 0 | ML:27, ML:170 |
| 0x04 | `RD_BEAT_LOST` | Error | `ev_rd_beat_lost_i` | 0 | ML:28, ML:171 |
| 0x05 | `RET_ORPHAN` | Error | `ev_ret_orphan_i` | 0 | ML:29, ML:172 |
| 0x06 | `DROPPED` | Error | internal drop counter non-zero and nothing else pending | [15:0] count lost | ML:30, ML:240-243 |
| 0x08 | `INIT_DONE` | Debug | `ev_init_done_i` rising | [4:0] init state | ML:31, ML:173 |
| 0x09 | `INIT_STATE` | Debug | `ev_init_state_i` changed | [4:0] new state | ML:32, ML:174 |
| 0x0A | `DIR_FLIP` | Debug | `ev_dir_flip_i` | [7:0] batch that ended, [8] new direction (1 = write), [10:9] cause (0 old-direction fire, 1 drained, 2 batch cap) | ML:33-36, ML:175, ML:275 |
| 0x0B | `REFRESH` | Debug | `ev_cmd_accept_i` with a REF or REFpb op | [4:0] `dram_op_e` | ML:37, ML:176, PKG:470-472 |
| 0x0C | `ZQ` | Debug | `ev_cmd_accept_i` with a ZQCS or ZQCL op | [4:0] `dram_op_e` | ML:38, ML:177, PKG:478-480 |
| 0x0D | `PAGE_TO_PRE` | Debug | `ev_accept_to_pre_i`, a page-timeout PRE accepted | 0 | ML:39, ML:178 |
| 0x0E | `STORE_FULL` | Debug | the store began refusing a push (rising of write-full OR read-full) | [0] write side, [1] read side | ML:40-41, ML:139, ML:179, ML:278 |
| 0x0F | `RING_FULL` | Debug | the read-return ring went full (rising) | 0 | ML:42-43, ML:180 |

: Table OC.3: Internal events of `mc_monlite`

The event codes are `mc_event_e` (PKG:320-336). Codes below 0x08 are sent as
Error packets and the rest as Debug packets (ML:298). The net each controller
connects to every `ev_*_i` port, and whether the event can fire there, is in
Table OC.8 for granite and gabbro and Table OC.14 for pumice.

### `u_arb`, the monitor-bus arbiter

#### Figure OC.4: Monitor-bus arbiter monbus_arbiter (u_arb): three clients, a round-robin grant held until acknowledged, and the output skid

![Monitor-bus arbiter monbus_arbiter (u_arb): three clients, a round-robin grant held until acknowledged, and the output skid](../assets/graphviz/ocelus_arbiter.png)

**Source:** [ocelus_arbiter.dot](../assets/graphviz/ocelus_arbiter.dot)

A client's valid is its request. The grant is held until the granted
client's packet has actually been taken by the output skid; the dashed arrow
is that acknowledge. The input skids of the module are not built in this
plane, so the three monitors' queue outputs reach the mux directly.

A round-robin arbiter in ACK mode over three clients: 0 = read monitor,
1 = write monitor, 2 = `mc_monlite` (OP:28-30, ARB:198-201). The input skids
are off and the output skid is 2 deep (OP:419-421). `block_arb` is tied 0
(OP:425).

### `u_group`, the packet writer

#### Figure OC.5: Packet writer monbus_axil4_group_1wr (u_group): route by ERR_SELECT, two beat FIFOs, two window writers, one AXI-Lite write port

![Packet writer monbus_axil4_group_1wr (u_group): route by ERR_SELECT, two beat FIFOs, two window writers, one AXI-Lite write port](../assets/graphviz/ocelus_group_writer.png)

**Source:** [ocelus_group_writer.dot](../assets/graphviz/ocelus_group_writer.dot)

The left column is the error path and the right column is the trace path.
Each packet becomes three 64-bit beats, waits in its path's FIFO, and is
written into its window by its own writer. The merge block puts the two
writers on the one write port, error writer first.

The dashed path on the left counts error records that have landed: the error
writer's write responses are pooled and every three beats give one interrupt
pulse and one count. The compressor of the module is not built in this plane
and is not drawn.

`monbus_axil4_group_1wr` wraps `monbus_group_core_1wr` with a single-beat
AXI-Lite master (GRP:7-18). The core splits each accepted packet by type:

- types selected in `ERR_SELECT` become raw 3-beat records in the 192-beat
  error FIFO, written to the error window, with priority at the write port;
- everything else becomes raw 3-beat records in the 96-beat trace FIFO,
  written to the trace window (GCO:7-24, GCO:53-54, GCO:354-358, GCO:531-535).

Each window has its own burst writer and flush watermark. `monbus_wr_mux2`
merges the two writers onto one port in AW order (GCO:26-30, GCO:572-644).
Compression is off (`USE_COMPRESSION` 0, `cfg_compress_en` 0; OP:445, OP:475).

The group's per-protocol filters are all open: the AXI and CORE packet masks
are 0, and both protocols route by the same `cfg_err_select` (OP:476-486,
OP:496-504). The AXIS slot has no source and is tied to drop nothing and
select nothing (OP:487-495). The group also supplies the free-running
timestamp that all three sources stamp their packets with (OP:167-170,
OP:455).

Beat layout in both windows: beat 0 = `{4'h0, source_ts[59:0]}`, beat 1 =
`packet[127:64]`, beat 2 = `packet[63:0]` (GCO:38-39).

## The error and trace windows

| Window | Base | Limit | Flush watermark | Packets | Source |
|---|---|---|---|---|---|
| Error | `MON_ERR_BASE_ADDR` | `MON_ERR_LIMIT_ADDR` | `MON_WATERMARK.ERR_FLUSH` (3 = every record) | types with `ERR_SELECT` bit set | GCO:12-19 |
| Trace | `MON_BASE_ADDR` | `MON_LIMIT_ADDR` | `MON_WATERMARK.FLUSH` (8 beats) | everything else | GCO:21-24 |

: Table OC.4: The two memory windows

Both writers are the same module, `monbus_burst_writer`, with the same window
logic (GCO:572-611): when no whole record fits before the limit, the write
pointer goes back to the base (`rtl/amba/ocelus/monbus_burst_writer.sv:347-359`).
So both windows wrap. The RDL says so for the trace limit only (GRR:987,
GBR:679, PMR:1162) and is silent for the error limit (GRR:989, GBR:681,
PMR:1164). Each writer also flushes on a timeout: 1024 cycles for trace and
64 for error, the group defaults, which the plane does not override
(GRP:35-36, OP:442-446). All four window registers reset to
0, so software must program both windows before it enables any source.

`ERR_SELECT` resets to `0x0009`: bit 0 (Error) and bit 3 (Timeout)
(OPKG:58-61). With that reset, error and timeout packets go to the error
window and completion, threshold and debug packets go to the trace window.

## `mon_irq_o`

`mon_irq_o` is the group's `irq_out` (OP:467). It pulses once for each whole
error record whose three write responses have all returned. So when software
sees a pulse, the record is already in memory (GCO:15-19).
`MON_ERR_STATUS.REC_COUNT` counts the same records (OP:468, OP:156).
`mon_irq_o` leaves the geared top as a top-level output and is not routed to
any CSR (Table OC.11). With `HAS_MON` 0 it is 0 (OP:534).

## Interfaces

| Group | Signals | Neighbour | Source |
|---|---|---|---|
| Clock, reset | `aclk`, `aresetn` | core | OP:72-73 |
| AXI taps | `tap_ar*`, `tap_r*`, `tap_aw*`, `tap_w*`, `tap_b*` | core `s_axi_*` | OP:76-97 |
| Event taps | `ev_*_i`, Table OC.3 and Table OC.8 | training plane, refresh logic, scheduler, AXI and DFI planes, store, ring | OP:100-117 |
| Configuration | `cfg_*` from `mon_cfg_i` (`mc_mon_cfg_t`) | top, `MON_*` CSRs | OP:120-139, PKG:340-361 |
| Packet writer | `m_axil_aw*`, `m_axil_w*`, `m_axil_b*` -> `m_axil_mon_*` | top output, memory | OP:142-152 |
| Interrupt | `irq_o` -> `mon_irq_o` | top output | OP:155 |
| Status | `err_rec_count`, `rd_/wr_error_count`, `rd_/wr_compl_count`, `core_error_count`, `dropped_count` -> `mon_stat_o` (`mc_mon_stat_t`) | top, `MON_*` status CSRs | OP:156-162, PKG:363-371 |

: Table OC.5: Ocelus plane interfaces

`dropped_count` is the saturating sum of the three sources' loss counts
(OP:521-524). Each source clears its own count when its DROPPED packet goes
out (AML:941, ML:279-282), so the sum can fall as well as rise. The port
monitors' error and completion counts stop at `16'hFFFF`, and all four of a
port monitor's counts are cleared while its enable is 0 (AML:937-946).
`mc_monlite`'s error count wraps (ML:320-325). The writer port is 32-bit address, 64-bit data, write channels
only (OP:142-152 with `MON_ADDR_WIDTH` 32). The lines where each core and top
connect these groups are in Table OC.11.

## CSR fields

### Figure OC.6: Ocelus plane configuration and status: the MON_* fields in, where each goes, and the status counts back

![Ocelus plane configuration and status: the MON_* fields in, where each goes, and the status counts back](../assets/graphviz/ocelus_plane_cfg_status.png)

**Source:** [ocelus_plane_cfg_status.dot](../assets/graphviz/ocelus_plane_cfg_status.dot)

The configuration fields enter at the top from the register block and fan out
to the three monitors and the packet writer. Two things happen to them on the
way: a timeout of 0 is mapped to the largest value, meaning never, and the
writer's per-protocol masks are tied to 0, so the writer only routes by
`ERR_SELECT`. The status counts come back at the bottom; the dropped count is
the saturating sum of the three monitors' loss counts.

The `MON_*` block starts at 0x200 in all three controllers. The register
names, offsets, field names, bit positions and reset values are identical in
the three RDL files. granite's and pumice's text for the 13 registers is the
same line for line (GRR:949-1022, PMR:1124-1197); gabbro's differs only in
shorter descriptions and in declaring the unused bits of `MON_CTRL` as
explicit read-only reserved fields (GBR:649, GBR:651). Each top copies every
field into `mc_mon_cfg_t` and returns `mc_mon_stat_t` into the status
registers. The RDL and top line citations are in Table OC.12 for granite and
gabbro and Table OC.18 for pumice.

| Register | Offset | Field | Bits | Reset | Drives |
|---|---|---|---|---|---|
| `MON_CTRL` | 0x200 | `RD_EN` | 0 | 0 | read monitor enable; 0 clears its table |
| `MON_CTRL` | 0x200 | `WR_EN` | 1 | 0 | write monitor enable; 0 clears its table |
| `MON_CTRL` | 0x200 | `CORE_EN` | 2 | 0 | `mc_monlite` enable |
| `MON_CTRL` | 0x200 | `ERROR_EN` | 3 | 1 | port monitors' error packets |
| `MON_CTRL` | 0x200 | `COMPL_EN` | 4 | 0 | completion packets |
| `MON_CTRL` | 0x200 | `TIMEOUT_EN` | 5 | 1 | timeout packets |
| `MON_CTRL` | 0x200 | `THRESH_EN` | 6 | 0 | threshold packets |
| `MON_CTRL` | 0x200 | `FREQ_SEL` | 11:8 | 0 | tick table index (no effect, see the port monitors above) |
| `MON_CTRL` | 0x200 | `TIMEOUT_US` | 31:16 | 1000 | no-progress timeout, microseconds; 0 = never |
| `MON_LATENCY_THRESH` | 0x204 | `VAL` | 31:0 | 4096 | latency threshold, cycles |
| `MON_ROUTE` | 0x208 | `PKT_MASK` | 15:0 | 0 | port monitors drop a packet type |
| `MON_ROUTE` | 0x208 | `ERR_SELECT` | 31:16 | `0x0009` | packet types to the error window |
| `MON_CORE_EV` | 0x20C | `EV_EN` | 15:0 | `0x007F` | `mc_monlite` event enables, bit = code |
| `MON_CORE_EV` | 0x20C | `ACTIVE_THRESH` | 31:16 | 8 | port monitors' active-count threshold |
| `MON_BASE_ADDR` | 0x210 | `VAL` | 31:0 | 0 | trace window base |
| `MON_LIMIT_ADDR` | 0x214 | `VAL` | 31:0 | 0 | trace window limit |
| `MON_ERR_BASE_ADDR` | 0x218 | `VAL` | 31:0 | 0 | error window base |
| `MON_ERR_LIMIT_ADDR` | 0x21C | `VAL` | 31:0 | 0 | error window limit |
| `MON_WATERMARK` | 0x220 | `FLUSH` | 15:0 | 8 | trace flush, beats |
| `MON_WATERMARK` | 0x220 | `ERR_FLUSH` | 31:16 | 3 | error flush, beats |
| `MON_ERR_STATUS` | 0x224 | `REC_COUNT` | 15:0 | hw | error records landed (wraps) |
| `MON_ERR_STATUS` | 0x224 | `DROPPED` | 31:16 | hw | events lost at the sources (saturating) |
| `MON_RD_STATS` | 0x228 | `ERRORS`, `COMPLETIONS` | 15:0, 31:16 | hw | read monitor error + timeout packets, completion packets |
| `MON_WR_STATS` | 0x22C | `ERRORS`, `COMPLETIONS` | 15:0, 31:16 | hw | write monitor counts |
| `MON_CORE_STATS` | 0x230 | `ERRORS` | 15:0 | hw | `mc_monlite` error packets (bits 31:16 reserved) |

: Table OC.6: The `MON_*` CSR fields, the same in granite, gabbro and pumice

With every reset value, all three sources are off (`RD_EN`, `WR_EN`, `CORE_EN`
all 0), so a `HAS_MON` 1 build is silent until software enables a source.
`EV_EN` `0x007F` enables the seven error events, including `DROPPED`, and none
of the debug events (PKG:320-336). With `HAS_MON` 0 the registers still exist
and hold what software writes; every status field reads 0 (OP:535-541).

## Per controller

### Parameters

Every parameter resolves to the same value in granite and gabbro. pumice's
instance resolves to the same eleven values; its columns, resolved through
its board build chain, are in Table OC.13 in the subsection "pumice".

| Parameter | Resolved value (both) | granite: passed as, default | granite source | gabbro: passed as, default | gabbro source |
|---|---|---|---|---|---|
| `HAS_MON` | 0 | `HAS_MON`, `1'b0` | GRC:1210, GRC:114, GRT:65, GRT:542 | `HAS_MON`, `1'b0` | GBC:1482, GBC:129, GBT:91, GBT:691 |
| `AXI_ID_WIDTH` | 8 | `IW` = `AXI_ID_WIDTH`, 8 | GRC:1211, GRC:156, GRC:31, GRT:35 | `IW` = `AXI_ID_WIDTH`, 8 | GBC:1483, GBC:59, GBT:52 |
| `AXI_ADDR_WIDTH` | 32 | `AW` = `AXI_ADDR_WIDTH`, 32 | GRC:1212, GRC:157, GRC:32, GRT:36 | `AW` = `AXI_ADDR_WIDTH`, 32 | GBC:1484, GBC:60, GBT:53 |
| `MON_ADDR_WIDTH` | 32 | literal 32 | GRC:1213 | literal 32 | GBC:1485 |
| `ACLK_MHZ` | 100 | `MON_ACLK_MHZ`, 100 | GRC:1214, GRC:115, GRT:66, GRT:543 | `MON_ACLK_MHZ`, `GABBRO_ACLK_MHZ` = 100 | GBC:1486, GBC:130, GBT:92, GBT:692, `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:52` |
| `UNIT_ID` | `8'h20` | `MON_UNIT_ID`, `8'h20` | GRC:1215, GRC:116, GRT:67, GRT:544 | `MON_UNIT_ID`, `8'h20` | GBC:1487, GBC:131, GBT:93, GBT:693 |
| `AGENT_RD` | `16'h0010` | `MON_AGENT_RD`, `16'h0010` | GRC:1216, GRC:117, GRT:68, GRT:545 | `MON_AGENT_RD`, `16'h0010` | GBC:1488, GBC:132, GBT:94, GBT:694 |
| `AGENT_WR` | `16'h0011` | `MON_AGENT_WR`, `16'h0011` | GRC:1217, GRC:118, GRT:69, GRT:546 | `MON_AGENT_WR`, `16'h0011` | GBC:1489, GBC:133, GBT:95, GBT:695 |
| `AGENT_CORE` | `16'h0012` | `MON_AGENT_CORE`, `16'h0012` | GRC:1218, GRC:119, GRT:70, GRT:547 | `MON_AGENT_CORE`, `16'h0012` | GBC:1490, GBC:134, GBT:96, GBT:696 |
| `MAX_TRANSACTIONS` | 8 | not passed, plane default | OP:65 | not passed, plane default | OP:65 |
| `REF_BACKLOG_MAX` | `4'd8` | not passed, plane default | OP:66 | not passed, plane default | OP:66 |

: Table OC.7: Parameters of `u_ocelus_plane` in granite and gabbro

The resolved values are those of each controller's default build. A build
that overrides `HAS_MON` or `MON_ACLK_MHZ` at the top changes them for that
build only; granite's board rig does both (Table OC.9, Table OC.10). The
only textual difference is the spelling of the `MON_ACLK_MHZ` default: a
literal 100 in granite, the package constant `GABBRO_ACLK_MHZ` (100) in
gabbro.

### Internal-event taps

The two figures below show, for granite and for gabbro, which core net drives
each event tap. Table OC.8 after them gives the same facts with citations,
and says for each event whether it can fire. pumice's figure and table are
in the subsection "pumice".

#### granite

##### Figure OC.7: granite internal-event taps: the net behind each mc_monlite event

![granite internal-event taps: the net behind each mc_monlite event](../../granite_mas/assets/graphviz/81_granite_ocelus_taps.png)

**Source:** [81_granite_ocelus_taps.dot](../../granite_mas/assets/graphviz/81_granite_ocelus_taps.dot)

The blocks at the top are the granite planes the taps come from. The table
has one row per event code: the packet class, the condition the monitor fires
on, the plane input, and the granite net that drives it. The figure does not
say whether an event can fire; that, with the reason, is in Table OC.8.

#### gabbro

##### Figure OC.8: gabbro internal-event taps: the net behind each mc_monlite event and whether it can fire

![gabbro internal-event taps: the net behind each mc_monlite event and whether it can fire](../../gabbro_mas/assets/graphviz/81_gabbro_ocelus_taps.png)

**Source:** [81_gabbro_ocelus_taps.dot](../../gabbro_mas/assets/graphviz/81_gabbro_ocelus_taps.dot)

The same layout as the granite figure. The packet class and firing condition
columns belong to the shared monitor; the driving net is gabbro's. gabbro
has one more source block than granite, its own refresh controller. Two taps
are tied off in gabbro, the calibration error and the init state: their rows
are shaded and marked "never in gabbro", and the dashed block at the top
right stands for the tie-off.

#### granite and gabbro, with citations

"Can fire" means the tap is a live net that the RTL can drive to the firing
condition; it does not mean a test has observed it. granite's Ocelus test
observes a direction flip among the core packets; no gabbro test observes
any event (Table OC.9).

| Code | Event | granite tap | Can fire in granite | gabbro tap | Can fire in gabbro |
|---|---|---|---|---|---|
| 0x00 | `CAL_ERR` | `cal_err_o` from the training plane's LPDDR2 DQ calibration (GRC:1244, GRC:1013, TP2:329) | Only with `HAS_LPDDR2` 1 and an LPDDR2 memory type: the calibration block is built under `HAS_LPDDR2` (GRC:81, GRC:982) and runs only for `MEMTYPE_LPDDR2` (`common-ip/rtl/fub/mc_lpddr2_dq_cal.sv:102`). Never on a DDR2 device, which is what the board carries | tied `1'b0`: no LPDDR2 DQ calibration on DDR3 (GBC:1516) | Never |
| 0x01 | `ZQ_OVERDUE` | `zq_overdue_o` from the training plane's LPDDR2 ZQ controller (GRC:1245, GRC:1017, TP2:142) | Only with `HAS_LPDDR2` 1 and an LPDDR2 memory type (GRC:981, `common-ip/rtl/fub/mc_lpddr2_zq_ctrl.sv:92`); tied 0 otherwise (TP2:150). The controller's demand input is wired (GRC:988) | `zq_overdue_o` rising, from the DDR3 training plane (GBC:1517, GBC:1209) | Wired, but never: the ZQ controller sets its overdue flag only under `demand_i` (ZQ3:152, ZQ3:176-177, ZQ3:194), which the training plane ties to 0 (TP3:106) |
| 0x02 | `REF_BACKLOG` | `w_ev_ref_pending`, the scheduler plane's `dbg_ref_pending_o`, the backlog of its internal refresh controller (GRC:1246, GRC:964, SP:810-839) | Yes: the backlog counter stops at `MAX_PENDING` 8, the monitor's trip level (see the notes below) | `w_ref_pending`, `u_refresh.pending_refreshes_o` of `mc_xddr3_refresh_ctrl`, outside the scheduler plane (GBC:1518, GBC:959) | Yes |
| 0x03 | `AW_RAGGED` | `w_ev_aw_ragged`, the axi4-plane's `dbg_aw_slverr_o`: an AW answered with SLVERR, a FIXED or WRAP burst (GRC:1247, GRC:592, AXP:180) | Yes | `w_ev_aw_ragged`, the axi4-plane's `dbg_aw_slverr_o` (GBC:1519, GBC:686, AXP:180) | Yes |
| 0x04 | `RD_BEAT_LOST` | `w_ev_rd_beat_lost`, DFI plane `rd_beat_lost_o` (GRC:1248, GRC:1093) | Yes | `w_ev_rd_beat_lost`, DFI plane `rd_beat_lost_o` (GBC:1520, GBC:1296) | Yes |
| 0x05 | `RET_ORPHAN` | `w_ev_ret_orphan`, the axi4-plane's `dbg_ret_orphan_o`, from the read return ring (GRC:1249, GRC:594, AXP:651) | Yes | `w_ev_ret_orphan`, the axi4-plane's `dbg_ret_orphan_o` (GBC:1521, GBC:688, AXP:651) | Yes |
| 0x06 | `DROPPED` | internal drop counter (ML:240-243) | Yes | internal drop counter (ML:240-243) | Yes |
| 0x08 | `INIT_DONE` | `init_done_o` rising; payload is the init state (GRC:1250, GRC:749) | Yes | `init_done_o` rising; payload (init state) always 0 (GBC:1522, GBC:1523) | Yes |
| 0x09 | `INIT_STATE` | `w_ev_init_state`, the init plane's `init_state_o` (GRC:1251, GRC:750) | Yes | tied `5'd0`: the DDR3 init sequencer exports no state (GBC:1523) | Never |
| 0x0A | `DIR_FLIP` | `w_ev_dir_flip`, `_dir`, `_dir_cause`, `_dir_batch` from the scheduler plane (GRC:1252-1255, GRC:960-963) | Yes; seen by granite's Ocelus test | `w_ev_dir_flip`, `_dir`, `_dir_cause`, `_dir_batch` from the scheduler plane (GBC:1524-1527, GBC:1175-1178) | Yes |
| 0x0B | `REFRESH` | `w_ev_accept` with a refresh op (GRC:1256-1257, GRC:957, GRC:959) | Yes. The scheduler is built with `REF_HAS_REFPB` 0 (GRC:792) | `w_ev_accept` with a REF op (GBC:1528-1529, GBC:1172, GBC:1174) | Yes. DDR3 is all-bank refresh (GBC:941), so only REF ops occur; the per-bank op the event also accepts never does |
| 0x0C | `ZQ` | `w_ev_accept` with a ZQCS or ZQCL op (GRC:1256-1257) | Never: the scheduler has `HAS_ZQ` 0 and `zq_req_i` tied 0 (GRC:779, GRC:967), and granite's ZQ goes through the maintenance channel as an MRW to MR10 with op `OP_MRS` (`common-ip/rtl/fub/mc_lpddr2_zq_ctrl.sv:56`, `:190`, `:193`), so `is_zq_op` never matches (PKG:478-480) | `w_ev_accept` with a ZQCS or ZQCL op (GBC:1528-1529) | Yes, for the periodic ZQCS and for the init ZQCL (see the notes below) |
| 0x0D | `PAGE_TO_PRE` | `w_ev_to_pre`, a page-timeout PRE (GRC:1258, GRC:965) | Yes | `w_ev_to_pre`, a page-timeout PRE (GBC:1530, GBC:1181) | Yes |
| 0x0E | `STORE_FULL` | `w_ev_aw_stall`, `w_ev_ar_stall`: the storage-plane's `ev_aw_stall_o` and `ev_ar_stall_o`, a DRAM burst held in the write or the read record expander because the store does not take it (GRC:1259-1260, GRC:660-661, SBF:345-346) | Yes | the same two outputs of gabbro's storage-plane (GBC:1531-1532, GBC:752-753, SBF:345-346) | Yes |
| 0x0F | `RING_FULL` | `w_ev_ring_full`, the axi4-plane's `ev_ring_full_o` = not `rd_alloc_ready_o`: the read return ring has no free entry or its window queue has no free slot (GRC:1261, GRC:591, AXP:614, AXP:711) | Yes | `w_ev_ring_full`, the axi4-plane's `ev_ring_full_o` (GBC:1533, GBC:685, AXP:614, AXP:711) | Yes |

: Table OC.8: Internal-event taps in granite and gabbro

Notes on granite's taps:

- `CAL_ERR`, `ZQ_OVERDUE`. Both come from the LPDDR2 blocks of the training
  plane. LPDDR2 is simulated only on granite; on the DDR2 board these two of
  the seven error events that `EV_EN` enables at reset never fire.
- `REF_BACKLOG`. The scheduler plane's refresh controller counts one
  pending refresh per refresh interval that passes without a grant and stops
  at `MAX_PENDING` 8 (`common-ip/rtl/fub/mc_xddr2_refresh_ctrl.sv:124`,
  `:211-222`). That equals the monitor's trip level `REF_BACKLOG_MAX` 8
  (OP:66, ML:138), so the event marks a full backlog: eight intervals with
  no refresh granted. granite builds the controller without postpone and
  pull-in (GRC:790-791).
- `AW_RAGGED`. The event keeps its name, but since the single axi4-plane
  the net behind it is the plane's "AW answered SLVERR" flag: a FIXED or
  WRAP write burst (GRC:592, AXP:180). The plane pads a partial burst
  itself, so there is no ragged-write condition left to report. The
  read-side flag `dbg_ar_slverr_o` is left open (GRC:593), so an AR answered
  with SLVERR raises no core event (open question 10). The same holds for
  gabbro (GBC:686-687).
- `STORE_FULL`. granite builds one storage-plane, `mc_store_bank_fifo`
  (GRC:611-693); any other `STORE_BACKEND` stops elaboration (GRC:711-716).
  The two taps are that module's expander stalls: a DRAM burst is waiting
  in the write expander, or in the read expander, and the store core does
  not accept it (SBF:345-346).
- `ZQ`. How granite's ZQ calibration is issued is in the training plane
  chapter of the granite book.

Notes on gabbro's taps:

- `REF_BACKLOG`. The backlog comes from `mc_xddr3_refresh_ctrl`, outside the
  scheduler plane (GBC:933-970). The scheduler plane's own
  `dbg_ref_pending_o` is 0 in gabbro, which builds the scheduler with
  `HAS_REFRESH_CTRL` 0, and is left open (GBC:999, GBC:1179-1180, SP:854).
  The refresh controller's backlog saturates at `MAX_PENDING` 8 (RC3:136,
  RC3:265), which equals the monitor's trip level `REF_BACKLOG_MAX` 8 (OP:66,
  ML:138), so the event marks a saturated backlog.
- `ZQ`. gabbro's periodic calibration is a ZQCS that the pick core issues on
  the scheduler's ZQ port (GBC:996, GBC:1183-1185;
  `common-ip/rtl/fub/mc_cmd_arb_bank.sv:1801-1803`, `:2274`), so `is_zq_op`
  matches it. The init sequence's ZQCL
  (`common-ip/rtl/fub/mc_xddr3_init_sequencer.sv:479`) enters through the
  scheduler plane's external-init port (SP:764-767). The pick core sends
  every init command out on its command port as an override
  (`mc_cmd_arb_bank.sv:1764-1769`, `:1855`, `:1905-1906`, `:2224-2225`), and
  that port is the accept point `cmd_accept_o` reports (SP:1640, SP:1643,
  SP:1955-1956). So the init ZQCL raises a `ZQ` event too, but only if
  software has set `CORE_EN` and bit 12 of `EV_EN` before init reaches it.
  Neither path has been observed in a test.

### Builds and tests that turn the plane on

| Controller | Build or test | `HAS_MON` | Source |
|---|---|---|---|
| granite | `granite_core` / `granite_top_geared` defaults | 0 | GRC:114, GRT:65 |
| granite | DV test `test_granite_ocelus`, cells `on` and `off` | 1, `MON_ACLK_MHZ` 100 | `perf-efficient-ip/granite-ddr2-lpddr2/dv/tests/top/test_granite_ocelus.py:77`, `:57` |
| granite | Board-harness simulation `test_granite_uart_ocelus`, on `granite_char_uart_tb_top` | 1 | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/dv/tests/test_granite_char_uart.py:281-283`, `:233-236` |
| granite | Nexys A7 rig, default | 0 | GRH:75, GRM:66 |
| granite | Nexys A7 rig with env `GRANITE_HAS_MON=1` | 1 | GRTCL:176, GRX:600-602 |
| gabbro | `gabbro_core` / `gabbro_top_geared` defaults | 0 | GBC:129, GBT:91 |
| gabbro | Core testbench `gabbro_core_tb` | 0: `mon_cfg_i` all zero, writer responses tied off | GBTB:26-27, GBTB:272-276 |
| gabbro | Top testbench `gabbro_top_geared_tb` | 0: writer responses held idle | `perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tb/gabbro_top_geared_tb.sv:10`, `:152` |
| gabbro | Genesys2 board build | 0: the char macro's parameter default; no build file overrides it | GBM:51-52, GBM:89, GBM:682 |

: Table OC.9: Which builds carry the Ocelus plane

granite. The plane's test is `test_granite_ocelus`, the test the module
header names (OP:44-45). Its `on` cell enables every source and checks the
two windows, the interrupt count and the status registers against the
traffic; its `off` cell builds the plane and leaves every source at its
reset value, and checks that nothing is written (lines 11-23 of the test
file). The board's light Ocelus check,
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/bin/seq_ocelus.py`, needs a
`GRANITE_HAS_MON=1` bitstream (lines 3-9 of that file).
`test_granite_uart_ocelus` runs the same checks in simulation on the board
harness, through the UART path and the macro's write-acknowledge sink. No
default build turns the plane on.

gabbro. No gabbro build in the repository turns the plane on, and no gabbro
test builds `HAS_MON` 1 (open question 4).

pumice's builds and tests are in Table OC.15.

### The board rigs

granite's and gabbro's rigs are compared here; pumice's rig is in Table OC.16.

| Item | granite, Nexys A7 | gabbro, Genesys2 |
|---|---|---|
| `HAS_MON` | macro and harness parameter, default 0; the top passes `` `GRANITE_HAS_MON `` when the build defines it (GRM:66, GRH:75, GRX:600-602) | macro parameter, default 0, passed to the controller (GBM:89, GBM:682) |
| `MON_ACLK_MHZ` | the harness passes `FPGA_CLK_HZ / 1_000_000` (GRH:721); the top sets `FPGA_CLK_HZ` from the clock plan: 75 MHz default, 100 MHz, or 66,666,667 Hz (GRX:632-638) | not passed (GBM:668-687), so the 100 MHz default applies; the board point is 100 MHz (GBM:664-666) |
| Writer `m_axil_mon_*` | a write-acknowledge sink: AW and W are taken independently, then one OKAY B, then the next pair; no data kept (GRM:674-705, GRM:771-781) | a tie-off: ready on both channels while no B is pending, one OKAY B only for a cycle in which AW and W are valid together; no data kept (GBM:650-661, GBM:708-718). Enough for `HAS_MON` 0; not a working sink for `HAS_MON` 1 (open question 7) |
| Writer address, protection, data, strobe | left open (GRM:773-774, GRM:777-778) | left open (GBM:710-711, GBM:714-715) |
| `mon_irq_o` | left open (GRM:770) | left open (GBM:707) |
| How the host checks the plane | only through the `MON_*` status registers (GRM:674-679) | not checked: the plane is not built |

: Table OC.10: What each board rig does with the plane

granite's sink remembers an AW or a W that arrives alone and answers once it
has both, so a `HAS_MON` 1 build keeps the writer drained. It stores no
packet, so the plane can be checked only through the `MON_*` status
registers. gabbro's tie-off does not remember: it accepts an AW that arrives
alone and never answers it. It is correct only while the plane is not built.

### Connections in each core and top

granite's and gabbro's connections are in Table OC.11; pumice's, which pass
through one more top, are in Table OC.17.

| Group | granite core | granite top | gabbro core | gabbro top |
|---|---|---|---|---|
| Instance | GRC:1209-1301 | core instance parameters GRT:542-547 | GBC:1481-1573 | core instance parameters GBT:691-696 |
| Clock, reset | GRC:1220-1221 | - | GBC:1492-1493 | - |
| AXI taps | GRC:1222-1243 | - | GBC:1494-1515 | - |
| Event taps | GRC:1244-1261 | - | GBC:1516-1533 | - |
| Configuration | GRC:1262-1281, port GRC:252 | struct built GRT:376-397, connected GRT:665 | GBC:1534-1553, port GBC:322 | struct built GBT:487-506, connected GBT:826 |
| Packet writer | GRC:1282-1292, ports GRC:255-265 | ports GRT:142-152, connected GRT:668-678 | GBC:1554-1564, ports GBC:325-335 | ports GBT:154-164, connected GBT:829-839 |
| Interrupt | GRC:1293, port GRC:254 | port GRT:141, connected GRT:667 | GBC:1565, port GBC:324 | port GBT:153, connected GBT:828 |
| Status | GRC:1294-1300, port GRC:253 | CSRs driven GRT:445-451, connected GRT:666 | GBC:1566-1572, port GBC:323 | CSRs driven GBT:576-582, connected GBT:827 |

: Table OC.11: Where each core and top connect the plane

### The `MON_*` CSR block

The functional content of the block is the same in granite's and gabbro's
RDL files (Table OC.6). Two things differ:

- line numbers, listed below;
- gabbro's RDL declares bit 7 and bits 15:12 of `MON_CTRL` as explicit
  read-only reserved fields, `RSVD_7` and `RSVD_15_12` (GBR:649, GBR:651).
  granite's RDL leaves those bits undeclared (GRR:957-959). Software sees 0
  in both.

The block header is at GRR:943-948 in granite and GBR:636-639 in gabbro.

| Register and field | granite RDL | granite top | gabbro RDL | gabbro top |
|---|---|---|---|---|
| `MON_CTRL.RD_EN` | GRR:951 | GRT:377 | GBR:642 | GBT:487 |
| `MON_CTRL.WR_EN` | GRR:952 | GRT:378 | GBR:643 | GBT:488 |
| `MON_CTRL.CORE_EN` | GRR:953 | GRT:379 | GBR:644 | GBT:489 |
| `MON_CTRL.ERROR_EN` | GRR:954 | GRT:380 | GBR:645 | GBT:490 |
| `MON_CTRL.COMPL_EN` | GRR:955 | GRT:381 | GBR:646 | GBT:491 |
| `MON_CTRL.TIMEOUT_EN` | GRR:956 | GRT:382 | GBR:647 | GBT:492 |
| `MON_CTRL.THRESH_EN` | GRR:957 | GRT:383 | GBR:648 | GBT:493 |
| `MON_CTRL.FREQ_SEL` | GRR:958 | GRT:385 | GBR:650 | GBT:495 |
| `MON_CTRL.TIMEOUT_US` | GRR:959 | GRT:384 | GBR:652 | GBT:494 |
| `MON_LATENCY_THRESH.VAL` | GRR:965 | GRT:387 | GBR:658 | GBT:497 |
| `MON_ROUTE.PKT_MASK` | GRR:973 | GRT:388 | GBR:666 | GBT:498 |
| `MON_ROUTE.ERR_SELECT` | GRR:974 | GRT:390 | GBR:667 | GBT:500 |
| `MON_CORE_EV.EV_EN` | GRR:982 | GRT:389 | GBR:674 | GBT:499 |
| `MON_CORE_EV.ACTIVE_THRESH` | GRR:983 | GRT:386 | GBR:675 | GBT:496 |
| `MON_BASE_ADDR.VAL` | GRR:986 | GRT:391 | GBR:678 | GBT:501 |
| `MON_LIMIT_ADDR.VAL` | GRR:987 | GRT:392 | GBR:679 | GBT:502 |
| `MON_ERR_BASE_ADDR.VAL` | GRR:988 | GRT:394 | GBR:680 | GBT:504 |
| `MON_ERR_LIMIT_ADDR.VAL` | GRR:989 | GRT:395 | GBR:681 | GBT:505 |
| `MON_WATERMARK.FLUSH` | GRR:994 | GRT:393 | GBR:686 | GBT:503 |
| `MON_WATERMARK.ERR_FLUSH` | GRR:995 | GRT:396 | GBR:687 | GBT:506 |
| `MON_ERR_STATUS.REC_COUNT` | GRR:1002 | GRT:445 | GBR:693 | GBT:576 |
| `MON_ERR_STATUS.DROPPED` | GRR:1003 | GRT:446 | GBR:694 | GBT:577 |
| `MON_RD_STATS.ERRORS`, `.COMPLETIONS` | GRR:1008-1009 | GRT:447-448 | GBR:699-700 | GBT:578-579 |
| `MON_WR_STATS.ERRORS`, `.COMPLETIONS` | GRR:1014-1015 | GRT:449-450 | GBR:705-706 | GBT:580-581 |
| `MON_CORE_STATS.ERRORS` | GRR:1020 | GRT:451 | GBR:711 | GBT:582 |

: Table OC.12: `MON_*` CSR citations per controller

### pumice

This subsection gives for pumice what the subsections above give for granite
and gabbro, in the same order: parameters, event taps, builds and tests, the
board rig, and the connection and CSR citations. The plane itself, its
children, its interfaces and its `MON_*` fields are the shared ones described
before "Per controller".

#### Parameters on the pumice board build

The pumice board is the Nexys A7. Its build chain is `ddr2_char_top` to
`ddr2_char_harness` to `ddr2_char_macro` to `pumice_top_geared` (instance
`u_ctrl`, PMM:545) to `pumice_top` (PMG:396) to `pumice_core` (PMT:435).
Table OC.13 resolves each parameter through that chain. "Not passed" means
the instance in `ddr2_char_macro` (PMM:545-583) does not name the parameter,
so the default of `pumice_top_geared` applies.

| Parameter | Value on the pumice board build | Same as Table OC.7 | Passed to the plane as | Default chain | Set by the board chain |
|---|---|---|---|---|---|
| `HAS_MON` | 0 | yes | `HAS_MON` (PMC:1586) | `1'b0` at PMC:41, PMT:79, PMG:92; passed down PMG:416, PMT:475 | not passed (PMM:545-583); no knob in the project script |
| `AXI_ID_WIDTH` | 8 | yes | `IW` = `AXI_ID_WIDTH` (PMC:1587, PMC:365) | 8 at PMC:37 | 8 (PMM:88, PMM:565) |
| `AXI_ADDR_WIDTH` | 32 | yes | `AW` = `AXI_ADDR_WIDTH` (PMC:1588, PMC:366) | 32 at PMC:47 | 32 (PMM:82, PMM:566) |
| `MON_ADDR_WIDTH` | 32 | yes | literal 32 (PMC:1589) | - | - |
| `ACLK_MHZ` | 100 | yes | `MON_ACLK_MHZ` (PMC:1590) | 100 at PMC:42, PMT:80, PMG:93; passed down PMG:417, PMT:476 | not passed |
| `UNIT_ID` | `8'h20` | yes | `MON_UNIT_ID` (PMC:1591) | `8'h20` at PMC:43, PMT:81, PMG:94; passed down PMG:418, PMT:477 | not passed |
| `AGENT_RD` | `16'h0010` | yes | `MON_AGENT_RD` (PMC:1592) | `16'h0010` at PMC:44, PMT:82, PMG:95; passed down PMG:419, PMT:478 | not passed |
| `AGENT_WR` | `16'h0011` | yes | `MON_AGENT_WR` (PMC:1593) | `16'h0011` at PMC:45, PMT:83, PMG:96; passed down PMG:420, PMT:479 | not passed |
| `AGENT_CORE` | `16'h0012` | yes | `MON_AGENT_CORE` (PMC:1594) | `16'h0012` at PMC:46, PMT:84, PMG:97; passed down PMG:421, PMT:480 | not passed |
| `MAX_TRANSACTIONS` | 8 | yes | not passed, plane default | OP:65 | - |
| `REF_BACKLOG_MAX` | `4'd8` | yes | not passed, plane default | OP:66 | - |

: Table OC.13: Parameters of `u_ocelus_plane` on the pumice board build

The values on the board build and the values of `pumice_core`'s defaults are
the same for all eleven. "Not passed" has two consequences on pumice's rig.
The pumice board build cannot turn the plane on (open question 7). And
`ACLK_MHZ` stays 100 whatever clock plan the board builds (100 MHz, 75 MHz,
50 MHz or 66,666,667 Hz, PMX:388-395), which matters only once the plane is
built (open question 2).

#### Internal-event taps in pumice

##### Figure OC.9: pumice internal-event taps: the net behind each mc_monlite event

![pumice internal-event taps: the net behind each mc_monlite event](../../pumice_mas/assets/graphviz/81_pumice_ocelus_taps.png)

**Source:** [81_pumice_ocelus_taps.dot](../../pumice_mas/assets/graphviz/81_pumice_ocelus_taps.dot)

The same layout as the granite figure. The packet class and firing condition
columns belong to the shared monitor and are identical; the last column is
pumice's. pumice drives all 18 event inputs from nets and ties none off.
Three of them come from the axi4-plane, `u_axi_plane` (the same module as
granite's, built with the read return FIFO instead of the ring), and two
from the storage-plane, `mc_store_cam u_store`; together they feed four
events. Two of those events mean something different on pumice:
`STORE_FULL` and `RING_FULL` (Table OC.14).

"Can fire" has the meaning given above Table OC.8: the RTL can drive the tap
to its firing condition. Where the answer differs on the Nexys A7 build,
which sets `HAS_LPDDR2` 0 (PMX:348-352), the table says so; that answer
would apply to a board build with `HAS_MON` 1, and there is none.

| Code | Event | pumice tap | Can fire in pumice |
|---|---|---|---|
| 0x00 | `CAL_ERR` | `cal_err_o` from the training plane's LPDDR2 DQ calibration (PMC:1620, PMC:1422, TP2:329) | Only with `HAS_LPDDR2` 1 (the core default, PMC:104, PMC:1391) and an LPDDR2 memory type, as for granite. Never on the board build: `HAS_LPDDR2` 0 (PMX:351) |
| 0x01 | `ZQ_OVERDUE` | `zq_overdue_o` from the training plane's LPDDR2 ZQ controller (PMC:1621, PMC:1426, TP2:142) | Only with `HAS_LPDDR2` 1 and an LPDDR2 memory type; tied 0 otherwise (PMC:1390, TP2:150). The controller's demand input is wired (PMC:1397). Never on the board build |
| 0x02 | `REF_BACKLOG` | `w_ev_ref_pending`, the scheduler plane's `dbg_ref_pending_o`, the backlog of its internal refresh controller (PMC:1622, PMC:1377, SP:839) | Yes: the backlog counter stops at `MAX_PENDING` 8, the monitor's trip level (`common-ip/rtl/fub/mc_xddr2_refresh_ctrl.sv:124`, `:211-222`; the note on granite's tap applies). pumice leaves the scheduler's refresh parameters at the plane defaults, with postpone and pull-in built (PMC:1127-1176 names none of them; SP:120, SP:216-217) |
| 0x03 | `AW_RAGGED` | `w_ev_aw_ragged`, driven by the axi4-plane's `dbg_aw_slverr_o` (PMC:1623, PMC:899) | Yes, with granite's meaning: an AW that the axi4-plane answered with SLVERR, a FIXED or WRAP burst (AXP:180, PMC:899) |
| 0x04 | `RD_BEAT_LOST` | `w_ev_rd_beat_lost`, DFI plane `rd_beat_lost_o` (PMC:1624, PMC:1479) | Yes |
| 0x05 | `RET_ORPHAN` | `w_ev_ret_orphan`, the axi4-plane's `dbg_ret_orphan_o`: a DFI return with no burst issued (PMC:1625, PMC:901, AXP:182, AXP:702) | Yes |
| 0x06 | `DROPPED` | internal drop counter (ML:240-243) | Yes |
| 0x08 | `INIT_DONE` | `init_done_o` rising; payload is the init state (PMC:1626, PMC:1116) | Yes |
| 0x09 | `INIT_STATE` | `w_ev_init_state`, the init plane's `init_state_o` (PMC:1627, PMC:1117) | Yes |
| 0x0A | `DIR_FLIP` | `w_ev_dir_flip`, `_dir`, `_dir_cause`, `_dir_batch` from the scheduler plane (PMC:1628-1631, PMC:1373-1376) | Yes; seen by pumice's Ocelus test (Table OC.15) |
| 0x0B | `REFRESH` | `w_ev_accept` with a refresh op (PMC:1632-1633, PMC:1370, PMC:1372) | Yes |
| 0x0C | `ZQ` | `w_ev_accept` with a ZQCS or ZQCL op (PMC:1632-1633) | Never, for granite's reason: the scheduler's `HAS_ZQ` is left at its default 0 (SP:57) and `zq_req_i` is tied 0 (PMC:1364); ZQ goes through the training plane's maintenance channel (PMC:1352-1362) as an MRW with op `OP_MRS`, so `is_zq_op` never matches (PKG:478-480) |
| 0x0D | `PAGE_TO_PRE` | `w_ev_to_pre`, a page-timeout PRE (PMC:1634, PMC:1378) | Yes |
| 0x0E | `STORE_FULL` | `w_ev_aw_stall`, `w_ev_ar_stall`: the storage-plane's `ev_aw_stall_o` and `ev_ar_stall_o` (PMC:1635-1636, PMC:1040-1041) | Yes. On pumice the two taps mean a write record waits for a CAM slot or a B entry, and a read record waits for a CAM slot (SCM:222-223, SCM:638-639) |
| 0x0F | `RING_FULL` | `w_ev_ring_full`, the axi4-plane's `ev_ring_full_o` (PMC:1637, PMC:898) | Yes. On pumice it means the read return FIFO has no free entry (AXP:179, AXP:683, AXP:711) |

: Table OC.14: Internal-event taps in pumice

Notes on pumice's taps:

- `AW_RAGGED`. The event keeps its family name, but the net behind it is
  the axi4-plane's "AW answered SLVERR" flag, and the comment at PMC:899
  says so. A reader of a packet with code 0x03 from any of the three
  controllers needs that. The
  matching read-side flag, `dbg_ar_slverr_o`, is left open (PMC:900), so an
  AR answered with SLVERR raises no core event (open question 10).
- `CAL_ERR`, `ZQ_OVERDUE`, `ZQ`. pumice uses the same training plane module
  as granite, so the conditions are granite's. The `mc_lpddr2_*` citations
  in Table OC.8 apply unchanged. LPDDR2 is simulated only on pumice, as on
  granite.
- The event nets are declared at PMC:773-781 and PMC:798 with the note
  "pruned at HAS_MON 0".

#### Builds and tests that turn the plane on in pumice

| Build or test | `HAS_MON` | Source |
|---|---|---|
| `pumice_core` / `pumice_top` / `pumice_top_geared` defaults | 0 | PMC:41, PMT:79, PMG:92 |
| DV test `test_pumice_ocelus`, cells `on` and `off`, on `pumice_top_geared_tb_top` | 1, `MON_ACLK_MHZ` 100 | `research-ip/pumice-ddr2-lpddr2/dv/tests/top/test_pumice_ocelus.py:113`, `research-ip/pumice-ddr2-lpddr2/dv/tb/pumice_top_geared_tb_top.sv:26-27`, `:120` |
| Other pumice benches (`pumice_core_tb_top`, `pumice_top_tb_top`, `pumice_top_csr_tb_top`) | 0: writer handshakes tied idle | `research-ip/pumice-ddr2-lpddr2/dv/tb/pumice_core_tb_top.sv:314`, `pumice_top_tb_top.sv:209`, `pumice_top_csr_tb_top.sv:139` |
| Nexys A7 board build | 0: `ddr2_char_macro` has no `HAS_MON` parameter and does not pass one | PMM:545-583, PMM:604 |

: Table OC.15: Which pumice builds carry the Ocelus plane

The plane's pumice test is `test_pumice_ocelus`. It runs the family's shared
checks (`McOcelusTB`), the same ones granite's test runs. Its `on` cell
enables every source and checks that the trace window holds one read and one
write completion per burst, that no Error or Timeout packet appears, that
the error window holds `mc_monlite` Debug records with a direction flip among
them, and that the interrupt count, the record count and
`MON_ERR_STATUS.REC_COUNT` agree. Its `off` cell builds the plane, leaves
every source at reset, and checks that nothing is written (lines 3-25 of the
test file).

The board's light Ocelus check, `seq_ocelus.py`, needs a `GRANITE_HAS_MON=1`
bitstream and does not apply to pumice.

#### The pumice board rig

| Item | pumice, Nexys A7 |
|---|---|
| `HAS_MON` | no parameter in the macro; 0 from the default of `pumice_top_geared` (PMG:92) |
| `MON_ACLK_MHZ` | not passed (PMM:545-583); 100 from the default (PMG:93) |
| Writer `m_axil_mon_*` | a constant tie-off: `awready` 1, `wready` 1, `bvalid` 0, `bresp` 0 (PMM:607, PMM:611, PMM:614, PMM:616). There is no acknowledge sink |
| Writer address, protection, data, strobe | left open (PMM:608-609, PMM:612-613) |
| `mon_irq_o` | left open (PMM:605) |
| How the host checks the plane | not checked: the plane is not built |

: Table OC.16: What the pumice board rig does with the plane

The tie-off never returns a B response. That is correct only while `HAS_MON`
is 0. A pumice board build with the plane on would need a `HAS_MON`
parameter in the macro and the acknowledge sink granite's macro has
(Table OC.10); with this tie-off the writer's first write would never get
its B response (open question 7).

#### Connections and CSR citations in pumice

| Group | pumice core | pumice top | pumice geared top |
|---|---|---|---|
| Instance | PMC:1585-1677 | core instance parameters PMT:475-480 | top instance parameters PMG:416-421 |
| Clock, reset | PMC:1596-1597 | - | - |
| AXI taps | PMC:1598-1619 | - | - |
| Event taps | PMC:1620-1637 | - | - |
| Configuration | PMC:1638-1657, port PMC:523 | struct built PMT:205-226, connected PMT:616 | - |
| Packet writer | PMC:1658-1668, ports PMC:526-536 | ports PMT:120-130, connected PMT:619-629 | ports PMG:165-175, connected PMG:465-475 |
| Interrupt | PMC:1669, port PMC:525 | port PMT:119, connected PMT:618 | port PMG:164, connected PMG:464 |
| Status | PMC:1670-1676, port PMC:524 | CSRs driven PMT:301-307, connected PMT:617 | - |

: Table OC.17: Where the pumice core and tops connect the plane

The block header is at PMR:1114-1122. Like granite's RDL, pumice's leaves
bit 7 and bits 15:12 of `MON_CTRL` undeclared (PMR:1126-1134).

| Register and field | pumice RDL | pumice top |
|---|---|---|
| `MON_CTRL.RD_EN` | PMR:1126 | PMT:206 |
| `MON_CTRL.WR_EN` | PMR:1127 | PMT:207 |
| `MON_CTRL.CORE_EN` | PMR:1128 | PMT:208 |
| `MON_CTRL.ERROR_EN` | PMR:1129 | PMT:209 |
| `MON_CTRL.COMPL_EN` | PMR:1130 | PMT:210 |
| `MON_CTRL.TIMEOUT_EN` | PMR:1131 | PMT:211 |
| `MON_CTRL.THRESH_EN` | PMR:1132 | PMT:212 |
| `MON_CTRL.FREQ_SEL` | PMR:1133 | PMT:214 |
| `MON_CTRL.TIMEOUT_US` | PMR:1134 | PMT:213 |
| `MON_LATENCY_THRESH.VAL` | PMR:1140 | PMT:216 |
| `MON_ROUTE.PKT_MASK` | PMR:1148 | PMT:217 |
| `MON_ROUTE.ERR_SELECT` | PMR:1149 | PMT:219 |
| `MON_CORE_EV.EV_EN` | PMR:1157 | PMT:218 |
| `MON_CORE_EV.ACTIVE_THRESH` | PMR:1158 | PMT:215 |
| `MON_BASE_ADDR.VAL` | PMR:1161 | PMT:220 |
| `MON_LIMIT_ADDR.VAL` | PMR:1162 | PMT:221 |
| `MON_ERR_BASE_ADDR.VAL` | PMR:1163 | PMT:223 |
| `MON_ERR_LIMIT_ADDR.VAL` | PMR:1164 | PMT:224 |
| `MON_WATERMARK.FLUSH` | PMR:1169 | PMT:222 |
| `MON_WATERMARK.ERR_FLUSH` | PMR:1170 | PMT:225 |
| `MON_ERR_STATUS.REC_COUNT` | PMR:1177 | PMT:301 |
| `MON_ERR_STATUS.DROPPED` | PMR:1178 | PMT:302 |
| `MON_RD_STATS.ERRORS`, `.COMPLETIONS` | PMR:1183-1184 | PMT:303-304 |
| `MON_WR_STATS.ERRORS`, `.COMPLETIONS` | PMR:1189-1190 | PMT:305-306 |
| `MON_CORE_STATS.ERRORS` | PMR:1195 | PMT:307 |

: Table OC.18: `MON_*` CSR citations for pumice

## Measured results

### Measured on granite

- The event register stage. Before the stage existed, the internal-event
  taps fed `mc_monlite`'s detect and drop count in the same cycle, and that
  was the Nexys A7's worst 100 MHz path: 17 logic levels, -1.4 ns
  (granite TASK-008; the figure is quoted in the shared file at OP:178-182).
  The stage took the scheduler's pick and the store's full flags off that
  path. The tracker item records the -1.4 ns; the 17 levels are in the RTL
  comment only.
- Area, synthesis only, `granite_top_geared` at the Nexys A7 geometry, on
  2026-11-01: 9,189 LUT and 5,672 FF with `HAS_MON` 0; 14,396 LUT and 9,489
  FF with `HAS_MON` 1. Inside the plane: packet writer 2,097 LUT, read
  monitor 1,025, write monitor 1,305, arbiter 312, `mc_monlite` 211. The
  `MON_*` registers cost about 280 FF in the CSR block with `HAS_MON` 0 as
  well.
- Timing, Nexys A7, 100 MHz, `GRANITE_HAS_MON=1`, on 2026-11-02: WNS
  +0.006 ns, WHS +0.021 ns, 43,147 LUT (68.1 %) for the whole board design.
- Board, that bitstream, the `seq_ocelus.py` check: three passes of 64
  bursts gave 64 read and 64 write completions, 0 errors, about 31,820
  error-window records and 334 to 338 dropped events; one pass of 1,000
  bursts gave 1,000 and 1,000 completions, 0 errors and 6,943 dropped.

All four are from granite TASK-008
(`vault/tracking/projects/components/mem-ctrl-ip/perf-efficient-ip/granite-ddr2-lpddr2/task/closed/TASK-008.md`).
They date from the first two days of November 2026 and have not been
repeated on the current RTL.

### Measured on gabbro

Not measured on gabbro: no gabbro simulation or board build carries the
plane, so there is no packet capture, area or timing figure for it. The
figure in OP:178-182 is granite's; gabbro's board is a Kintex-7 and has never
built the plane.

### Measured on pumice

Not measured on pumice: no pumice board build carries the plane, so there is
no packet capture, area or timing figure for it. `test_pumice_ocelus` builds
the plane in simulation only.

## Open questions and stale comments

Stale or misleading comments:

- OP:178-182 (shared file) quotes a timing result measured on granite's
  Nexys A7 board without saying it is one controller's.
- OP:44-45 (shared file) names only granite's test as the plane's test.
  pumice has `test_pumice_ocelus`; gabbro has none.
- OP:36 (shared file) says that with `HAS_MON` 0 "every output" is tied to
  0. `m_axil_bready` is tied to 1 (OP:533). The same line's "m_axil idle" is
  right.
- gabbro: TP3:106 says "`mc_xddr3_zq_ctrl` does not use demand". It does:
  the deferral and the overdue flag are both gated on `demand_i` (ZQ3:152,
  ZQ3:176-177, ZQ3:194). See open question 8.
- gabbro: GBM:650-652 says "HAS_MON = 0 on this build", yet `HAS_MON` is a
  parameter of the macro (GBM:89); the statement holds only because no build
  file overrides it. The same comment says the tie-off "keeps it drained if
  a later build turns the plane on". It does not (open question 7).
- pumice: PMR:1115-1116 says "The same block at the same addresses on
  granite and pumice". gabbro has it at the same addresses too (Table OC.6).

Open questions:

1. All three controllers. The lite tables hold `MAX_TRANSACTIONS` 8 per
   direction (OP:65), but the controllers allow `RD_RET_DEPTH` reads in
   flight: 32 by default in all three (GRC:42, GRT:87; GBC:73, GBT:64;
   PMC:81), and 64 on granite's rig (GRX:615-619) and on pumice's
   (PMX:320-324). A command that finds no free slot is counted as refused,
   and its beats then surface as ORPHAN error packets (AML:29-32). The
   refused count is left open (OP:304, OP:364). Under deep traffic the read
   monitor can therefore report errors that did not happen. Should the cores
   pass `MAX_TRANSACTIONS` sized to `RD_RET_DEPTH`, or wire the refused
   count to a CSR?
2. All three controllers. `MON_ACLK_MHZ` must match the real `aclk`, because
   the tick table holds only that frequency. granite: the rig derives it
   from the clock plan (GRH:721, GRX:632-638), which is right for the 75 MHz
   and 100 MHz plans; the 66,666,667 Hz plan gives the integer 66, about 1 %
   low. A user of `granite_top_geared` outside the rig gets the 100 MHz
   default (GRT:66, GRC:115) unless they pass it, although granite's own
   package constant for the clock is 75
   (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv:147`,
   `GRANITE_ACLK_MHZ`); gabbro's default is its package constant
   (Table OC.7). Should granite's default be `GRANITE_ACLK_MHZ`? gabbro: the
   board macro does not pass it (GBM:668-687). That is right at the 100 MHz
   board point; a build at another clock would count microseconds wrongly.
   pumice: the macro does not pass it either, so a plane built on the pumice
   rig would count microseconds for a 100 MHz clock whichever clock plan the
   board builds (PMX:388-395); on the 75 MHz plan a 1,000 microsecond
   timeout would take 1,333 microseconds. Should the gabbro and pumice
   macros derive `MON_ACLK_MHZ` from the build clock, as granite's harness
   does?
3. granite and pumice. The `ZQ` debug event (0x0C) can never fire, because
   ZQ calibration is issued as an MRW with op `OP_MRS` (Table OC.8,
   Table OC.14). Should that MRW to MR10 count as a ZQ event?
4. gabbro. The plane is unverified in gabbro. No gabbro test builds
   `HAS_MON` 1, and the DDR3-specific taps (`ev_zq_overdue_i` from the DDR3
   training plane, `ev_ref_pending_i` from `mc_xddr3_refresh_ctrl`, the ZQCS
   and ZQCL on the accept stream) have never been observed producing
   packets. Should gabbro get an Ocelus test?
5. gabbro. `INIT_STATE` can never fire and `INIT_DONE` always carries state
   0, because `ev_init_state_i` is tied `5'd0` (GBC:1523). The DDR3 init
   sequencer has `init_busy_o`, left open (GBC:888), but no state output.
   Should `mc_xddr3_init_sequencer` export its state so init progress is
   visible, as the event set intends?
6. gabbro. `CAL_ERR` can never fire (GBC:1516). gabbro's training plane
   reports a write-leveling timeout (`wrlvl_timeout_o`, GBC:306, GBC:1227)
   that reaches only a CSR. Should a write-leveling timeout raise an Ocelus
   error event?
7. The board rigs. No rig gives the packet writer a memory, and `mon_irq_o`
   and the writer's address and data are open on all three (Table OC.10,
   Table OC.16), so a board build with the plane on can be checked only
   through the `MON_*` status registers. Only granite's rig can build the
   plane today:
   - pumice: `ddr2_char_macro` has no `HAS_MON` parameter (PMM:545-583), the
     project script has no knob, and the writer tie-off never returns a B
     response (Table OC.16).
   - gabbro, suspected RTL defect in the board macro, read from the RTL and
     not simulated: the tie-off raises B only in a cycle in which AW and W
     are valid together (GBM:659-660), and it accepts either one alone
     because both readies are just "no B pending" (GBM:709, GBM:713). The
     writer raises W at least one cycle after its AW
     (`rtl/amba/ocelus/monbus_burst_writer.sv:412-425`, `:604-607`,
     `:630-631`), so an AW that arrives while nothing is pending is taken
     alone and never answered. Each window writer allows 4 writes outstanding
     (`:152`, `:414`); once four of its B responses are missing it stops, its FIFO
     fills, and every later packet is dropped at the monitors.
   Should the gabbro and pumice macros take granite's acknowledge sink
   (GRM:674-705), and pumice's macro a `HAS_MON` parameter?
8. gabbro, suspected RTL defect. `ZQ_OVERDUE` (0x01) is wired but dead: the
   DDR3 training plane ties the ZQ controller's `demand_i` to 0 (TP3:106),
   and the controller raises its overdue flag only under demand
   (ZQ3:176-177) or in the deferral state, which it enters only under demand
   (ZQ3:152, ZQ3:194-204). So the overdue telemetry and the deferral mode
   are both unreachable in gabbro. The DDR2 training plane had the same
   tie-off and it was removed (the note at TP2:41-46); granite now drives
   demand from the store (GRC:988). Should gabbro's training plane take the
   same demand term?
9. All three controllers. `MON_CTRL.FREQ_SEL` has no effect on the tick
   rate, because the plane builds the tick table with one frequency
   (OP:262-263, OP:322-323). Should the field be removed, or should the
   plane pass a real frequency range?
10. All three controllers. An AW answered with SLVERR raises `AW_RAGGED`;
    an AR answered with SLVERR raises nothing, because `dbg_ar_slverr_o` is
    left open (GRC:593, GBC:687, PMC:900). Should the read side raise an
    event too, and should the event be renamed now that it no longer marks a
    ragged write?
