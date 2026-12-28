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

# AXI5 Master Write with Monitor and Clock Gating

**Module:** `axi5_master_wr_mon_cg.sv`
**Location:** `rtl/amba/axi5/` (protocol monitors live with their protocol; only the monitor CORE pieces are in `rtl/amba/ocelus/`)
**Status:** Production Ready

---

## Overview

Take the monitored write master and add power management. This module combines `axi5_master_wr_mon` (AXI5 write master with integrated monitoring) with activity-driven clock gating, so the write path keeps its full transaction monitoring and error detection while the clock shuts itself off during idle stretches.

**Scope:** this module transports AXI5 signals; it does not implement AXI5 transaction semantics. It performs no MTE tag checking, no chunk reassembly, no poison generation, and no atomic read-modify-write -- `AWATOP` is transported, not executed. The monitor observes handshakes, responses and timing; it performs no protocol checking of handshake stability, ID width, burst length or address alignment. See [Scope of This Implementation](README.md) in the AXI5 index for the full coverage statement.

### Key Features

- Carries the full AXI5 signal set unmodified -- transport, not semantics; see Scope above
- **All AXI5 write extensions:** ATOP, NSAID, TRACE, MPAM, MECID, IDUNQ, MTE, POISON, WAKEUP
- **Integrated AXI monitor** with 2-Level Filtering: packet-type drop masks + per-event masks (err_select is reserved -- no routing)
- **Error detection:** Protocol violations, SLVERR, DECERR
- **Timeout monitoring:** Stuck transactions, stalled channels
- **Performance metrics:** Latency, throughput, outstanding transactions
- **MonBus output:** Standardized 128-bit monitor packet format paired with 64-bit side-band timestamp
- **Automatic clock gating** based on write activity detection
- **Configurable idle threshold** before clock gating activates
- **Power savings** during idle periods
- **Transparent operation** - no protocol changes
- **Dual status outputs:** Monitor status + clock gating status
- **Power Savings:** traffic-dependent; unmeasured in this repo -- treat any percentage as a placeholder until characterized

### Module Architecture

![axi5_master_wr_mon_cg block diagram](../../assets/rtl-amba/graphviz/axi5_master_wr_mon_cg.png)

The base `axi5_master_wr_mon` is one box (see its own diagram). The clock is the heavy main column: `aclk` enters `amba_clock_gate_ctrl`, which counts down idle cycles and drives `gated_aclk` into the child. AXI traffic passes straight through; while the clock is gated, the wrapper forces the incoming readies to 0 so no handshake is lost. Activity is `fub_axi` valids, the child's busy, and `fub_axi_awakeup` when `ENABLE_WAKEUP=1` on the upstream side, plus the `m_axi` valids. The monitored child's `monbus_valid` and active-transaction count also count as activity, so the clock never stops under a pending packet.

---

## Parameters

> A lite-monitor version of this clock-gated wrapper exists as [`axi5_master_wr_monlite_cg`](../monitor/axi_monitor_lite_wrappers.md): the same gating logic around `axi5_master_wr_monlite` instead of `axi5_master_wr_mon`, about a fifth of the monitor gates.

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| SKID_DEPTH_AW | int | 2 | AW channel SKID buffer depth |
| SKID_DEPTH_W | int | 4 | W channel SKID buffer depth |
| SKID_DEPTH_B | int | 2 | B channel SKID buffer depth |
| AXI_ID_WIDTH | int | 8 | Transaction ID width |
| AXI_ADDR_WIDTH | int | 32 | Address bus width |
| AXI_DATA_WIDTH | int | 32 | Data bus width |
| AXI_USER_WIDTH | int | 1 | User signal width |
| AXI_ATOP_WIDTH | int | 6 | Atomic operation width |
| AXI_NSAID_WIDTH | int | 4 | Non-secure access ID width |
| AXI_MPAM_WIDTH | int | 11 | MPAM width (PartID + PMG) |
| AXI_MECID_WIDTH | int | 16 | Memory encryption context ID width |
| AXI_TAG_WIDTH | int | 4 | Memory tag width per 16 bytes |
| AXI_TAGOP_WIDTH | int | 2 | Tag operation width |
| ENABLE_ATOMIC | bit | 1 | Enable atomic operations |
| ENABLE_NSAID | bit | 1 | Enable non-secure access ID |
| ENABLE_TRACE | bit | 1 | Enable trace signals |
| ENABLE_MPAM | bit | 1 | Enable memory partitioning |
| ENABLE_MECID | bit | 1 | Enable memory encryption context |
| ENABLE_UNIQUE | bit | 1 | Enable the unique ID indicator (AxIDUNQ, and BIDUNQ/RIDUNQ on the responses) |
| ENABLE_MTE | bit | 1 | Enable Memory Tagging Extension |
| ENABLE_POISON | bit | 1 | Enable poison indicator |
| ENABLE_WAKEUP | bit | 1 | Enable AWAKEUP (IHI 0022L §A14.1.1); 0 ties the output low |
| UNIT_ID | int | 1 | Monitor unit identifier |
| AGENT_ID | int | 11 | Monitor agent identifier (default 11 for write) |
| MAX_TRANSACTIONS | int | 16 | Transaction table size |
| `ENABLE_FILTERING` | bit | 1 | Enable packet filtering: two active drop levels (packet type, then event code). Level 2 is reserved and routes nothing |
| ADD_PIPELINE_STAGE | bit | 0 | Add pipeline stage in monitor |
| USE_MONITOR | bit | 1 | Synthesis-time monitor enable (forwarded to inner monitor). |
| N_ADDR_RANGES | int | 0 | Number of address-range comparators (forwarded to base module). |
| ENABLE_ERROR_LOGIC | bit | 1 | Synthesis-cone enable for error detection (forwarded to base module) |
| ENABLE_TIMEOUT_LOGIC | bit | 1 | Synthesis-cone enable for timeout detection (forwarded to base module) |
| ENABLE_COMPL_LOGIC | bit | 1 | Synthesis-cone enable for completion tracking (forwarded to base module) |
| ENABLE_THRESHOLD_LOGIC | bit | 1 | Synthesis-cone enable for threshold detection (forwarded to base module) |
| ENABLE_PERF_LOGIC | bit | 1 | Synthesis-cone enable for the REPORTER's legacy perf-packet cone and the two lifetime counters only -- the window FSM and bucket/beat/byte/burst counters are unconditional (always compiled, always live) |
| ENABLE_DEBUG_LOGIC | bit | 0 | Synthesis-cone enable for the debug/trace cone (forwarded to base module) |
| `ACLK_MHZ` | int | 100 | Clock frequency in MHz. Builds the microsecond tick LUT in `counter_freq_invariant`. **Leave this at 100 on a 90 MHz part and every us-denominated timeout is wrong, silently** -- it was unreachable through this wrapper until 2026-09-01. |
| `CFI_MIN_FREQ_MHZ` | int | `ACLK_MHZ` | Lowest frequency the tick LUT must cover (dynamic-frequency builds). |
| `CFI_MAX_FREQ_MHZ` | int | `ACLK_MHZ` | Highest frequency the tick LUT must cover. |
| `USE_WDATA_ORDER_Q` | bit | 0 | Write-data ordering queue. Required (=1) whenever `NUM_BANKS` > 1. |
| `NUM_BANKS` | int | 1 | Transaction-table banking. **>1 on this WRITE monitor requires `USE_WDATA_ORDER_Q`=1** -- `axi_monitor_trans_mgr` fails elaboration otherwise (the WID-less fallback double-counts one W beat across banks). |
| `ADDR_FILTER_ENABLE` | bit | 0 | Synthesises the address-range report filter. **The parameter only decides whether the logic EXISTS** -- a build that sets it and leaves `cfg_addr_filter_enable` low filters nothing and looks broken. |
| `ID_FILTER_ENABLE` | bit | 0 | Synthesises the ID report filter (see `cfg_id_*` for the runtime override). |
| `ID_MATCH_BASE` | int | 0 | First ID this instance owns. |
| `ID_MATCH_COUNT` | int | 0 | How many IDs; `0` means ALL, so a zeroed register block does not silently filter everything away. |
| **CG_IDLE_COUNT_WIDTH** | int | 4 | Width of idle counter (max 2^N-1 cycles) |

---

### Derived Parameters (do not override)

These are declared as `parameter` so the elaborator can compute them, not so callers can set them. Each defaults to an expression over the parameters above; overriding one desynchronises it from its source and the design fails to elaborate or silently mis-sizes a bus. Set the parameters they are derived FROM and leave these alone.

| Derived parameter | Default expression |
|---|---|
| `AXI_WSTRB_WIDTH` | `AXI_DATA_WIDTH / 8` |
| `DW` | `AXI_DATA_WIDTH` |
| `IW` | `AXI_ID_WIDTH` |
| `SW` | `AXI_WSTRB_WIDTH` |
| `UW` | `AXI_USER_WIDTH` |
| `NUM_TAGS` | `(AXI_DATA_WIDTH / 128) > 0 ? (AXI_DATA_WIDTH / 128) : 1` |
| `TW` | `AXI_TAG_WIDTH * NUM_TAGS` |

## Ports

### Filter configuration (forwarded)

These reach the inner monitor through this wrapper; before 2026-09-01 they did not.

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `cfg_addr_filter_enable` | Input | 1 | High: suppress packets for transactions outside the window. Low: inert, whatever `ADDR_FILTER_ENABLE` says |
| `cfg_addr_filter_low` | Input | ADDR_WIDTH | Window base, inclusive |
| `cfg_addr_filter_high` | Input | ADDR_WIDTH | Window limit, inclusive |
| `cfg_id_filter_enable` | Input | 1 | High: use the runtime window below instead of the `ID_MATCH_*` parameters |
| `cfg_id_match_base` | Input | ID_WIDTH | First ID to accept |
| `cfg_id_match_count` | Input | ID_WIDTH+1 | How many; `0` means ALL |

### Clock and Reset

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| aclk | 1 | Input | AXI clock (ungated) |
| aresetn | 1 | Input | AXI active-low reset |

### Clock Gating Configuration

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| cfg_cg_enable | 1 | Input | Clock gating enable (1=enable, 0=always active) |
| cfg_cg_idle_count | CG_IDLE_COUNT_WIDTH | Input | Idle cycles before gating activates |

### FUB AXI5 Interface (Slave Side)

Same as `axi5_master_wr_mon` - see [AXI5 Master Write Monitor](axi5_master_wr_mon.md).

### Master AXI5 Interface (Output Side)

Same as `axi5_master_wr_mon` - see [AXI5 Master Write Monitor](axi5_master_wr_mon.md).

### Monitor Configuration

Same as `axi5_master_wr_mon` - see [AXI5 Master Write Monitor](axi5_master_wr_mon.md).

### Monitor Bus Output

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| monbus_valid | 1 | Output | Monitor packet valid |
| monbus_ready | 1 | Input | Monitor packet ready (backpressure) |
| monbus_packet | 128 | Output | `monitor_packet_t` (128-bit format) |
| monbus_timestamp | 64 | Output | `monbus_timestamp_t` paired atomically with `monbus_packet` |
| i_mon_time | 64 | Input | Free-running counter from `monbus_group_core`, sampled at packet emission |

### Status Outputs

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| busy | 1 | Output | Core busy indicator |
| active_transactions | 8 | Output | Number of outstanding write transactions |
| error_count | 16 | Output | Cumulative error count (live -- reporter lifetime counter) |
| transaction_count | 32 | Output | Total transaction count (live -- reporter lifetime counter, zero-extended) |
| cfg_conflict_error | 1 | Output | Configuration conflict detected |
| **cg_gating** | 1 | Output | Clock gating active (1=gated, 0=running) |
| **cg_idle** | 1 | Output | Interface idle (1=no activity) |

---

## Functional Description

### Combined Write Monitoring and Power Management

This module stacks both jobs on the write path:

**Monitoring (from axi5_master_wr_mon):**
- Real-time write transaction monitoring (AW/W/B)
- Error and timeout detection
- Performance metrics collection
- Atomic operation tracking
- Configurable packet filtering
- MonBus output for system integration

**Power Management (from axi5_master_wr_cg):**
- Automatic clock gating during write idle periods
- Configurable idle threshold
- Activity-based wake-up
- Status outputs for power monitoring

### Clock Gating with Write Monitor Active

The clock gating logic considers all three write channels plus monitor activity:

```systemverilog
user_valid = (ENABLE_WAKEUP && fub_axi_awakeup) || fub_axi_awvalid || fub_axi_wvalid || fub_axi_bvalid || int_busy ||
             w_monbus_valid || (|active_transactions);  // peer VALID, never peer READY
axi_valid = m_axi_awvalid || m_axi_wvalid || m_axi_bvalid;

// Clock remains active if:
// - AW channel active (address phase)
// - W channel active (data phase)
// - B channel active (response phase)
// - Internal busy (transactions in flight)
// - A monitor packet is pending on the monitor bus (w_monbus_valid)
// - The monitor CAM still holds entries (|active_transactions) -- covers
//   the reporter's retire -> FIFO -> output emission window
```

The monitor continues operating during clock gating transitions, ensuring no write events are lost. A packet pending on the monitor bus holds the block awake until the consumer accepts it, and the external `monbus_valid` is masked with `!cg_gating`, so monitor-bus delivery is exactly-once across gating at any idle count (asserted by `val/amba/test_mon_cg_gating.py` phase 6). The monitor CAM's occupancy (`active_transactions`) is also a wake term: a tracked entry stays in the CAM until its packet is marked into the reporter FIFO, so the clock cannot stop inside the reporter's few-cycle emission window and strand a trailing packet, even at `cfg_cg_idle_count = 0`.

### Ready Signal Control During Gating

When clock gating is active, all write channel ready signals are forced low:

```systemverilog
fub_axi_awready = cg_gating ? 1'b0 : int_awready;
fub_axi_wready = cg_gating ? 1'b0 : int_wready;
m_axi_bready = cg_gating ? 1'b0 : int_bready;
```

This ensures protocol compliance during power management across all write phases.

### Performance Monitoring

The clock-gated wrapper exposes the full perfmon interface of the base module and **forwards every port unchanged** to the inner `axi5_master_wr_mon`. The measurement-window state machine, the four W-channel utilization buckets (productive / back-pressure / starvation / idle), and the beat/byte/burst throughput counters behave exactly as documented in the base module — see [Performance Monitoring in axi5_master_wr_mon](axi5_master_wr_mon.md#performance-monitoring) for the full narrative and per-bit semantics.

Forwarded perfmon ports (identical width and direction to the base module):

- **Inputs:** `cfg_perf_enable`, `cfg_start_event_sel` (3), `cfg_end_event_sel` (3), `cfg_start_trigger`, `cfg_end_trigger`, `cfg_window_force_close`
- **Outputs:** `window_active`, `window_cycles` (32), `perf_prod_cycles` (32), `perf_bp_cycles` (32), `perf_starv_cycles` (32), `perf_idle_cycles` (32), `perf_beat_count` (32), `perf_byte_count` (64), `perf_burst_count` (32)

The `perf_burst_count` output tracks AW (write address) handshakes.
**WARNING:** an open measurement window is NOT a wake term -- the window
FSM and all counters run on the gated clock, so if the bus idles past
`cfg_cg_idle_count` mid-window the counters FREEZE while wall-clock time
passes, and trigger pulses arriving while gated are DROPPED. For exact
wall-clock windows hold `cfg_cg_enable` low around the measurement, or
use the base module.

Alongside perfmon, the wrapper forwards the `cfg_compl_enable`, `cfg_threshold_enable`, and `cfg_debug_enable` control inputs, plus the six `ENABLE_*_LOGIC` synthesis-cone parameters (see [Parameters](#parameters)), straight through to the base monitor.

---

## Timing Characteristics

### Clock Gating with Write Burst and Monitoring

> **Timing diagram pending.** The signals and sequence this scenario
> exercises:
>
> - ACLK (ungated)
> - GATED_ACLK (gated clock)
> - AW channel: AWVALID, AWREADY
> - W channel: WDATA, WLAST, WVALID, WREADY
> - B channel: BVALID, BREADY
> - Monitor packets generated
> - Idle period detection after B phase
> - cg_gating activation
> - Monitor quiescent before clock stops

### Atomic Operation with Monitor + Clock Gating

> **Timing diagram pending.** The signals and sequence this scenario
> exercises:
>
> - AWATOP encoding
> - Atomic write sequence
> - Monitor packet for atomic operation
> - B response with BTAGMATCH
> - Clock gating after atomic completion

---

## Usage Examples


Every parameter and port below is read from the module declaration.

```systemverilog
axi5_master_wr_mon_cg #(
    .SKID_DEPTH_AW         (2),
    .SKID_DEPTH_W          (4),
    .SKID_DEPTH_B          (2),
    .AXI_ID_WIDTH          (8),
    .AXI_ADDR_WIDTH        (32),
    .AXI_DATA_WIDTH        (32),
    .AXI_USER_WIDTH        (1),
    .AXI_ATOP_WIDTH        (6),
    .AXI_NSAID_WIDTH       (4),
    .AXI_MPAM_WIDTH        (11)
) u_axi5_master_wr_mon_cg (
    .aclk                  (aclk),
    .aresetn               (aresetn),
    .cam_clear             (cam_clear),
    .cfg_cg_enable         (cfg_cg_enable),
    .cfg_cg_idle_count     (cfg_cg_idle_count),
    .fub_axi_awid          (fub_axi_awid),
    .fub_axi_awaddr        (fub_axi_awaddr),
    .fub_axi_awlen         (fub_axi_awlen),
    .fub_axi_awsize        (fub_axi_awsize),
    .fub_axi_awburst       (fub_axi_awburst),
    .fub_axi_awlock        (fub_axi_awlock),
    .fub_axi_awcache       (fub_axi_awcache),
    .fub_axi_awprot        (fub_axi_awprot),
    .fub_axi_awqos         (fub_axi_awqos),
    .fub_axi_awuser        (fub_axi_awuser),
    .fub_axi_awvalid       (fub_axi_awvalid),
    .fub_axi_awakeup       (fub_axi_awakeup),
    .fub_axi_awready       (fub_axi_awready),
    .fub_axi_awatop        (fub_axi_awatop),
    .fub_axi_awnsaid       (fub_axi_awnsaid),
    .fub_axi_awtrace       (fub_axi_awtrace),
    .fub_axi_awmpam        (fub_axi_awmpam),
    .fub_axi_awmecid       (fub_axi_awmecid),
    .fub_axi_awidunq      (fub_axi_awidunq),
    .fub_axi_awtagop       (fub_axi_awtagop),
    .fub_axi_wdata         (fub_axi_wdata),
    .fub_axi_wstrb         (fub_axi_wstrb),
    .fub_axi_wlast         (fub_axi_wlast),
    .fub_axi_wuser         (fub_axi_wuser),
    .fub_axi_wvalid        (fub_axi_wvalid),
    .fub_axi_wready        (fub_axi_wready),
    .fub_axi_wpoison       (fub_axi_wpoison),
    .fub_axi_wtag          (fub_axi_wtag),
    .fub_axi_wtagupdate    (fub_axi_wtagupdate),
    .fub_axi_bid           (fub_axi_bid),
    .fub_axi_bresp         (fub_axi_bresp),
    .fub_axi_buser         (fub_axi_buser),
    .fub_axi_bvalid        (fub_axi_bvalid),
    .fub_axi_bready        (fub_axi_bready),
    .fub_axi_btrace        (fub_axi_btrace),
    .fub_axi_bidunq        (fub_axi_bidunq),
    .fub_axi_btagmatch     (fub_axi_btagmatch),
    .m_axi_awid            (m_axi_awid),
    .m_axi_awaddr          (m_axi_awaddr),
    .m_axi_awlen           (m_axi_awlen),
    .m_axi_awsize          (m_axi_awsize),
    .m_axi_awburst         (m_axi_awburst),
    .m_axi_awlock          (m_axi_awlock),
    .m_axi_awcache         (m_axi_awcache),
    .m_axi_awprot          (m_axi_awprot),
    .m_axi_awqos           (m_axi_awqos),
    .m_axi_awuser          (m_axi_awuser),
    .m_axi_awvalid         (m_axi_awvalid),
    .m_axi_awakeup         (m_axi_awakeup),
    .m_axi_awready         (m_axi_awready),
    .m_axi_awatop          (m_axi_awatop),
    .m_axi_awnsaid         (m_axi_awnsaid),
    .m_axi_awtrace         (m_axi_awtrace),
    .m_axi_awmpam          (m_axi_awmpam),
    .m_axi_awmecid         (m_axi_awmecid),
    .m_axi_awidunq        (m_axi_awidunq),
    .m_axi_awtagop         (m_axi_awtagop),
    .m_axi_wdata           (m_axi_wdata),
    .m_axi_wstrb           (m_axi_wstrb),
    .m_axi_wlast           (m_axi_wlast),
    .m_axi_wuser           (m_axi_wuser),
    .m_axi_wvalid          (m_axi_wvalid),
    .m_axi_wready          (m_axi_wready),
    .m_axi_wpoison         (m_axi_wpoison),
    .m_axi_wtag            (m_axi_wtag),
    .m_axi_wtagupdate      (m_axi_wtagupdate),
    .m_axi_bid             (m_axi_bid),
    .m_axi_bresp           (m_axi_bresp),
    .m_axi_buser           (m_axi_buser),
    .m_axi_bvalid          (m_axi_bvalid),
    .m_axi_bready          (m_axi_bready),
    .m_axi_btrace          (m_axi_btrace),
    .m_axi_bidunq          (m_axi_bidunq),
    .m_axi_btagmatch       (m_axi_btagmatch),
    .cfg_monitor_enable    (cfg_monitor_enable),
    .cfg_error_enable      (cfg_error_enable),
    .cfg_timeout_enable    (cfg_timeout_enable),
    .cfg_perf_enable       (cfg_perf_enable),
    .cfg_compl_enable      (cfg_compl_enable),
    .cfg_threshold_enable  (cfg_threshold_enable),
    .cfg_debug_enable      (cfg_debug_enable),
    .cfg_timeout_cycles    (cfg_timeout_cycles),
    .cfg_freq_sel          (cfg_freq_sel),
    .cfg_latency_threshold (cfg_latency_threshold),
    .cfg_axi_pkt_mask      (cfg_axi_pkt_mask),
    .cfg_axi_err_select    (cfg_axi_err_select),
    .cfg_axi_error_mask    (cfg_axi_error_mask),
    .cfg_axi_timeout_mask  (cfg_axi_timeout_mask),
    .cfg_axi_compl_mask    (cfg_axi_compl_mask),
    .cfg_axi_thresh_mask   (cfg_axi_thresh_mask),
    .cfg_axi_perf_mask     (cfg_axi_perf_mask),
    .cfg_axi_addr_mask     (cfg_axi_addr_mask),
    .cfg_axi_debug_mask    (cfg_axi_debug_mask),
    .cfg_addr_check_enable (cfg_addr_check_enable),
    .cfg_addr_range_enable (cfg_addr_range_enable),
    .cfg_addr_range_low    (cfg_addr_range_low),
    .cfg_addr_range_high   (cfg_addr_range_high),
    .cfg_addr_filter_enable(cfg_addr_filter_enable),
    .cfg_addr_filter_low   (cfg_addr_filter_low),
    .cfg_addr_filter_high  (cfg_addr_filter_high),
    .cfg_id_filter_enable  (cfg_id_filter_enable),
    .cfg_id_match_base     (cfg_id_match_base),
    .cfg_id_match_count    (cfg_id_match_count),
    .i_mon_time            (i_mon_time),
    .monbus_valid          (monbus_valid),
    .monbus_ready          (monbus_ready),
    .monbus_packet         (monbus_packet),
    .monbus_timestamp      (monbus_timestamp),
    .busy                  (busy),
    .active_transactions   (active_transactions),
    .error_count           (error_count),
    .transaction_count     (transaction_count),
    .cfg_conflict_error    (cfg_conflict_error),
    .cg_gating             (cg_gating),
    .cg_idle               (cg_idle),
    .cfg_start_event_sel   (cfg_start_event_sel),
    .cfg_end_event_sel     (cfg_end_event_sel),
    .cfg_start_trigger     (cfg_start_trigger),
    .cfg_end_trigger       (cfg_end_trigger),
    .cfg_window_force_close(cfg_window_force_close),
    .window_active         (window_active),
    .window_cycles         (window_cycles),
    .perf_prod_cycles      (perf_prod_cycles),
    .perf_bp_cycles        (perf_bp_cycles),
    .perf_starv_cycles     (perf_starv_cycles),
    .perf_idle_cycles      (perf_idle_cycles),
    .perf_beat_count       (perf_beat_count),
    .perf_byte_count       (perf_byte_count),
    .perf_burst_count      (perf_burst_count)
);
```

## Design Notes

### When to Use This Module

**Ideal for:**
- Battery-powered systems with write-intensive workloads
- Systems with bursty write traffic and significant idle periods
- Designs requiring comprehensive write path visibility
- Production systems needing runtime monitoring + power optimization
- Write-heavy cache implementations
- DMA engines with intermittent activity

**Consider alternatives if:**
- Continuous streaming writes (clock gating ineffective)
- Ultra-low write latency requirements (avoid gating overhead)
- Area-constrained designs (monitor + CG adds ~12% area) (first-order estimate -- no power/area analysis has been run)
- Simple write-through caches (simpler monitoring sufficient)

### Write-Specific Configuration Strategy

**Write Path Characteristics:**

| Aspect | Typical Value | Impact on Configuration |
|--------|--------------|------------------------|
| Write latency | 10-100 cycles | Set higher cfg_latency_threshold |
| Burst length | 4-16 beats | Longer monitoring windows |
| Response delay | 5-50 cycles | Longer idle count before gating |
| Atomic operations | 20-200 cycles | Extended timeout thresholds |

**Recommended Configuration:**

```systemverilog
// For write path (vs. read path adjustments)
.cfg_cg_idle_count      (4'd5),    // Longer than read (B latency)
.cfg_timeout_cycles     (16'd15),   // 15 microseconds per phase (full 16-bit range)
.cfg_latency_threshold  (32'd800)   // Higher variance than reads
```

### Monitor + Clock Gating Interaction for Writes

**Key Write-Specific Considerations:**

1. **Three-channel coordination:**
   - Monitor tracks AW, W, B phases independently
   - All three must be idle before gating
   - Longer idle detection time than read (2 channels)

2. **Write buffering impact:**
   - Posted writes may delay B responses
   - Clock gating may activate between W and B
   - Monitor ensures B responses still tracked after wake

3. **Atomic operation handling:**
   - Atomic ops have read+write phases
   - Longer latency prevents premature gating
   - Monitor tracks full atomic sequence

4. **Power savings accounting:**
   - Writes typically 60-70% traffic vs. reads (system dependent)
   - Write-specific gating saves 15-30% total power
   - Combined with read path CG: 40-60% total savings

### Performance Analysis with Write Monitoring

The monitor provides valuable write path metrics:

```systemverilog
// Extract write performance from monitor packets
always_comb begin
    write_bandwidth = (write_count * data_width) / elapsed_cycles;
    write_efficiency = (active_write_cycles) / total_cycles;
    avg_outstanding = total_outstanding_samples / sample_count;
end

// Compare with/without clock gating
$display("Write Perf: BW=%d GB/s, Efficiency=%d%%, Power saved=%d%%",
    write_bandwidth, write_efficiency,
    (power_cycles_saved * 100) / total_cycles);
```

---

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 6993 |
| Combinational cells | 77234 |
| Area excluding SRAMs | 9,025.57 um^2 (sequential 2,548.95, combinational 6,476.63) |
| Memories built from flops | 8x85 (1R1W, async read), 2x107 (2R3W, async read), 4x44 (5R6W, async read), 16x7 (1R0W, async read), 2x15 (2R3W, async read) |
| Unmapped cells (no area counted) | $_FF_ x1 |

: axi5_master_wr_mon_cg ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **[AXI5 Master Write](../axi5/axi5_master_wr.md)** - Base module
- **[AXI5 Master Write CG](../axi5/axi5_master_wr_cg.md)** - Clock gating only
- **[AXI5 Master Write Monitor](axi5_master_wr_mon.md)** - Monitor only
- **[AXI5 Master Read Monitor CG](axi5_master_rd_mon_cg.md)** - Read variant
- **[AXI Monitor Configuration Guide](../../../user-guides/AXI_Monitor_Configuration_Guide.md)** - Monitor setup
- **[AMBA Clock Gate Controller](../shared/amba_clock_gate_ctrl.md)** - Clock gating details

---

## Testing

### Verification Recommendations for Write Path

1. **Test write burst + gating:**
   ```systemverilog
   // Phase 1: Short bursts with gating between
   for (int i = 0; i < 100; i++) begin
       write_burst(addr, len=4);
       wait_idle_cycles(10);  // Allow gating
       check_monitor_packets();
   end
   ```

2. **Test atomic operations:**
   ```systemverilog
   // Verify atomic ops don't get interrupted by gating
   atomic_compare_swap(addr, old_val, new_val);
   check_no_premature_gating();
   verify_atomic_completion_monitored();
   ```

3. **Test write errors with gating:**
   ```systemverilog
   // Trigger SLVERR, verify monitored correctly
   write_to_protected_address();
   wait_error_packet();
   check_gating_after_error_handled();
   ```

## References

- Arm. *AMBA AXI Protocol Specification*, ARM IHI 0022, Issue L, Aug. 2025. [developer.arm.com/documentation/ihi0022/latest](https://developer.arm.com/documentation/ihi0022/latest/) -- §A3.3.1 "Write response" and §A3.3.2 "Read response" (the SLVERR/DECERR codes the monitor reports), §A5.1 "Transaction identifiers" and §A5.3 "Request ordering" (per-ID tracking of outstanding transactions), §A2.3.2 "Dependencies between channel handshake signals" (the orderings a monitor timeout watches); the AXI5 payload is carried as on the base module.
- Benini, L., De Micheli, G. "Automatic Synthesis of Low-Power Gated-Clock Finite-State Machines." *IEEE Trans. Computer-Aided Design of Integrated Circuits and Systems*, 15(6), June 1996. DOI: [10.1109/43.503933](https://doi.org/10.1109/43.503933) -- the latch-based clock-gating cell (`icg`, via `amba_clock_gate_ctrl` and `clock_gate_ctrl`) that gates this wrapper's clock.
- Benini, L., Bogliolo, A., De Micheli, G. "A Survey of Design Techniques for System-Level Dynamic Power Management." *IEEE Trans. VLSI Systems*, 8(3), June 2000. DOI: [10.1109/92.845896](https://doi.org/10.1109/92.845896) -- fixed-timeout shutdown: gate after `cfg_cg_idle_count` idle cycles, wake on activity.
- Arm. *AMBA AXI Protocol Specification*, ARM IHI 0022, Issue L, Aug. 2025. [developer.arm.com/documentation/ihi0022/latest](https://developer.arm.com/documentation/ihi0022/latest/) -- §A14.1.1 "AWAKEUP rules and recommendations" in Issue L (§E1.7 "Wake-up Signaling" in Issue H) defines AWAKEUP, which lets a manager restart a gated interface before VALID. This wrapper counts AWAKEUP as an activity term (behind `ENABLE_WAKEUP`), so a manager that raises it a cycle ahead of VALID, as §A14.1.1 recommends, finds the clock running and its first request is accepted on the cycle it is presented; a manager that never drives it still wakes the block through the flopped OR of the VALIDs, with READY held low while gated (GitHub #102).
- The monitor's own techniques are cited on the [AXI Monitor Base](../monitor/axi_monitor_base.md) page and in the monitor family of the archive.
- Indexed in `rtl/amba/references/README.md` (local PDF, archived under `rtl/common/references/`: `LatchBasedClockGating__Benini1996.pdf`, `DynamicPowerManagementTimeout__Benini2000.pdf`)

---

## Navigation

- **[← Back to AXI5 Index](../_book_monitor_index.md)**
- **[← Back to rtl-amba Index](../index.md)**
- **[← Back to Main Documentation Index](../../index.md)**
