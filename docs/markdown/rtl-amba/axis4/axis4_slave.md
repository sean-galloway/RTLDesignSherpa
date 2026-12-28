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

# axis4_slave

An AXI4-Stream slave module that provides high-throughput streaming data reception with configurable buffering and comprehensive support for all AXI4-Stream sideband signals including ID, DEST, and USER channels.

## Overview

The `axis4_slave` module implements a complete AXI4-Stream slave interface with integrated skid buffering for optimal streaming performance. It supports the full AXI4-Stream protocol with configurable data widths, optional sideband signals, and intelligent buffer management for streaming data applications. It's the mirror image of `axis4_master` — the interconnect talks to the `s_axis_*` side, your backend drinks from the `fub_axis_*` side, and the skid buffer in the middle keeps the two from tripping over each other.

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| SKID_DEPTH | int | 4 | Skid buffer depth in **entries** (not a log2 exponent). Passed directly to `gaxi_skid_buffer.DEPTH`, which supports 2..8 inclusive |
| AXIS_DATA_WIDTH | int | 32 | AXI4-Stream data bus width in **bits** (must be a multiple of 8; `SW = AXIS_DATA_WIDTH/8`) |
| AXIS_ID_WIDTH | int | 8 | Stream ID width (0 to disable) |
| AXIS_DEST_WIDTH | int | 4 | Destination width (0 to disable) |
| AXIS_USER_WIDTH | int | 1 | User signal width (0 to disable) |

> **SKID_DEPTH is a literal entry count.** `SKID_DEPTH = 4` yields a 4-entry buffer, not 16.
> The underlying `gaxi_skid_buffer` is a shift-register FIFO whose `count` port is 4 bits wide;
> only the values 2..8 inclusive are supported. Any integer in that range is
> legal, odd values included -- `gaxi_skid_buffer` states "2..8 inclusive (any
> integer)" and guards it. The `{2,4,6,8}` restriction claimed here was an
> inference, not a contract.

## Ports

The full declaration, straight from the RTL:

```systemverilog
module axis4_slave #(
    parameter int SKID_DEPTH         = 4,
    parameter int AXIS_DATA_WIDTH    = 32,
    parameter int AXIS_ID_WIDTH      = 8,
    parameter int AXIS_DEST_WIDTH    = 4,
    parameter int AXIS_USER_WIDTH    = 1,

    // Short and calculated params
    parameter int DW       = AXIS_DATA_WIDTH,
    parameter int IW       = AXIS_ID_WIDTH,
    parameter int DESTW    = AXIS_DEST_WIDTH,
    parameter int UW       = AXIS_USER_WIDTH,
    parameter int SW       = DW / 8,
    parameter int IW_WIDTH = (IW > 0) ? IW : 1,
    parameter int DESTW_WIDTH = (DESTW > 0) ? DESTW : 1,
    parameter int UW_WIDTH = (UW > 0) ? UW : 1,
    parameter int TSize    = DW+SW+1+IW_WIDTH+DESTW_WIDTH+UW_WIDTH
) (
    // Global Clock and Reset
    input  logic                       aclk,
    input  logic                       aresetn,

    // Slave AXI4-Stream Interface (Input Side from interconnect)
    input  logic [DW-1:0]              s_axis_tdata,
    input  logic [SW-1:0]              s_axis_tstrb,
    input  logic                       s_axis_tlast,
    input  logic [IW_WIDTH-1:0]        s_axis_tid,
    input  logic [DESTW_WIDTH-1:0]     s_axis_tdest,
    input  logic [UW_WIDTH-1:0]        s_axis_tuser,
    input  logic                       s_axis_tvalid,
    output logic                       s_axis_tready,

    // Master AXI4-Stream Interface (Output Side to backend)
    output logic [DW-1:0]              fub_axis_tdata,
    output logic [SW-1:0]              fub_axis_tstrb,
    output logic                       fub_axis_tlast,
    output logic [IW_WIDTH-1:0]        fub_axis_tid,
    output logic [DESTW_WIDTH-1:0]     fub_axis_tdest,
    output logic [UW_WIDTH-1:0]        fub_axis_tuser,
    output logic                       fub_axis_tvalid,
    input  logic                       fub_axis_tready,

    // Status outputs for clock gating
    output logic                       busy
);
```

### Slave AXI4-Stream Interface (Input from Interconnect)

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| s_axis_tdata | DW | Input | Stream data |
| s_axis_tstrb | SW | Input | Data strobes (byte-valid indicators) |
| s_axis_tlast | 1 | Input | Last transfer in packet |
| s_axis_tid | IW | Input | Stream ID (routing/reordering) |
| s_axis_tdest | DESTW | Input | Destination routing |
| s_axis_tuser | UW | Input | User-defined sideband |
| s_axis_tvalid | 1 | Input | Data valid |
| s_axis_tready | 1 | Output | Ready to accept data |

### Backend Interface (Output to Processing Logic)

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| fub_axis_tdata | DW | Output | Stream data (to backend) |
| fub_axis_tstrb | SW | Output | Data strobes |
| fub_axis_tlast | 1 | Output | Last transfer in packet |
| fub_axis_tid | IW | Output | Stream ID |
| fub_axis_tdest | DESTW | Output | Destination routing |
| fub_axis_tuser | UW | Output | User-defined sideband |
| fub_axis_tvalid | 1 | Output | Data valid (to backend) |
| fub_axis_tready | 1 | Input | Backend ready |

### Status

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| busy | 1 | Output | Interface active (for clock gating) |

## Functional Description

### Block diagram

![axis4_slave block diagram](../../assets/rtl-amba/graphviz/axis4_slave.png)

The mirror of `axis4_master`: an AXI4-Stream beat from the bus drops down the center, packed, through one `gaxi_skid_buffer` (`i_t_channel`) and unpacked onto `fub_axis_t*`. `fub_axis_tready` drains the skid buffer, and its registered `wr_ready` is `s_axis_tready`.

The slave accepts an AXI4-Stream on `s_axis_*` and
presents it on the FUB-facing `fub_axis_*` side through a `gaxi_skid_buffer`. The
buffer registers both `rd_valid` and its storage, so every beat costs one cycle even
when neither side stalls; `SKID_DEPTH` sets how much upstream backpressure can be
absorbed before it propagates, not the sustained rate.

TLAST, TSTRB, TID, TDEST and TUSER are carried verbatim when their widths are
non-zero. The module holds no packet state -- it is a buffer, not a framer.

### Busy Signal Generation

```systemverilog
busy = (buffer_count > 0) || s_axis_tvalid;
```

`busy` is asserted while any beat is held in the skid buffer or a new beat is being offered
on the slave interface. It is the wakeup term consumed by `axis4_slave_cg`.

---

## Timing Characteristics
| Characteristic | Value | Description |
|----------------|-------|-------------|
| Buffer Depth | 4 entries (default) | `SKID_DEPTH` entries, verbatim |
| Buffering Latency | 1 clock cycle | `s_axis` to `fub_axis` delay |
| Flow Control Latency | 1 clock cycle | `fub_axis_tready` to `s_axis_tready` propagation |
| Sustained Throughput | 1 beat/cycle | Once the pipeline is primed |

`gaxi_skid_buffer` registers both `rd_valid` and the storage array, so the 1-cycle latency
applies on **every** transfer, including the unstalled case. There is no combinational path
from `s_axis_tdata` to `fub_axis_tdata`.

## Usage Examples
```systemverilog
axis4_slave #(
    .SKID_DEPTH(4),           // 4 entries
    .AXIS_DATA_WIDTH(64),
    .AXIS_ID_WIDTH(8),
    .AXIS_DEST_WIDTH(4),
    .AXIS_USER_WIDTH(1)
) u_axis_slave (
    .aclk(stream_clk),
    .aresetn(stream_resetn),

    // Slave interface (from network/interconnect)
    .s_axis_tdata(net_tdata),
    .s_axis_tstrb(net_tstrb),
    .s_axis_tlast(net_tlast),
    .s_axis_tid(net_tid),
    .s_axis_tdest(net_tdest),
    .s_axis_tuser(net_tuser),
    .s_axis_tvalid(net_tvalid),
    .s_axis_tready(net_tready),

    // Backend interface (to processing logic)
    .fub_axis_tdata(proc_tdata),
    .fub_axis_tstrb(proc_tstrb),
    .fub_axis_tlast(proc_tlast),
    .fub_axis_tid(proc_tid),
    .fub_axis_tdest(proc_tdest),
    .fub_axis_tuser(proc_tuser),
    .fub_axis_tvalid(proc_tvalid),
    .fub_axis_tready(proc_tready),

    .busy(slave_busy)
);
```

## Design Notes

- **Signal Flow:** Interconnect → Skid Buffer → Backend
- **Use Case:** Stream receivers, packet processors, video decoders
- **Buffering:** Allows backend to consume at its own pace without stalling interconnect

### Features

- **Full AXI4-Stream Protocol:** Support for all optional sideband signals
- **Elastic Buffering:** Skid buffer decouples interconnect and backend timing
- **Configurable Width:** Optional ID, DEST, USER signals (set width to 0 to disable)
- **Activity Monitoring:** Busy signal for power management

### Known Limitations

| Limitation | Detail |
|------------|--------|
| No `TKEEP` | Only `TSTRB` is implemented. A protocol-compliant null-byte / position-byte distinction is not available |
| No `TWAKEUP` | The AXI4-Stream `TWAKEUP` low-power signal is not implemented |
| No native CDC | Both interfaces are on `aclk`. Crossing clock domains requires an external `gaxi_fifo_async` |
| No routing or demultiplexing | `TID`/`TDEST` are carried through unmodified; they are not decoded |
| No protocol checking | The module does not detect or report `TVALID` deassertion before `TREADY`, or `TLAST` framing errors |
| `SKID_DEPTH` limited to 2..8 inclusive | The buffer is a timing element, not a rate adapter. Use a `gaxi_fifo_sync` downstream for deep elastic storage |

### TSTRB and TKEEP

ARM IHI 0051A defines two byte qualifiers: `TKEEP` (byte is part of the data stream) and
`TSTRB` (byte is a data byte rather than a position byte). This module implements **`TSTRB`
only** — there is no `TKEEP` port. `s_axis_tstrb` is packed into the skid buffer entry and
reproduced on `fub_axis_tstrb` unmodified, so it can equally carry a `TKEEP` mask if the
surrounding design treats it that way. That is an integrator-side naming convention, not
protocol-compliant `TKEEP` support.

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 206 |
| Combinational cells | 1569 |
| Area excluding SRAMs | 208.28 um^2 (sequential 75.09, combinational 133.19) |
| Memories built from flops | 4x50 (5R6W, async read) |

: axis4_slave ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **[axis4_master](axis4_master.md)** - Stream master counterpart
- **[axis4_slave_cg](axis4_slave_cg.md)** - Clock-gated version
- **[AXIS4 Clock-Gated Variants Guide](axis4_clock_gating_guide.md)** - Clock gating configuration and behaviour

---

**Last Updated:** 2025-10-20

## Testing

`val/amba/test_axis4_slave.py` exercises this module. It collects 14 parameter cases at the default `REG_LEVEL`.

```bash
source env_python
pytest val/amba/test_axis4_slave.py -v
```

## References

- Arm. *AMBA 4 AXI4-Stream Protocol Specification*, Version 1.0, ARM IHI 0051A, Mar. 2010. [developer.arm.com/documentation/ihi0051/a](https://developer.arm.com/documentation/ihi0051/a/) -- §2.2 "Transfer signaling" (`TVALID`/`TREADY`), §2.4 "Byte qualifiers" (`TSTRB`; the ports carry no `TKEEP`), §2.5 "Packet boundaries" (`TLAST`), §2.6 "Source and destination signaling" (`TID`/`TDEST`), ch. 3 "Default Signaling Requirements". Citation only.
- Carloni, L.P., McMillan, K.L., Sangiovanni-Vincentelli, A.L. "Theory of Latency-Insensitive Design." *IEEE Trans. Computer-Aided Design of Integrated Circuits and Systems*, 20(9), Sept. 2001. DOI: [10.1109/43.945302](https://doi.org/10.1109/43.945302) -- the valid/ready channel discipline behind the `gaxi_skid_buffer` queues: a buffered stage may stall or add latency without changing what the endpoints compute.
- Maaref, M. *Architecting and Building High-Speed SoCs*, Packt, 2022, ch. 3 "Basic and Advanced On-Chip Busses and Interconnects", section "ARM AMBA interconnect protocols suite" (AXI Stream bus protocol overview) -- textbook treatment (secondary source).
- Chipressian. *Crack the Hardware Interview - from RTL Designers' Perspective*, Part 2 ch. 2 "Handshake Protocols" (valid-ready protocol and valid-ready slices) -- textbook treatment of the skid buffer (secondary source).
- Indexed in `rtl/amba/references/README.md` (local PDF: `LatencyInsensitiveDesign__Carloni2001.pdf`)

---

## Navigation

- **[← Back to AXIS4 Index](README.md)**
- **[← Back to rtl-amba Index](../index.md)**
