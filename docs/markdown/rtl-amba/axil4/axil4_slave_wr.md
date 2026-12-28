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

# AXIL4 Slave Write

**Module:** `axil4_slave_wr.sv`
**Location:** `rtl/amba/axil4/`
**Status:** Production Ready

---

## Overview

The AXIL4 Slave Write module provides a buffered AXI4-Lite write interface for
slave devices (memory, peripherals). It accepts write requests from an
interconnect/master and forwards them to backend logic with elastic buffering
for timing closure.

Key features:

- **AXI4-Lite Slave:** Buffered write-only interface (AW, W, B channels)
- **Single-Beat Transactions:** No burst support
- **Byte Strobes:** WSTRB support for partial writes
- **Elastic Buffering:** Decouples interconnect and backend timing
- **Activity Monitoring:** Busy signal for clock gating
- **Minimal Latency:** 1-cycle buffer overhead per channel

---

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `AXIL_ADDR_WIDTH` | int | 32 | Address bus width |
| `AXIL_DATA_WIDTH` | int | 32 | Data bus width: 32 or 64 only (IHI 0022H §B1.1.2); checked at elaboration |
| `SKID_DEPTH_AW` | int | 2 | AW channel skid buffer depth, in entries |
| `SKID_DEPTH_W` | int | 2 | W channel skid buffer depth, in entries |
| `SKID_DEPTH_B` | int | 2 | B channel skid buffer depth, in entries |
| `BSize` | int | `2            // resp only` | See the RTL declaration. |

### Derived Parameters (do not override)

These are declared as `parameter` so the elaborator can compute them, not so callers can set them. Each defaults to an expression over the parameters above; overriding one desynchronises it from its source and the design fails to elaborate or silently mis-sizes a bus. Set the parameters they are derived FROM and leave these alone.

| Derived parameter | Default expression |
|---|---|
| `AWSize` | `AW+3` |
| `WSize` | `DW+(DW/8)` |

**Data width is checked at elaboration.** `AXIL_DATA_WIDTH` must be 32 or 64 (IHI 0022H §B1.1.2); any other value stops the build in the module's `param_check` block, the elaboration-time guard form described in `vault/handbook/design/no-assertions-in-rtl.md`. `val/amba/test_axil_param_guard.py` checks it.

---

## Ports

### Slave Interface (Input Side from Interconnect)

**Write Address Channel (AW):**

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `s_axil_awaddr` | Input | AW | Write address (from interconnect) |
| `s_axil_awprot` | Input | 3 | Protection attributes |
| `s_axil_awvalid` | Input | 1 | Address valid |
| `s_axil_awready` | Output | 1 | Address ready (buffer status) |

**Write Data Channel (W):**

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `s_axil_wdata` | Input | DW | Write data (from interconnect) |
| `s_axil_wstrb` | Input | DW/8 | Write strobes |
| `s_axil_wvalid` | Input | 1 | Data valid |
| `s_axil_wready` | Output | 1 | Data ready (buffer status) |

**Write Response Channel (B):**

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `s_axil_bresp` | Output | 2 | Write response (to interconnect) |
| `s_axil_bvalid` | Output | 1 | Response valid |
| `s_axil_bready` | Input | 1 | Response ready |

### Backend Interface (Output Side to Memory/Logic)

**Write Address Channel (AW):**

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `fub_awaddr` | Output | AW | Write address (to backend) |
| `fub_awprot` | Output | 3 | Protection attributes |
| `fub_awvalid` | Output | 1 | Address valid |
| `fub_awready` | Input | 1 | Address ready (from backend) |

**Write Data Channel (W):**

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `fub_wdata` | Output | DW | Write data (to backend) |
| `fub_wstrb` | Output | DW/8 | Write strobes |
| `fub_wvalid` | Output | 1 | Data valid |
| `fub_wready` | Input | 1 | Data ready (from backend) |

**Write Response Channel (B):**

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `fub_bresp` | Input | 2 | Write response (from backend) |
| `fub_bvalid` | Input | 1 | Response valid |
| `fub_bready` | Output | 1 | Response ready |

### Status Outputs

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `busy` | Output | 1 | Interface active (for clock gating) |

---

## Functional Description

### Block diagram

![axil4_slave_wr block diagram](../../assets/rtl-amba/graphviz/axil4_slave_wr.png)

The AXI4-Lite bus (`s_axil_*`) sits at the top and the completer backend (`fub_*`) is the bar at the bottom. AW and W run down through their own `gaxi_skid_buffer` instances to the bottom, and the B response climbs back up its own lane on the right through another skid buffer, so every channel crosses exactly one buffer. `busy` is a status output that is high while any buffer holds a beat or a new command or response is arriving.

Signal flow runs Interconnect → AW/W Buffers → Backend → B Buffer →
Interconnect. Each channel crosses its own buffer, so the backend can respond
at its own pace without stalling the interconnect — that decoupling is the
elastic buffering the Overview mentions, and it's what buys you the timing
closure.

---

## Usage Examples
```systemverilog
axil4_slave_wr #(
    .AXIL_ADDR_WIDTH(32),
    .AXIL_DATA_WIDTH(32),
    .SKID_DEPTH_AW(2),
    .SKID_DEPTH_W(2),
    .SKID_DEPTH_B(2)
) u_axil_slave_wr (
    .aclk           (axi_clk),
    .aresetn        (axi_resetn),

    // Slave interface (from interconnect)
    .s_axil_awaddr  (interconnect_awaddr),
    .s_axil_awprot  (interconnect_awprot),
    .s_axil_awvalid (interconnect_awvalid),
    .s_axil_awready (interconnect_awready),

    .s_axil_wdata   (interconnect_wdata),
    .s_axil_wstrb   (interconnect_wstrb),
    .s_axil_wvalid  (interconnect_wvalid),
    .s_axil_wready  (interconnect_wready),

    .s_axil_bresp   (interconnect_bresp),
    .s_axil_bvalid  (interconnect_bvalid),
    .s_axil_bready  (interconnect_bready),

    // Backend interface (to memory/peripheral)
    .fub_awaddr     (mem_awaddr),
    .fub_awprot     (mem_awprot),
    .fub_awvalid    (mem_awvalid),
    .fub_awready    (mem_awready),

    .fub_wdata      (mem_wdata),
    .fub_wstrb      (mem_wstrb),
    .fub_wvalid     (mem_wvalid),
    .fub_wready     (mem_wready),

    .fub_bresp      (mem_bresp),
    .fub_bvalid     (mem_bvalid),
    .fub_bready     (mem_bready),

    // Status
    .busy           (wr_busy)
);
```

---

## Design Notes

- **Use Case:** Memory controllers, peripheral slaves, register blocks
- **Write Strobes:** Backend must honor WSTRB for partial word writes

---

## Timing Characteristics

### Buffer Depths and Latency

| Parameter | Default | Channel |
|-----------|---------|---------|
| `SKID_DEPTH_AW` | 2 entries | Skid depth on the AW channel |
| `SKID_DEPTH_W` | 2 entries | Skid depth on the W channel |
| `SKID_DEPTH_B` | 2 entries | Skid depth on the B channel |

Each channel traverses one `gaxi_skid_buffer`. That module registers both
`rd_valid` and the storage array, so the **1-cycle input-to-output latency
applies on every transfer, including the unstalled case** -- there is no
combinational bypass from the upstream payload to the downstream one. Full
throughput (one transfer per cycle) is still sustained once the pipeline is
primed; the depth sets how much backpressure can be absorbed before it
propagates upstream, not the steady-state rate.

Legal depth range is 2..8 inclusive, odd values included.

---

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 164 |
| Combinational cells | 1114 |
| Area excluding SRAMs | 148.59 um^2 (sequential 59.78, combinational 88.81) |
| Memories built from flops | 2x35 (2R3W, async read), 2x36 (2R3W, async read), 2x2 (2R3W, async read) |

: axil4_slave_wr ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **[axil4_slave_rd](axil4_slave_rd.md)** - Slave read counterpart
- **[axil4_master_wr](axil4_master_wr.md)** - Master write interface
- **[axil4_slave_wr_mon](../axil4/axil4_slave_wr_mon.md)** - Slave write with monitoring (`rtl/amba/ocelus/`)
- **[axil4_slave_wr_cg](axil4_clock_gating_guide.md)** - Clock-gated version

---

**Last Updated:** 2026-07-19

---

## Testing

`val/amba/test_axil4_slave_wr.py` drives this module with the AXI4-Lite BFMs from `TBClasses/axil4`. It collects 3 parameter cases at the default `REG_LEVEL`. Run it with:

```bash
source env_python
pytest val/amba/test_axil4_slave_wr.py -v
```

## References

- Arm. *AMBA AXI and ACE Protocol Specification*, ARM IHI 0022, Issue H, 2020. [developer.arm.com/documentation/ihi0022/h](https://developer.arm.com/documentation/ihi0022/h) -- Part B ch. B1 "AMBA AXI4-Lite": §B1.1 (one beat per transaction at full bus width), §B1.1.2 data bus width 32 or 64 (enforced by the `param_check` guard), §B1.1.3 write strobes, §B1.1.4 no IDs so every transaction is in order; AxPROT in §A4.7. §A3.2.1 "Handshake process" and §A3.3.1 "Dependencies between channel handshake signals" govern the AW, W and B channels; §A1.2.3 "Register slices" permits the per-channel skid stage. Issue H is the last issue that defines AXI4-Lite.
- Cortadella, J., Kishinevsky, M., Grundmann, B. "Synthesis of Synchronous Elastic Architectures." *Proc. 43rd Design Automation Conf. (DAC '06)*, pp. 657-662, 2006. DOI: [10.1145/1146909.1147077](https://doi.org/10.1145/1146909.1147077) -- the elastic buffer; its Property 3.1 (capacity C >= 2 for full throughput) is the depth-2 floor of each channel's `gaxi_skid_buffer`.
- Carloni, L.P., McMillan, K.L., Sangiovanni-Vincentelli, A.L. "Theory of Latency-Insensitive Design." *IEEE Trans. Computer-Aided Design of Integrated Circuits and Systems*, 20(9), Sept. 2001. DOI: [10.1109/43.945302](https://doi.org/10.1109/43.945302) -- relay stations: storage on a back-pressured channel adds latency without changing function.
- Chipressian. *Crack the Hardware Interview -- from RTL Designers' Perspective: Architecture and Micro-architecture Design*, ch. 2 "Handshake Protocols", Q8 valid-ready protocol and Q9 valid-ready slices -- textbook treatment of register slices (secondary source).
- Bruno, F., Eschemann, G. *The FPGA Programming Handbook*, 2nd ed., Packt, 2024, ch. 8 "Introduction to AXI", §8.3 "AXI4 interfaces (full and AXI-Lite)" -- textbook treatment of the AXI-Lite channel set (secondary source).
- Indexed in `rtl/amba/references/README.md` (local PDF: `ElasticBuffer__Cortadella2006.pdf`)

---

## Navigation

- **[← Back to AXIL4 Index](README.md)**
- **[← Back to rtl-amba Index](../index.md)**
- **[← Back to Main Documentation Index](../../index.md)**
