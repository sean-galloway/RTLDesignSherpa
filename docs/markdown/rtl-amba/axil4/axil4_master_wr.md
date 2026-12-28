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

# AXIL4 Master Write

**Module:** `axil4_master_wr.sv`
**Location:** `rtl/amba/axil4/`
**Status:** Production Ready

---

## Overview

The AXIL4 Master Write module gives a master device a buffered AXI4-Lite write interface. AXI4-Lite is the simplified subset of AXI4 designed for control-register access: reduced signal count, single-beat transactions only.

### Key Features

- **AXI4-Lite Protocol:** Simplified write-only interface (AW, W, B channels)
- **Single-Beat Transactions:** No burst support (always 1 transfer)
- **Buffered Channels:** Configurable skid buffers for all 3 channels
- **Byte Strobes:** WSTRB support for partial word writes
- **Elastic Buffering:** Decouples frontend and backend timing
- **Activity Monitoring:** Busy signal for clock gating
- **Minimal Latency:** 1-cycle buffer overhead per channel

---

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `AXIL_ADDR_WIDTH` | int | 32 | Address bus width (typically 32) |
| `AXIL_DATA_WIDTH` | int | 32 | Data bus width: 32 or 64 only (IHI 0022H §B1.1.2); checked at elaboration |
| `SKID_DEPTH_AW` | int | 2 | AW channel skid buffer depth, in entries |
| `SKID_DEPTH_W` | int | 2 | W channel skid buffer depth, in entries |
| `SKID_DEPTH_B` | int | 2 | B channel skid buffer depth, in entries |

### Derived Parameters

Each channel's skid buffer stores the whole channel payload as one packed
vector, so the derived `*Size` parameters are just the sum of the widths of the
signals concatenated into that buffer.

| Parameter | Calculation | Description |
|-----------|-------------|-------------|
| `AW` | AXIL_ADDR_WIDTH | Internal address width alias |
| `DW` | AXIL_DATA_WIDTH | Internal data width alias |
| `AWSize` | AW+3 | AW packet: `{awaddr[AW-1:0], awprot[2:0]}` — the 3 is `AWPROT` |
| `WSize` | DW+(DW/8) | W packet: `{wdata[DW-1:0], wstrb[DW/8-1:0]}` — one strobe bit per byte lane |
| `BSize` | 2 | B packet: `bresp[1:0]` only |

**Data width is checked at elaboration.** `AXIL_DATA_WIDTH` must be 32 or 64 (IHI 0022H §B1.1.2); any other value stops the build in the module's `param_check` block, the elaboration-time guard form described in `vault/handbook/design/no-assertions-in-rtl.md`. `val/amba/test_axil_param_guard.py` checks it.

---

## Ports

### Clock and Reset

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `aclk` | Input | 1 | AXI clock |
| `aresetn` | Input | 1 | Active-low asynchronous reset |

### Frontend AXI4-Lite Write Interface (Input Side)

**Write Address Channel (AW):**
| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `fub_awaddr` | Input | AW | Write address |
| `fub_awprot` | Input | 3 | Protection attributes |
| `fub_awvalid` | Input | 1 | Address valid |
| `fub_awready` | Output | 1 | Address ready (from buffer) |

**Write Data Channel (W):**
| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `fub_wdata` | Input | DW | Write data |
| `fub_wstrb` | Input | DW/8 | Write strobes (byte lane enables) |
| `fub_wvalid` | Input | 1 | Data valid |
| `fub_wready` | Output | 1 | Data ready (from buffer) |

**Write Response Channel (B):**
| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `fub_bresp` | Output | 2 | Write response (OKAY, SLVERR, DECERR) |
| `fub_bvalid` | Output | 1 | Response valid (from buffer) |
| `fub_bready` | Input | 1 | Response ready |

### Backend AXI4-Lite Master Interface (Output Side)

**Write Address Channel (AW):**
| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `m_axil_awaddr` | Output | AW | Write address (to slave) |
| `m_axil_awprot` | Output | 3 | Protection attributes |
| `m_axil_awvalid` | Output | 1 | Address valid (from buffer) |
| `m_axil_awready` | Input | 1 | Address ready (from slave) |

**Write Data Channel (W):**
| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `m_axil_wdata` | Output | DW | Write data (to slave) |
| `m_axil_wstrb` | Output | DW/8 | Write strobes |
| `m_axil_wvalid` | Output | 1 | Data valid (from buffer) |
| `m_axil_wready` | Input | 1 | Data ready (from slave) |

**Write Response Channel (B):**
| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `m_axil_bresp` | Input | 2 | Write response (from slave) |
| `m_axil_bvalid` | Input | 1 | Response valid (from slave) |
| `m_axil_bready` | Output | 1 | Response ready (to slave) |

### Status Outputs

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `busy` | Output | 1 | Interface active (for clock gating) |

---

## Functional Description

### Block diagram

![axil4_master_wr block diagram](../../assets/rtl-amba/graphviz/axil4_master_wr.png)

The requester (`fub_*`) sits at the top and the AXI4-Lite bus (`m_axil_*`) is the bar at the bottom. AW and W run down through their own `gaxi_skid_buffer` instances to the bottom, and the B response climbs back up its own lane on the right through another skid buffer, so every channel crosses exactly one buffer. `busy` is a status output that is high while any buffer holds a beat or a new request or response is arriving.

### Write Transaction Sequence

AW and W travel in parallel through their own buffers, and the B response comes back on its own — one clock of buffer overhead on each leg:

```
Cycle 1:  fub_awaddr=0x2000, fub_awvalid=1, fub_awprot=0
          fub_wdata=0xCAFEBABE, fub_wstrb=4'b1111, fub_wvalid=1
          fub_awready=1, fub_wready=1 (buffers accept)

Cycle 2:  Buffers forward to backend:
          m_axil_awaddr=0x2000, m_axil_awvalid=1
          m_axil_wdata=0xCAFEBABE, m_axil_wstrb=4'b1111, m_axil_wvalid=1
          m_axil_awready=1, m_axil_wready=1 (slave accepts)

Cycle 3-5: Slave processes write

Cycle 6:  m_axil_bresp=OKAY, m_axil_bvalid=1
          m_axil_bready=1 (B buffer accepts)

Cycle 7:  B buffer forwards to frontend:
          fub_bresp=OKAY, fub_bvalid=1
          fub_bready=1 (frontend accepts)
```

---

## Timing Characteristics

### Latency

| Path | Cycles | Notes |
|------|--------|-------|
| Frontend → Backend (AW) | 1 | Skid buffer overhead |
| Frontend → Backend (W) | 1 | Skid buffer overhead |
| Backend → Frontend (B) | 1 | Skid buffer overhead |
| Total write latency | Slave latency + 2 | AW and W traverse in PARALLEL (separate channels, one cycle), then the slave, then B. Best case |

The `+2` best case assumes the slave asserts AWREADY and WREADY in the **same**
cycle, so the AW and W buffer traversals overlap: one cycle for that pair, not
one each. (This section said `+3`, which is the figure you get by adding both
hops -- the arithmetic the sentence right here rules out.) If the slave accepts the
address and the data in different cycles, the write completes off the later of
the two handshakes, and the total is that skew plus the slave and B latency.
Backpressure on B adds further cycles.

### Throughput

| Scenario | Rate | Notes |
|----------|------|-------|
| Back-to-back writes | 1 write/cycle | If buffers not stalled |
| Typical peripheral | 1 write/N cycles | N = slave response time |

### Resource Usage

These are **order-of-magnitude estimates**, not measured synthesis results — no
target device, tool version, or optimization setting is attached to them. They
scale with `AXIL_DATA_WIDTH` and the `SKID_DEPTH_*` settings. Synthesize for
your own device before budgeting area.

| Resource | Count | Notes |
|----------|-------|-------|
| LUTs | ~300 | Estimate, 32-bit data, 3 channels, default depths |
| FFs | ~250 | Buffer state + control |
| BRAM | 0 | Skid buffers are flop-based |

---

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

## Usage Examples

### Basic Integration

```systemverilog
axil4_master_wr #(
    .AXIL_ADDR_WIDTH(32),
    .AXIL_DATA_WIDTH(32),
    .SKID_DEPTH_AW(2),      // 2 entries
    .SKID_DEPTH_W(2),       // 2 entries
    .SKID_DEPTH_B(2)        // 2 entries
) u_axil_master_wr (
    .aclk           (axi_clk),
    .aresetn        (axi_resetn),

    // Frontend interface (from CPU)
    .fub_awaddr     (cpu_awaddr),
    .fub_awprot     (cpu_awprot),
    .fub_awvalid    (cpu_awvalid),
    .fub_awready    (cpu_awready),

    .fub_wdata      (cpu_wdata),
    .fub_wstrb      (cpu_wstrb),
    .fub_wvalid     (cpu_wvalid),
    .fub_wready     (cpu_wready),

    .fub_bresp      (cpu_bresp),
    .fub_bvalid     (cpu_bvalid),
    .fub_bready     (cpu_bready),

    // Backend interface (to peripheral/memory)
    .m_axil_awaddr  (periph_awaddr),
    .m_axil_awprot  (periph_awprot),
    .m_axil_awvalid (periph_awvalid),
    .m_axil_awready (periph_awready),

    .m_axil_wdata   (periph_wdata),
    .m_axil_wstrb   (periph_wstrb),
    .m_axil_wvalid  (periph_wvalid),
    .m_axil_wready  (periph_wready),

    .m_axil_bresp   (periph_bresp),
    .m_axil_bvalid  (periph_bvalid),
    .m_axil_bready  (periph_bready),

    // Status
    .busy           (wr_busy)
);
```

### Register Write Example (Testbench Stimulus)

The two snippets below are **testbench stimulus, not RTL**. They use an
`initial` block and blocking assignments to drive the frontend ports and are not
synthesizable. In a real design the frontend handshake is driven by an
`always_ff` block or by the register-access state machine of the requesting
logic.

```systemverilog
// Write to control register at 0x2000
initial begin
    @(posedge aclk);

    // Present address and data simultaneously
    fub_awaddr  = 32'h2000;
    fub_awprot  = 3'b000;
    fub_awvalid = 1'b1;

    fub_wdata   = 32'hDEADBEEF;
    fub_wstrb   = 4'b1111;  // All bytes valid
    fub_wvalid  = 1'b1;

    @(posedge aclk);
    while (!(fub_awready && fub_wready)) @(posedge aclk);
    fub_awvalid = 1'b0;
    fub_wvalid  = 1'b0;

    // Wait for write response
    fub_bready = 1'b1;
    @(posedge aclk);
    while (!fub_bvalid) @(posedge aclk);

    $display("Write response: BRESP=%0d", fub_bresp);
end
```

### Partial Write Example (Byte Strobes)

```systemverilog
// Write only upper 16 bits to 32-bit register
fub_awaddr  = 32'h2004;
fub_awprot  = 3'b000;
fub_awvalid = 1'b1;

fub_wdata   = 32'hABCD0000;  // Data in upper half
fub_wstrb   = 4'b1100;       // Only upper 2 bytes valid
fub_wvalid  = 1'b1;

// Result: Register[31:16] = 0xABCD, Register[15:0] unchanged
```

---

## Design Notes

### AXI4-Lite Protocol Constraints

**Single-Beat Only:**
- No burst support (implicitly AWLEN=0, AWSIZE=log2(DW/8))
- Each AW+W transaction results in exactly 1 B response
- No WLAST signal (always last and only beat)

**No Out-of-Order:**
- No AWID/BID signals
- Responses always in order
- AW and W can arrive in any order as far as **this module** is concerned: the
  AW and W skid buffers are fully independent and nothing here pairs an address
  with its data. The protocol permits either order, but a downstream slave may
  still require AW before W (or at least in the same cycle) to decode the
  target before it can consume the data. Check the slave's requirements — this
  module will not reorder for you.

**Reduced Signals:**
- No AWCACHE, AWQOS, AWREGION, AWLOCK, AWSIZE, AWLEN, AWBURST
- Only AWADDR and AWPROT for control

### Buffer Depth Selection

`SKID_DEPTH_AW`, `SKID_DEPTH_W`, and `SKID_DEPTH_B` are passed straight through
to the `DEPTH` parameter of `gaxi_skid_buffer`. `DEPTH` is the **literal entry
count**, not an exponent, and is constrained to one of 2..8 inclusive.

**AW Channel (Addresses):**
- **SKID_DEPTH_AW = 2** (2 entries): Typical for control registers
- Increase if many back-to-back writes with slow slave

**W Channel (Data):**
- **SKID_DEPTH_W = 2** (2 entries): Matches AW depth
- Should be >= SKID_DEPTH_AW to avoid W channel stalls

**B Channel (Responses):**
- **SKID_DEPTH_B = 2** (2 entries): Responses are single-beat
- Smaller depth acceptable if frontend can always accept

### Write Strobe (WSTRB) Usage

**32-bit Data Width:**
| WSTRB[3:0] | Bytes Written | Use Case |
|------------|---------------|----------|
| 4'b0001 | [7:0] | Byte write to offset 0 |
| 4'b0010 | [15:8] | Byte write to offset 1 |
| 4'b0011 | [15:0] | Half-word write |
| 4'b1100 | [31:16] | Upper half-word |
| 4'b1111 | [31:0] | Full word write |

**64-bit Data Width:**
| WSTRB[7:0] | Bytes Written | Use Case |
|------------|---------------|----------|
| 8'b0000_0001 | [7:0] | Byte write |
| 8'b0000_1111 | [31:0] | Lower word |
| 8'b1111_0000 | [63:32] | Upper word |
| 8'b1111_1111 | [63:0] | Full double-word |

### Busy Signal

`busy` is the OR of three persistent terms and two transient terms:

| Term | Kind | Condition |
|------|------|-----------|
| AW buffer occupancy | Persistent | `int_aw_count > 0` |
| W buffer occupancy | Persistent | `int_w_count > 0` |
| B buffer occupancy | Persistent | `int_b_count > 0` |
| Frontend presenting a new transaction | Transient | `fub_awvalid \|\| fub_wvalid` |
| Backend presenting a response | Transient | `m_axil_bvalid` |

The two transient terms can be high for a single cycle, so `busy` itself can
pulse. This is intentional: the clock-gate controller does not gate on `busy`
directly. `amba_clock_gate_ctrl` registers activity into a `wakeup` flop and
then requires `cfg_cg_idle_count` consecutive idle cycles before gating, so a
one-cycle handshake reloads the idle counter rather than causing the gate to
oscillate.

**Use for:**
- Clock gating control (see `axil4_master_wr_cg`)
- Power management
- Interface idle detection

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

: axil4_master_wr ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

### Core Modules
- **[axil4_master_rd](axil4_master_rd.md)** - Read master counterpart
- **[axil4_slave_rd](axil4_slave_rd.md)** - Slave read interface
- **[axil4_slave_wr](axil4_slave_wr.md)** - Slave write interface

### Monitor Modules
- **[axil4_master_wr_mon](../axil4/axil4_master_wr_mon.md)** - Master write with monitoring (`rtl/amba/ocelus/`)

### Clock-Gated Variants
- **[axil4_master_wr_cg](axil4_clock_gating_guide.md)** - Clock-gated version

### Supporting Infrastructure
- **gaxi_skid_buffer** - Elastic buffering (rtl/amba/gaxi/)

---

## References

### Specifications, papers and textbooks
- Arm. *AMBA AXI and ACE Protocol Specification*, ARM IHI 0022, Issue H, 2020. [developer.arm.com/documentation/ihi0022/h](https://developer.arm.com/documentation/ihi0022/h) -- Part B ch. B1 "AMBA AXI4-Lite": §B1.1 (one beat per transaction at full bus width), §B1.1.2 data bus width 32 or 64 (enforced by the `param_check` guard), §B1.1.3 write strobes, §B1.1.4 no IDs so every transaction is in order; AxPROT in §A4.7. §A3.2.1 "Handshake process" and §A3.3.1 "Dependencies between channel handshake signals" govern the AW, W and B channels; §A1.2.3 "Register slices" permits the per-channel skid stage. Issue H is the last issue that defines AXI4-Lite.
- Cortadella, J., Kishinevsky, M., Grundmann, B. "Synthesis of Synchronous Elastic Architectures." *Proc. 43rd Design Automation Conf. (DAC '06)*, pp. 657-662, 2006. DOI: [10.1145/1146909.1147077](https://doi.org/10.1145/1146909.1147077) -- the elastic buffer; its Property 3.1 (capacity C >= 2 for full throughput) is the depth-2 floor of each channel's `gaxi_skid_buffer`.
- Carloni, L.P., McMillan, K.L., Sangiovanni-Vincentelli, A.L. "Theory of Latency-Insensitive Design." *IEEE Trans. Computer-Aided Design of Integrated Circuits and Systems*, 20(9), Sept. 2001. DOI: [10.1109/43.945302](https://doi.org/10.1109/43.945302) -- relay stations: storage on a back-pressured channel adds latency without changing function.
- Chipressian. *Crack the Hardware Interview -- from RTL Designers' Perspective: Architecture and Micro-architecture Design*, ch. 2 "Handshake Protocols", Q8 valid-ready protocol and Q9 valid-ready slices -- textbook treatment of register slices (secondary source).
- Bruno, F., Eschemann, G. *The FPGA Programming Handbook*, 2nd ed., Packt, 2024, ch. 8 "Introduction to AXI", §8.3 "AXI4 interfaces (full and AXI-Lite)" -- textbook treatment of the AXI-Lite channel set (secondary source).
- Indexed in `rtl/amba/references/README.md` (local PDF: `ElasticBuffer__Cortadella2006.pdf`)

### Documentation
- **[rtl-amba Overview](../overview.md)** - Complete AMBA subsystem
- **[AXI4 Master Write](../axi4/axi4_master_wr.md)** - Full AXI4 comparison

### Source Code
- RTL: `rtl/amba/axil4/axil4_master_wr.sv`
- Tests: `val/amba/test_axil4_master_wr.py`
- Framework: `bin/TBClasses/components/axil4/`

---

**Last Updated:** 2026-07-19

---

## Testing

`val/amba/test_axil4_master_wr.py` drives this module with the AXI4-Lite BFMs from `TBClasses/axil4`. It collects 3 parameter cases at the default `REG_LEVEL`. Run it with:

```bash
source env_python
pytest val/amba/test_axil4_master_wr.py -v
```

---

## Navigation

- **[← Back to AXIL4 Index](README.md)**
- **[← Back to rtl-amba Index](../index.md)**
- **[← Back to Main Documentation Index](../../index.md)**
