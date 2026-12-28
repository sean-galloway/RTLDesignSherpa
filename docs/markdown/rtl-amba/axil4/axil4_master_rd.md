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

# AXIL4 Master Read

**Module:** `axil4_master_rd.sv`
**Location:** `rtl/amba/axil4/`
**Status:** Production Ready

---

## Overview

The AXIL4 Master Read module gives a master device a buffered AXI4-Lite read interface. AXI4-Lite is the simplified subset of AXI4 designed for control-register access: reduced signal count, single-beat transactions only. Think of it as a clean pipe — your frontend logic and the interconnect each get their own valid/ready pair, and neither ever sees a combinational path to the other.

### Key Features

- **AXI4-Lite Protocol:** Simplified read-only interface (AR and R channels)
- **Single-Beat Transactions:** No burst support (always 1 transfer)
- **Buffered Channels:** Configurable skid buffers for timing closure
- **Elastic Buffering:** Decouples frontend and backend timing
- **Activity Monitoring:** Busy signal for clock gating
- **Minimal Latency:** 1-cycle buffer overhead per channel

---

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `AXIL_ADDR_WIDTH` | int | 32 | Address bus width (typically 32) |
| `AXIL_DATA_WIDTH` | int | 32 | Data bus width: 32 or 64 only (IHI 0022H §B1.1.2); checked at elaboration |
| `SKID_DEPTH_AR` | int | 2 | AR channel skid buffer depth, in entries |
| `SKID_DEPTH_R` | int | 4 | R channel skid buffer depth, in entries |

### Derived Parameters

Each channel's skid buffer stores the whole channel payload as one packed
vector, so the derived `*Size` parameters are just the sum of the widths of the
signals concatenated into that buffer.

| Parameter | Calculation | Description |
|-----------|-------------|-------------|
| `AW` | AXIL_ADDR_WIDTH | Internal address width alias |
| `DW` | AXIL_DATA_WIDTH | Internal data width alias |
| `ARSize` | AW+3 | AR packet size: `{araddr[AW-1:0], arprot[2:0]}` — the 3 is `ARPROT` |
| `RSize` | DW+2 | R packet size: `{rdata[DW-1:0], rresp[1:0]}` — the 2 is `RRESP` |

**Data width is checked at elaboration.** `AXIL_DATA_WIDTH` must be 32 or 64 (IHI 0022H §B1.1.2); any other value stops the build in the module's `param_check` block, the elaboration-time guard form described in `vault/handbook/design/no-assertions-in-rtl.md`. `val/amba/test_axil_param_guard.py` checks it.

---

## Ports

### Clock and Reset

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `aclk` | Input | 1 | AXI clock |
| `aresetn` | Input | 1 | Active-low asynchronous reset |

### Frontend AXI4-Lite Read Interface (Input Side)

**Read Address Channel (AR):**
| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `fub_araddr` | Input | AW | Read address |
| `fub_arprot` | Input | 3 | Protection attributes |
| `fub_arvalid` | Input | 1 | Address valid |
| `fub_arready` | Output | 1 | Address ready (from buffer) |

**Read Data Channel (R):**
| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `fub_rdata` | Output | DW | Read data |
| `fub_rresp` | Output | 2 | Read response (OKAY, SLVERR, DECERR) |
| `fub_rvalid` | Output | 1 | Data valid (from buffer) |
| `fub_rready` | Input | 1 | Data ready |

### Backend AXI4-Lite Master Interface (Output Side)

**Read Address Channel (AR):**
| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `m_axil_araddr` | Output | AW | Read address (to slave) |
| `m_axil_arprot` | Output | 3 | Protection attributes |
| `m_axil_arvalid` | Output | 1 | Address valid (from buffer) |
| `m_axil_arready` | Input | 1 | Address ready (from slave) |

**Read Data Channel (R):**
| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `m_axil_rdata` | Input | DW | Read data (from slave) |
| `m_axil_rresp` | Input | 2 | Read response |
| `m_axil_rvalid` | Input | 1 | Data valid (from slave) |
| `m_axil_rready` | Output | 1 | Data ready (to slave) |

### Status Outputs

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `busy` | Output | 1 | Interface active (for clock gating) |

---

## Functional Description

### Block diagram

![axil4_master_rd block diagram](../../assets/rtl-amba/graphviz/axil4_master_rd.png)

The requester (`fub_*`) sits at the top and the AXI4-Lite bus (`m_axil_*`) is the bar at the bottom. AR runs down through its `gaxi_skid_buffer` to the bottom, and the R response climbs back up its own lane on the right through another skid buffer, so every channel crosses exactly one buffer. `busy` is a status output that is high while any buffer holds a beat or a new request or response is arriving.

### Read Transaction Sequence

One address in, one data beat out — each channel pays one clock in its skid buffer along the way:

```
Cycle 1:  fub_araddr=0x1000, fub_arvalid=1, fub_arprot=0
          fub_arready=1 (buffer accepts)

Cycle 2:  AR buffer forwards to backend:
          m_axil_araddr=0x1000, m_axil_arvalid=1
          m_axil_arready=1 (slave accepts)

Cycle 3-5: Slave processes read

Cycle 6:  m_axil_rdata=0xDEADBEEF, m_axil_rresp=OKAY
          m_axil_rvalid=1, m_axil_rready=1 (R buffer accepts)

Cycle 7:  R buffer forwards to frontend:
          fub_rdata=0xDEADBEEF, fub_rresp=OKAY
          fub_rvalid=1, fub_rready=1 (frontend accepts)
```

---

## Timing Characteristics

### Latency

| Path | Cycles | Notes |
|------|--------|-------|
| Frontend → Backend (AR) | 1 | Skid buffer overhead |
| Backend → Frontend (R) | 1 | Skid buffer overhead |
| Total read latency | Slave latency + 2 | AR + Slave + R |

### Throughput

| Scenario | Rate | Notes |
|----------|------|-------|
| Back-to-back reads | 1 read/cycle | If buffers not stalled |
| Typical peripheral | 1 read/N cycles | N = slave response time |

### Resource Usage

These are **order-of-magnitude estimates**, not measured synthesis results — no
target device, tool version, or optimization setting is attached to them. They
scale with `AXIL_DATA_WIDTH` and the `SKID_DEPTH_*` settings. Synthesize for
your own device before budgeting area.

| Resource | Count | Notes |
|----------|-------|-------|
| LUTs | ~200 | Estimate, 32-bit data, default depths |
| FFs | ~150 | Buffer state + control |
| BRAM | 0 | Skid buffers are flop-based |

---

### Buffer Depths and Latency

| Parameter | Default | Channel |
|-----------|---------|---------|
| `SKID_DEPTH_AR` | 2 entries | Skid depth on the AR channel |
| `SKID_DEPTH_R` | 4 entries | Skid depth on the R channel |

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
axil4_master_rd #(
    .AXIL_ADDR_WIDTH(32),
    .AXIL_DATA_WIDTH(32),
    .SKID_DEPTH_AR(2),      // 2 entries
    .SKID_DEPTH_R(4)        // 4 entries
) u_axil_master_rd (
    .aclk           (axi_clk),
    .aresetn        (axi_resetn),

    // Frontend interface (from CPU)
    .fub_araddr     (cpu_araddr),
    .fub_arprot     (cpu_arprot),
    .fub_arvalid    (cpu_arvalid),
    .fub_arready    (cpu_arready),

    .fub_rdata      (cpu_rdata),
    .fub_rresp      (cpu_rresp),
    .fub_rvalid     (cpu_rvalid),
    .fub_rready     (cpu_rready),

    // Backend interface (to peripheral/memory)
    .m_axil_araddr  (periph_araddr),
    .m_axil_arprot  (periph_arprot),
    .m_axil_arvalid (periph_arvalid),
    .m_axil_arready (periph_arready),

    .m_axil_rdata   (periph_rdata),
    .m_axil_rresp   (periph_rresp),
    .m_axil_rvalid  (periph_rvalid),
    .m_axil_rready  (periph_rready),

    // Status
    .busy           (rd_busy)
);
```

### Register Read Example (Testbench Stimulus)

The snippet below is **testbench stimulus, not RTL**. It uses an `initial` block
and blocking assignments to drive the frontend ports and is not synthesizable.
In a real design the frontend handshake is driven by an `always_ff` block or by
the register-access state machine of the requesting logic.

```systemverilog
// Read from control register at 0x1000
initial begin
    @(posedge aclk);
    fub_araddr  = 32'h1000;
    fub_arprot  = 3'b000;  // Unprivileged, secure, data access
    fub_arvalid = 1'b1;

    @(posedge aclk);
    while (!fub_arready) @(posedge aclk);  // Wait for buffer accept
    fub_arvalid = 1'b0;

    // Wait for read data
    fub_rready = 1'b1;
    @(posedge aclk);
    while (!fub_rvalid) @(posedge aclk);

    $display("Read data: 0x%08x, RRESP: %0d", fub_rdata, fub_rresp);
end
```

---

## Design Notes

### AXI4-Lite Protocol Constraints

**Single-Beat Only:**
- No burst support (implicitly ARLEN=0, ARSIZE=log2(DW/8))
- Each AR transaction results in exactly 1 R transaction
- No RLAST signal (always last)

**No Out-of-Order:**
- No ARID/RID signals
- Responses always in order
- Simpler transaction tracking

**Reduced Signals:**
- No ARCACHE, ARQOS, ARREGION, ARLOCK, ARSIZE, ARLEN, ARBURST
- Only ARADDR and ARPROT for control

### Buffer Depth Selection

`SKID_DEPTH_AR` and `SKID_DEPTH_R` are passed straight through to the `DEPTH`
parameter of `gaxi_skid_buffer`. `DEPTH` is the **literal entry count**, not an
exponent, and is constrained to one of 2..8 inclusive.

**AR Channel (Addresses):**
- **SKID_DEPTH_AR = 2** (2 entries): Typical for control registers
- Increase if many back-to-back reads with slow slave response

**R Channel (Data):**
- **SKID_DEPTH_R = 4** (4 entries): Accommodates pipeline latency
- Increase for high-latency backends (DRAM, off-chip peripherals)

### Busy Signal

`busy` is the OR of two persistent terms and two transient terms:

| Term | Kind | Condition |
|------|------|-----------|
| AR buffer occupancy | Persistent | `int_ar_count > 0` |
| R buffer occupancy | Persistent | `int_r_count > 0` |
| Frontend presenting a new address | Transient | `fub_arvalid` |
| Backend presenting new data | Transient | `m_axil_rvalid` |

The two transient terms can be high for a single cycle, so `busy` itself can
pulse. This is intentional: the clock-gate controller does not gate on `busy`
directly. `amba_clock_gate_ctrl` registers activity into a `wakeup` flop and
then requires `cfg_cg_idle_count` consecutive idle cycles before gating, so a
one-cycle handshake reloads the idle counter rather than causing the gate to
oscillate. Consumers of `busy` outside the clock-gating path should qualify or
stretch it themselves if they need a level signal.

**Use for:**
- Clock gating control (see `axil4_master_rd_cg`)
- Power management
- Interface idle detection

### PROT Encoding

| ARPROT[2:0] | Privilege | Security | Type |
|-------------|-----------|----------|------|
| 3'b000 | Unprivileged | Secure | Data |
| 3'b001 | Privileged | Secure | Data |
| 3'b010 | Unprivileged | Non-secure | Data |
| 3'b011 | Privileged | Non-secure | Data |
| 3'b100 | Unprivileged | Secure | Instruction |
| 3'b101 | Privileged | Secure | Instruction |
| 3'b110 | Unprivileged | Non-secure | Instruction |
| 3'b111 | Privileged | Non-secure | Instruction |

Per AMBA AXI (IHI 0022, A4.7): `AxPROT[0]` is privilege (1 = privileged),
`AxPROT[1]` is security (1 = NON-secure), `AxPROT[2]` is type (1 = instruction).
This table previously had bits 0 and 2 swapped, which only 3'b000 and 3'b111
agree on -- every other row named the wrong access.

**Typical:** `3'b000` (unprivileged secure data) for most peripherals

---

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 218 |
| Combinational cells | 1617 |
| Area excluding SRAMs | 220.61 um^2 (sequential 79.46, combinational 141.15) |
| Memories built from flops | 2x35 (2R3W, async read), 4x34 (5R6W, async read) |

: axil4_master_rd ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

### Core Modules
- **[axil4_master_wr](axil4_master_wr.md)** - Write master counterpart
- **[axil4_slave_rd](axil4_slave_rd.md)** - Slave read interface
- **[axil4_slave_wr](axil4_slave_wr.md)** - Slave write interface

### Monitor Modules
- **[axil4_master_rd_mon](../axil4/axil4_master_rd_mon.md)** - Master read with monitoring (`rtl/amba/ocelus/`)

### Clock-Gated Variants
- **[axil4_master_rd_cg](axil4_clock_gating_guide.md)** - Clock-gated version

### Supporting Infrastructure
- **gaxi_skid_buffer** - Elastic buffering (rtl/amba/gaxi/)

---

## References

### Specifications, papers and textbooks
- Arm. *AMBA AXI and ACE Protocol Specification*, ARM IHI 0022, Issue H, 2020. [developer.arm.com/documentation/ihi0022/h](https://developer.arm.com/documentation/ihi0022/h) -- Part B ch. B1 "AMBA AXI4-Lite": §B1.1 (one beat per transaction at full bus width), §B1.1.2 data bus width 32 or 64 (enforced by the `param_check` guard), §B1.1.3 write strobes, §B1.1.4 no IDs so every transaction is in order; AxPROT in §A4.7. §A3.2.1 "Handshake process" and §A3.3.1 "Dependencies between channel handshake signals" govern the AR and R channels; §A1.2.3 "Register slices" permits the per-channel skid stage. Issue H is the last issue that defines AXI4-Lite.
- Cortadella, J., Kishinevsky, M., Grundmann, B. "Synthesis of Synchronous Elastic Architectures." *Proc. 43rd Design Automation Conf. (DAC '06)*, pp. 657-662, 2006. DOI: [10.1145/1146909.1147077](https://doi.org/10.1145/1146909.1147077) -- the elastic buffer; its Property 3.1 (capacity C >= 2 for full throughput) is the depth-2 floor of each channel's `gaxi_skid_buffer`.
- Carloni, L.P., McMillan, K.L., Sangiovanni-Vincentelli, A.L. "Theory of Latency-Insensitive Design." *IEEE Trans. Computer-Aided Design of Integrated Circuits and Systems*, 20(9), Sept. 2001. DOI: [10.1109/43.945302](https://doi.org/10.1109/43.945302) -- relay stations: storage on a back-pressured channel adds latency without changing function.
- Chipressian. *Crack the Hardware Interview -- from RTL Designers' Perspective: Architecture and Micro-architecture Design*, ch. 2 "Handshake Protocols", Q8 valid-ready protocol and Q9 valid-ready slices -- textbook treatment of register slices (secondary source).
- Bruno, F., Eschemann, G. *The FPGA Programming Handbook*, 2nd ed., Packt, 2024, ch. 8 "Introduction to AXI", §8.3 "AXI4 interfaces (full and AXI-Lite)" -- textbook treatment of the AXI-Lite channel set (secondary source).
- Indexed in `rtl/amba/references/README.md` (local PDF: `ElasticBuffer__Cortadella2006.pdf`)

### Documentation
- **[rtl-amba Overview](../overview.md)** - Complete AMBA subsystem
- **[AXI4 Master Read](../axi4/axi4_master_rd.md)** - Full AXI4 comparison

### Source Code
- RTL: `rtl/amba/axil4/axil4_master_rd.sv`
- Tests: `val/amba/test_axil4_master_rd.py`
- Framework: `bin/TBClasses/components/axil4/`

---

**Last Updated:** 2026-07-19

---

## Testing

`val/amba/test_axil4_master_rd.py` drives this module with the AXI4-Lite BFMs from `TBClasses/axil4`. It collects 3 parameter cases at the default `REG_LEVEL`. Run it with:

```bash
source env_python
pytest val/amba/test_axil4_master_rd.py -v
```

---

## Navigation

- **[← Back to AXIL4 Index](README.md)**
- **[← Back to rtl-amba Index](../index.md)**
- **[← Back to Main Documentation Index](../../index.md)**
