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

# axi4_master_rd

An AXI4 read master module that provides high-performance read transaction processing with dual skid buffer architecture for optimal throughput and pipeline efficiency in AXI4 memory-mapped systems.

## Overview

The `axi4_master_rd` module implements a complete AXI4 read master interface with integrated address and data channel buffering using GAXI skid buffers. It acts as a bridge between upstream AXI4 read requestors and downstream AXI4 memory interfaces, providing transaction buffering, pipeline optimization, and flow control to maximize memory subsystem performance. It's a complete, high-performance read-master solution: advanced buffering, full protocol compliance, and the system integration hooks (busy status for clock gating, full sideband support) you'd expect.

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| SKID_DEPTH_AR | int | 2 | Address channel skid buffer depth in entries (2..8 inclusive, any integer) |
| SKID_DEPTH_R | int | 4 | Read data channel skid buffer depth in entries (2..8 inclusive, any integer) |
| AXI_ID_WIDTH | int | 8 | AXI transaction ID width |
| AXI_ADDR_WIDTH | int | 32 | AXI address bus width |
| AXI_DATA_WIDTH | int | 32 | AXI data bus width |
| AXI_USER_WIDTH | int | 1 | AXI user signal width |
| AXI_WSTRB_WIDTH | int | AXI_DATA_WIDTH/8 | AXI write strobe width (calculated) |

## Ports

### Module Declaration

```systemverilog
module axi4_master_rd #(
    parameter int SKID_DEPTH_AR     = 2,
    parameter int SKID_DEPTH_R      = 4,
    parameter int AXI_ID_WIDTH      = 8,
    parameter int AXI_ADDR_WIDTH    = 32,
    parameter int AXI_DATA_WIDTH    = 32,
    parameter int AXI_USER_WIDTH    = 1,
    parameter int AXI_WSTRB_WIDTH   = AXI_DATA_WIDTH / 8,
    // Short and calculated params
    parameter int AW       = AXI_ADDR_WIDTH,
    parameter int DW       = AXI_DATA_WIDTH,
    parameter int IW       = AXI_ID_WIDTH,
    parameter int SW       = AXI_WSTRB_WIDTH,
    parameter int UW       = AXI_USER_WIDTH,
    parameter int ARSize   = IW+AW+8+3+2+1+4+3+4+4+UW,
    parameter int RSize    = IW+DW+2+1+UW
) (
    // Global Clock and Reset
    input  logic                       aclk,
    input  logic                       aresetn,

    // Slave AXI Interface (Input Side) - FUB
    // Read address channel (AR)
    input  logic [IW-1:0]              fub_axi_arid,
    input  logic [AW-1:0]              fub_axi_araddr,
    input  logic [7:0]                 fub_axi_arlen,
    input  logic [2:0]                 fub_axi_arsize,
    input  logic [1:0]                 fub_axi_arburst,
    input  logic                       fub_axi_arlock,
    input  logic [3:0]                 fub_axi_arcache,
    input  logic [2:0]                 fub_axi_arprot,
    input  logic [3:0]                 fub_axi_arqos,
    input  logic [3:0]                 fub_axi_arregion,
    input  logic [UW-1:0]              fub_axi_aruser,
    input  logic                       fub_axi_arvalid,
    output logic                       fub_axi_arready,

    // Read data channel (R)
    output logic [IW-1:0]              fub_axi_rid,
    output logic [DW-1:0]              fub_axi_rdata,
    output logic [1:0]                 fub_axi_rresp,
    output logic                       fub_axi_rlast,
    output logic [UW-1:0]              fub_axi_ruser,
    output logic                       fub_axi_rvalid,
    input  logic                       fub_axi_rready,

    // Master AXI Interface (Output Side)
    // Read address channel (AR)
    output logic [IW-1:0]              m_axi_arid,
    output logic [AW-1:0]              m_axi_araddr,
    output logic [7:0]                 m_axi_arlen,
    output logic [2:0]                 m_axi_arsize,
    output logic [1:0]                 m_axi_arburst,
    output logic                       m_axi_arlock,
    output logic [3:0]                 m_axi_arcache,
    output logic [2:0]                 m_axi_arprot,
    output logic [3:0]                 m_axi_arqos,
    output logic [3:0]                 m_axi_arregion,
    output logic [UW-1:0]              m_axi_aruser,
    output logic                       m_axi_arvalid,
    input  logic                       m_axi_arready,

    // Read data channel (R)
    input  logic [IW-1:0]              m_axi_rid,
    input  logic [DW-1:0]              m_axi_rdata,
    input  logic [1:0]                 m_axi_rresp,
    input  logic                       m_axi_rlast,
    input  logic [UW-1:0]              m_axi_ruser,
    input  logic                       m_axi_rvalid,
    output logic                       m_axi_rready,

    // Status outputs for clock gating
    output logic                       busy
);
```

### Clock and Reset

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| aclk | 1 | Input | AXI clock |
| aresetn | 1 | Input | AXI active-low reset |

### Slave AXI Interface (Input Side - FUB)

#### Read Address Channel (AR)
| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| fub_axi_arid | AXI_ID_WIDTH | Input | Read address ID |
| fub_axi_araddr | AXI_ADDR_WIDTH | Input | Read address |
| fub_axi_arlen | 8 | Input | Burst length, AXI-encoded: beats - 1 (`0x00` = 1 beat, `0xFF` = 256) |
| fub_axi_arsize | 3 | Input | Transfer size (bytes per beat) |
| fub_axi_arburst | 2 | Input | Burst type (FIXED, INCR, WRAP) |
| fub_axi_arlock | 1 | Input | Lock type (atomic access) |
| fub_axi_arcache | 4 | Input | Cache attributes |
| fub_axi_arprot | 3 | Input | Protection attributes |
| fub_axi_arqos | 4 | Input | Quality of Service |
| fub_axi_arregion | 4 | Input | Region identifier |
| fub_axi_aruser | AXI_USER_WIDTH | Input | User-defined signals |
| fub_axi_arvalid | 1 | Input | Read address valid |
| fub_axi_arready | 1 | Output | Read address ready |

#### Read Data Channel (R)
| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| fub_axi_rid | AXI_ID_WIDTH | Output | Read data ID |
| fub_axi_rdata | AXI_DATA_WIDTH | Output | Read data |
| fub_axi_rresp | 2 | Output | Read response (OKAY, EXOKAY, SLVERR, DECERR) |
| fub_axi_rlast | 1 | Output | Last read transfer in burst |
| fub_axi_ruser | AXI_USER_WIDTH | Output | User-defined signals |
| fub_axi_rvalid | 1 | Output | Read data valid |
| fub_axi_rready | 1 | Input | Read data ready |

### Master AXI Interface (Output Side)

#### Read Address Channel (AR)
| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| m_axi_arid | AXI_ID_WIDTH | Output | Read address ID |
| m_axi_araddr | AXI_ADDR_WIDTH | Output | Read address |
| m_axi_arlen | 8 | Output | Burst length, AXI-encoded: beats - 1 (`0x00` = 1 beat, `0xFF` = 256) |
| m_axi_arsize | 3 | Output | Transfer size (bytes per beat) |
| m_axi_arburst | 2 | Output | Burst type (FIXED, INCR, WRAP) |
| m_axi_arlock | 1 | Output | Lock type (atomic access) |
| m_axi_arcache | 4 | Output | Cache attributes |
| m_axi_arprot | 3 | Output | Protection attributes |
| m_axi_arqos | 4 | Output | Quality of Service |
| m_axi_arregion | 4 | Output | Region identifier |
| m_axi_aruser | AXI_USER_WIDTH | Output | User-defined signals |
| m_axi_arvalid | 1 | Output | Read address valid |
| m_axi_arready | 1 | Input | Read address ready |

#### Read Data Channel (R)
| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| m_axi_rid | AXI_ID_WIDTH | Input | Read data ID |
| m_axi_rdata | AXI_DATA_WIDTH | Input | Read data |
| m_axi_rresp | 2 | Input | Read response (OKAY, EXOKAY, SLVERR, DECERR) |
| m_axi_rlast | 1 | Input | Last read transfer in burst |
| m_axi_ruser | AXI_USER_WIDTH | Input | User-defined signals |
| m_axi_rvalid | 1 | Input | Read data valid |
| m_axi_rready | 1 | Output | Read data ready |

### Status Interface

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| busy | 1 | Output | Module activity indicator for clock gating |

## Functional Description

### Block diagram

![axi4_master_rd block diagram](../../assets/rtl-amba/graphviz/axi4_master_rd.png)

AR travels down the left lane from the requester (FUB) side through its own `gaxi_skid_buffer` to the m_axi master port; read data (R) comes back up the right lane through a second skid buffer. Busy Detect sits between the lanes: it watches both buffers' occupancy and the incoming valids, and drives `busy`, the activity input the `_cg` clock-gated wrapper uses. `SKID_DEPTH_AR` and `SKID_DEPTH_R` set how many entries each buffer holds.

### Dual Buffer Design

The module employs a dual skid buffer architecture:

1. **AR Channel Buffer**: Buffers read address transactions
2. **R Channel Buffer**: Buffers read data responses

### Key Features

- **Pipeline Optimization**: Dual buffering eliminates pipeline stalls
- **AXI4 Compliance**: Full AXI4 protocol support including all signals
- **Flow Control**: Independent buffering for address and data channels
- **Clock Gating Support**: Busy signal for power optimization
- **Burst Support**: Full burst transaction handling (1-256 beats)
- **ID Preservation**: Transaction ID forwarding (no matching -- IDs pass through unchecked, as the ID handling section states)
- **Error Handling**: Proper error response propagation

### Address Channel Processing

1. **Address Capture**: Incoming address transactions buffered in AR skid buffer
2. **Address Forward**: Buffered addresses forwarded to master interface
3. **Flow Control**: Ready/valid handshaking manages buffer flow

### Data Channel Processing

1. **Data Reception**: Read data from master interface buffered in R skid buffer
2. **Data Forward**: Buffered data forwarded to FUB interface
3. **ID Pass-Through**: `RID` is carried through the R skid buffer as ordinary
   payload bits. The module does not maintain a transaction table and performs
   no ID matching, reordering, or outstanding-transaction tracking; ordering is
   whatever the downstream slave produces.

### Busy Signal Generation

The busy output indicates module activity:
```systemverilog
assign busy = (int_ar_count > 0) || (int_r_count > 0) ||
                fub_axi_arvalid || m_axi_rvalid;
```

## Timing Characteristics

### Buffer Latency

| Buffer | Default Depth | Latency | Description |
|--------|---------------|---------|-------------|
| AR Channel | 2 entries (SKID_DEPTH_AR=2) | 1 cycle | Address buffering |
| R Channel | 4 entries (SKID_DEPTH_R=4) | 1 cycle | Data buffering |

### Performance Metrics

| Metric | Value | Conditions |
|--------|-------|------------|
| Maximum Frequency | 300-600 MHz | Technology dependent |
| Address Throughput | 1 transaction/cycle | When buffers not full |
| Data Throughput | 1 beat/cycle | When buffers not empty |
| Pipeline Efficiency | 95-99% | With appropriate buffer sizing |

### Transaction Latency

| Transaction Type | Latency | Description |
|------------------|---------|-------------|
| Single Read | 2-3 cycles | Address → Data (minimum) |
| Burst Read | 2+N cycles | Address + N data beats |
| Back-to-back | 1 cycle/txn | Sustained rate with buffering |

## Usage Examples


Every parameter and port below is read from the module declaration.

```systemverilog
axi4_master_rd #(
    .SKID_DEPTH_AR         (2),
    .SKID_DEPTH_R          (4),
    .AXI_ID_WIDTH          (8),
    .AXI_ADDR_WIDTH        (32),
    .AXI_DATA_WIDTH        (32),
    .AXI_USER_WIDTH        (1)
) u_axi4_master_rd (
    .aclk                  (aclk),
    .aresetn               (aresetn),
    .fub_axi_arid          (fub_axi_arid),
    .fub_axi_araddr        (fub_axi_araddr),
    .fub_axi_arlen         (fub_axi_arlen),
    .fub_axi_arsize        (fub_axi_arsize),
    .fub_axi_arburst       (fub_axi_arburst),
    .fub_axi_arlock        (fub_axi_arlock),
    .fub_axi_arcache       (fub_axi_arcache),
    .fub_axi_arprot        (fub_axi_arprot),
    .fub_axi_arqos         (fub_axi_arqos),
    .fub_axi_arregion      (fub_axi_arregion),
    .fub_axi_aruser        (fub_axi_aruser),
    .fub_axi_arvalid       (fub_axi_arvalid),
    .fub_axi_arready       (fub_axi_arready),
    .fub_axi_rid           (fub_axi_rid),
    .fub_axi_rdata         (fub_axi_rdata),
    .fub_axi_rresp         (fub_axi_rresp),
    .fub_axi_rlast         (fub_axi_rlast),
    .fub_axi_ruser         (fub_axi_ruser),
    .fub_axi_rvalid        (fub_axi_rvalid),
    .fub_axi_rready        (fub_axi_rready),
    .m_axi_arid            (m_axi_arid),
    .m_axi_araddr          (m_axi_araddr),
    .m_axi_arlen           (m_axi_arlen),
    .m_axi_arsize          (m_axi_arsize),
    .m_axi_arburst         (m_axi_arburst),
    .m_axi_arlock          (m_axi_arlock),
    .m_axi_arcache         (m_axi_arcache),
    .m_axi_arprot          (m_axi_arprot),
    .m_axi_arqos           (m_axi_arqos),
    .m_axi_arregion        (m_axi_arregion),
    .m_axi_aruser          (m_axi_aruser),
    .m_axi_arvalid         (m_axi_arvalid),
    .m_axi_arready         (m_axi_arready),
    .m_axi_rid             (m_axi_rid),
    .m_axi_rdata           (m_axi_rdata),
    .m_axi_rresp           (m_axi_rresp),
    .m_axi_rlast           (m_axi_rlast),
    .m_axi_ruser           (m_axi_ruser),
    .m_axi_rvalid          (m_axi_rvalid),
    .m_axi_rready          (m_axi_rready),
    .busy                  (busy)
);
```

## Design Notes

### Buffer Depth Selection

Choose buffer depths based on system characteristics:

`SKID_DEPTH_*` is an entry count, not a log2 exponent. The underlying
`gaxi_skid_buffer` stores one register slot per entry and tracks occupancy in a
4-bit counter, so legal values are 2..8 inclusive (any
integer -- odd depths are legal). Values above 8 fail elaboration
(the guard errors rather than overflowing); for deeper elasticity use a
`gaxi_fifo_sync` stage ahead of the module instead.

| System Type | SKID_DEPTH_AR | SKID_DEPTH_R | Rationale |
|-------------|---------------|--------------|-----------|
| Low Latency CPU | 2 | 2 | Minimize latency |
| High Throughput DMA | 4 | 8 | Maximize bandwidth |
| DDR4 Interface | 4 | 8 | Handle refresh cycles |
| PCIe Interface | 4 | 6 | Variable latency tolerance |

### Burst Optimization

```systemverilog
// Optimize for burst efficiency
localparam BURST_LENGTH = 16; // Optimize for cache line size

// Generate efficient burst addresses
always_comb begin
    axi_araddr = base_addr & ~(BURST_LENGTH * DATA_BYTES - 1); // Align
    axi_arlen  = BURST_LENGTH - 1;                            // Length
    axi_arsize = $clog2(DATA_BYTES);                          // Size
    axi_arburst = 2'b01;                                      // INCR
end
```

### Quality of Service (QoS)

```systemverilog
// QoS-aware read master configuration
always_comb begin
    case (requestor_type)
        CPU_CRITICAL:  axi_arqos = 4'hF;    // Highest priority
        CPU_NORMAL:    axi_arqos = 4'h8;    // Medium priority
        DMA_BULK:      axi_arqos = 4'h4;    // Lower priority
        BACKGROUND:    axi_arqos = 4'h1;    // Lowest priority
        default:       axi_arqos = 4'h0;
    endcase
end
```

### Transaction Monitoring

```systemverilog
// Performance monitoring integration
logic [31:0] read_transaction_count;
logic [31:0] read_burst_total;
logic [31:0] read_latency_accumulator;

always_ff @(posedge axi_clk) begin
    // Count transactions
    if (fub_axi_arvalid && fub_axi_arready) begin
        read_transaction_count <= read_transaction_count + 1;
        read_burst_total <= read_burst_total + fub_axi_arlen + 1;
    end

    // Measure latency (simplified)
    if (fub_axi_rvalid && fub_axi_rready && fub_axi_rlast) begin
        read_latency_accumulator <= read_latency_accumulator + measured_latency;
    end
end

// Average burst length and latency calculations
assign avg_burst_length = read_burst_total / read_transaction_count;
assign avg_latency = read_latency_accumulator / read_transaction_count;
```

### Error Handling and Recovery

```systemverilog
// Enhanced error handling
logic error_detected;
logic [7:0] error_count;

always_ff @(posedge axi_clk) begin
    error_detected <= fub_axi_rvalid && fub_axi_rready &&
                     (fub_axi_rresp == 2'b10 || fub_axi_rresp == 2'b11);

    if (error_detected) begin
        error_count <= error_count + 1;
        // Log error details for debugging
        error_log <= {fub_axi_rid, fub_axi_rresp, timestamp};
    end
end
```

### Synthesis Considerations

**Area Optimization:**
- Reduce buffer depths for area-constrained designs
- Use smaller ID widths when possible
- Share buffers across multiple masters if timing allows

**Timing Optimization:**
- Register all interface signals for timing closure
- Use appropriate buffer depths to break critical paths
- Consider pipeline stages for very high-frequency operation

**Power Optimization:**
- Use clock gating variant (`axi4_master_rd_cg`) when available
- Implement QoS-based power scaling
- Size buffers appropriately to minimize switching activity

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 328 |
| Combinational cells | 2409 |
| Area excluding SRAMs | 321.10 um^2 (sequential 119.56, combinational 201.54) |
| Memories built from flops | 2x70 (2R3W, async read), 4x44 (5R6W, async read) |

: axi4_master_rd ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **axi4_master_rd_cg**: Clock-gated version for power optimization
- **axi4_master_wr**: Complementary AXI4 write master
- **gaxi_skid_buffer**: Underlying buffer infrastructure
- **axi4_interconnect**: AXI4 interconnect for multi-master systems
- **axi_monitor_base**: AXI4 protocol monitoring and analysis

## Testing

### Protocol Compliance
- Verify AXI4 handshaking on all channels
- Check burst handling and RLAST generation
- Validate ID preservation through the pipeline

### Buffer Verification
- Test buffer overflow/underflow protection
- Verify data integrity through buffers
- Check flow control under various load conditions

### Performance Verification
- Measure sustained throughput with various patterns
- Verify buffer efficiency and utilization
- Check latency under different loading conditions

## References

- Arm. *AMBA AXI and ACE Protocol Specification*, ARM IHI 0022, Issue H, Mar. 2020. [developer.arm.com/documentation/ihi0022/h](https://developer.arm.com/documentation/ihi0022/h/) -- §A3.2.1 "Handshake process" and §A3.3.1 "Dependencies between channel handshake signals" (the per-channel VALID/READY contract each skid buffer preserves); §A1.2.3 "Register slices" and §A3.1.1 "Clock" (a register stage may sit in any channel for one cycle of latency, and an interface must have no combinational input-to-output path, which a slice breaks). §A5.2.1 "Read data ordering" (same-ID read data returns in order, so a FIFO per channel is enough). Issue H is the last issue that defines the AXI4 interface.
- Carloni, L.P., McMillan, K.L., Sangiovanni-Vincentelli, A.L. "Theory of Latency-Insensitive Design." *IEEE Trans. Computer-Aided Design of Integrated Circuits and Systems*, 20(9), Sept. 2001. DOI: [10.1109/43.945302](https://doi.org/10.1109/43.945302) -- relay stations: a channel can be pipelined by any number of back-pressured stages without changing its behavior, which is why a skid buffer per channel is transparent to both ends.
- Cortadella, J., Kishinevsky, M., Grundmann, B. "Synthesis of Synchronous Elastic Architectures." *Proc. 43rd Design Automation Conference (DAC '06)*, July 2006, pp. 657-662. DOI: [10.1145/1146909.1147077](https://doi.org/10.1145/1146909.1147077) -- the elastic buffer with valid/stop back-pressure, the structure a skid buffer implements.
- Chipressian. *Crack the Hardware Interview: from RTL Designers' Perspective*, Part 2 ch. 2 "Handshake Protocols" (forward and backward register slices) -- textbook treatment of the valid/ready slice; the backward slice's extra data register is the skid entry (secondary source).
- Maaref, M. *Architecting and Building High-Speed SoCs*, Packt, 2022, ch. 3 "Basic and Advanced On-Chip Busses and Interconnects" ("AXI bus protocol overview") -- textbook overview of the AXI channels, bursts and ID ordering (secondary source).
- Indexed in `rtl/amba/references/README.md` (local PDF: `LatencyInsensitiveDesign__Carloni2001.pdf`, `ElasticBuffer__Cortadella2006.pdf`)

---

## Navigation

- **[← Back to AXI4 Index](README.md)**
- **[← Back to rtl-amba Index](../index.md)**
- **[← Back to Main Documentation Index](../../index.md)**
