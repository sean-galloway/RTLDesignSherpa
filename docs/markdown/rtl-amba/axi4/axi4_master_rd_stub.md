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

# AXI4 Master Read Stub

**Module:** `axi4_master_rd_stub.sv`
**Location:** `rtl/amba/axi4/stubs/`
**Status:** Production Ready

---

## Overview

Drive AXI4 read transactions without writing an AXI4 master into your testbench. The AXI4 Master Read Stub packs the AR (read address) and R (read data) channels into single wide packet buses through skid buffers, so the stimulus side sees one valid/ready handshake and one concatenated payload per channel instead of a dozen individual signals. That makes it a natural fit for testbenches and integration scenarios where a simplified interface beats a protocol-faithful one.

### Key Features

- Packed packet interface for AR and R channels
- Configurable skid buffer depth on each channel
- Full AXI4 read transaction support
- Burst, ID, and user signal support
- Parameterized data widths

---

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| SKID_DEPTH_AR | int | 2 | AR channel skid buffer depth in entries (2..8 inclusive, any integer) |
| SKID_DEPTH_R | int | 4 | R channel skid buffer depth in entries (2..8 inclusive, any integer) |
| AXI_ID_WIDTH | int | 8 | AXI transaction ID width |
| AXI_ADDR_WIDTH | int | 32 | AXI address bus width |
| AXI_DATA_WIDTH | int | 32 | AXI data bus width |
| AXI_USER_WIDTH | int | 1 | AXI user signal width |
| AXI_WSTRB_WIDTH | int | AXI_DATA_WIDTH/8 | Write strobe width (unused) |
| AW | int | AXI_ADDR_WIDTH | Short alias for address width |
| DW | int | AXI_DATA_WIDTH | Short alias for data width |
| IW | int | AXI_ID_WIDTH | Short alias for ID width |
| SW | int | AXI_WSTRB_WIDTH | Short alias for strobe width |
| UW | int | AXI_USER_WIDTH | Short alias for user width |
| ARSize | int | IW+AW+8+3+2+1+4+3+4+4+UW | AR packet size (calculated) |
| RSize | int | IW+DW+2+1+UW | R packet size (calculated) |

---

## Ports

### Clock and Reset

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| aclk | Input | 1 | AXI clock |
| aresetn | Input | 1 | AXI reset (active low) |

### AXI4 Read Address Channel (AR)

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| m_axi_arid | Output | AXI_ID_WIDTH | Read address ID |
| m_axi_araddr | Output | AXI_ADDR_WIDTH | Read address |
| m_axi_arlen | Output | 8 | Burst length |
| m_axi_arsize | Output | 3 | Burst size |
| m_axi_arburst | Output | 2 | Burst type |
| m_axi_arlock | Output | 1 | Lock type |
| m_axi_arcache | Output | 4 | Cache type |
| m_axi_arprot | Output | 3 | Protection type |
| m_axi_arqos | Output | 4 | Quality of service |
| m_axi_arregion | Output | 4 | Region identifier |
| m_axi_aruser | Output | AXI_USER_WIDTH | User signal |
| m_axi_arvalid | Output | 1 | Read address valid |
| m_axi_arready | Input | 1 | Read address ready |

### AXI4 Read Data Channel (R)

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| m_axi_rid | Input | AXI_ID_WIDTH | Read data ID |
| m_axi_rdata | Input | AXI_DATA_WIDTH | Read data |
| m_axi_rresp | Input | 2 | Read response |
| m_axi_rlast | Input | 1 | Read last |
| m_axi_ruser | Input | AXI_USER_WIDTH | User signal |
| m_axi_rvalid | Input | 1 | Read data valid |
| m_axi_rready | Output | 1 | Read data ready |

### AR Packet Interface

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| fub_axi_arvalid | Input | 1 | AR packet valid |
| fub_axi_arready | Output | 1 | Ready to accept AR packet |
| fub_axi_ar_count | Output | 4 | AR skid occupancy (driven since the round_20 fix) |
| fub_axi_ar_pkt | Input | ARSize | Packed AR packet data |

### R Packet Interface

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| fub_axi_rvalid | Output | 1 | R packet valid |
| fub_axi_rready | Input | 1 | Ready to accept R packet |
| fub_axi_r_pkt | Output | RSize | Packed R packet data |

---

## Functional Description

### Block diagram

![axi4_master_rd_stub block diagram](../../assets/rtl-amba/graphviz/axi4_master_rd_stub.png)

This stub is `axi4_master_rd` with a packed-packet interface at the top (FUB side): each channel's fields travel as one packet (`*_pkt`) through its own `gaxi_skid_buffer` (`inst_*_phase`), and are unpacked onto, or packed from, the AXI4 fields at the other side. The AR buffer's occupancy is exported as `fub_axi_ar_count`. There is no busy output and no clock gating.

Two skid buffers do all the real work here. The AR buffer unpacks your packet onto the AXI4 AR channel; the R buffer packs the returning read data back into a packet. Everything else is wiring.

### Packet Formats

Packets are packed MSB-to-LSB in AXI signal order, so building one in the testbench is a single concatenation.

#### AR Packet Structure (Read Address)

```mermaid
flowchart LR
    subgraph AR["AR Packet (MSB to LSB)"]
        arid["arid<br/>(IW)"]
        araddr["araddr<br/>(AW)"]
        arlen["arlen<br/>(8b)"]
        arsize["arsize<br/>(3b)"]
        arburst["arburst<br/>(2b)"]
        arlock["arlock<br/>(1b)"]
        arcache["arcache<br/>(4b)"]
        arprot["arprot<br/>(3b)"]
        arqos["arqos<br/>(4b)"]
        arregion["arregion<br/>(4b)"]
        aruser["aruser<br/>(UW)"]
    end
```

**Bit Positions:**
```
fub_axi_ar_pkt = {arid, araddr, arlen, arsize, arburst, arlock, arcache, arprot, arqos, arregion, aruser}

Width = IW + AW + 8 + 3 + 2 + 1 + 4 + 3 + 4 + 4 + UW
```

#### R Packet Structure (Read Data)

```mermaid
flowchart LR
    subgraph R["R Packet (MSB to LSB)"]
        rid["rid<br/>(IW)"]
        rdata["rdata<br/>(DW)"]
        rresp["rresp<br/>(2b)"]
        rlast["rlast<br/>(1b)"]
        ruser["ruser<br/>(UW)"]
    end
```

**Bit Positions:**
```
fub_axi_r_pkt = {rid, rdata, rresp, rlast, ruser}

Width = IW + DW + 2 + 1 + UW
```

### Transaction Flow

```mermaid
sequenceDiagram
    participant TB as Testbench
    participant STUB as AXI4 Master Read Stub
    participant BUS as AXI4 Bus
    participant SLAVE as AXI4 Slave

    TB->>STUB: fub_axi_arvalid, fub_axi_ar_pkt
    Note over STUB: Unpack AR packet via skid buffer
    STUB->>BUS: m_axi_arvalid, AR signals
    BUS->>SLAVE: AR transaction
    SLAVE-->>BUS: m_axi_arready

    Note over SLAVE: Process read request

    SLAVE->>BUS: m_axi_rvalid, R signals
    BUS->>STUB: R channel data
    Note over STUB: Pack R data via skid buffer
    STUB-->>TB: fub_axi_rvalid, fub_axi_r_pkt
```

---

## Timing Characteristics
<!-- TODO: Add wavedrom timing diagram for stub transactions -->
> **Timing diagram pending.** The signals and sequence this scenario
> exercises:
>
> - aclk
> - fub_axi_arvalid, fub_axi_arready, fub_axi_ar_pkt
> - AXI AR signals (m_axi_arvalid, m_axi_araddr, m_axi_arlen, etc.)
> - AXI R signals (m_axi_rvalid, m_axi_rdata, m_axi_rlast, etc.)
> - fub_axi_rvalid, fub_axi_rready, fub_axi_r_pkt
> - Packet-to-AXI timing relationship with skid buffer operation

---

## Usage Examples
```systemverilog
axi4_master_rd_stub #(
    .SKID_DEPTH_AR   (2),
    .SKID_DEPTH_R    (4),
    .AXI_ID_WIDTH    (8),
    .AXI_ADDR_WIDTH  (32),
    .AXI_DATA_WIDTH  (64),
    .AXI_USER_WIDTH  (4)
) u_axi4_master_rd_stub (
    .aclk            (axi_clk),
    .aresetn         (axi_rst_n),

    // AXI4 master read interface
    .m_axi_arid      (m_axi_arid),
    .m_axi_araddr    (m_axi_araddr),
    .m_axi_arlen     (m_axi_arlen),
    .m_axi_arsize    (m_axi_arsize),
    .m_axi_arburst   (m_axi_arburst),
    .m_axi_arlock    (m_axi_arlock),
    .m_axi_arcache   (m_axi_arcache),
    .m_axi_arprot    (m_axi_arprot),
    .m_axi_arqos     (m_axi_arqos),
    .m_axi_arregion  (m_axi_arregion),
    .m_axi_aruser    (m_axi_aruser),
    .m_axi_arvalid   (m_axi_arvalid),
    .m_axi_arready   (m_axi_arready),

    .m_axi_rid       (m_axi_rid),
    .m_axi_rdata     (m_axi_rdata),
    .m_axi_rresp     (m_axi_rresp),
    .m_axi_rlast     (m_axi_rlast),
    .m_axi_ruser     (m_axi_ruser),
    .m_axi_rvalid    (m_axi_rvalid),
    .m_axi_rready    (m_axi_rready),

    // Packed AR interface
    .fub_axi_arvalid (tb_ar_valid),
    .fub_axi_arready (tb_ar_ready),
    .fub_axi_ar_count(tb_ar_count),
    .fub_axi_ar_pkt  (tb_ar_pkt),

    // Packed R interface
    .fub_axi_rvalid  (tb_r_valid),
    .fub_axi_rready  (tb_r_ready),
    .fub_axi_r_pkt   (tb_r_pkt)
);

// Build AR packet (single beat read at address 0x1000)
localparam ARSize = 8 + 32 + 8 + 3 + 2 + 1 + 4 + 3 + 4 + 4 + 4;  // Calculate size
assign tb_ar_pkt = {
    8'd0,           // arid
    32'h0000_1000,  // araddr
    8'd0,           // arlen (1 beat)
    3'b011,         // arsize (8 bytes)
    2'b01,          // arburst (INCR)
    1'b0,           // arlock
    4'b0011,        // arcache
    3'b000,         // arprot
    4'b0000,        // arqos
    4'b0000,        // arregion
    4'h0            // aruser
};

// Parse R packet
localparam int RSize = 8+64+2+1+4;  // match your instance widths
wire [7:0]  r_id   = tb_r_pkt[RSize-1:RSize-8];
wire [63:0] r_data = tb_r_pkt[RSize-9:RSize-72];
wire [1:0]  r_resp = tb_r_pkt[6:5];
wire        r_last = tb_r_pkt[4];
wire [3:0]  r_user = tb_r_pkt[3:0];
```

---

## Design Notes

### Skid Buffer Operation

The stub is only as smart as its `gaxi_skid_buffer` instances, which is exactly the point. They:

- Decouple timing between testbench and AXI bus
- Provide configurable buffering depth per channel
- Handle backpressure gracefully
- Support burst transactions without stalling

**Recommended Depths:**
- **AR Channel:** 2-4 (address transactions)
- **R Channel:** 4-8 (data beats for bursts)

### Packet Packing Order

AR and R packets are packed MSB-to-LSB following AXI signal order:

- Simplifies testbench packet creation
- Matches common concatenation order
- Efficient for burst transaction handling

### Internal Architecture

The stub instantiates two `gaxi_skid_buffer` modules:

- **AR Skid Buffer:** Unpacks AR packets to AXI AR channel
- **R Skid Buffer:** Packs AXI R channel to R packets

All AXI protocol handling is done by the skid buffers and downstream modules.

---

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 328 |
| Combinational cells | 2361 |
| Area excluding SRAMs | 317.55 um^2 (sequential 119.56, combinational 198.00) |
| Memories built from flops | 2x70 (2R3W, async read), 4x44 (5R6W, async read) |

: axi4_master_rd_stub ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **[AXI4 Master Read](axi4_master_rd.md)** - Full AXI4 master read module (if wrapping one)
- **[AXI4 Master Write Stub](axi4_master_wr_stub.md)** - Corresponding write stub
- **[AXI4 Master Stub](axi4_master_stub.md)** - Combined read/write stub
- **[AXI4 Slave Read Stub](axi4_slave_rd_stub.md)** - Slave-side read stub

---

## Testing

**No dedicated testbench, and none is expected.** This is a stub: a tie-off
shell that presents the interface and drives inert values, so there is no
behaviour to verify beyond elaboration. `make verilator` lints it as its own
top on every run, which is the coverage that applies.

Treat any behaviour described on this page as unverified by simulation.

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
