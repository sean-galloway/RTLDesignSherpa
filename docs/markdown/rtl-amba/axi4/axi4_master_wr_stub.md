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

# AXI4 Master Write Stub

**Module:** `axi4_master_wr_stub.sv`
**Location:** `rtl/amba/axi4/stubs/`
**Status:** Production Ready

---

## Overview

The write-side counterpart to the read stub. The AXI4 Master Write Stub packs the AW (write address), W (write data), and B (write response) channels into simple packet interfaces through skid buffers, so your testbench drives one wide payload per channel instead of handshaking a dozen AXI signals. Ideal for testbenches and integration scenarios where a simplified interface is the whole point.

### Key Features

- Packed packet interface for AW, W, and B channels
- Configurable skid buffer depth on each channel
- Full AXI4 write transaction support
- Burst, ID, strobe, and user signal support
- Parameterized data widths

---

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| SKID_DEPTH_AW | int | 2 | AW channel skid buffer depth in entries (2..8 inclusive, any integer) |
| SKID_DEPTH_W | int | 4 | W channel skid buffer depth in entries (2..8 inclusive, any integer) |
| SKID_DEPTH_B | int | 2 | B channel skid buffer depth in entries (2..8 inclusive, any integer) |
| AXI_ID_WIDTH | int | 8 | AXI transaction ID width |
| AXI_ADDR_WIDTH | int | 32 | AXI address bus width |
| AXI_DATA_WIDTH | int | 32 | AXI data bus width |
| AXI_USER_WIDTH | int | 1 | AXI user signal width |
| AXI_WSTRB_WIDTH | int | AXI_DATA_WIDTH/8 | Write strobe width |
| AW | int | AXI_ADDR_WIDTH | Short alias for address width |
| DW | int | AXI_DATA_WIDTH | Short alias for data width |
| IW | int | AXI_ID_WIDTH | Short alias for ID width |
| SW | int | AXI_WSTRB_WIDTH | Short alias for strobe width |
| UW | int | AXI_USER_WIDTH | Short alias for user width |
| AWSize | int | IW+AW+8+3+2+1+4+3+4+4+UW | AW packet size (calculated) |
| WSize | int | DW+SW+1+UW | W packet size (calculated) |
| BSize | int | IW+2+UW | B packet size (calculated) |

---

## Ports

### Clock and Reset

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| aclk | Input | 1 | AXI clock |
| aresetn | Input | 1 | AXI reset (active low) |

### AXI4 Write Address Channel (AW)

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| m_axi_awid | Output | IW | Write address ID |
| m_axi_awaddr | Output | AW | Write address |
| m_axi_awlen | Output | 8 | Burst length |
| m_axi_awsize | Output | 3 | Burst size |
| m_axi_awburst | Output | 2 | Burst type |
| m_axi_awlock | Output | 1 | Lock type |
| m_axi_awcache | Output | 4 | Cache type |
| m_axi_awprot | Output | 3 | Protection type |
| m_axi_awqos | Output | 4 | Quality of service |
| m_axi_awregion | Output | 4 | Region identifier |
| m_axi_awuser | Output | UW | User signal |
| m_axi_awvalid | Output | 1 | Write address valid |
| m_axi_awready | Input | 1 | Write address ready |

### AXI4 Write Data Channel (W)

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| m_axi_wdata | Output | DW | Write data |
| m_axi_wstrb | Output | SW | Write strobes |
| m_axi_wlast | Output | 1 | Write last |
| m_axi_wuser | Output | UW | User signal |
| m_axi_wvalid | Output | 1 | Write data valid |
| m_axi_wready | Input | 1 | Write data ready |

### AXI4 Write Response Channel (B)

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| m_axi_bid | Input | IW | Response ID |
| m_axi_bresp | Input | 2 | Write response |
| m_axi_buser | Input | UW | User signal |
| m_axi_bvalid | Input | 1 | Write response valid |
| m_axi_bready | Output | 1 | Write response ready |

### AW Packet Interface

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| fub_axi_awvalid | Input | 1 | AW packet valid |
| fub_axi_awready | Output | 1 | Ready to accept AW packet |
| fub_axi_aw_count | Output | 4 | AW buffer occupancy |
| fub_axi_aw_pkt | Input | AWSize | Packed AW packet data |

### W Packet Interface

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| fub_axi_wvalid | Input | 1 | W packet valid |
| fub_axi_wready | Output | 1 | Ready to accept W packet |
| fub_axi_w_pkt | Input | WSize | Packed W packet data |

### B Packet Interface

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| fub_axi_bvalid | Output | 1 | B packet valid |
| fub_axi_bready | Input | 1 | Ready to accept B packet |
| fub_axi_b_pkt | Output | BSize | Packed B packet data |

---

## Functional Description

### Block diagram

![axi4_master_wr_stub block diagram](../../assets/rtl-amba/graphviz/axi4_master_wr_stub.png)

This stub is `axi4_master_wr` with a packed-packet interface at the top (FUB side): each channel's fields travel as one packet (`*_pkt`) through its own `gaxi_skid_buffer` (`inst_*_phase`), and are unpacked onto, or packed from, the AXI4 fields at the other side. The AW buffer's occupancy is exported as `fub_axi_aw_count`. There is no busy output and no clock gating.

### Packet Formats

Packets are packed MSB-to-LSB in AXI signal order — one concatenation per channel, no bit shuffling required on the testbench side.

#### AW Packet Structure (Write Address)

```mermaid
flowchart LR
    subgraph AW["AW Packet (MSB to LSB)"]
        awid["awid<br/>(IW)"]
        awaddr["awaddr<br/>(AW)"]
        awlen["awlen<br/>(8b)"]
        awsize["awsize<br/>(3b)"]
        awburst["awburst<br/>(2b)"]
        awlock["awlock<br/>(1b)"]
        awcache["awcache<br/>(4b)"]
        awprot["awprot<br/>(3b)"]
        awqos["awqos<br/>(4b)"]
        awregion["awregion<br/>(4b)"]
        awuser["awuser<br/>(UW)"]
    end
```

**Bit Positions:**
```
fub_axi_aw_pkt = {awid, awaddr, awlen, awsize, awburst, awlock, awcache, awprot, awqos, awregion, awuser}

Width = IW + AW + 8 + 3 + 2 + 1 + 4 + 3 + 4 + 4 + UW
```

#### W Packet Structure (Write Data)

```mermaid
flowchart LR
    subgraph W["W Packet (MSB to LSB)"]
        wdata["wdata<br/>(DW)"]
        wstrb["wstrb<br/>(SW)"]
        wlast["wlast<br/>(1b)"]
        wuser["wuser<br/>(UW)"]
    end
```

**Bit Positions:**
```
fub_axi_w_pkt = {wdata, wstrb, wlast, wuser}

Width = DW + SW + 1 + UW
```

#### B Packet Structure (Write Response)

```mermaid
flowchart LR
    subgraph B["B Packet (MSB to LSB)"]
        bid["bid<br/>(IW)"]
        bresp["bresp<br/>(2b)"]
        buser["buser<br/>(UW)"]
    end
```

**Bit Positions:**
```
fub_axi_b_pkt = {bid, bresp, buser}

Width = IW + 2 + UW
```

### Transaction Flow

```mermaid
sequenceDiagram
    participant TB as Testbench
    participant STUB as AXI4 Master Write Stub
    participant BUS as AXI4 Bus
    participant SLAVE as AXI4 Slave

    TB->>STUB: fub_axi_awvalid, fub_axi_aw_pkt
    TB->>STUB: fub_axi_wvalid, fub_axi_w_pkt
    Note over STUB: Unpack AW and W packets via skid buffers
    STUB->>BUS: m_axi_awvalid, AW signals
    STUB->>BUS: m_axi_wvalid, W signals
    BUS->>SLAVE: AW and W transactions
    SLAVE-->>BUS: m_axi_awready, m_axi_wready

    Note over SLAVE: Process write data

    SLAVE->>BUS: m_axi_bvalid, B signals
    BUS->>STUB: B channel response
    Note over STUB: Pack B response via skid buffer
    STUB-->>TB: fub_axi_bvalid, fub_axi_b_pkt
```

---

## Timing Characteristics
<!-- TODO: Add wavedrom timing diagram for stub transactions -->
> **Timing diagram pending.** The signals and sequence this scenario
> exercises:
>
> - aclk
> - fub_axi_awvalid, fub_axi_awready, fub_axi_aw_pkt
> - fub_axi_wvalid, fub_axi_wready, fub_axi_w_pkt
> - AXI AW signals (m_axi_awvalid, m_axi_awaddr, m_axi_awlen, etc.)
> - AXI W signals (m_axi_wvalid, m_axi_wdata, m_axi_wstrb, m_axi_wlast, etc.)
> - AXI B signals (m_axi_bvalid, m_axi_bid, m_axi_bresp, etc.)
> - fub_axi_bvalid, fub_axi_bready, fub_axi_b_pkt
> - Packet-to-AXI timing relationship with skid buffer operation

---

## Usage Examples
```systemverilog
axi4_master_wr_stub #(
    .SKID_DEPTH_AW   (2),
    .SKID_DEPTH_W    (4),
    .SKID_DEPTH_B    (2),
    .AXI_ID_WIDTH    (8),
    .AXI_ADDR_WIDTH  (32),
    .AXI_DATA_WIDTH  (64),
    .AXI_USER_WIDTH  (4)
) u_axi4_master_wr_stub (
    .aclk            (axi_clk),
    .aresetn         (axi_rst_n),

    // AXI4 master write interface
    .m_axi_awid      (m_axi_awid),
    .m_axi_awaddr    (m_axi_awaddr),
    .m_axi_awlen     (m_axi_awlen),
    .m_axi_awsize    (m_axi_awsize),
    .m_axi_awburst   (m_axi_awburst),
    .m_axi_awlock    (m_axi_awlock),
    .m_axi_awcache   (m_axi_awcache),
    .m_axi_awprot    (m_axi_awprot),
    .m_axi_awqos     (m_axi_awqos),
    .m_axi_awregion  (m_axi_awregion),
    .m_axi_awuser    (m_axi_awuser),
    .m_axi_awvalid   (m_axi_awvalid),
    .m_axi_awready   (m_axi_awready),

    .m_axi_wdata     (m_axi_wdata),
    .m_axi_wstrb     (m_axi_wstrb),
    .m_axi_wlast     (m_axi_wlast),
    .m_axi_wuser     (m_axi_wuser),
    .m_axi_wvalid    (m_axi_wvalid),
    .m_axi_wready    (m_axi_wready),

    .m_axi_bid       (m_axi_bid),
    .m_axi_bresp     (m_axi_bresp),
    .m_axi_buser     (m_axi_buser),
    .m_axi_bvalid    (m_axi_bvalid),
    .m_axi_bready    (m_axi_bready),

    // Packed AW interface
    .fub_axi_awvalid (tb_aw_valid),
    .fub_axi_awready (tb_aw_ready),
    .fub_axi_aw_count(tb_aw_count),
    .fub_axi_aw_pkt  (tb_aw_pkt),

    // Packed W interface
    .fub_axi_wvalid  (tb_w_valid),
    .fub_axi_wready  (tb_w_ready),
    .fub_axi_w_pkt   (tb_w_pkt),

    // Packed B interface
    .fub_axi_bvalid  (tb_b_valid),
    .fub_axi_bready  (tb_b_ready),
    .fub_axi_b_pkt   (tb_b_pkt)
);

// Build AW packet (single beat write at address 0x1000)
localparam AWSize = 8 + 32 + 8 + 3 + 2 + 1 + 4 + 3 + 4 + 4 + 4;  // Calculate size
assign tb_aw_pkt = {
    8'd0,           // awid
    32'h0000_1000,  // awaddr
    8'd0,           // awlen (1 beat)
    3'b011,         // awsize (8 bytes)
    2'b01,          // awburst (INCR)
    1'b0,           // awlock
    4'b0011,        // awcache
    3'b000,         // awprot
    4'b0000,        // awqos
    4'b0000,        // awregion
    4'h0            // awuser
};

// Build W packet
localparam WSize = 64 + 8 + 1 + 4;  // Calculate size
assign tb_w_pkt = {
    64'hDEAD_BEEF_CAFE_BABE,  // wdata
    8'hFF,                     // wstrb (all bytes)
    1'b1,                      // wlast
    4'h0                       // wuser
};

// Parse B packet
localparam int BSize = 8 + 2 + 4;   // IW + resp + UW
wire [7:0] b_id   = tb_b_pkt[BSize-1:BSize-8];
wire [1:0] b_resp = tb_b_pkt[5:4];
wire [3:0] b_user = tb_b_pkt[3:0];
```

---

## Design Notes

### Skid Buffer Operation

The stub is three `gaxi_skid_buffer` instances and nothing fancier. They:

- Decouple timing between testbench and AXI bus
- Provide configurable buffering depth per channel
- Handle backpressure gracefully
- Support burst transactions without stalling

**Recommended Depths:**
- **AW Channel:** 2-4 (address transactions)
- **W Channel:** 4-8 (data beats for bursts)
- **B Channel:** 2-4 (responses)

### Channel Independence

The AW, W, and B channels are independent:
- AW and W can be driven in any order
- Stub handles proper AXI timing
- B responses arrive asynchronously

### Packet Packing Order

AW, W, and B packets are packed MSB-to-LSB following AXI signal order:
- Simplifies testbench packet creation
- Matches common concatenation order
- Efficient for burst transaction handling

### Internal Architecture

The stub instantiates three `gaxi_skid_buffer` modules:
- **AW Skid Buffer:** Unpacks AW packets to AXI AW channel
- **W Skid Buffer:** Unpacks W packets to AXI W channel
- **B Skid Buffer:** Packs AXI B channel to B packets

All AXI protocol handling is done by the skid buffers and downstream modules.

---

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 332 |
| Combinational cells | 2354 |
| Area excluding SRAMs | 317.83 um^2 (sequential 121.01, combinational 196.81) |
| Memories built from flops | 2x11 (2R3W, async read), 2x70 (2R3W, async read), 2x76 (2R3W, async read) |

: axi4_master_wr_stub ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **[AXI4 Master Write](axi4_master_wr.md)** - Full AXI4 master write module (if wrapping one)
- **[AXI4 Master Read Stub](axi4_master_rd_stub.md)** - Corresponding read stub
- **[AXI4 Master Stub](axi4_master_stub.md)** - Combined read/write stub
- **[AXI4 Slave Write Stub](axi4_slave_wr_stub.md)** - Slave-side write stub

---

## Testing

**No dedicated testbench, and none is expected.** This is a stub: a tie-off
shell that presents the interface and drives inert values, so there is no
behaviour to verify beyond elaboration. `make verilator` lints it as its own
top on every run, which is the coverage that applies.

Treat any behaviour described on this page as unverified by simulation.

## References

- Arm. *AMBA AXI and ACE Protocol Specification*, ARM IHI 0022, Issue H, Mar. 2020. [developer.arm.com/documentation/ihi0022/h](https://developer.arm.com/documentation/ihi0022/h/) — §A3.2.1 "Handshake process" and §A3.3.1 "Dependencies between channel handshake signals" (the per-channel VALID/READY contract each skid buffer preserves); §A1.2.3 "Register slices" and §A3.1.1 "Clock" (a register stage may sit in any channel for one cycle of latency, and an interface must have no combinational input-to-output path, which a slice breaks). Issue H is the last issue that defines the AXI4 interface.
- Carloni, L.P., McMillan, K.L., Sangiovanni-Vincentelli, A.L. "Theory of Latency-Insensitive Design." *IEEE Trans. Computer-Aided Design of Integrated Circuits and Systems*, 20(9), Sept. 2001. DOI: [10.1109/43.945302](https://doi.org/10.1109/43.945302) — relay stations: a channel can be pipelined by any number of back-pressured stages without changing its behavior, which is why a skid buffer per channel is transparent to both ends.
- Cortadella, J., Kishinevsky, M., Grundmann, B. "Synthesis of Synchronous Elastic Architectures." *Proc. 43rd Design Automation Conference (DAC '06)*, July 2006, pp. 657-662. DOI: [10.1145/1146909.1147077](https://doi.org/10.1145/1146909.1147077) — the elastic buffer with valid/stop back-pressure, the structure a skid buffer implements.
- Chipressian. *Crack the Hardware Interview: from RTL Designers' Perspective*, Part 2 ch. 2 "Handshake Protocols" (forward and backward register slices) — textbook treatment of the valid/ready slice; the backward slice's extra data register is the skid entry (secondary source).
- Maaref, M. *Architecting and Building High-Speed SoCs*, Packt, 2022, ch. 3 "Basic and Advanced On-Chip Busses and Interconnects" ("AXI bus protocol overview") — textbook overview of the AXI channels, bursts and ID ordering (secondary source).
- Indexed in `rtl/amba/references/README.md` (local PDF: `LatencyInsensitiveDesign__Carloni2001.pdf`, `ElasticBuffer__Cortadella2006.pdf`)

---

## Navigation

- **[← Back to AXI4 Index](README.md)**
- **[← Back to rtl-amba Index](../index.md)**
- **[← Back to Main Documentation Index](../../index.md)**
