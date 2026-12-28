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

# apb4_master

## Overview

The `apb4_master` is a full AMBA 4 APB (APB4) master with integrated command and response buffering. It gives you a high-performance interface for accessing APB slave devices behind a simple command/response handshake, and it supports every APB4 feature — write strobes, protection attributes, and error responses included.

**Protocol scope:** APB4 only. For `PWAKEUP`, the `P*USER` sidebands, or optional
parity, use `apb5_master` from `rtl/amba/apb5/` — see the
[APB5 book](../apb5/apb5_master.md).

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| ADDR_WIDTH | int | 32 | APB address bus width |
| DATA_WIDTH | int | 32 | APB data bus width |
| PROT_WIDTH | int | 3 | APB protection signal width |
| CMD_DEPTH | int | 6 | Command buffer depth in **entries** (not a log2 exponent) |
| RSP_DEPTH | int | 6 | Response buffer depth in **entries** (not a log2 exponent) |
| STRB_WIDTH | int | DATA_WIDTH/8 | Write strobe width (calculated) |

**CMD_DEPTH and RSP_DEPTH are literal entry counts.** Both buffers are
`gaxi_skid_buffer` instances, which store their payload in an unpacked array of
`DEPTH` slots. The default of 6 means six entries, not sixty-four. Supported
values are 2..8 inclusive.

## Ports

```systemverilog
module apb4_master #(
    parameter int ADDR_WIDTH      = 32,
    parameter int DATA_WIDTH      = 32,
    parameter int PROT_WIDTH      = 3,
    parameter int CMD_DEPTH       = 6,
    parameter int RSP_DEPTH       = 6,
    parameter int STRB_WIDTH      = DATA_WIDTH / 8,
    // Short Parameters
    parameter int AW  = ADDR_WIDTH,
    parameter int DW  = DATA_WIDTH,
    parameter int SW  = STRB_WIDTH,
    parameter int PW  = PROT_WIDTH,
    parameter int CPW = AW + DW + SW + PW + 1,  // Command packet width
    parameter int RPW = DW + 1                  // Response packet width
) (
    // Clock and Reset
    input  logic              pclk,
    input  logic              presetn,

    // APB Master Interface
    output logic              m_apb_PSEL,
    output logic              m_apb_PENABLE,
    output logic [AW-1:0]     m_apb_PADDR,
    output logic              m_apb_PWRITE,
    output logic [DW-1:0]     m_apb_PWDATA,
    output logic [SW-1:0]     m_apb_PSTRB,
    output logic [PW-1:0]     m_apb_PPROT,
    input  logic [DW-1:0]     m_apb_PRDATA,
    input  logic              m_apb_PSLVERR,
    input  logic              m_apb_PREADY,

    // Command Interface
    input  logic              cmd_valid,
    output logic              cmd_ready,
    input  logic              cmd_pwrite,
    input  logic [AW-1:0]     cmd_paddr,
    input  logic [DW-1:0]     cmd_pwdata,
    input  logic [SW-1:0]     cmd_pstrb,
    input  logic [PW-1:0]     cmd_pprot,

    // Response Interface
    output logic              rsp_valid,
    input  logic              rsp_ready,
    output logic [DW-1:0]     rsp_prdata,
    output logic              rsp_pslverr
);
```

### Clock and Reset

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| pclk | 1 | Input | APB clock |
| presetn | 1 | Input | APB active-low reset |

### APB Master Interface

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| m_apb_PSEL | 1 | Output | APB select signal |
| m_apb_PENABLE | 1 | Output | APB enable signal |
| m_apb_PADDR | ADDR_WIDTH | Output | APB address |
| m_apb_PWRITE | 1 | Output | APB write/read indicator |
| m_apb_PWDATA | DATA_WIDTH | Output | APB write data |
| m_apb_PSTRB | STRB_WIDTH | Output | APB write strobes |
| m_apb_PPROT | PROT_WIDTH | Output | APB protection attributes |
| m_apb_PRDATA | DATA_WIDTH | Input | APB read data |
| m_apb_PSLVERR | 1 | Input | APB slave error |
| m_apb_PREADY | 1 | Input | APB ready |

### Command Interface

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| cmd_valid | 1 | Input | Command valid |
| cmd_ready | 1 | Output | Command ready (FIFO not full) |
| cmd_pwrite | 1 | Input | Command write/read |
| cmd_paddr | ADDR_WIDTH | Input | Command address |
| cmd_pwdata | DATA_WIDTH | Input | Command write data |
| cmd_pstrb | STRB_WIDTH | Input | Command write strobes |
| cmd_pprot | PROT_WIDTH | Input | Command protection attributes |

### Response Interface

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| rsp_valid | 1 | Output | Response valid |
| rsp_ready | 1 | Input | Response ready |
| rsp_prdata | DATA_WIDTH | Output | Response read data |
| rsp_pslverr | 1 | Output | Response error status |

## Functional Description

### Block diagram

![apb4_master block diagram](../../assets/rtl-amba/graphviz/apb4_master.png)

Commands drop down the left: the command port feeds the `CMD_DEPTH` command skid
(`gaxi_skid_buffer`), and the transfer FSM pops one entry per transfer and drives
PSEL, PENABLE and the address, data, strobe and protection fields onto the bus
(IDLE > SETUP > ACCESS). PRDATA and PSLVERR climb the right lane into the
`RSP_DEPTH` response skid and out the response port. The FSM launches a transfer
only when the response skid has room, so a completed transfer can always be
enqueued; PREADY, returned from the bus, completes ACCESS.

### APB Protocol Implementation

The module implements the complete APB protocol state machine:

1. **IDLE**: No transaction active, waiting for commands
2. **SETUP**: PSEL asserted, transaction parameters set up
3. **ACCESS**: PENABLE asserted, waiting for PREADY from slave

### Command Processing Flow

```
Command Interface → Command FIFO → APB State Machine → APB Interface
                                      ↓
Response Interface ← Response FIFO ← APB Response Processing
```

### Key Features

- **Buffered Operation**: Command and response buffers prevent blocking
- **APB4 Compliance**: Full protocol support including PSTRB and PPROT
- **Error Handling**: Proper PSLVERR propagation and handling
- **Flow Control**: Ready/valid handshaking on all interfaces

### Protection Attributes (PPROT)

The module passes APB protection attributes through unmodified. Per the AMBA APB
specification each bit is independent:

| Bit | 0 | 1 |
|-----|---|---|
| PPROT[0] | Normal access | Privileged access |
| PPROT[1] | Secure access | Non-secure access |
| PPROT[2] | Data access | Instruction access |

Note the polarity of PPROT[1]: **0 means secure**, 1 means non-secure. The full
encoding follows from the per-bit table:

| PPROT[2:0] | Description |
|------------|-------------|
| 000 | Normal, Secure, Data |
| 001 | Privileged, Secure, Data |
| 010 | Normal, Non-secure, Data |
| 011 | Privileged, Non-secure, Data |
| 100 | Normal, Secure, Instruction |
| 101 | Privileged, Secure, Instruction |
| 110 | Normal, Non-secure, Instruction |
| 111 | Privileged, Non-secure, Instruction |

### Write Strobe Support

Fine-grained byte-level write control:

```systemverilog
// Example: Write only upper 16 bits of 32-bit register
cmd_pwdata <= {new_upper_data, 16'h0000};
cmd_pstrb  <= 4'b1100;  // Only upper 2 bytes
```

### Error Handling

Comprehensive error handling and reporting:

```systemverilog
always_ff @(posedge clk) begin
    if (rsp_valid && rsp_ready) begin
        if (rsp_pslverr) begin
            // Log error details
            error_count <= error_count + 1;
            error_addr  <= last_cmd_addr;
            error_type  <= last_cmd_write ? ERR_WRITE : ERR_READ;
        end
    end
end
```

## Timing Characteristics

### APB Transaction Timing

| Characteristic | Value | Description |
|----------------|-------|-------------|
| Setup Phase | 2 clock cycles cold, 1 back-to-back | PSEL asserts in IDLE and again through SETUP before PENABLE; ACCESS -> SETUP skips the IDLE cycle |
| Access Phase | ≥1 clock cycle | PENABLE assertion until PREADY |
| Total Latency | 3+ clock cycles cold, 2+ back-to-back | Minimum transaction time (a standalone transfer pays the extra IDLE-entry cycle) |
| FIFO Latency | 1 clock cycle | Command to APB delay |
| Response Latency | 1 clock cycle | APB to response delay |

### Performance Metrics

| Metric | Value | Conditions |
|--------|-------|------------|
| Maximum Frequency | 200-400 MHz | Technology dependent, not characterized in this repository |
| Command Buffering | 6 commands | With default `CMD_DEPTH=6` |
| Response Buffering | 6 responses | With default `RSP_DEPTH=6` |
| Outstanding APB transfers | 1 | APB is non-pipelined |

**On throughput:** APB is non-pipelined — the FSM issues one transfer at a time
and cannot start the next until `PREADY` for the current one. Buffering lets the
command producer run ahead and lets responses drain lazily; it does not overlap
bus transfers. Peak throughput is therefore
`DATA_WIDTH / (transfer cycles × pclk period)`, with a minimum of two cycles
(SETUP + one ACCESS cycle) per transfer against a zero-wait-state slave —
back-to-back only; a cold (standalone) transfer takes THREE cycles, paying an
extra PSEL cycle on the IDLE -> SETUP entry.

## Waveforms

The following timing diagrams show comprehensive APB master behavior across 6 scenarios.

**Known diagram defect:** the WaveDrom generator stamps a fixed header string,
`APB READ Transaction`, onto every scenario image regardless of direction. The
signal traces themselves are correct — read `PWRITE` in the trace, not the
header, to determine transaction direction.

### Scenario 1: Basic Write Transaction

Shows APB write with command FIFO and response handling:

![APB Write](../../assets/WAVES/apb4_master/apb_write_sequence_001.png)

**WaveJSON:** [apb_write_sequence_001.json](../../assets/WAVES/apb4_master/apb_write_sequence_001.json)

**Key Observations:**
- Command accepted into CMD FIFO
- APB SETUP phase (PSEL=1)
- APB ACCESS phase (PENABLE=1)
- Response captured in RSP FIFO

### Scenario 2: Basic Read Transaction

![APB Read](../../assets/WAVES/apb4_master/apb_read_sequence_001.png)

**WaveJSON:** [apb_read_sequence_001.json](../../assets/WAVES/apb4_master/apb_read_sequence_001.json)

**Key Observations:**
- Read command with PWRITE=0
- APB protocol phases
- Read data returned via response interface

### Scenario 3: Back-to-Back Writes

![B2B Writes](../../assets/WAVES/apb4_master/apb_back_to_back_writes_001.png)

**WaveJSON:** [apb_back_to_back_writes_001.json](../../assets/WAVES/apb4_master/apb_back_to_back_writes_001.json)

**Key Observations:**
- Multiple commands queued in CMD FIFO
- Sequential APB transactions
- Pipelined command/response flow

### Scenario 4: Back-to-Back Reads

![B2B Reads](../../assets/WAVES/apb4_master/apb_back_to_back_reads_001.png)

**WaveJSON:** [apb_back_to_back_reads_001.json](../../assets/WAVES/apb4_master/apb_back_to_back_reads_001.json)

**Key Observations:**
- Multiple read commands queued
- Response FIFO accumulates read data
- Burst read performance

### Scenario 5: Write-to-Read Transition

![Write-to-Read](../../assets/WAVES/apb4_master/apb_write_to_read_001.png)

**WaveJSON:** [apb_write_to_read_001.json](../../assets/WAVES/apb4_master/apb_write_to_read_001.json)

**Key Observations:**
- Transition between write and read operations
- No dead cycles between transaction types

### Scenario 6: Read-to-Write Transition

![Read-to-Write](../../assets/WAVES/apb4_master/apb_read_to_write_001.png)

**WaveJSON:** [apb_read_to_write_001.json](../../assets/WAVES/apb4_master/apb_read_to_write_001.json)

**Key Observations:**
- Seamless transition from read to write
- Protocol state machine efficiency

---

## Usage Examples


Every parameter and port below is read from the module declaration.

```systemverilog
apb4_master #(
    .ADDR_WIDTH            (32),
    .DATA_WIDTH            (32),
    .PROT_WIDTH            (3),
    .CMD_DEPTH             (6),
    .RSP_DEPTH             (6)
) u_apb4_master (
    .pclk                  (pclk),
    .presetn               (presetn),
    .m_apb_PSEL            (m_apb_PSEL),
    .m_apb_PENABLE         (m_apb_PENABLE),
    .m_apb_PADDR           (m_apb_PADDR),
    .m_apb_PWRITE          (m_apb_PWRITE),
    .m_apb_PWDATA          (m_apb_PWDATA),
    .m_apb_PSTRB           (m_apb_PSTRB),
    .m_apb_PPROT           (m_apb_PPROT),
    .m_apb_PRDATA          (m_apb_PRDATA),
    .m_apb_PSLVERR         (m_apb_PSLVERR),
    .m_apb_PREADY          (m_apb_PREADY),
    .cmd_valid             (cmd_valid),
    .cmd_ready             (cmd_ready),
    .cmd_pwrite            (cmd_pwrite),
    .cmd_paddr             (cmd_paddr),
    .cmd_pwdata            (cmd_pwdata),
    .cmd_pstrb             (cmd_pstrb),
    .cmd_pprot             (cmd_pprot),
    .rsp_valid             (rsp_valid),
    .rsp_ready             (rsp_ready),
    .rsp_prdata            (rsp_prdata),
    .rsp_pslverr           (rsp_pslverr)
);
```

## Design Notes

### FIFO Depth Selection

Depths are entry counts and must be one of 2..8 inclusive. Because APB is
non-pipelined, deeper buffers do not increase bus throughput — they only let the
command producer run further ahead of the bus and absorb bursty response
draining.

| Application | CMD_DEPTH | RSP_DEPTH | Rationale |
|-------------|-----------|-----------|-----------|
| CPU Access | 2 | 2 | Low latency, one access at a time |
| DMA / block transfer | 6 | 6 | Producer runs ahead of the bus |
| Bridged (AXI4-to-APB) | 8 | 8 | Upstream pipelines commands well ahead of responses |

### Clock Gating

For power-sensitive applications, use `apb4_master_cg`. It wraps `apb4_master` in
`amba_clock_gate_ctrl` and adds runtime configuration inputs rather than
compile-time enables:

```systemverilog
apb4_master_cg #(
    .ADDR_WIDTH          (32),
    .DATA_WIDTH          (32),
    .CG_IDLE_COUNT_WIDTH (4)   // width of the idle countdown
) u_apb4_master_cg (
    .pclk              (apb_clk),
    .presetn           (apb_resetn),

    // Clock gating control (runtime inputs, not parameters)
    .cfg_cg_enable     (cg_enable),      // 1 = allow gating
    .cfg_cg_idle_count (4'd8),           // idle cycles before gating

    // ... all other ports identical to apb4_master ...

    // Status
    .cg_gating  (apb_cg_active)   // 1 while the clock is gated
);
```

See [apb4_master_cg.md](apb4_master_cg.md) for the full interface.

### Synthesis Considerations

**Area:**
- Reduce FIFO depths for area-constrained designs
- Use synchronous reset for smaller area
- Consider shared resources for multiple APB masters

**Timing:**
- Register all outputs for timing closure
- Use appropriate FIFO depths to break critical paths
- Consider skid buffers for high-frequency operation

**Power:**
- Use clock gating variant when available
- Implement power gating for inactive masters
- Use appropriate FIFO depths to minimize switching

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 645 |
| Combinational cells | 5241 |
| Area excluding SRAMs | 659.39 um^2 (sequential 235.10, combinational 424.29) |
| Memories built from flops | 4x66 (4R5W, async read), 4x144 (4R5W, async read) |

: apb4_master ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **apb4_master_cg**: Clock-gated version for power optimization
- **apb4_master_stub**: Packed-interface variant wrapping this module, adds first/last framing
- **apb4_slave**: APB slave implementation
- **apb5_master**: APB5 equivalent with `PWAKEUP`, `P*USER` and optional parity
- **apbx_xbar_1to4 / apbx_xbar_2to4**: Generated APB crossbars for multi-slave systems
- **apb4_monitor**: APB protocol monitor and analyzer

## Testing

### Protocol Compliance
- Verify APB setup and access phases
- Check PSEL and PENABLE timing
- Validate PREADY handling and wait states

### Interface Verification
- Test command/response FIFO overflow/underflow
- Verify backpressure handling
- Check error propagation and handling

### Performance Verification
- Measure sustained throughput
- Verify FIFO efficiency
- Check latency under various loads

## References

- Arm. *AMBA APB Protocol Specification*, Version 2.0, ARM IHI 0024C, Apr. 2010. [developer.arm.com/documentation/ihi0024/c](https://developer.arm.com/documentation/ihi0024/c/) — ch. 4 "Operating States" (the IDLE, SETUP, ACCESS sequence this Requester drives) and ch. 3 "Transfers" (§3.1 write and §3.3 read transfers with `PREADY` wait states, §3.2 `PSTRB`, §3.4 `PSLVERR`, §3.5 `PPROT`). Citation only.
- Carloni, L.P., McMillan, K.L., Sangiovanni-Vincentelli, A.L. "Theory of Latency-Insensitive Design." *IEEE Trans. Computer-Aided Design of Integrated Circuits and Systems*, 20(9), Sept. 2001. DOI: [10.1109/43.945302](https://doi.org/10.1109/43.945302) — the valid/ready channel discipline behind the `gaxi_skid_buffer` queues: a buffered stage may stall or add latency without changing what the endpoints compute.
- Maaref, M. *Architecting and Building High-Speed SoCs*, Packt, 2022, ch. 3 "Basic and Advanced On-Chip Busses and Interconnects", section "ARM AMBA interconnect protocols suite" (APB bus protocol overview) — textbook treatment (secondary source).
- Chipressian. *Crack the Hardware Interview - from RTL Designers' Perspective*, Part 2 ch. 2 "Handshake Protocols" (valid-ready protocol and valid-ready slices) — textbook treatment of the skid buffer (secondary source).
- Indexed in `rtl/amba/references/README.md` (local PDF: `LatencyInsensitiveDesign__Carloni2001.pdf`)

---

## Navigation

- **[← Back to rtl-amba Index](../index.md)**
- **[← Back to Main Documentation Index](../../index.md)**
