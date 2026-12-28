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

# APB5 Master Stub

**Module:** `apb5_master_stub.sv`
**Location:** `rtl/amba/apb5/`
**Status:** Production Ready

---

## Overview

The APB5 Master Stub provides a simplified packed-data interface for driving APB5 transactions. It wraps the full `apb5_master` module with packet-based command/response interfaces, making it ideal for testbenches and integration scenarios where a simpler interface is preferred.

### Key Features

- Packed command/response packet interface
- Wraps fully-tested `apb5_master` internally
- All APB5 extensions (PAUSER, PWUSER, PRUSER, PBUSER)
- PWAKEUP Requester wake-up output (IHI 0024E §3.7.2)
- Optional IHI 0024E ch. 5 interface parity (`*CHK` signals, odd parity)
- First/last markers for transaction tracking

---

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| CMD_DEPTH | int | 6 | Command skid-buffer depth in entries; 2..8 inclusive (any integer) |
| RSP_DEPTH | int | 6 | Response skid-buffer depth in entries; 2..8 inclusive (any integer) |
| ADDR_WIDTH | int | 32 | APB address bus width |
| DATA_WIDTH | int | 32 | APB data bus width |
| PROT_WIDTH | int | 3 | Protection signal width |
| AUSER_WIDTH | int | 4 | Address user signal width |
| WUSER_WIDTH | int | 4 | Write user signal width |
| RUSER_WIDTH | int | 4 | Read user signal width |
| BUSER_WIDTH | int | 4 | Response user signal width |
| ENABLE_PARITY | bit | 0 | Enable parity signals |
| STRB_WIDTH | int | DATA_WIDTH/8 | Write strobe width |
| CMD_PACKET_WIDTH | int | (calculated) | Total command packet width |
| RESP_PACKET_WIDTH | int | (calculated) | Total response packet width |

`CMD_PACKET_WIDTH` and `RESP_PACKET_WIDTH` are computed from the width
parameters and must not be overridden:

```
CMD_PACKET_WIDTH  = ADDR_WIDTH + DATA_WIDTH + STRB_WIDTH + PROT_WIDTH
                  + AUSER_WIDTH + WUSER_WIDTH + 1 + 1 + 1
                    // the three single bits are pwrite, first, last

RESP_PACKET_WIDTH = DATA_WIDTH + RUSER_WIDTH + BUSER_WIDTH + 1 + 1 + 1
                    // the three single bits are pslverr, first, last
```

With all defaults (32-bit address and data, 4-bit strobe, 3-bit protection,
4-bit user fields) this gives `CMD_PACKET_WIDTH = 82` and
`RESP_PACKET_WIDTH = 43`. (Before issue #102 item 7 the packet also carried
a `pwakeup` bit captured from a slave-driven PWAKEUP; PWAKEUP is now a
master output, so that bit is gone and the packet is one bit narrower.)

### Derived Parameters (do not override)

These are declared as `parameter` so the elaborator can compute them, not so callers can set them. Each defaults to an expression over the parameters above; overriding one desynchronises it from its source and the design fails to elaborate or silently mis-sizes a bus. Set the parameters they are derived FROM and leave these alone.

| Derived parameter | Default expression |
|---|---|
| `PW` | `PROT_WIDTH` |
| `CPW` | `CMD_PACKET_WIDTH` |
| `RPW` | `RESP_PACKET_WIDTH` |

---

## Ports

### Clock and Reset

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| pclk | 1 | Input | APB clock |
| presetn | 1 | Input | APB reset (active low) |

### APB5 Master Interface

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| m_apb_PSEL | 1 | Output | APB select signal |
| m_apb_PENABLE | 1 | Output | APB enable signal |
| m_apb_PADDR | ADDR_WIDTH | Output | APB address |
| m_apb_PWRITE | 1 | Output | Write/read indicator |
| m_apb_PWDATA | DATA_WIDTH | Output | Write data |
| m_apb_PSTRB | STRB_WIDTH | Output | Write byte strobes |
| m_apb_PPROT | PROT_WIDTH | Output | Protection attributes |
| m_apb_PAUSER | AUSER_WIDTH | Output | User request attributes |
| m_apb_PWUSER | WUSER_WIDTH | Output | User write attributes |
| m_apb_PRDATA | DATA_WIDTH | Input | Read data from slave |
| m_apb_PSLVERR | 1 | Input | Slave error response |
| m_apb_PREADY | 1 | Input | Slave ready |
| m_apb_PWAKEUP | 1 | Output | Requester wake-up (IHI 0024E §3.7.2) |
| m_apb_PRUSER | RUSER_WIDTH | Input | User read attributes |
| m_apb_PBUSER | BUSER_WIDTH | Input | User response attributes |

### Parity Signals (Optional)

Present unconditionally; meaningful only when `ENABLE_PARITY=1`. Semantics are
identical to [apb5_master](apb5_master.md#parity-implementation).

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| m_apb_PADDRCHK | ceil(ADDR_WIDTH/8) | Output | Odd parity over PADDR, one bit per 8 bits |
| m_apb_PCTRLCHK | 1 | Output | Odd parity over PPROT and PWRITE (PNSE not carried) |
| m_apb_PSELCHK | 1 | Output | Odd parity over PSEL (the spec's PSELxCHK) |
| m_apb_PENABLECHK | 1 | Output | Odd parity over PENABLE |
| m_apb_PWDATACHK | DATA_WIDTH/8 | Output | Odd parity over PWDATA, one bit per byte lane |
| m_apb_PSTRBCHK | 1 | Output | Odd parity over all of PSTRB |
| m_apb_PAUSERCHK | ceil(AUSER_WIDTH/8) | Output | Odd parity over PAUSER, one bit per 8 bits |
| m_apb_PWUSERCHK | ceil(WUSER_WIDTH/8) | Output | Odd parity over PWUSER, one bit per 8 bits |
| m_apb_PRDATACHK | DATA_WIDTH/8 | Input | Odd parity over PRDATA, one bit per byte lane |
| m_apb_PREADYCHK | 1 | Input | Odd parity over PREADY |
| m_apb_PSLVERRCHK | 1 | Input | Odd parity over PSLVERR |
| m_apb_PWAKEUPCHK | 1 | Output | Odd parity over PWAKEUP |
| m_apb_PRUSERCHK | ceil(RUSER_WIDTH/8) | Input | Odd parity over PRUSER, one bit per 8 bits |
| m_apb_PBUSERCHK | ceil(BUSER_WIDTH/8) | Input | Odd parity over PBUSER, one bit per 8 bits |

### Command Packet Interface

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| cmd_valid | 1 | Input | Command packet valid |
| cmd_ready | 1 | Output | Ready to accept command |
| cmd_data | CMD_PACKET_WIDTH | Input | Packed command data |

### Response Packet Interface

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| rsp_valid | 1 | Output | Response packet valid |
| rsp_ready | 1 | Input | Ready to accept response |
| rsp_data | RESP_PACKET_WIDTH | Output | Packed response data |

### Status Outputs

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| parity_error_rdata | 1 | Output | PRDATACHK or PRUSERCHK mismatch on a read completion |
| parity_error_ctrl | 1 | Output | PREADYCHK, PSLVERRCHK or PBUSERCHK mismatch |

---

## Functional Description

### Block diagram

![apb5_master_stub block diagram](../../assets/rtl-amba/graphviz/apb5_master_stub.png)

A packed-port wrapper around `apb5_master` (one box; see its diagram). Unpack
sends the APB fields to the core; Pack builds `rsp_data` from the core's response
and `{last, first}`. `{last, first}` do not come from the live `cmd_data`: a
framing side FIFO (`gaxi_fifo_sync`, `u_first_last_fifo`) pushes them on every
command handshake and pops them on every response handshake, so each response
carries the framing of the command that produced it even when later commands
are already accepted. Its depth, `CMD_DEPTH + RSP_DEPTH + 2`, is the true
outstanding bound (command skid, the transfer in flight, response skid), so it
never overflows. This is the `apb4_master_stub` fix (TASK-067), ported for
issue #111; `test_apb5_master_stub_framing` pins it.

### Packet Formats

#### Command Packet Structure

```mermaid
flowchart LR
    subgraph CMD["Command Packet (MSB to LSB)"]
        last["last<br/>(1b)"]
        first["first<br/>(1b)"]
        pwrite["pwrite<br/>(1b)"]
        pprot["pprot<br/>(3b)"]
        pstrb["pstrb<br/>(SW)"]
        paddr["paddr<br/>(AW)"]
        pwdata["pwdata<br/>(DW)"]
        pauser["pauser<br/>(AUW)"]
        pwuser["pwuser<br/>(WUW)"]
    end
```

**Bit Positions:**
```
cmd_data = {last, first, pwrite, pprot, pstrb, paddr, pwdata, pauser, pwuser}
```

#### Response Packet Structure

```mermaid
flowchart LR
    subgraph RSP["Response Packet (MSB to LSB)"]
        last["last<br/>(1b)"]
        first["first<br/>(1b)"]
        pslverr["pslverr<br/>(1b)"]
        prdata["prdata<br/>(DW)"]
        pruser["pruser<br/>(RUW)"]
        pbuser["pbuser<br/>(BUW)"]
    end
```

**Bit Positions:**
```
rsp_data = {last, first, pslverr, prdata, pruser, pbuser}
```

### Transaction Flow

#### Write Transaction

```mermaid
sequenceDiagram
    participant TB as Testbench
    participant STUB as APB5 Master Stub
    participant APB as APB5 Bus

    TB->>STUB: cmd_valid, cmd_data (write)
    Note over STUB: Unpack command
    STUB->>APB: PSEL=1, PADDR, PWDATA
    STUB->>APB: PENABLE=1
    APB-->>STUB: PREADY=1
    Note over STUB: Pack response
    STUB-->>TB: rsp_valid, rsp_data
```

---

## Timing Characteristics

<!-- TODO: Add wavedrom timing diagram for stub transactions -->
> **Timing diagram pending.** The signals and sequence this scenario
> exercises:
>
> - pclk
> - cmd_valid, cmd_ready, cmd_data
> - APB signals (PSEL, PENABLE, PADDR, PWDATA, PREADY)
> - rsp_valid, rsp_ready, rsp_data
> - Packet-to-APB timing relationship

This module is **purely combinational** -- it contains no `always_ff` and no
latch, so it holds no state and adds no clock cycles. Its outputs settle a
propagation delay after its inputs, and it introduces no latency into a
pipeline that instantiates it.

Timing closure is therefore a question of the surrounding logic's slack, not of
this module's cycle count. No synthesis figures are quoted; none have been
measured.

---

## Usage Examples

```systemverilog
apb5_master_stub #(
    .CMD_DEPTH      (6),
    .RSP_DEPTH      (6),
    .ADDR_WIDTH     (32),
    .DATA_WIDTH     (32),
    .AUSER_WIDTH    (4),
    .WUSER_WIDTH    (4),
    .RUSER_WIDTH    (4),
    .BUSER_WIDTH    (4),
    .ENABLE_PARITY  (0)
) u_apb5_master_stub (
    .pclk           (apb_clk),
    .presetn        (apb_rst_n),

    // APB5 master interface
    .m_apb_PSEL     (m_apb_psel),
    .m_apb_PENABLE  (m_apb_penable),
    .m_apb_PADDR    (m_apb_paddr),
    .m_apb_PWRITE   (m_apb_pwrite),
    .m_apb_PWDATA   (m_apb_pwdata),
    .m_apb_PSTRB    (m_apb_pstrb),
    .m_apb_PPROT    (m_apb_pprot),
    .m_apb_PAUSER   (m_apb_pauser),
    .m_apb_PWUSER   (m_apb_pwuser),
    .m_apb_PRDATA   (m_apb_prdata),
    .m_apb_PSLVERR  (m_apb_pslverr),
    .m_apb_PREADY   (m_apb_pready),
    .m_apb_PWAKEUP  (m_apb_pwakeup),   // output: Requester wake-up
    .m_apb_PRUSER   (m_apb_pruser),
    .m_apb_PBUSER   (m_apb_pbuser),

    // Packed command interface
    .cmd_valid      (tb_cmd_valid),
    .cmd_ready      (tb_cmd_ready),
    .cmd_data       (tb_cmd_data),

    // Packed response interface
    .rsp_valid      (tb_rsp_valid),
    .rsp_ready      (tb_rsp_ready),
    .rsp_data       (tb_rsp_data),

    // Status
    .parity_error_rdata (),
    .parity_error_ctrl  ()
);

// Build command packet.
// Field widths follow the module parameters; the literals below assume the
// defaults, giving CMD_PACKET_WIDTH = 82.
assign tb_cmd_data = {
    1'b1,           // last     (1 bit)
    1'b1,           // first    (1 bit)
    1'b1,           // pwrite   (1 bit, write transaction)
    3'b000,         // pprot    (PROT_WIDTH  = 3)
    4'hF,           // pstrb    (STRB_WIDTH  = 4, all bytes)
    32'h1000_0000,  // paddr    (ADDR_WIDTH  = 32)
    32'hDEAD_BEEF,  // pwdata   (DATA_WIDTH  = 32)
    4'h0,           // pauser   (AUSER_WIDTH = 4)
    4'h0            // pwuser   (WUSER_WIDTH = 4)
};
```

For a parameterized testbench, build the packet from the parameters rather than
from literals so it tracks any width change:

```systemverilog
assign tb_cmd_data = {
    cmd_last, cmd_first, cmd_pwrite,
    cmd_pprot[PROT_WIDTH-1:0],
    cmd_pstrb[STRB_WIDTH-1:0],
    cmd_paddr[ADDR_WIDTH-1:0],
    cmd_pwdata[DATA_WIDTH-1:0],
    cmd_pauser[AUSER_WIDTH-1:0],
    cmd_pwuser[WUSER_WIDTH-1:0]
};
```

---

## Design Notes

### First/Last Markers

The first/last bits in packets enable:
- Transaction boundary detection
- Burst transaction support
- Testbench synchronization

### Internal Architecture

The stub instantiates the full `apb5_master` internally:
- All protocol handling done by proven `apb5_master`
- Stub only handles packet packing/unpacking
- Maintains full APB5 compliance

---

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 782 |
| Combinational cells | 6416 |
| Area excluding SRAMs | 831.47 um^2 (sequential 285.04, combinational 546.43) |
| Memories built from flops | 14x2 (1R1W, async read), 4x82 (4R5W, async read), 8x80 (9R10W, async read) |

: apb5_master_stub ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **[APB5 Master](apb5_master.md)** - Core master module (wrapped by stub)
- **[APB5 Slave Stub](apb5_slave_stub.md)** - Corresponding slave stub

---

## Testing

`val/amba/test_apb5_master_stub.py` exercises this module. It collects 3 parameter cases at the default `REG_LEVEL`.

```bash
source env_python
pytest val/amba/test_apb5_master_stub.py -v
```

## References

- Arm. *AMBA APB Protocol Specification*, ARM IHI 0024E, Feb. 2023 (APB5 first published in Issue D, Apr. 2021). [developer.arm.com/documentation/ihi0024/e](https://developer.arm.com/documentation/ihi0024/e/) -- ch. 3 "Transfers", ch. 4 "Operating States", §3.7 "Wake-up signaling" and §3.8 "User signaling": the protocol of the wrapped APB5 block. Citation only.
- Carloni, L.P., McMillan, K.L., Sangiovanni-Vincentelli, A.L. "Theory of Latency-Insensitive Design." *IEEE Trans. Computer-Aided Design of Integrated Circuits and Systems*, 20(9), Sept. 2001. DOI: [10.1109/43.945302](https://doi.org/10.1109/43.945302) -- the valid/ready channel discipline behind the `gaxi_skid_buffer` queues: a buffered stage may stall or add latency without changing what the endpoints compute.
- Indexed in `rtl/amba/references/README.md` (local PDF: `LatencyInsensitiveDesign__Carloni2001.pdf`)

---

## Navigation

- **[← Back to APB5 Index](README.md)**
- **[← Back to rtl-amba Index](../index.md)**
- **[← Back to Main Documentation Index](../../index.md)**
