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

# wb4_master

## Overview

`wb4_master` turns a command stream into Wishbone B4 **pipelined** bus
cycles and returns every termination as a response. It is the Wishbone
counterpart of `apb4_master`: the same `cmd_*`/`rsp_*` valid/ready queues
on the FUB side, each a `gaxi_skid_buffer`. There is no state machine in
here. `STB` follows the head of the command queue, the slave accepts a
request on `STB && !STALL`, and every `ACK`, `ERR` or `RTY` is enqueued as
it arrives. Terminations arrive in issue order — a B4 rule — so nothing is
tagged.

**Protocol scope:** B4 pipelined. `RTY` is reported in `rsp_status`; the
master never retries on its own. `CTI`/`BTE` burst hints are carried when
`USE_BURST_HINTS = 1` and tied to CLASSIC/LINEAR otherwise; no `LOCK` or
tag signals.

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| ADDR_WIDTH | int | 32 | Wishbone address width |
| DATA_WIDTH | int | 32 | Wishbone data width (port size) |
| CMD_DEPTH | int | 4 | Command queue depth in **entries**, 2..8 |
| RSP_DEPTH | int | 4 | Response queue depth in **entries**, 2..8; also the maximum transfers in flight |
| CLASSIC | int | 0 | 0 = B4 pipelined; 1 = B4 standard ("classic") mode, see the [family README](README.md). Match the peer: the modes do not mix |
| USE_BURST_HINTS | int | 0 | 0 = `CTI`/`BTE` are driven CLASSIC/LINEAR and `cmd_cti`/`cmd_bte` are ignored; 1 = the FUB's hints ride with their transfer onto the bus |
| SEL_WIDTH | int | DATA_WIDTH/8 | Byte-select width (derived) |

**RSP_DEPTH is the outstanding limit.** Wishbone gives a master no way to
refuse a termination, so a request is only put on the bus when its response
slot is already reserved. `RSP_DEPTH` therefore bounds both the queue and
the pipeline depth; 4 sustains one transfer per clock against a slave with
up to four clocks of termination latency.

## Ports

The full declaration, straight from the RTL:

```systemverilog
module wb4_master
    import wb4_pkg::*;
#(
    parameter int ADDR_WIDTH = 32,
    parameter int DATA_WIDTH = 32,
    parameter int CMD_DEPTH  = 4,
    parameter int RSP_DEPTH  = 4,
    parameter int CLASSIC    = 0,
    // Registered-feedback burst hints (B4 ch.4). 0 = the hint ports read
    // CLASSIC/LINEAR and cmd_cti/cmd_bte are ignored.
    parameter int USE_BURST_HINTS = 0,
    parameter int SEL_WIDTH  = DATA_WIDTH / 8,
    // Short Parameters
    parameter int AW  = ADDR_WIDTH,
    parameter int DW  = DATA_WIDTH,
    parameter int SW  = SEL_WIDTH,
    parameter int STW = WB4_STATUS_WIDTH,
    parameter int CTW = WB4_CTI_WIDTH,
    parameter int BTW = WB4_BTE_WIDTH,
    // command packet: {we, adr, dat, sel} plus the hints when carried
    parameter int CPW = 1 + AW + DW + SW + ((USE_BURST_HINTS != 0) ? CTW + BTW : 0),
    parameter int RPW = STW + DW            // response packet: {status, dat}
) (
    input  logic              clk,
    input  logic              aresetn,

    // Wishbone B4 pipelined master
    output logic              m_wb_CYC,
    output logic              m_wb_STB,
    output logic              m_wb_WE,
    output logic [AW-1:0]     m_wb_ADR,
    output logic [DW-1:0]     m_wb_DAT_W,
    output logic [SW-1:0]     m_wb_SEL,
    output logic [CTW-1:0]    m_wb_CTI,      // burst hint; CLASSIC when USE_BURST_HINTS=0
    output logic [BTW-1:0]    m_wb_BTE,      // burst type; LINEAR when USE_BURST_HINTS=0
    input  logic              m_wb_STALL,
    input  logic              m_wb_ACK,
    input  logic              m_wb_ERR,
    input  logic              m_wb_RTY,
    input  logic [DW-1:0]     m_wb_DAT_R,

    // Command queue (FUB -> bus)
    input  logic              cmd_valid,
    output logic              cmd_ready,
    input  logic              cmd_we,
    input  logic [AW-1:0]     cmd_adr,
    input  logic [DW-1:0]     cmd_dat,
    input  logic [SW-1:0]     cmd_sel,
    input  logic [CTW-1:0]    cmd_cti,       // ignored when USE_BURST_HINTS=0
    input  logic [BTW-1:0]    cmd_bte,       // ignored when USE_BURST_HINTS=0

    // Response queue (bus -> FUB)
    output logic              rsp_valid,
    input  logic              rsp_ready,
    output logic [STW-1:0]    rsp_status,
    output logic [DW-1:0]     rsp_dat
);
```

### Clock and Reset

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| clk | 1 | Input | Bus clock |
| aresetn | 1 | Input | Active-low asynchronous reset (invert Wishbone `RST_I` at the boundary) |

### Wishbone Master Interface

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| m_wb_CYC | 1 | Output | Cycle: high from the first `STB` until the last outstanding transfer terminates |
| m_wb_STB | 1 | Output | Strobe: a request is presented |
| m_wb_WE | 1 | Output | Write enable |
| m_wb_ADR | ADDR_WIDTH | Output | Address |
| m_wb_DAT_W | DATA_WIDTH | Output | Write data (`DAT_O` in the specification) |
| m_wb_SEL | SEL_WIDTH | Output | Byte select, reads and writes |
| m_wb_CTI | 3 | Output | Burst hint, cycle type; CLASSIC unless `USE_BURST_HINTS=1` |
| m_wb_BTE | 2 | Output | Burst hint, burst type; LINEAR unless `USE_BURST_HINTS=1` |
| m_wb_STALL | 1 | Input | Slave cannot accept this clock; the request is held |
| m_wb_ACK | 1 | Input | Normal termination |
| m_wb_ERR | 1 | Input | Error termination |
| m_wb_RTY | 1 | Input | Retry termination |
| m_wb_DAT_R | DATA_WIDTH | Input | Read data (`DAT_I`) |

### Command Interface

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| cmd_valid | 1 | Input | Command valid |
| cmd_ready | 1 | Output | Command queue has room |
| cmd_we | 1 | Input | Write (1) or read (0) |
| cmd_adr | ADDR_WIDTH | Input | Address |
| cmd_dat | DATA_WIDTH | Input | Write data |
| cmd_sel | SEL_WIDTH | Input | Byte select |
| cmd_cti | 3 | Input | Burst hint for this transfer; ignored unless `USE_BURST_HINTS=1` |
| cmd_bte | 2 | Input | Burst type for this transfer; ignored unless `USE_BURST_HINTS=1` |

### Response Interface

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| rsp_valid | 1 | Output | Response valid |
| rsp_ready | 1 | Input | FUB takes the response |
| rsp_status | 2 | Output | `WB4_RSP_ACK` (0), `WB4_RSP_ERR` (1), `WB4_RSP_RTY` (2) |
| rsp_dat | DATA_WIDTH | Output | Read data (undefined for writes, ERR and RTY) |

## Functional Description

### Block diagram

![wb4_master block diagram](../../assets/rtl-amba/graphviz/wb4_master.png)

Commands drop down the left lane: the FUB's command port feeds the command skid buffer, and the issue-credit logic puts the head on the bus as CYC/STB with its address, data and select. Terminations climb the right lane: ACK, ERR or RTY with DAT_R is pushed into the response skid and handed back on the response port. There is no FSM. Two counters gate issue (`r_reserved < RSP_DEPTH`), so a response slot is reserved before a transfer reaches the bus; Wishbone gives a master no way to refuse a termination. `CLASSIC` selects B4 standard mode, where STB is held until the termination and STALL is ignored.

Two counters and three wires do the work an APB master needs an FSM for:

```
issue    = cmd head valid && r_reserved < RSP_DEPTH
STB      = issue
CYC      = issue || r_inflight != 0
accept   = STB && !STALL          -> pop command, r_inflight++, r_reserved++
term     = CYC && (ACK|ERR|RTY)   -> push {status, DAT_R}, r_inflight--
rsp pop  = rsp_valid && rsp_ready -> r_reserved--
```

`r_inflight` counts transfers the slave has accepted but not terminated;
`r_reserved` counts everything issued that the FUB has not yet taken off
the response queue — which is exactly what can occupy that queue in the
worst case. Reserving at issue, rather than reading the queue's count
back, avoids the "count is stale by one" reasoning the APB master's
back-to-back path needs.

**Classic mode** (`CLASSIC=1`): the command retires with its termination
(`accept = term`), so nothing is in flight between clocks; `CYC` follows
`STB`; `STALL` is ignored. The credit gate still guarantees the push at
termination has room, since `r_reserved` then counts only queued responses.

`ERR` and `RTY` are mutually exclusive in the specification. If a slave
asserts both, `ERR` wins — a broken slave reads as an error rather than a
retry.

## Timing

| Path | Clocks |
|---|---|
| `cmd_valid` accepted to `STB` | 1 (command skid) |
| `ACK`/`ERR`/`RTY` to `rsp_valid` | 1 (response skid) |
| Sustained throughput | one request and one termination per clock |

A stalled request is held unchanged until accepted: the command skid's
head does not move until `STB && !STALL`.

## Usage Example

```systemverilog
wb4_master #(
    .ADDR_WIDTH (32),
    .DATA_WIDTH (32),
    .CMD_DEPTH  (4),
    .RSP_DEPTH  (4)
) u_wb_master (
    .clk        (clk),
    .aresetn    (aresetn),
    .m_wb_CYC   (wb_cyc),   .m_wb_STB   (wb_stb),
    .m_wb_WE    (wb_we),    .m_wb_ADR   (wb_adr),
    .m_wb_DAT_W (wb_dat_o), .m_wb_SEL   (wb_sel),
    .m_wb_STALL (wb_stall), .m_wb_ACK   (wb_ack),
    .m_wb_ERR   (wb_err),   .m_wb_RTY   (wb_rty),
    .m_wb_DAT_R (wb_dat_i),
    .cmd_valid  (cmd_valid), .cmd_ready (cmd_ready),
    .cmd_we     (cmd_we),    .cmd_adr   (cmd_adr),
    .cmd_dat    (cmd_dat),   .cmd_sel   (cmd_sel),
    .rsp_valid  (rsp_valid), .rsp_ready (rsp_ready),
    .rsp_status (rsp_status),.rsp_dat   (rsp_dat)
);
```

## Design Notes

- A termination that arrives with nothing in flight is a slave protocol
  violation. It is still enqueued (the FUB sees it) and reported in
  simulation.
- **Burst hints are carried, never acted on.** `CTI` and `BTE` are
  advisory in B4: the master puts the FUB's hint on the wires with the
  transfer it belongs to and changes nothing else. They ride inside the
  command queue, so a hint cannot slip onto a neighbouring transfer when
  the queue delays one. With `USE_BURST_HINTS = 0` the ports still exist
  and the bus reads CLASSIC/LINEAR, which is a legal non-burst Wishbone
  cycle.
- Under `ifdef FORMAL` the block asserts: `STB` implies `CYC`; `CYC`
  covers every in-flight transfer; a stalled request is held stable; the
  credit invariant `r_reserved <= RSP_DEPTH`; and that every termination
  found queue space.

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 430 |
| Combinational cells | 3314 |
| Area excluding SRAMs | 432.19 um^2 (sequential 156.74, combinational 275.46) |
| Memories built from flops | 2x68 (2R3W, async read), 2x138 (2R3W, async read) |

: wb4_master ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- [wb4_slave](wb4_slave.md) — the mirror image
- [apb4_master](../apb4/apb4_master.md) — the same FUB-side contract over
  APB
- [gaxi_skid_buffer](../gaxi/gaxi_skid_buffer.md) — both queues

## Testing

`val/amba/test_wb4_master.py` drives the block alone against the
framework's Wishbone BFMs (`CocoTBFramework.components.wb4`), with the GAXI
BFMs on the queues; `val/amba/test_wb4_master_slave_loop.py` runs it back
to back with its counterpart. See the [family README](README.md). Formal:
`formal/amba/wb4_master/`.

## References

- Herveille, R. (ed.). *Wishbone B4: WISHBONE System-on-Chip (SoC) Interconnection Architecture for Portable IP Cores*. OpenCores, 2010 — ch. 3 "WISHBONE Classic Bus Cycles" (§3.1.3 handshaking protocol, §3.1.5 `ACK`/`ERR`/`RTY` termination, §3.2.2 and §3.2.4 classic pipelined single read and write with `STALL`), ch. 4 "WISHBONE Registered Feedback Bus Cycles" (`CTI`/`BTE`, §4.3), ch. 5 "Interfacing standard and pipelined peripherals".
- Carloni, L.P., McMillan, K.L., Sangiovanni-Vincentelli, A.L. "Theory of Latency-Insensitive Design." *IEEE Trans. Computer-Aided Design of Integrated Circuits and Systems*, 20(9), Sept. 2001. DOI: [10.1109/43.945302](https://doi.org/10.1109/43.945302) — the valid/ready channel discipline behind the `gaxi_skid_buffer` queues: a buffered stage may stall or add latency without changing what the endpoints compute.
- Dally, W.J., Towles, B. *Principles and Practices of Interconnection Networks*, Morgan Kaufmann, 2004, ch. 22 "Buses", §22.1 "Bus Basics" and §22.2 "Bus Arbitration" — textbook treatment of the shared-bus model (secondary source).
- Chipressian. *Crack the Hardware Interview - from RTL Designers' Perspective*, Part 2 ch. 2 "Handshake Protocols" (valid-ready protocol and valid-ready slices) — textbook treatment of the skid buffer (secondary source).
- Indexed in `rtl/amba/references/README.md` (local PDF: `WishboneB4Spec__OpenCores2010.pdf`, `LatencyInsensitiveDesign__Carloni2001.pdf`)
