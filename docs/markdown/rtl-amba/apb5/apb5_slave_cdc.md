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

# APB5 Slave CDC

**Module:** `apb5_slave_cdc.sv`
**Location:** `rtl/amba/apb5/`
**Status:** Production Ready

---

## Overview

The APB5 Slave CDC module provides clock domain crossing between an APB5 bus clock domain and a backend clock domain: full APB5 slave on the `pclk` side, a command/response backend interface on the `aclk` side, and transactions carried safely across the asynchronous boundary in between.

### Key Features

- Full APB5 protocol support with CDC
- Asynchronous FIFO-based clock domain crossing (Gray pointers by default;
  Johnson available via `USE_JOHNSON`, and opt-in by design)
- All APB5 user signals (PAUSER, PWUSER, PRUSER, PBUSER)
- PWAKEUP is a `pclk`-domain input from the Requester (IHI 0024E §3.7.2)
- Single `DEPTH` parameter sizes both directions
- Metastability protection with 2-flop pointer synchronizers

---

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `ADDR_WIDTH` | int | 32 | APB address bus width |
| `DATA_WIDTH` | int | 32 | APB data bus width |
| `STRB_WIDTH` | int | DATA_WIDTH/8 | Write strobe width (calculated) |
| `PROT_WIDTH` | int | 3 | Protection signal width |
| `AUSER_WIDTH` | int | 4 | Address user signal width |
| `WUSER_WIDTH` | int | 4 | Write user signal width |
| `RUSER_WIDTH` | int | 4 | Read user signal width |
| `BUSER_WIDTH` | int | 4 | Response user signal width |
| `DEPTH` | int | 2 | Skid-buffer depth of the wrapped `apb5_slave`; 2..8 inclusive (any integer) |
| `USE_JOHNSON` | int | 0 (Gray) | CDC-FIFO pointer encoding: `0` Gray, `1` Johnson, `-1` auto-select. See below. |
| `ENABLE_PARITY` | bit | 0 | Enable parity generation and checking |
| `USE_2_PHASE_CDC` | bit | 1 | Deprecated and ignored — retained for source compatibility |

There is no `CMD_DEPTH`, `RSP_DEPTH` or `SYNC_STAGES` parameter on this module.
The two asynchronous FIFOs are sized internally from `DEPTH`:

```
localparam int CDC_FIFO_DEPTH = (DEPTH < 4) ? 4 : DEPTH;
```

so the CDC FIFOs are never shallower than 4 entries regardless of `DEPTH`. The
synchronizer depth is fixed at 2 flops (`N_FLOP_CROSS(2)` on both
`gaxi_fifo_async` instances) and is not exposed as a parameter. If your design
needs 3-flop synchronization for an extreme clock ratio, you're editing the
instantiation in the RTL.

### Derived Parameters (do not override)

These are declared as `parameter` so the elaborator can compute them, not so callers can set them. Each defaults to an expression over the parameters above; overriding one desynchronises it from its source and the design fails to elaborate or silently mis-sizes a bus. Set the parameters they are derived FROM and leave these alone.

| Derived parameter | Default expression |
|---|---|
| `DW` | `DATA_WIDTH` |
| `AW` | `ADDR_WIDTH` |
| `SW` | `STRB_WIDTH` |
| `PW` | `PROT_WIDTH` |
| `AUW` | `AUSER_WIDTH` |
| `WUW` | `WUSER_WIDTH` |
| `RUW` | `RUSER_WIDTH` |
| `BUW` | `BUSER_WIDTH` |
| `CPW` | `AW + DW + SW + PW + AUW + WUW + 1` |
| `RPW` | `DW + RUW + BUW + 1` |

---

## Ports

### Clock and Reset

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| `pclk` | 1 | Input | APB bus clock |
| `presetn` | 1 | Input | APB reset (active low) |
| `aclk` | 1 | Input | Backend/user clock |
| `aresetn` | 1 | Input | Backend/user reset (active low) |

The backend clock and reset are named `aclk` and `aresetn`, matching the rest of
the AMBA library. There are no `bclk`/`bresetn` ports.

### APB5 Slave Interface

Same as [apb5_slave](apb5_slave.md) - operates in `pclk` domain, including the
optional parity signals.

### Backend Interface

Same command/response interface as [apb5_slave](apb5_slave.md) - operates in the
`aclk` domain. There is no backend `wakeup_request` input: PWAKEUP is a
Requester signal (IHI 0024E §3.7.2) and arrives on the `pclk`-side APB port.

`parity_error_wdata` and `parity_error_ctrl` are **not** `aclk`-domain signals,
despite sitting next to these ports. `apb5_slave` drives them combinationally
from the APB inputs, qualified by each check's IHI 0024E Table 5-1 Check Enable
term (`PSEL`, `PSEL & PWRITE`, or reset deasserted for `PSELCHK`; see
[apb5_slave](apb5_slave.md#parity-implementation)), so they are `pclk`-domain
(gated-`pclk` in the CG variant) and they cross no synchronizer. Sample them in `pclk`, or synchronize
them yourself before using them in `aclk`.

---

## Functional Description

### Architecture

![apb5_slave_cdc block diagram](../../assets/rtl-amba/graphviz/apb5_slave_cdc.png)

The APB side runs on `pclk`: the bus feeds the wrapped `apb5_slave` (one box; see
its diagram). Each direction crosses to the `aclk` backend through its own
`gaxi_fifo_async` (`max(DEPTH, 4)` entries): the command drops down the left lane
(pclk to aclk), the response climbs the right lane (aclk to pclk). The Gray-pointer
crossings are inside the async FIFOs.

### CDC Mechanism

```mermaid
sequenceDiagram
    participant APB as APB Domain
    participant CMDFIFO as CMD Async FIFO
    participant RSPFIFO as RSP Async FIFO
    participant BE as Backend Domain

    APB->>CMDFIFO: Write cmd (pclk)
    Note over CMDFIFO: Gray or Johnson pointers (see below)
    CMDFIFO->>BE: Read cmd (aclk)
    BE->>BE: Process
    BE->>RSPFIFO: Write rsp (aclk)
    Note over RSPFIFO: Gray or Johnson pointers (see below)
    RSPFIFO->>APB: Read rsp (pclk)
    APB->>APB: Complete transaction
```

Both directions cross through `gaxi_fifo_async` instances with a fixed 2-flop
synchronizer (`N_FLOP_CROSS(2)`) on each pointer crossing. The command FIFO is
written in `pclk` and read in `aclk`; the response FIFO is written in `aclk` and
read in `pclk`.

Every crossing goes through one of the two FIFOs. (The old `wakeup_request`
level synchronizer is gone with that port: PWAKEUP is a Requester output and
enters on the `pclk` side, so it needs no crossing here.)

### CDC FIFO Pointer Encoding

The wrapper derives `CDC_FIFO_DEPTH = (DEPTH < 4) ? 4 : DEPTH` and hands that to
two `gaxi_fifo_async` instances (command and response). Gray pointers only close
on a power-of-2 depth, so a FIFO depth of 6 cannot use Gray — `gaxi_fifo_async`
carries an elaboration-time `$error` for exactly that case.

`USE_JOHNSON` selects the encoding:

| `USE_JOHNSON` | Encoding | Pointer width | Depth constraint |
|---|---|---|---|
| `0` (default) | Gray | `$clog2(max(DEPTH, 4))+1` | floored `max(DEPTH, 4)` must be a power of 2: DEPTH in {2, 3, 4, 8} |
| `1` | Johnson | `max(DEPTH, 4)` bits | any depth |
| `-1` | auto | per depth | none — Gray when the derived FIFO depth is a power of 2, Johnson otherwise |

**The default is Gray, not auto.** With defaults, DEPTH 2, 3, 4 and 8
elaborate (2, 3 and 4 all derive a depth-4 FIFO) and **DEPTH 5, 6 and 7 fail
the build**. That is intentional. Johnson costs `max(DEPTH, 4)`-bit pointers against Gray's `$clog2(max(DEPTH, 4))+1` (widths follow the floored FIFO depth, so the default `DEPTH = 2` pays 4 bits vs 3)
— at depth 6, 6 bits against 4 — duplicated in both domains and again in every
synchronizer stage. Nobody should pay that because a default quietly decided for
them.

If you want a non-power-of-2 depth, say so: pass `USE_JOHNSON=1` for Johnson, or
`USE_JOHNSON=-1` to restore per-depth auto-selection. The capability is intact;
only the default changed, so that the choice is visible in the instantiation.

**`USE_JOHNSON=0` with `DEPTH=6` is an elaboration error, deliberately.** Asking
for Gray at a non-power-of-2 depth is a real configuration mistake and should
fail the build.

**The pointer encoding is selectable, and defaults to Gray.** `USE_JOHNSON`
feeds a localparam that resolves against the DERIVED depth:

```systemverilog
localparam int CDC_FIFO_DEPTH  = (DEPTH < 4) ? 4 : DEPTH;
localparam bit CDC_DEPTH_POW2  = ((CDC_FIFO_DEPTH & (CDC_FIFO_DEPTH - 1)) == 0);
localparam int CDC_USE_JOHNSON = (USE_JOHNSON >= 0) ? USE_JOHNSON
                                                    : (CDC_DEPTH_POW2 ? 0 : 1);
```

With the default `USE_JOHNSON = 0`, `CDC_USE_JOHNSON` is 0 and the crossing is
Gray — the default `DEPTH = 2` derives 4, a power of 2, so it elaborates.
`DEPTH = 6` would not; pass `USE_JOHNSON = 1` for 6-bit Johnson pointers, or
`-1` to let the derived depth decide. See the CDC FIFO pointer encoding section
above for the full table.

### Reset Synchronization

`presetn` and `aresetn` are independent reset domains and either may be asserted
alone. **A one-sided reset is not safe. Quiesce the bus first.**

The local reset clears that domain's own pointer, but the crossed copy of the
*remote* pointer is a live synchronizer (`glitch_free_n_dff_arn`, N=2) that
keeps sampling the non-reset domain the moment reset deasserts — it does not
hold at zero. The reset side therefore comes back with its own pointer at zero
and the remote pointer at whatever the other side had reached, which is not an
empty FIFO. It is a mismatched one.

Two concrete consequences, neither of which is a clean discard:

- **Consumed commands are re-presented.** Pulsing `aresetn` with an
  **already-consumed** command in the cmd FIFO rewinds the read pointer behind
  the write pointer, so the backend sees that command again after reset. It does
  not time out — it re-executes. An *unread* command is not at risk: its read
  pointer is already behind the write pointer, so resetting it to 0 rewinds
  nothing and the entry is delivered exactly once.
- **The response FIFO can fabricate responses.** The same rewind on the
  response path presents entries the APB side never queued, so the APB master
  can complete a transfer that the backend did not answer.

Pointers being absolute positions rather than toggle parity is what makes the
*steady-state* crossing reliable; it does not make a one-sided reset safe.

Neither reset is internally synchronized to the other domain's clock; each is
expected to be already synchronized (or asynchronously asserted and
synchronously deasserted) in its own domain by the integrator.

---

## Timing Characteristics

### Latency

- Crossing latency is the async-FIFO write-to-read pointer synchronization: on
  the order of 2-3 destination-clock cycles per direction, plus the source-clock
  cycle that performs the write
- A full APB transfer therefore costs the command crossing plus the response
  crossing before PREADY can assert
- Additional latency if the FIFOs are full (backpressure) or the backend is slow

### Timing Considerations

<!-- TODO: Add wavedrom timing diagram for CDC -->
> **Timing diagram pending.** The signals and sequence this scenario
> exercises:
>
> - pclk
> - aclk (different frequency)
> - APB transaction signals
> - FIFO write/read pointers
> - Backend transaction signals
> - CDC latency

---

## Usage Examples

```systemverilog
apb5_slave_cdc #(
    .ADDR_WIDTH     (32),
    .DATA_WIDTH     (32),
    .AUSER_WIDTH    (4),
    .WUSER_WIDTH    (4),
    .RUSER_WIDTH    (4),
    .BUSER_WIDTH    (4),
    .DEPTH          (2),
    .ENABLE_PARITY  (0)
) u_apb5_slave_cdc (
    // APB clock domain
    .pclk           (apb_clk),
    .presetn        (apb_rst_n),

    // Backend clock domain
    .aclk           (backend_clk),
    .aresetn        (backend_rst_n),

    // APB5 slave interface (pclk domain)
    .s_apb_PSEL     (s_apb_psel),
    .s_apb_PENABLE  (s_apb_penable),
    // ... other APB signals

    // Backend interface (aclk domain)
    .cmd_valid      (backend_cmd_valid),
    .cmd_ready      (backend_cmd_ready)
    // ... other backend signals
);
```

---

## Design Notes

### FIFO Depth Sizing

- `DEPTH` sizes the `apb5_slave` skid buffers; the CDC FIFOs are sized
  separately as `max(DEPTH, 4)`, so the crossing itself is never shallower than
  4 entries even at the default `DEPTH=2`
- Deeper FIFOs buy tolerance for a slow backend or a bursty APB master; they do
  not reduce the per-transfer crossing latency
- Because APB is single-outstanding, depth beyond a handful of entries has
  little effect on throughput for this module

---

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 834 |
| Combinational cells | 4335 |
| Area excluding SRAMs | 651.77 um^2 (sequential 303.99, combinational 347.78) |
| Memories built from flops | 2x41 (2R3W, async read), 2x80 (2R3W, async read), 4x80 (1R1W, async read), 4x41 (1R1W, async read) |

: apb5_slave_cdc ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **[APB5 Slave](apb5_slave.md)** - Base slave without CDC
- **[APB5 Slave CDC CG](apb5_slave_cdc_cg.md)** - CDC with clock gating
- **[GAXI Async FIFO](../../rtl-cdc/gaxi_fifo_async.md)** - The async FIFO used for both crossings
- **[Clock Domain Crossing](../../rtl-cdc/cdc.md)** - CDC design patterns and reset behavior

---

## Testing

`val/amba/test_apb5_slave_cdc.py` exercises this module. It collects 3 parameter cases at the default `REG_LEVEL`.

```bash
source env_python
pytest val/amba/test_apb5_slave_cdc.py -v
```

## References

- Arm. *AMBA APB Protocol Specification*, ARM IHI 0024E, Feb. 2023 (APB5 first published in Issue D, Apr. 2021). [developer.arm.com/documentation/ihi0024/e](https://developer.arm.com/documentation/ihi0024/e/) — ch. 3 "Transfers", ch. 4 "Operating States", §3.7 "Wake-up signaling" and §3.8 "User signaling": the protocol of the wrapped APB5 block. Citation only.
- Cummings, C.E. "Simulation and Synthesis Techniques for Asynchronous FIFO Design." *SNUG San Jose*, 2002 — the Gray-pointer async FIFO (`gaxi_fifo_async`) that carries the command and response across the two clocks.
- Ginosar, R. "Metastability and Synchronizers: A Tutorial." *IEEE Design & Test of Computers*, 28(5), Sept./Oct. 2011. DOI: [10.1109/MDT.2011.113](https://doi.org/10.1109/MDT.2011.113) — synchronizer depth versus MTBF for the pointer crossings.
- Deschamps, J.-P., Sutter, G.D., Cantó, E. *Guide to FPGA Implementation of Arithmetic Functions*, Springer (LNEE 149), 2012, ch. 5 "Electronic Aspects of Digital Design", §5.3.5.3 "Asynchronous FIFO" — textbook treatment (secondary source).
- Indexed in `rtl/amba/references/README.md` (local PDF: `rtl/cdc/references/AsyncFifoGrayPointers__Cummings2002.pdf`, `rtl/cdc/references/MetastabilitySynchronizers__Ginosar2011.pdf`)

---

## Navigation

- **[← Back to APB5 Index](README.md)**
- **[← Back to rtl-amba Index](../index.md)**
- **[← Back to Main Documentation Index](../../index.md)**
