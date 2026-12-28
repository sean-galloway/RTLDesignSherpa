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

# apb4_slave_cdc_cg

**Module:** `apb4_slave_cdc_cg.sv`
**Base Module:** [apb4_slave_cdc](./apb4_slave_cdc.md)
**Location:** `rtl/amba/apb4/`
**Status:** Production Ready

---

## Overview

This is the **clock-gated variant** of [apb4_slave_cdc](./apb4_slave_cdc.md).

**For the clock-gating architecture and the underlying gate cell, see:**

**→ [Clock-Gated Variants Guide](../shared/clock_gated_variants.md)** and
**→ [amba_clock_gate_ctrl](../shared/amba_clock_gate_ctrl.md)**

Both live in the Shared book, which is published as a separate PDF. Take the
parameter and port names for this module from the tables below, not from the
generic guide.

The `apb4_slave_cdc_cg` module adds power optimization to `apb4_slave_cdc` through
activity-based clock gating. **Both clock domains are gated independently** — the
module instantiates two `amba_clock_gate_ctrl` blocks, one on `pclk` and one on
`aclk`, sharing the same configuration inputs.

Structurally it's a sibling of `apb4_slave_cdc`, not a wrapper around it: it
re-instantiates the same `apb4_slave` plus the same pair of `gaxi_fifo_async`
CDC FIFOs, but drives them from the gated clocks. The CDC behaviour described in
[apb4_slave_cdc.md](./apb4_slave_cdc.md) — gray pointers, `N_FLOP_CROSS=2`,
no maximum clock ratio — applies unchanged. That includes the reset rule: a
one-sided reset is NOT safe here either, for the same reason (the crossed
pointer copy is a live synchronizer, not a snapshot).

While a domain is gated, that domain's `ready` outputs are forced low, so no
handshake can complete against a stopped clock.

- **Same Functionality:** 100% equivalent to base module
- **Dual-Domain Gating:** Separate gate cell per clock domain
- **Runtime Control:** Gating is enabled and tuned by input signals, not parameters
- **Bypassable:** Tie `cfg_cg_enable = 0` for behaviour identical to the base module

---

## Parameters

In addition to all [apb4_slave_cdc](./apb4_slave_cdc.md) parameters:

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `CG_IDLE_COUNT_WIDTH` | int | 4 | Width of the idle countdown counter, shared by both domains |

`USE_2_PHASE_CDC` is inherited from the base module and is likewise **deprecated
and ignored**. There is no `ENABLE_CLOCK_GATING` parameter and no per-domain
`CG_GATE_*` parameters.

### Derived Parameters (do not override)

These are declared as `parameter` so the elaborator can compute them, not so callers can set them. Each defaults to an expression over the parameters above; overriding one desynchronizes it from its source and the design fails to elaborate or silently mis-sizes a bus. Set the parameters they are derived FROM and leave these alone.

| Derived parameter | Default expression |
|---|---|
| `STRB_WIDTH` | `DATA_WIDTH / 8` |
| `DW` | `DATA_WIDTH` |
| `AW` | `ADDR_WIDTH` |
| `SW` | `STRB_WIDTH` |
| `PW` | `PROT_WIDTH` |
| `CPW` | `AW + DW + SW + PW + 1` |
| `RPW` | `DW + 1` |

## Ports

In addition to all [apb4_slave_cdc](./apb4_slave_cdc.md) ports:

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| `cfg_cg_enable` | 1 | Input | Global clock-gate enable for both domains. 0 = never gate |
| `cfg_cg_idle_count` | CG_IDLE_COUNT_WIDTH | Input | Idle cycles to count down before gating |
| `cg_gating` | 1 | Output | Asserted while the `pclk` domain is gated |
| `cg_idle` | 1 | Output | Asserted one cycle after the `pclk`-domain activity terms go low. **Not an occupancy flag** — see below |
| `cg_gating` | 1 | Output | Asserted while the `aclk` domain is gated |
| `cg_idle` | 1 | Output | Asserted one cycle after the `aclk`-domain activity terms go low. **Not an occupancy flag** — see below |

> **`*_cg_idle` does not know whether the FIFOs are empty.** `amba_clock_gate_ctrl`
> has no occupancy input at all — its whole idle logic is
> `r_wakeup <= user_valid || axi_valid;` and `assign idle = ~r_wakeup`. So idle
> asserts one cycle after the activity terms drop, whatever the CDC FIFOs hold.
> On this wrapper the activity terms mostly hide occupancy anyway: APB holds
> `s_apb_PSEL` until `PREADY`, and this slave asserts `PREADY` only when the
> response returns, so a stalled backend keeps `pclk_user_valid` high and
> `cg_idle` low for the whole stall; an unconsumed response likewise
> holds `w_rsp_valid`/`rsp_valid` high. Do not read that as "idle implies
> empty" — it does not, here or anywhere: idle is "nothing has been handed to
> me recently", the input to the gating countdown.
>
> **Do not use it as a safe-to-reset or safe-to-power-down qualifier**; that
> requires an emptiness check this signal does not perform.

---

### Clock-gating status outputs

This wrapper spans TWO clock domains and gates each independently, so it
carries three pairs rather than one. They are not interchangeable.

| Port | Dir | Width | Description |
|---|---|---|---|
| `pclk_cg_gating` | Out | 1 | APB-domain clock gated. Masks `s_apb_PREADY` and the command-side ready. |
| `pclk_cg_idle` | Out | 1 | APB-domain activity terms quiet. |
| `aclk_cg_gating` | Out | 1 | AXI-domain clock gated. Masks the response-side ready. |
| `aclk_cg_idle` | Out | 1 | AXI-domain activity terms quiet. |
| `cg_gating` | Out | 1 | Whole-module aggregate: `pclk_cg_gating && aclk_cg_gating`. High only when BOTH domains are gated. |
| `cg_idle` | Out | 1 | Whole-module aggregate: `pclk_cg_idle && aclk_cg_idle`. |

Use the per-domain signals to reason about one side's readys; use `cg_gating`
only as the "is this block asleep" summary. Treating `cg_gating` as equivalent
to `pclk_cg_gating` is wrong: with one domain busy the aggregate stays low
while that domain's readys are still masked.

---

## Functional Description

### Block diagram

![apb4_slave_cdc_cg block diagram](../../assets/rtl-amba/graphviz/apb4_slave_cdc_cg.png)

`apb4_slave_cdc` with a clock gate in each domain. The pclk gate's gated clock
(heavy) runs the `apb4_slave` core and the pclk sides of both CDC FIFOs; the aclk
gate's gated clock runs their aclk sides. Each gate wakes on its own domain's
activity (the aclk gate sees PSEL through a two-flop synchronizer). While a domain
is gated, the ready signals it drives are forced to 0 (the Gating Mask legend),
and `cg_gating` / `cg_idle` are the AND of both domains.

This wrapper is the base module plus one `amba_clock_gate_ctrl` instance. The
datapath is untouched -- every channel signal is forwarded verbatim -- so
functional behaviour is identical to the base module and the wrapper adds no
latency of its own.

What it adds is a gated clock. `amba_clock_gate_ctrl` watches two activity
terms, `user_valid` (this side's valids plus the base module's `busy`) and
`axi_valid` (the far side's valids), registers their OR into `r_wakeup`, and
stops the inner module's clock once both have been quiet for
`cfg_cg_idle_count` cycles. The clock restarts on the next activity, one cycle
later.

While the clock is stopped the wrapper masks its outward-facing READY signals
with `!cg_gating`, so a peer sees no acceptance until the clock runs again and
no handshake is lost across the wake boundary.

`cfg_cg_enable` arms this behaviour; with it low the clock free-runs and the
module is indistinguishable from its base.

---

## Timing Characteristics

This module is **sequential**: it contains 1 `always_ff` block(s),
clocked on `aclk` with active-low asynchronous reset `aresetn`. Outputs derived
in those blocks are registered and therefore appear one clock after the inputs
that produced them.

Per-path cycle counts are not enumerated here; read the block that drives the
signal you care about. No synthesis frequency or area figures are quoted --
none have been measured against a target device.

---

## Usage Examples
```systemverilog
apb4_slave_cdc_cg #(
    // Base module parameters (see apb4_slave_cdc.md)
    .ADDR_WIDTH          (32),
    .DATA_WIDTH          (32),
    .DEPTH               (2),
    .USE_JOHNSON         (0),   // 0 = Gray: DEPTH in {2,3,4,8} (floored max(DEPTH,4) must be pow2); 1 = Johnson: any DEPTH 2..8

    // Clock gating
    .CG_IDLE_COUNT_WIDTH (4)
) u_cg (
    .pclk              (apb_clk),
    .presetn           (apb_resetn),
    .aclk              (core_clk),
    .aresetn           (core_resetn),

    // Clock gating control (applies to both domains)
    .cfg_cg_enable     (1'b1),
    .cfg_cg_idle_count (4'd8),

    // Per-domain gating status
    .cg_gating    (pclk_gated),
    .cg_idle      (pclk_idle),
    .cg_gating    (aclk_gated),
    .cg_idle      (aclk_idle),

    // ... all other ports same as apb4_slave_cdc
);
```

**Simulation note:** set `cfg_cg_enable = 0` when debugging CDC waveforms. Two
independently gated clocks make cross-domain timing very hard to read.

---

## Design Notes

**A peer's READY must never enter the activity term.** A consumer that parks
its response-ready high while idle is behaving correctly; folding that signal
into `user_valid` pins this block permanently awake and defeats gating
entirely -- silently, because function is unaffected. Ten wrappers in this
repository shipped that way and nothing failed until someone measured.
`val/amba/test_cg_peer_ready.py` parks the peer READY high, holds every VALID
low, and requires `cg_gating`. Canonical rule:
`vault/handbook/design/clock-gating-activity-terms.md`.

**`cfg_cg_enable` is not a kill switch.** It arms gating and reaches
`amba_clock_gate_ctrl` only; the datapath and any monitor enables are forwarded
untouched. With it low the clock free-runs and this module behaves exactly like
its base.

**Gating latency.** The clock stops `cfg_cg_idle_count` + 2 cycles after the
last bus activity -- the idle counter, plus one for the `r_wakeup` flop. Size
the idle count against your traffic's inter-burst gap: too small and the block
wakes constantly, too large and it never gates.

**Cost.** Five flops: `r_wakeup` plus `r_idle_counter` at `IDLE_CNTR_WIDTH`,
scaling as 1 + `CG_IDLE_COUNT_WIDTH`. The ICG itself is a latch or BUFGCE, not
fabric flops.

---

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 748 |
| Combinational cells | 3703 |
| Area excluding SRAMs | 569.85 um^2 (sequential 272.65, combinational 297.20) |
| Memories built from flops | 4x72 (1R1W, async read), 4x33 (1R1W, async read), 2x33 (2R3W, async read), 2x72 (2R3W, async read) |
| Unmapped cells (no area counted) | $_FF_ x2 |

: apb4_slave_cdc_cg ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **Base Module Functionality:** [apb4_slave_cdc.md](./apb4_slave_cdc.md)
- **Clock Gating Guide:** [clock_gated_variants.md](../shared/clock_gated_variants.md)
- **Detailed CG Examples:**
  - [axi4_master_rd_mon_cg.md](../axi4/axi4_master_rd_mon_cg.md) (AXI4 monitor)
  - [axil4_master_rd_mon_cg.md](../axil4/axil4_master_rd_mon_cg.md) (AXIL4 monitor)
  - [apb4_slave_cg.md](apb4_slave_cg.md) (APB interface)

---

## Testing

`val/amba/test_apb4_slave_cdc_cg.py` exercises this module. It collects 2 parameter cases at the default `REG_LEVEL`.

```bash
source env_python
pytest val/amba/test_apb4_slave_cdc_cg.py -v
```

## References

- Arm. *AMBA APB Protocol Specification*, Version 2.0, ARM IHI 0024C, Apr. 2010. [developer.arm.com/documentation/ihi0024/c](https://developer.arm.com/documentation/ihi0024/c/) — ch. 3 "Transfers": the Completer side of §3.1 write and §3.3 read transfers (extending ACCESS with `PREADY` low), §3.2 `PSTRB`, §3.4 error response (`PSLVERR`), §3.5 `PPROT`; ch. 4 "Operating States". Citation only.
- Cummings, C.E. "Simulation and Synthesis Techniques for Asynchronous FIFO Design." *SNUG San Jose*, 2002 — the Gray-pointer async FIFO (`gaxi_fifo_async`) that carries the command and response across the two clocks.
- Ginosar, R. "Metastability and Synchronizers: A Tutorial." *IEEE Design & Test of Computers*, 28(5), Sept./Oct. 2011. DOI: [10.1109/MDT.2011.113](https://doi.org/10.1109/MDT.2011.113) — synchronizer depth versus MTBF for the pointer crossings.
- Benini, L., Bogliolo, A., De Micheli, G. "A Survey of Design Techniques for System-Level Dynamic Power Management." *IEEE Trans. VLSI Systems*, 8(3), June 2000. DOI: [10.1109/92.845896](https://doi.org/10.1109/92.845896) — the fixed-timeout policy `amba_clock_gate_ctrl` implements: gate after `cfg_cg_idle_count` idle cycles, wake on activity.
- Benini, L., De Micheli, G. "Automatic Synthesis of Low-Power Gated-Clock Finite-State Machines." *IEEE Trans. CAD*, 15(6), June 1996. DOI: [10.1109/43.503933](https://doi.org/10.1109/43.503933) — the latch-based gated clock (`icg`) at the bottom of the gating chain.
- Deschamps, J.-P., Sutter, G.D., Cantó, E. *Guide to FPGA Implementation of Arithmetic Functions*, Springer (LNEE 149), 2012, ch. 5 "Electronic Aspects of Digital Design", §5.3.5.3 "Asynchronous FIFO" — textbook treatment (secondary source).
- Roy, S. *Advanced Digital System Design*, Springer, ch. 15 "Low-Power Digital System Design", §15.5.5 "Logic Level Power Down" — textbook treatment of clock gating (secondary source).
- Indexed in `rtl/amba/references/README.md` (local PDF: `rtl/cdc/references/AsyncFifoGrayPointers__Cummings2002.pdf`, `rtl/cdc/references/MetastabilitySynchronizers__Ginosar2011.pdf`, `rtl/common/references/DynamicPowerManagementTimeout__Benini2000.pdf`, `rtl/common/references/LatchBasedClockGating__Benini1996.pdf`)

---

## Navigation

- **[← Back to APB Index](./README.md)**
- **[← Back to rtl-amba Index](../index.md)**
- **[← Back to Main Documentation Index](../../index.md)**
