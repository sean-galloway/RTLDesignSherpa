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

# AXI4 Slave Write Interface (Clock-Gated)

**Module:** `axi4_slave_wr_cg.sv`
**Base Module:** [axi4_slave_wr](./axi4_slave_wr.md)
**Location:** `rtl/amba/axi4/`
**Status:** Production Ready

---

## Overview

This is the **clock-gated variant** of [axi4_slave_wr](./axi4_slave_wr.md). The base page owns the functional story; this page only covers what changes when you put the module behind a clock gate.

For complete clock-gating documentation, usage examples, and configuration guidelines, see the [Clock-Gated Variants Guide](../shared/clock_gated_variants.md).

The `axi4_slave_wr_cg` module adds power optimization to `axi4_slave_wr` through activity-based clock gating:

- **Same Functionality:** 100% equivalent to base module
- **Power Savings:** traffic-dependent; unmeasured in this repo -- treat any percentage as a placeholder until characterized
- **Configurable at runtime:** `cfg_cg_enable` / `cfg_cg_idle_count` inputs
- **Zero Overhead When Disabled:** `cfg_cg_enable=0` bypasses the gate

---

## Parameters

In addition to all [axi4_slave_wr](./axi4_slave_wr.md) parameters:

| Parameter | Default | Description |
|-----------|---------|-------------|
| `CG_IDLE_COUNT_WIDTH` | 4 | Width of the idle countdown, sizing `cfg_cg_idle_count` |
| `SKID_DEPTH_AW` | `2` | Skid-buffer depth on the AW channel. Legal range 2..8 inclusive; odd depths are legal. |
| `SKID_DEPTH_B` | `2` | Skid-buffer depth on the B channel. Legal range 2..8 inclusive; odd depths are legal. |
| `SKID_DEPTH_W` | `4` | Skid-buffer depth on the W channel. Legal range 2..8 inclusive; odd depths are legal. |

The gating controls are RUNTIME INPUTS, not parameters: `cfg_cg_enable`
and `cfg_cg_idle_count`; status outputs `cg_gating` / `cg_idle`. One
`amba_clock_gate_ctrl` gates the whole module -- no per-domain gates. The
base module's `busy` output is NOT re-exported (consumed internally as a
wake term). (The ENABLE_CLOCK_GATING / CG_IDLE_CYCLES / CG_GATE_*
interface this page once documented never existed.)

---

### Derived Parameters (do not override)

These are declared as `parameter` so the elaborator can compute them, not so callers can set them. Each defaults to an expression over the parameters above; overriding one desynchronises it from its source and the design fails to elaborate or silently mis-sizes a bus. Set the parameters they are derived FROM and leave these alone.

| Derived parameter | Default expression |
|---|---|
| `AXI_WSTRB_WIDTH` | `AXI_DATA_WIDTH / 8` |
| `AW` | `AXI_ADDR_WIDTH` |
| `DW` | `AXI_DATA_WIDTH` |
| `IW` | `AXI_ID_WIDTH` |
| `SW` | `AXI_WSTRB_WIDTH` |
| `UW` | `AXI_USER_WIDTH` |
| `AWSize` | `IW+AW+8+3+2+1+4+3+4+4+UW` |
| `WSize` | `DW+SW+1+UW` |
| `BSize` | `IW+2+UW` |

## Ports

| Port | Dir | Width | Description |
|---|---|---|---|
| `aclk` | In | 1 |  |
| `aresetn` | In | 1 |  |
| `cfg_cg_enable` | In | 1 |  |
| `cfg_cg_idle_count` | In | `[CG_IDLE_COUNT_WIDTH-1:0]` |  |
| `s_axi_awid` | In | `[IW-1:0]` |  |
| `s_axi_awaddr` | In | `[AW-1:0]` |  |
| `s_axi_awlen` | In | `[7:0]` |  |
| `s_axi_awsize` | In | `[2:0]` |  |
| `s_axi_awburst` | In | `[1:0]` |  |
| `s_axi_awlock` | In | 1 |  |
| `s_axi_awcache` | In | `[3:0]` |  |
| `s_axi_awprot` | In | `[2:0]` |  |
| `s_axi_awqos` | In | `[3:0]` |  |
| `s_axi_awregion` | In | `[3:0]` |  |
| `s_axi_awuser` | In | `[UW-1:0]` |  |
| `s_axi_awvalid` | In | 1 |  |
| `s_axi_awready` | Out | 1 |  |
| `s_axi_wdata` | In | `[DW-1:0]` |  |
| `s_axi_wstrb` | In | `[SW-1:0]` |  |
| `s_axi_wlast` | In | 1 |  |
| `s_axi_wuser` | In | `[UW-1:0]` |  |
| `s_axi_wvalid` | In | 1 |  |
| `s_axi_wready` | Out | 1 |  |
| `s_axi_bid` | Out | `[IW-1:0]` |  |
| `s_axi_bresp` | Out | `[1:0]` |  |
| `s_axi_buser` | Out | `[UW-1:0]` |  |
| `s_axi_bvalid` | Out | 1 |  |
| `s_axi_bready` | In | 1 |  |
| `fub_axi_awid` | Out | `[IW-1:0]` |  |
| `fub_axi_awaddr` | Out | `[AW-1:0]` |  |
| `fub_axi_awlen` | Out | `[7:0]` |  |
| `fub_axi_awsize` | Out | `[2:0]` |  |
| `fub_axi_awburst` | Out | `[1:0]` |  |
| `fub_axi_awlock` | Out | 1 |  |
| `fub_axi_awcache` | Out | `[3:0]` |  |
| `fub_axi_awprot` | Out | `[2:0]` |  |
| `fub_axi_awqos` | Out | `[3:0]` |  |
| `fub_axi_awregion` | Out | `[3:0]` |  |
| `fub_axi_awuser` | Out | `[UW-1:0]` |  |
| `fub_axi_awvalid` | Out | 1 |  |
| `fub_axi_awready` | In | 1 |  |
| `fub_axi_wdata` | Out | `[DW-1:0]` |  |
| `fub_axi_wstrb` | Out | `[SW-1:0]` |  |
| `fub_axi_wlast` | Out | 1 |  |
| `fub_axi_wuser` | Out | `[UW-1:0]` |  |
| `fub_axi_wvalid` | Out | 1 |  |
| `fub_axi_wready` | In | 1 |  |
| `fub_axi_bid` | In | `[IW-1:0]` |  |
| `fub_axi_bresp` | In | `[1:0]` |  |
| `fub_axi_buser` | In | `[UW-1:0]` |  |
| `fub_axi_bvalid` | In | 1 |  |
| `fub_axi_bready` | Out | 1 |  |
| `cg_gating` | Out | 1 |  |
| `cg_idle` | Out | 1 |  |

---

## Functional Description

### Block diagram

![axi4_slave_wr_cg block diagram](../../assets/rtl-amba/graphviz/axi4_slave_wr_cg.png)

The base `axi4_slave_wr` is one child box (see its own diagram), clocked by `gated_aclk`. The clock is the heavy center column: `aclk` enters `amba_clock_gate_ctrl`, which stops it after `cfg_cg_idle_count` idle clocks. Activity Detect ORs this side's valids with the base's `busy` (`user_valid`) and the far side's valids (`axi_valid`) to wake the clock. While gating, the outward ready signals are forced to 0, so no handshake is lost; `cg_gating` and `cg_idle` report the gate's state.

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

| Skid parameter | Default depth |
|---|---|
| `SKID_DEPTH_AW` | 2 entries |
| `SKID_DEPTH_W` | 4 entries |
| `SKID_DEPTH_B` | 2 entries |

Each channel traverses one `gaxi_skid_buffer`, which registers both `rd_valid`
and its storage. The **1-cycle input-to-output latency therefore applies on
every transfer, including the unstalled case** -- there is no combinational
bypass. Depth buys backpressure absorption, not throughput; full rate is
sustained once the pipeline is primed. Legal range is 2..8 inclusive, odd
values included.

Clocking: `aclk`, reset `aresetn` (active-low asynchronous).

No synthesis numbers are quoted here. Frequency and area depend on the target
device and the parameters you elaborate with; run your own build.

---

## Usage Examples
```systemverilog
axi4_slave_wr_cg #(
    // Base module parameters (see axi4_slave_wr.md)
    .AXI_ID_WIDTH(8),
    .AXI_ADDR_WIDTH(32),
    .AXI_DATA_WIDTH(64),

    .CG_IDLE_COUNT_WIDTH(4)
) u_cg (
    .aclk(clk),
    .aresetn(rst_n),
    .cfg_cg_enable(1'b1),
    .cfg_cg_idle_count(4'd8),
    .cg_gating(), .cg_idle(),
    // ... all other ports same as axi4_slave_wr (except busy)
);
```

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
| Flip-flop cells | 340 |
| Combinational cells | 2477 |
| Area excluding SRAMs | 341.36 um^2 (sequential 123.93, combinational 217.43) |
| Memories built from flops | 2x11 (2R3W, async read), 2x76 (2R3W, async read), 2x70 (2R3W, async read) |
| Unmapped cells (no area counted) | $_FF_ x1 |

: axi4_slave_wr_cg ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **Base Module Functionality:** [axi4_slave_wr.md](./axi4_slave_wr.md)
- **Clock Gating Guide:** [clock_gated_variants.md](../shared/clock_gated_variants.md)
- **Detailed CG Examples:**
  - [axi4_master_rd_mon_cg.md](../axi4/axi4_master_rd_mon_cg.md) (AXI4 monitor)
  - [axil4_master_rd_mon_cg.md](../axil4/axil4_master_rd_mon_cg.md) (AXIL4 monitor)
  - [apb4_slave_cg.md](../apb4/apb4_slave_cg.md) (APB interface)

---

## Testing

`val/amba/test_axi4_slave_wr_cg.py` exercises this module. It collects 1 parameter cases at the default `REG_LEVEL`.

```bash
source env_python
pytest val/amba/test_axi4_slave_wr_cg.py -v
```

## References

- Arm. *AMBA AXI and ACE Protocol Specification*, ARM IHI 0022, Issue H, Mar. 2020. [developer.arm.com/documentation/ihi0022/h](https://developer.arm.com/documentation/ihi0022/h/) -- §A3.2.1 "Handshake process" and §A3.3.1 "Dependencies between channel handshake signals" (the per-channel VALID/READY contract each skid buffer preserves); §A1.2.3 "Register slices" and §A3.1.1 "Clock" (a register stage may sit in any channel for one cycle of latency, and an interface must have no combinational input-to-output path, which a slice breaks). Issue H is the last issue that defines the AXI4 interface.
- Benini, L., De Micheli, G. "Automatic Synthesis of Low-Power Gated-Clock Finite-State Machines." *IEEE Trans. Computer-Aided Design of Integrated Circuits and Systems*, 15(6), June 1996. DOI: [10.1109/43.503933](https://doi.org/10.1109/43.503933) -- the latch-based clock-gating cell (`icg`, via `amba_clock_gate_ctrl` and `clock_gate_ctrl`) that gates this wrapper's clock.
- Benini, L., Bogliolo, A., De Micheli, G. "A Survey of Design Techniques for System-Level Dynamic Power Management." *IEEE Trans. VLSI Systems*, 8(3), June 2000. DOI: [10.1109/92.845896](https://doi.org/10.1109/92.845896) -- fixed-timeout shutdown: gate after `cfg_cg_idle_count` idle cycles, wake on activity.
- Arm. *AMBA AXI and ACE Protocol Specification*, ARM IHI 0022, Issue H, Mar. 2020. [developer.arm.com/documentation/ihi0022/h](https://developer.arm.com/documentation/ihi0022/h/) -- AXI4 has no wake-up signal. AXI5 adds AWAKEUP (Issue H §E1.7 "Wake-up Signaling"; Issue L §A14.1.1), which lets a manager restart a gated interface before VALID. This wrapper wakes on the flopped OR of the VALIDs and holds READY low while gated.
- Indexed in `rtl/amba/references/README.md` (local PDF, archived under `rtl/common/references/`: `LatchBasedClockGating__Benini1996.pdf`, `DynamicPowerManagementTimeout__Benini2000.pdf`)

---

## Navigation

- **[<- Back to AXI4 Index](./README.md)**
- **[<- Back to rtl-amba Index](../index.md)**
- **[<- Back to Main Documentation Index](../../index.md)**
