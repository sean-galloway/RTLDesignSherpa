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

# icg

## Overview

An Integrated Clock Gating (ICG) cell: a latch-based clock gate that lets you selectively kill clock signals to cut dynamic power consumption. It's one of the fundamental power management moves in modern ASIC and FPGA designs, and for good reason.

### Module Declaration

```systemverilog
module icg(
    input  logic en,
    input  logic clk,
    output logic gclk
);
```

## Parameters

This module has no parameters.

## Ports

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `en` | Input | 1 | Enable signal - when high, allows clock to pass through |
| `clk` | Input | 1 | Input clock signal to be gated |
| `gclk` | Output | 1 | Gated clock output - clk when en=1, low when en=0 |

## Functional Description

### Block diagram

![icg block diagram](../assets/rtl-common/graphviz/icg.png)

The clock is the main flow: `clk` goes straight through the AND gate to
`gclk`. The enable latch is transparent while `clk` is low and holds while it
is high, so `en_out` can only change while `clk` is low, and the AND never
cuts a high phase short or adds a glitch. There is no test-enable input.


### Clock Gating Operation

The ICG does clock gating the safe way:

1. **Latches Enable Signal**: Uses a level-sensitive latch, transparent while `clk` is low, to capture the enable signal
2. **Prevents Glitches**: Ensures the enable signal is stable during clock high periods
3. **Generates Gated Clock**: ANDs the latched enable with the input clock

### Implementation Details

```systemverilog
logic en_out;

// Latch-based approach - enable is latched on clock low
always_latch begin
    if (!clk) begin
        en_out = en;
    end
end

// Generate gated clock
assign gclk = en_out && clk;
```

## Timing Characteristics

### Critical Timing Requirements

| Characteristic | Description |
|----------------|-------------|
| Setup Time | `en` must be stable before `clk` rising edge |
| Hold Time | `en` must remain stable after `clk` rising edge |
| Propagation Delay | Delay from `clk` to `gclk` through AND gate |
| Enable Latching | `en` is latched when `clk` is low |

### Timing Diagram

```
Clock Cycle:    |1    |2    |3    |4    |5    |
                |     |     |     |     |     |
clk      ____   |  ___   |  ___   |  ___   |  ___
            |___|     |___|     |___|     |___|
                |     |     |     |     |     |
en       ____   |     |     |___________     |
            |___|     |     |           |_____|
                |     |     |     |     |     |
en_out   ____   |     |_____|_____|_____|  ___
            |___|     |                 |_____|
                |     |     |     |     |     |
gclk     ____   |     | ___ | ___ | ___ |  ___
            |___|     ||___|||___|||___|||_____|
```

## Usage Examples

### Basic Register Bank Gating

```systemverilog
// Clock gating for a register bank
logic bank_enable;
logic gated_clk;

icg u_bank_icg (
    .en   (bank_enable),
    .clk  (sys_clk),
    .gclk (gated_clk)
);

// Register bank using gated clock
always_ff @(posedge gated_clk or negedge rst_n) begin
    if (!rst_n) begin
        register_bank <= '0;
    end else begin
        register_bank <= next_register_values;
    end
end
```

### CPU Pipeline Stage Gating

```systemverilog
// Pipeline stage clock gating
logic pipe_stage_valid;
logic stage_clk;

icg u_pipe_icg (
    .en   (pipe_stage_valid),
    .clk  (cpu_clk),
    .gclk (stage_clk)
);

// Pipeline stage registers
always_ff @(posedge stage_clk or negedge rst_n) begin
    if (!rst_n) begin
        pipe_stage_regs <= '0;
    end else begin
        pipe_stage_regs <= pipe_stage_inputs;
    end
end
```

### Memory Interface Gating

```systemverilog
// Memory controller clock gating
logic mem_access_active;
logic mem_clk;

icg u_mem_icg (
    .en   (mem_access_active),
    .clk  (system_clk),
    .gclk (mem_clk)
);

assign mem_access_active = mem_read_req || mem_write_req || mem_busy;
```

## Design Notes

### Power Optimization Benefits

The ICG cuts dynamic power on three fronts:

- **Clock Tree Power**: Eliminates switching activity in downstream clock networks
- **Register Power**: Prevents unnecessary flip-flop transitions when data is not changing
- **Combinational Power**: Reduces spurious switching in logic fed by gated registers

Clock gating removes switching on the gated clock branch while a block is idle.
The actual saving is **design- and technology-specific** — it depends on the
activity factor, gating ratio, process node, and clock-tree structure — so no
fixed percentage applies here. Quantify it from synthesis/power analysis of your
own design rather than a generic figure. (Earlier revisions of this page quoted
20-40% / 30-60% / 10-30% numbers that had no source or stated conditions.)

### Safety Requirements

- **Glitch-Free Operation**: Latch-based design prevents glitches on gated clock
- **Setup/Hold Timing**: Enable signal must meet timing requirements relative to clock
- **Clock Domain**: All logic using `gclk` must be in the same clock domain

### Enable Signal Guidelines

```systemverilog
// Good: Enable changes during clock low period
always_ff @(posedge clk) begin
    if (rst_n) begin
        enable_reg <= new_enable_value;  // Changes on clock edge
    end
end

// Caution: Ensure enable is stable during clock high
assign icg_enable = enable_reg && additional_condition;
```

### Implementation Alternatives

Many ASIC libraries provide optimized ICG cells:

```systemverilog
// Using library ICG cell (example)
CLOCK_GATE_ICG u_lib_icg (
    .CLK    (clk),
    .EN     (en),
    .GCLK   (gclk)
);
```

For FPGA targets, use dedicated clock control primitives:

```systemverilog
// Xilinx BUFGCE example
BUFGCE u_bufgce (
    .I  (clk),
    .CE (en),
    .O  (gclk)
);
```

### Synthesis Guidelines

Technology mapping:
- **ASIC**: Use library-specific ICG cells for optimal area/power/timing
- **FPGA**: Map to dedicated clock control primitives (BUFGCE, etc.)
- **Timing Closure**: Account for additional setup/hold requirements

Clock tree synthesis:

```tcl
# Example synthesis constraints for ICG
set_case_analysis 0 [get_pins u_icg/en]  ;# For power analysis
set_clock_gating_check -setup 0.1 [get_pins u_icg/gclk]
set_clock_gating_check -hold 0.1 [get_pins u_icg/gclk]
```

### Design Integration

Where you put the ICG in the clock tree matters:

```
Main Clock → ICG → Local Clock Tree → Registers
           ↑
     Enable Logic
```

Power domain considerations:
- **Retention**: Ensure enable logic remains powered during clock gating
- **Isolation**: Properly isolate gated domains in multi-voltage designs
- **Power Sequencing**: Coordinate with power management units

The `icg` module is a fundamental building block of power-efficient digital design: significant power savings through controlled clock gating, without giving up design safety or functionality.

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 0 |
| Combinational cells | 5 |
| Area excluding SRAMs | 0.36 um^2 (sequential 0.00, combinational 0.36) |
| Unmapped cells (no area counted) | $_FF_ x1 |

: icg ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- `clock_gate_ctrl`: Enhanced clock gating controller with additional features
- `clock_divider`: Clock frequency division functionality
- `reset_sync`: Reset synchronization for gated clock domains

## Testing

### Functional Tests

- **Enable/Disable**: Verify correct gating behavior for enable transitions
- **Clock Integrity**: Ensure gated clock maintains proper duty cycle when enabled
- **Reset Behavior**: Verify proper operation during reset sequences

### Timing Tests

```systemverilog
// Timing verification example
initial begin
    // Test enable setup/hold timing
    @(negedge clk);
    en = 1'b1;  // Enable during clock low
    @(posedge clk);
    // Verify gclk follows clk

    @(negedge clk);
    en = 1'b0;  // Disable during clock low
    @(posedge clk);
    // Verify gclk remains low
end
```

### Power Analysis

- **Activity Monitoring**: Track switching activity reduction in gated domains
- **Power Estimation**: Measure power savings using EDA power analysis tools
- **Efficiency Metrics**: Calculate gating efficiency (% time clock is disabled)

## References

- Benini, L., De Micheli, G. "Automatic Synthesis of Low-Power Gated-Clock Finite-State Machines." *IEEE Transactions on Computer-Aided Design of Integrated Circuits and Systems*, 15(6), June 1996. DOI: [10.1109/43.503933](https://doi.org/10.1109/43.503933) — Fig. 1(b) and Sec. II give exactly this structure: a latch transparent while the clock is low captures the enable, and an AND gate combines it with the clock so enable glitches cannot reach the gated clock.
- Benini, L., Siegel, P., De Micheli, G. "Saving Power by Synthesizing Gated Clocks for Sequential Circuits." *IEEE Design & Test of Computers*, 11(4), 1994. DOI: [10.1109/54.329451](https://doi.org/10.1109/54.329451) — the earlier paper introducing gated-clock synthesis for sequential circuits.
- Roy, S. *Advanced Digital System Design*, Springer, ch. 15 "Low-Power Digital System Design", §15.5.5 "Logic Level Power Down" — textbook treatment of disabling the clock to idle units (secondary source).
- Indexed in `rtl/common/references/README.md` (local PDF: `LatchBasedClockGating__Benini1996.pdf`)

## Navigation

- **[← Back to rtl-common Index](index.md)**
- **[← Back to Main Documentation Index](../index.md)**
