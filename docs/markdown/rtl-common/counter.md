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

# Basic Counter

## Overview

The `counter` module is as simple as it gets: a configurable up-counter that raises a tick pulse when it reaches its maximum value. Use it for basic timing jobs where all you need is a periodic signal.

## Module Interface
```systemverilog
module counter #(
    parameter int MAX = 32767
) (
    input  logic clk,
    input  logic rst_n,
    output logic tick
);
```

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `MAX` | `int` | `32767` | Maximum count value before wrapping to zero |

`MAX` can be any positive integer. The counter width is automatically calculated as `$clog2(MAX+1)`.

## Ports

### Inputs

| Port | Width | Description |
|------|-------|-------------|
| `clk` | 1 | System clock input |
| `rst_n` | 1 | Active-low asynchronous reset |

### Outputs

| Port | Width | Description |
|------|-------|-------------|
| `tick` | 1 | Pulse output when counter reaches MAX |

## Functional Description

### Block diagram

![counter block diagram](../assets/rtl-common/graphviz/counter.png)

The register `r_count` counts up by one every clock and wraps to 0 after
it reaches `MAX`, so it repeats every `MAX+1` clocks. Its current value climbs
the right edge back into the increment logic. A terminal compare raises `tick`
for the one clock in each cycle where `r_count == MAX`.

### Counter Register

```systemverilog
logic [$clog2(MAX+1)-1:0] r_count;
```

- **Width**: Automatically sized to accommodate MAX value
- **Reset Value**: `'0` (zero)
- **Operation**: Increments every clock cycle until reaching MAX

### State Machine Behavior

Behaviorally, it's a tiny state machine:

1. **Reset State**: `r_count = 0`, `tick = 0`
2. **Counting State**: `r_count` increments each cycle
3. **Maximum State**: `r_count = MAX`, `tick = 1` for one cycle
4. **Wrap State**: `r_count` returns to 0, cycle repeats

### Main Counter Logic

```systemverilog
always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
        r_count <= '0;
    end else begin
        if (r_count == MAX[$clog2(MAX+1)-1:0]) begin
            r_count <= '0;
        end else begin
            r_count <= r_count + 1'b1;
        end
    end
end
```

### Tick Generation

```systemverilog
assign tick = (r_count == MAX[$clog2(MAX+1)-1:0]);
```

### Key Features

- **Automatic Width Sizing**: Counter width adapts to MAX parameter
- **Wrap-around Operation**: Automatically returns to zero after MAX
- **Single Cycle Tick**: Tick pulse lasts exactly one clock cycle
- **Asynchronous Reset**: Immediate reset capability

## Timing Characteristics

### Period Calculation

- **Total Period**: `MAX + 1` clock cycles
- **Tick Frequency**: `f_clk / (MAX + 1)`
- **Duty Cycle**: `1 / (MAX + 1)`

### Examples

| MAX Value | Counter Width | Period (cycles) | Tick Frequency |
|-----------|---------------|-----------------|----------------|
| 7 | 3 bits | 8 | f_clk/8 |
| 15 | 4 bits | 16 | f_clk/16 |
| 99 | 7 bits | 100 | f_clk/100 |
| 999 | 10 bits | 1000 | f_clk/1000 |

### Resource Usage

- **LUTs**: Approximately `$clog2(MAX+1)` LUTs for the counter
- **FFs**: `$clog2(MAX+1)` flip-flops for the counter register
- **Logic Levels**: Single level for tick generation

### Maximum Frequency

- **Maximum Frequency**: Limited by counter increment logic
- **Reset Recovery**: One clock cycle after reset deassertion
- **Propagation Delay**: Tick output has minimal combinational delay

### Power Optimization

- **Clock Gating**: Consider gating when tick output not needed
- **Reset Strategy**: Asynchronous reset reduces reset tree loading
- **Parameter Selection**: Smaller MAX values reduce power consumption

## Usage Examples

### 1. Basic Timer (1ms tick at 100MHz)

```systemverilog
counter #(
    .MAX(99999)  // 100,000 cycles = 1ms at 100MHz
) timer_1ms (
    .clk(clk_100mhz),
    .rst_n(rst_n),
    .tick(tick_1ms)
);
```

### 2. Heartbeat Generator (1Hz at 50MHz)

```systemverilog
counter #(
    .MAX(49999999)  // 50M cycles = 1 second at 50MHz
) heartbeat (
    .clk(clk_50mhz),
    .rst_n(rst_n),
    .tick(heartbeat_1hz)
);
```

### 3. Simple Divider (Divide by 8)

```systemverilog
counter #(
    .MAX(7)  // 8 cycles total
) div8 (
    .clk(clk_in),
    .rst_n(rst_n),
    .tick(clk_div8)
);
```

1. **Periodic Timers**: Generating regular time intervals
2. **Clock Division**: Creating slower clock enables
3. **Timeout Generation**: Watchdog timers and timeouts
4. **Sampling Control**: Periodic data sampling triggers
5. **LED Blinking**: Visual indicators and status displays
6. **Protocol Timing**: Communication protocol timeouts

## Testing

### Test Scenarios

1. **Basic Counting**: Verify counting from 0 to MAX
2. **Wrap Behavior**: Confirm return to zero after MAX
3. **Tick Generation**: Verify single-cycle tick pulse
4. **Reset Functionality**: Test asynchronous reset operation
5. **Parameter Sweep**: Test various MAX values

### Coverage Points

- Counter reaches MAX value
- Counter wraps from MAX to 0
- Tick pulse generation timing
- Reset during counting operation

## Design Notes

### Parameter Constraints

```systemverilog
initial begin
    assert (MAX > 0) else $error("MAX must be positive");
    assert (MAX < 2**31) else $warning("Large MAX may impact synthesis");
end
```

### Optimization Hints

- **Binary MAX Values**: Powers of 2 minus 1 optimize better (7, 15, 31, etc.)
- **Tool Directives**: Consider synthesis attributes for timing-critical paths
- **Reset Inference**: Ensure reset is properly inferred as asynchronous

### Limitations

1. **No Enable Control**: Always counting when not in reset
2. **Up-Counter Only**: Cannot count down or bidirectionally
3. **Fixed Increment**: Always increments by 1
4. **No Load Capability**: Cannot load arbitrary values
5. **Single Output**: Only provides tick signal, not count value

Know these going in. If you need any of them, you want `counter_load_clear` — don't bolt an enable onto this one and call it done.

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 15 |
| Combinational cells | 78 |
| Area excluding SRAMs | 12.28 um^2 (sequential 5.47, combinational 6.81) |

: counter ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **counter_load_clear** - Adds load and clear functionality
- **counter_bin** - Specialized for FIFO applications
- **counter_freq_invariant** - Frequency-independent timing
- **clock_pulse** - Similar functionality with different interface

## References

- No peer paper — a free-running modulo-(MAX+1) counter with terminal-count tick is a standard technique with no defensible single origin (marked "standard technique" in the references index).
- Roy, S. *Advanced Digital System Design*, Springer, ch. 4 "Basic Sequential Circuits", §4.6 "Synchronous Counter Design" — textbook treatment (secondary source).
- Indexed in `rtl/common/references/README.md`

## Navigation

- **[← Back to rtl-common Index](index.md)**
- **[← Back to Main Documentation Index](../index.md)**
