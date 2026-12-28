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

# Binary Counter for FIFOs

## Overview

The `counter_bin` module is a binary counter with one job: FIFO (First-In-First-Out) buffer addressing. Instead of a plain wrap, it inverts the MSB and clears the lower bits when it reaches the maximum value. That folded counting pattern is exactly what circular buffer management wants — the MSB becomes your lap marker.

## Module Interface
```systemverilog
module counter_bin #(
    parameter int WIDTH = 5,
    parameter int MAX   = 10
) (
    input  logic             clk,
    input  logic             rst_n,
    input  logic             enable,
    output logic [WIDTH-1:0] counter_bin_curr,
    output logic [WIDTH-1:0] counter_bin_next
);
```

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `WIDTH` | `int` | `5` | Total width of the counter in bits |
| `MAX` | `int` | `10` | Maximum count value before special wrap behavior |

`WIDTH` must be ≥ 2 for proper MSB inversion operation, and it determines the counter's bit width and maximum representable value.

`MAX` ranges from `2` to `2^(WIDTH-1)` **inclusive**. The RTL computes
`w_max_val = (MAX-1)` in `WIDTH-1` bits, and `MAX-1 = 2^(WIDTH-1)-1` fits
exactly, so `MAX = 2^(WIDTH-1)` is legal (the doc's own validation asserts
`MAX <= 2**(WIDTH-1)`, and both examples use it: `#(.WIDTH(4), .MAX(8))` and
`#(.WIDTH(11), .MAX(1024))`). This matters because power-of-2 FIFO depths sit
exactly at `MAX = 2^(WIDTH-1)`. The one hard constraint: `MAX-1` must fit within the lower `WIDTH-1` bits.

## Ports

### Inputs

| Port | Width | Description |
|------|-------|-------------|
| `clk` | 1 | System clock input |
| `rst_n` | 1 | Active-low asynchronous reset |
| `enable` | 1 | Counter enable control |

### Outputs

| Port | Width | Description |
|------|-------|-------------|
| `counter_bin_curr` | WIDTH | Current counter value (registered) |
| `counter_bin_next` | WIDTH | Next counter value (combinational) |

## Functional Description

### Block diagram

![counter_bin block diagram](../assets/rtl-common/graphviz/counter_bin.png)

`enable` drives the next-state logic, which holds, increments, or wraps the
low `WIDTH-1` bits to 0 at `MAX-1` while inverting the MSB. That MSB is the
lap bit a FIFO compares to tell full from empty. The next value loads
`counter_bin_curr`, which climbs the right edge back into the logic. The next
value also leaves directly as the combinational `counter_bin_next`.

### Internal Signals

```systemverilog
logic [WIDTH-2:0] w_max_val;
assign w_max_val = (WIDTH-1)'(MAX - 1);
```

### Special Wrap Logic

Here's the wrap behavior that makes this a FIFO counter rather than a generic one:

```systemverilog
always_comb begin
    if (enable) begin
        if (counter_bin_curr[WIDTH-2:0] == w_max_val)
            counter_bin_next = {~counter_bin_curr[WIDTH-1], {(WIDTH - 1){1'b0}}};
        else
            counter_bin_next = counter_bin_curr + 1;
    end else begin
        counter_bin_next = counter_bin_curr;
    end
end
```

### Normal Counting

When `counter_bin_curr[WIDTH-2:0] < MAX-1`, nothing exotic happens:
- Counter increments normally by 1
- MSB remains unchanged
- Standard binary counting behavior

### Wrap Condition

When `counter_bin_curr[WIDTH-2:0] == MAX-1`:
- MSB is inverted: `~counter_bin_curr[WIDTH-1]`
- Lower bits are cleared: `{(WIDTH-1){1'b0}}`
- Creates a "folded" counting pattern

### Enable Control

- When `enable = 1`: Counter operates normally
- When `enable = 0`: Counter holds current value

### FIFO Application Context

### Address Generation

This pattern earns its keep in FIFO addressing because:
1. **Circular Addressing**: Lower bits provide circular buffer addresses
2. **Overflow Detection**: MSB toggles indicate buffer wrap-around
3. **Full/Empty Logic**: Comparing MSBs between read/write pointers

### FIFO Pointer Comparison

```systemverilog
// FIFO empty when pointers exactly equal
assign fifo_empty = (rd_ptr == wr_ptr);

// FIFO full when addresses equal but MSBs differ
assign fifo_full = (rd_ptr[WIDTH-2:0] == wr_ptr[WIDTH-2:0]) && 
                   (rd_ptr[WIDTH-1] != wr_ptr[WIDTH-1]);
```

### Advanced Variants

### Address Extraction

```systemverilog
// Extract memory address (lower bits only)
assign mem_addr = counter_bin_curr[WIDTH-2:0];

// Extract wrap flag (MSB only)
assign wrap_flag = counter_bin_curr[WIDTH-1];
```

### Gray Code Conversion

For asynchronous FIFOs, convert to Gray code:
```systemverilog
logic [WIDTH-1:0] gray_ptr;
bin2gray #(.WIDTH(WIDTH)) b2g (
    .binary(counter_bin_curr),
    .gray(gray_ptr)
);
```
## Timing Characteristics

This module is **sequential**: it contains clocked logic (via `always_ff` or
the repository's `ALWAYS_FF_RST` macro) and therefore holds state. Outputs
driven from those blocks are registered and appear one clock after the inputs
that produced them.

Per-path cycle counts are not enumerated here; read the block that drives the
signal you care about. No synthesis frequency or area figures are quoted --
none have been measured against a target device.

Timing closure is therefore a question of the surrounding logic's slack, not of
this module's cycle count. No synthesis figures are quoted; none have been
measured.

---

### Timing

- **Enable to Next**: Single logic level
- **Current to Next**: Increment/wrap logic depth
- **Critical Path**: Wrap detection and MSB inversion
- **Setup Time**: Standard flip-flop requirements
- **Clock-to-Q**: Standard flip-flop propagation
- **Reset Recovery**: One cycle after reset deassertion

### Maximum Frequency

- **Limiting Factor**: Wrap detection and MSB inversion logic
- **Typical Performance**: 300-500 MHz in modern FPGAs
- **Optimization**: Consider registering intermediate signals for high speed

### Power Consumption

- **Dynamic Power**: Proportional to toggle rate
- **Optimization**: Use enable signal to reduce unnecessary toggles
- **Clock Gating**: Gate clock when FIFO operations are idle

## Usage Examples

### 1. Small FIFO Buffer (8 entries)

```systemverilog
counter_bin #(
    .WIDTH(4),    // 4-bit counter
    .MAX(8)       // 8 entries (0-7)
) wr_ptr_counter (
    .clk(clk),
    .rst_n(rst_n),
    .enable(wr_enable),
    .counter_bin_curr(wr_ptr),
    .counter_bin_next(wr_ptr_next)
);
```

### 2. Large FIFO Buffer (1024 entries)

```systemverilog
counter_bin #(
    .WIDTH(11),   // 11-bit counter (10 bits address + 1 MSB)
    .MAX(1024)    // 1024 entries (0-1023)
) rd_ptr_counter (
    .clk(clk),
    .rst_n(rst_n), 
    .enable(rd_enable),
    .counter_bin_curr(rd_ptr),
    .counter_bin_next(rd_ptr_next)
);
```

### 3. Asymmetric FIFO

```systemverilog
// Write pointer - 16 entries
counter_bin #(.WIDTH(5), .MAX(16)) wr_cnt (...);

// Read pointer - different size for width conversion
counter_bin #(.WIDTH(6), .MAX(32)) rd_cnt (...);
```

### Counting Sequence Example

### Configuration: WIDTH=4, MAX=6

```
Initial:  0000 (MSB=0, lower=000)
         0001
         0010
         0011
         0100
         0101  <- MAX-1 reached
Wrap:    1000  <- MSB inverted (0→1), lower bits cleared
         1001
         1010
         1011
         1100
         1101  <- MAX-1 reached again
Wrap:    0000  <- MSB inverted (1→0), lower bits cleared
```

### Pattern Analysis

- **First Half**: MSB=0, counts 0 to MAX-1
- **Second Half**: MSB=1, counts 0 to MAX-1
- **Full Cycle**: 2×MAX states total
## Testing

### Test Scenarios

1. **Basic Increment**: Verify normal counting behavior
2. **Wrap Boundary**: Test MSB inversion at MAX-1
3. **Enable Control**: Verify hold behavior when disabled
4. **Reset Operation**: Confirm proper reset to zero
5. **Full Sequence**: Complete cycle through all states

### Coverage Points

```systemverilog
covergroup counter_bin_cg @(posedge clk);
    cp_lower_bits: coverpoint counter_bin_curr[WIDTH-2:0] {
        bins all_values[] = {[0:MAX-1]};
    }
    cp_msb: coverpoint counter_bin_curr[WIDTH-1] {
        bins low = {0};
        bins high = {1};
    }
    cp_wrap: coverpoint (counter_bin_curr[WIDTH-2:0] == w_max_val);
    cp_enable: coverpoint enable;
endcovergroup
```

## Design Notes

### Resource Utilization

- **Flip-Flops**: WIDTH registers for current counter
- **LUTs**: Increment, wrap detection, and MSB inversion logic
- **Optimization**: Synthesis tools typically optimize the wrap logic efficiently

### Timing Optimization

```systemverilog
// Optional: Pipeline for high-frequency operation
logic [WIDTH-1:0] counter_bin_pipe;
always_ff @(posedge clk) begin
    counter_bin_pipe <= counter_bin_next;
end
```

### Parameter Validation

```systemverilog
initial begin
    assert (WIDTH >= 2) 
        else $error("WIDTH must be at least 2 for MSB operation");
    assert (MAX <= (2**(WIDTH-1))) 
        else $error("MAX too large for given WIDTH");
    assert (MAX > 0) 
        else $error("MAX must be positive");
end
```

### Common Issues and Solutions

**Issue 1: Incorrect FIFO Size**
- **Problem**: MAX parameter doesn't match actual FIFO depth
- **Solution**: Ensure MAX equals the number of FIFO entries

**Issue 2: Width Mismatch**
- **Problem**: WIDTH too small for MAX value
- **Solution**: Set WIDTH ≥ `$clog2(2*MAX)` for full range

**Issue 3: Timing Violations**
- **Problem**: Wrap logic creates long combinational paths
- **Solution**: Pipeline the next value calculation or reduce MAX

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 5 |
| Combinational cells | 36 |
| Area excluding SRAMs | 5.18 um^2 (sequential 1.82, combinational 3.35) |

: counter_bin ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **counter_bingray** - Provides both binary and Gray code outputs
- **counter** - Basic counter without wrap behavior
- **counter_load_clear** - Loadable counter with different wrap behavior
- Standard FIFO controllers that use this addressing scheme

## References

- Cummings, C.E. "Simulation and Synthesis Techniques for Asynchronous FIFO Design." *SNUG San Jose*, 2002 (canonical non-peer conference paper) — FIFO style #1: pointers one bit wider than the address, empty when the pointers are equal, full when they differ only in the wrap (MSB) bit, the full/empty test this counter's MSB-inverting wrap exists to serve. The non-power-of-2 wrap (clear the low bits and invert the MSB at MAX-1) is repo practice.
- Roy, S. *Advanced Digital System Design*, Springer, ch. 4 "Basic Sequential Circuits", §4.6 "Synchronous Counter Design" — textbook treatment (secondary source).
- Indexed in `rtl/common/references/README.md` (PDF archived once, under `rtl/cdc/references/AsyncFifoGrayPointers__Cummings2002.pdf`)

## Navigation

- **[← Back to rtl-common Index](index.md)**
- **[← Back to Main Documentation Index](../index.md)**
