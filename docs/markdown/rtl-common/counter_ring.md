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

# Ring Counter

## Overview

The `counter_ring` module is the classic ring counter: a single '1' bit circulating through a shift register. The result is a one-hot encoded sequence — exactly what you want for sequential enable signals, walking LED patterns, or multi-phase operations where precisely one stage may be active at a time.

## Module Interface
```systemverilog
module counter_ring #(
    parameter int WIDTH = 4
) (
    input  wire             clk,
    input  wire             rst_n,
    input  wire             enable,
    output reg  [WIDTH-1:0] ring_out
);
```

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `WIDTH` | `int` | `4` | Number of stages in the ring counter |

`WIDTH` must be `>= 2`. At WIDTH=1 the rotate expression
`{ring_out[0], ring_out[WIDTH-1:1]}` becomes the illegal reversed
part-select `ring_out[0:1]` and the module does not elaborate. The counter
generates WIDTH unique states, with a single '1' bit rotating through WIDTH positions.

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
| `ring_out` | WIDTH | Ring counter output (one-hot encoded) |

## Functional Description

### Block diagram

![counter_ring block diagram](../assets/rtl-common/graphviz/counter_ring.png)

A single 1 rotates one place right on each enabled clock. Reset sets bit 0,
so exactly one bit is high from the first cycle. The register feeds back up
the right edge into the rotate logic, and `ring_out` leaves as a one-hot
vector cycling through `WIDTH` states.

### Ring Counter Principle

A ring counter is just a circular shift register:
- **Initialization**: Single '1' bit in LSB position
- **Operation**: The '1' bit rotates right each clock cycle
- **Feedback**: LSB connects back to MSB (no inversion)
- **States**: WIDTH unique one-hot states

### Mathematical Representation

For each clock cycle when enabled (`ring_out <= {ring_out[0], ring_out[WIDTH-1:1]}`):

```
ring_out[i] = ring_out[i+1]  for i = 0 to WIDTH-2
ring_out[WIDTH-1] = ring_out[0]
```

From reset `0001` this gives `0001 -> 1000 -> 0100 -> 0010 -> 0001`, matching
the state tables below.

### Core Logic

```systemverilog
always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
        ring_out <= 'b1;  // Initialize with LSB set
    end else if (enable) begin
        // Right rotate operation
        ring_out <= {ring_out[0], ring_out[WIDTH-1:1]};
    end
end
```

### Operation Breakdown

1. **Reset State**: `ring_out = 'b1` (only LSB set)
2. **Rotation**: `{ring_out[0], ring_out[WIDTH-1:1]}`
   - LSB becomes new MSB
   - All other bits shift right (toward the LSB)
3. **Enable Control**: Only advances when `enable` is high
4. **Circular**: After WIDTH cycles, returns to initial state

### State Sequences

### 4-bit Ring Counter (WIDTH=4)

| Step | ring_out | Binary | One-Hot Position |
|------|----------|--------|------------------|
| 0 | 0001 | Reset state | Position 0 active |
| 1 | 1000 | After 1 clock | Position 3 active |
| 2 | 0100 | After 2 clocks | Position 2 active |
| 3 | 0010 | After 3 clocks | Position 1 active |
| 4 | 0001 | After 4 clocks | Back to start |

### 3-bit Ring Counter (WIDTH=3)

| Step | ring_out | Active Stage |
|------|----------|--------------|
| 0 | 001 | Stage 0 |
| 1 | 100 | Stage 2 |
| 2 | 010 | Stage 1 |
| 3 | 001 | Stage 0 (repeat) |

### 8-bit Ring Counter Example

```
Step 0: 00000001 (Stage 0)
Step 1: 10000000 (Stage 7)
Step 2: 01000000 (Stage 6)
Step 3: 00100000 (Stage 5)
Step 4: 00010000 (Stage 4)
Step 5: 00001000 (Stage 3)
Step 6: 00000100 (Stage 2)
Step 7: 00000010 (Stage 1)
Step 8: 00000001 (Stage 0) - Cycle repeats
```

### Properties and Characteristics

### One-Hot Encoding

Ring counters hand you one-hot encoding for free:
- **Exactly One Bit Set**: Always exactly one bit is '1'
- **Unique States**: Each state is distinctly different
- **Easy Decode**: No additional decoding logic needed
- **Glitch-Free**: Clean transitions between states

### Self-Correcting Behavior

An honest word about self-correction — ring counters mostly don't:
- **All Zeros**: Will remain stuck (not self-correcting)
- **Multiple Ones**: Will maintain multiple bits indefinitely
- **Single One**: Will operate correctly

If an upset can land you in an illegal state, see the self-correcting variant under Advanced Variants.

### Comparison with Other Counters

| Counter Type | States | Decode Logic | One-Hot | Power |
|--------------|--------|--------------|---------|-------|
| Binary | 2^N | Complex | No | Low |
| Gray | 2^N | Moderate | No | Low |
| Johnson | 2×N | Moderate | No | Low |
| Ring | N | None | Yes | Medium |

### Advanced Variants

### 1. Self-Correcting Ring Counter

```systemverilog
// Add error correction for stuck states
logic error_detected;
logic [WIDTH-1:0] corrected_ring;

assign error_detected = (ring_out == 'b0) || ($countones(ring_out) != 1);

always_comb begin
    if (error_detected)
        corrected_ring = 'b1;  // Force to valid state
    else
        corrected_ring = ring_out;
end
```

### 2. Bidirectional Ring Counter

```systemverilog
logic direction;  // 0 = right, 1 = left

always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
        ring_out <= 'b1;
    end else if (enable) begin
        if (direction)
            // Left rotate
            ring_out <= {ring_out[WIDTH-2:0], ring_out[WIDTH-1]};
        else
            // Right rotate
            ring_out <= {ring_out[0], ring_out[WIDTH-1:1]};
    end
end
```

### 3. Programmable Ring Counter

```systemverilog
logic [WIDTH-1:0] init_pattern;
logic load_pattern;

always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
        ring_out <= 'b1;
    end else if (load_pattern) begin
        ring_out <= init_pattern;
    end else if (enable) begin
        ring_out <= {ring_out[0], ring_out[WIDTH-1:1]};
    end
end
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

### Maximum Frequency

- **Typical**: 400-600 MHz in modern FPGAs
- **Limitation**: Shift register timing
- **Advantage**: Very simple logic path

### Power Consumption

- **Dynamic**: Proportional to switching frequency
- **Optimization**: Higher switching than binary counters
- **Trade-off**: Simplicity vs. power efficiency

## Usage Examples

### 1. Sequential Enable Generator

```systemverilog
counter_ring #(
    .WIDTH(4)
) seq_enable (
    .clk(clk),
    .rst_n(rst_n),
    .enable(sequence_active),
    .ring_out(stage_enables)
);

// Use each bit as an enable for different stages
assign stage0_enable = stage_enables[0];
assign stage1_enable = stage_enables[1];
assign stage2_enable = stage_enables[2];
assign stage3_enable = stage_enables[3];

// Example: Pipeline stage control
always_ff @(posedge clk) begin
    if (stage0_enable) stage0_data <= input_data;
    if (stage1_enable) stage1_data <= process_stage0(stage0_data);
    if (stage2_enable) stage2_data <= process_stage1(stage1_data);
    if (stage3_enable) output_data <= process_stage2(stage2_data);
end
```

### 2. LED Chaser Display

```systemverilog
// Create walking LED pattern
counter_ring #(
    .WIDTH(8)
) led_chaser (
    .clk(slow_clk),          // ~2Hz for visible effect
    .rst_n(rst_n),
    .enable(chase_enabled),
    .ring_out(led_pattern)
);

// Connect directly to LEDs
assign leds[7:0] = led_pattern;

// Optional: Bidirectional chaser
logic direction;
logic [7:0] led_display;

always_comb begin
    if (direction)
        led_display = led_pattern;
    else
        led_display = {led_pattern[0], led_pattern[7:1]}; // Reverse
end
```

### 3. Memory Bank Sequencer

```systemverilog
counter_ring #(
    .WIDTH(4)
) bank_sequencer (
    .clk(clk),
    .rst_n(rst_n),
    .enable(memory_active),
    .ring_out(bank_select)
);

// Memory bank control
logic [3:0] bank_cs_n;
assign bank_cs_n = ~bank_select;  // Active low chip selects

// Example: Round-robin memory access
always_comb begin
    mem_addr = base_addr;
    mem_data_out = 32'h0;

    case (bank_select)
        4'b0001: begin
            mem_addr = bank0_addr;
            mem_data_out = bank0_data;
        end
        4'b0010: begin
            mem_addr = bank1_addr;
            mem_data_out = bank1_data;
        end
        4'b0100: begin
            mem_addr = bank2_addr;
            mem_data_out = bank2_data;
        end
        4'b1000: begin
            mem_addr = bank3_addr;
            mem_data_out = bank3_data;
        end
    endcase
end
```

### 4. State Machine Controller

```systemverilog
// Simple state machine using ring counter
counter_ring #(
    .WIDTH(5)
) state_machine (
    .clk(clk),
    .rst_n(rst_n),
    .enable(state_advance),
    .ring_out(current_state)
);

// Decode states
assign state_idle    = current_state[0];
assign state_request = current_state[1];
assign state_wait    = current_state[2];
assign state_active  = current_state[3];
assign state_done    = current_state[4];

// State machine logic
always_ff @(posedge clk) begin
    case (1'b1)  // One-hot case statement
        state_idle:    state_advance <= start_request;
        state_request: state_advance <= request_granted;
        state_wait:    state_advance <= ready_signal;
        state_active:  state_advance <= operation_complete;
        state_done:    state_advance <= 1'b1;  // Always advance from done
        default:       state_advance <= 1'b0;
    endcase
end
```

### 5. Clock Domain Multiplexer

```systemverilog
// Sequentially select different clock domains
counter_ring #(
    .WIDTH(3)
) clk_mux_ctrl (
    .clk(control_clk),
    .rst_n(rst_n),
    .enable(mux_advance),
    .ring_out(clk_select)
);

// Clock multiplexer (use proper clock muxing in real design)
logic selected_clk;
always_comb begin
    case (clk_select)
        3'b001: selected_clk = clk_domain_0;
        3'b010: selected_clk = clk_domain_1;
        3'b100: selected_clk = clk_domain_2;
        default: selected_clk = 1'b0;
    endcase
end
```

## Testing

### Test Scenarios

1. **Reset Behavior**: Verify initialization to single '1' bit
2. **Rotation Sequence**: Check complete WIDTH-step cycle
3. **Enable Control**: Test hold behavior when disabled
4. **One-Hot Property**: Ensure exactly one bit set always
5. **Cycle Completion**: Verify return to initial state

### Coverage Model

```systemverilog
covergroup ring_cg @(posedge clk);
    cp_ring_state: coverpoint ring_out {
        bins valid_states[] = {1, 2, 4, 8, 16, 32, 64, 128}; // For WIDTH=8
        bins invalid_states[] = default;
    }

    cp_enable: coverpoint enable {
        bins enabled = {1};
        bins disabled = {0};
    }

    cp_one_hot: coverpoint $countones(ring_out) {
        bins exactly_one = {1};
        bins zero = {0};
        bins multiple = {[2:WIDTH]};
    }

    // Verify complete cycle
    cp_transitions: coverpoint ring_out {
        bins cycle[] = (1 => 8), (8 => 4), (4 => 2), (2 => 1); // For WIDTH=4
    }
endcovergroup
```

### Assertions

```systemverilog
// Exactly one bit should be set (except during reset)
property one_hot_property;
    @(posedge clk) disable iff (!rst_n)
    $countones(ring_out) == 1;
endproperty

// After reset, should start with LSB set
property reset_state;
    @(posedge clk)
    $rose(rst_n) |-> ring_out == 1;
endproperty

// When enabled, should rotate right
property rotation_property;
    @(posedge clk) disable iff (!rst_n)
    enable |=> ring_out == {$past(ring_out[0]), $past(ring_out[WIDTH-1:1])};
endproperty

assert property (one_hot_property);
assert property (reset_state);
assert property (rotation_property);
```

## Design Notes

### Resource Utilization

- **Flip-Flops**: WIDTH registers
- **LUTs**: Minimal - just shift logic
- **Routing**: Simple interconnections

### Optimization Tips

```systemverilog
// Use SRL (Shift Register LUT) inference when appropriate
(* SRL_STYLE = "register" *) reg [WIDTH-1:0] ring_out;

// For very wide counters, consider using dedicated shift register primitives
```

### Timing Considerations

- **Clock Skew**: Ensure clean clock distribution
- **Setup/Hold**: Standard flip-flop requirements
- **Routing Delay**: Minimal due to simple structure

### Common Pitfalls

**1. Invalid Initial States**

```systemverilog
// Problem: Multiple bits set
ring_out <= 4'b1001;  // Invalid - two bits set

// Solution: Use proper initialization
ring_out <= 4'b0001;  // Valid - exactly one bit
```

**2. Stuck at Zero**

```systemverilog
// Problem: All zeros state
if (ring_out == 'b0) begin
    ring_out <= 'b1;  // Force recovery
end
```

**3. Width Mismatch**

```systemverilog
// Problem: Initialization doesn't match width
parameter WIDTH = 8;
ring_out <= 4'b0001;  // Wrong - should be 8'b00000001

// Solution: Use proper width
ring_out <= 'b1;      // Correct - sized automatically
```

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 4 |
| Combinational cells | 17 |
| Area excluding SRAMs | 2.87 um^2 (sequential 1.46, combinational 1.41) |

: counter_ring ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **counter_johnson** - Twisted-ring counter with 2×WIDTH states
- **counter_bingray** - Binary/Gray counter for different applications
- Standard shift register implementations
- One-hot state machines

## References

- No peer paper — the one-hot ring (shift-register) counter is a standard technique with no defensible single origin (marked "standard technique" in the references index).
- Roy, S. *Advanced Digital System Design*, Springer, ch. 4 "Basic Sequential Circuits", §4.9 "Shift Register Counters" (ring counter) — textbook treatment (secondary source).
- Indexed in `rtl/common/references/README.md`

## Navigation

- **[← Back to rtl-common Index](index.md)**
- **[← Back to Main Documentation Index](../index.md)**
