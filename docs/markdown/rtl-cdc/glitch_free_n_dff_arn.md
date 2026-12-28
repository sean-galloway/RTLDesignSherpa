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

# glitch_free_n_dff_arn

## Overview

This is the synchronizer the rest of the CDC toolbox is built on: a parameterized multi-stage flip-flop chain for safe clock domain crossing (CDC). You set the stage count and the width; the configurable flip-flop stages knock down metastability risk while your data makes the jump between asynchronous clock domains intact.

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `FLOP_COUNT` | `int` | 3 | Number of synchronizer flip-flop stages |
| `WIDTH` | `int` | 4 | Data width in bits |

## Ports

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `clk` | Input | 1 | Destination domain clock |
| `rst_n` | Input | 1 | Destination domain active-low reset |
| `d` | Input | WIDTH | Input data from source clock domain |
| `q` | Output | WIDTH | Synchronized output data in destination domain |

## Functional Description

### The Metastability Problem

When signals cross between asynchronous clock domains:

```
Source Clock     __|‾|__|‾|__|‾|__|‾|__
Data Change      ______|‾‾‾‾‾‾‾‾‾‾‾‾‾‾‾
Dest Clock       ___|‾|__|‾|__|‾|__|‾|_
Setup Violation?      ↑ Potential metastability
```

Metastability effects:

- **Undefined output**: Neither 0 nor 1, but an intermediate voltage
- **Extended resolution**: Takes longer than a normal clock period to settle
- **Propagation**: Can corrupt downstream logic
- **System failure**: Can take the entire design down

### Multi-Stage Synchronizer Solution

![glitch_free_n_dff_arn block diagram](../assets/rtl-cdc/graphviz/glitch_free_n_dff_arn.png)

`d` comes from any other clock domain and crosses into the `clk` domain at the
capture stage `r_q_array[0]`, the one flop that may go metastable. The
settling stages `r_q_array[1 .. FLOP_COUNT-1]` each give it another clock
period to resolve, and `q` is taken from the last stage. `rst_n` clears every
stage asynchronously.

Stage by stage:

1. **Stage 1 (FF1)**: Captures the source data — this is the one that may go metastable
2. **Stage 2 (FF2)**: Gives metastability time to resolve, low probability of propagation
3. **Stage 3+ (FFN)**: Further **increases** MTBF (Mean Time Between Failures) —
   each added stage gives metastability more time to resolve (see the ~1000×-per-
   stage table below)

### Packed Array Structure

```systemverilog
logic [FC-1:0][WIDTH-1:0] r_q_array;
```

- **Efficient storage**: Single declaration for all stages
- **Clear indexing**: `r_q_array[0]` is first stage, `r_q_array[FC-1]` is last
- **Synthesis friendly**: Maps well to FPGA/ASIC resources

### Shift Register Behavior

```systemverilog
always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
        // Reset all flip-flops to zero
        r_q_array <= {FC{{DW{1'b0}}}};
    end else begin
        // Load new data into first stage
        r_q_array[0] <= d;
        // Shift existing data through remaining stages
        for (int i = 1; i < FC; i++) begin
            r_q_array[i] <= r_q_array[i-1];
        end
    end
end
```

### Reset Behavior

- **Asynchronous reset** (active-low `rst_n`): the RTL uses
  `always_ff @(posedge clk or negedge rst_n)` (the "arn" suffix = async reset,
  active-low), driven by the destination-domain reset
- **Complete reset**: All stages reset to zero
- **Nested replication**: `{FC{{DW{1'b0}}}}` creates FC copies of DW zeros

### MTBF (Mean Time Between Failures) Analysis

The MTBF calculation:

```
MTBF = (e^(t_res/τ)) / (T₀ × f_clk × f_data)

Where:
- t_res = Resolution time available (clock period - setup - routing)
- τ     = Flip-flop metastability resolution time constant (~200ps typical)
- T₀    = Metastability aperture / window constant (device-specific, ~1e-12 s)
- f_clk = Destination clock frequency
- f_data = Data transition frequency
```

**τ appears ONLY in the exponent.** The denominator constant is `T₀`, not `τ` —
they are different device parameters and are not interchangeable. Both are
process/library specific: take them from the vendor's metastability
characterization data, not from a datasheet timing table.

The stage-count table below is a **rule of thumb** for relative improvement, not
a result derived from this formula. Use the formula only with real `τ`/`T₀`
values for your target device; otherwise rely on the table for sizing.

Stage count impact:

| Stages | Relative MTBF |
|--------|---------------|
| 1      | 1x (baseline) |
| 2      | ~1000x |
| 3      | ~1,000,000x |
| 4      | ~1,000,000,000x |

**Relative only, and deliberately so.** This table used to carry an absolute
column — Minutes / Hours / Years / Millennia — with no stated basis, and it
disagreed with this module's own RTL header (which claims ~10^6 hours at
FLOP_COUNT=2, about 114 years, where the table said "Hours") by roughly eight
orders of magnitude. Both figures were unsourced, so neither could be trusted
and the column is gone.

An absolute MTBF is a property of your device and your clock, not of this
module. If you need one, put your vendor's `tau` and `T0` into the formula above
with your real `f_clk` and `f_data`. If you do not have those numbers, use the
relative column for sizing and do not quote an absolute figure to anyone.

Practical guidelines:

- **2 stages**: Minimum for most applications
- **3 stages**: Recommended for high-reliability systems
- **4+ stages**: Extreme reliability requirements (aerospace, medical)

## Timing Characteristics

### Synchronizer Latency

- **Minimum latency**: 2 clock cycles (2-stage synchronizer)
- **General latency**: `FLOP_COUNT` clock cycles
- **Fixed delay**: Independent of data pattern

### Performance Impact

```systemverilog
// 2-stage: 2 cycle latency, good MTBF
glitch_free_n_dff_arn #(.FLOP_COUNT(2)) fast_sync (...);

// 3-stage: 3 cycle latency, excellent MTBF
glitch_free_n_dff_arn #(.FLOP_COUNT(3)) safe_sync (...);

// 4-stage: 4 cycle latency, extreme MTBF
glitch_free_n_dff_arn #(.FLOP_COUNT(4)) ultra_safe_sync (...);
```

## Usage Examples

### Reset Synchronizer Pattern

```systemverilog
// Asynchronous assert, synchronous deassert
logic reset_sync;
glitch_free_n_dff_arn #(.FLOP_COUNT(2), .WIDTH(1)) reset_sync_inst (
    .clk(dest_clk),
    .rst_n(1'b1),          // No reset feedback
    .d(~async_reset),      // Invert for active-low
    .q(reset_sync)
);

assign sync_reset_n = reset_sync & ~async_reset;
```

### Enable Signal Synchronization

```systemverilog
glitch_free_n_dff_arn #(.FLOP_COUNT(3), .WIDTH(1)) enable_sync (
    .clk(fast_clk),
    .rst_n(rst_n),
    .d(slow_enable),
    .q(fast_enable_sync)
);
```

### Status Flag Collection

```systemverilog
// Synchronize multiple independent status signals
glitch_free_n_dff_arn #(.FLOP_COUNT(2), .WIDTH(4)) status_sync (
    .clk(dest_clk),
    .rst_n(rst_n),
    .d({error_flag, done_flag, busy_flag, ready_flag}),
    .q({sync_error, sync_done, sync_busy, sync_ready})
);
```

## Design Notes

### Appropriate Use Cases

- **Control signals**: Reset, enable, mode switches
- **Slow status signals**: Error flags, configuration bits
- **Gray code pointers**: FIFO read/write pointers
- **Single-bit signals**: Generally safe for multi-bit if Gray coded

### Inappropriate Use Cases

- **High-speed data buses**: Use proper CDC techniques (handshaking, FIFOs)
- **Binary counters**: Multiple bits can transition simultaneously
- **Address buses**: Binary addresses are not CDC-safe
- **Clock signals**: Never synchronize clocks this way

### Multi-Bit Considerations

```systemverilog
// SAFE: Gray-coded FIFO pointers
glitch_free_n_dff_arn #(.WIDTH(5)) gray_sync (
    .d(gray_pointer),      // Gray code - only 1 bit changes
    .q(sync_gray_pointer)
);

// UNSAFE: Binary counter synchronization
// Don't do this - multiple bits can change simultaneously
glitch_free_n_dff_arn #(.WIDTH(8)) bad_sync (
    .d(binary_counter),    // Binary - multiple bit transitions
    .q(sync_counter)       // May capture inconsistent values
);
```

### Synthesis Considerations

On FPGA:

- **Dedicated resources**: Maps to flip-flop primitives
- **Placement**: Tools may place stages in different locations
- **Timing constraints**: Require proper CDC constraints

Timing constraints:

```tcl
# Constrain the synchronizer input as asynchronous
set_false_path -to [get_pins sync_inst/r_q_array[0]/D]

# Or set maximum delay if there's some relationship
set_max_delay -to [get_pins sync_inst/r_q_array[0]/D] 2.0
```

Optimization prevention:

```systemverilog
// Synthesis attributes to prevent optimization (one declaration, both attributes --
// two separate declarations of r_q_array do not compile)
(* ASYNC_REG = "TRUE", DONT_TOUCH = "TRUE" *) logic [FC-1:0][WIDTH-1:0] r_q_array;
```

### Debug Features

Flatten the array for waveform viewing:

```systemverilog
// Flatten array for waveform viewing
wire [(DW*FC)-1:0] flat_r_q;
genvar i;
generate
    for (i = 0; i < FC; i++) begin : gen_flatten_memory
        assign flat_r_q[i*DW+:DW] = r_q_array[i];
    end
endgenerate
```

Simulation visibility:

- **All stages visible**: Can observe data propagation through stages
- **Metastability injection**: Can inject X values for testing
- **Timing analysis**: Observe setup/hold violations

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 12 |
| Combinational cells | 16 |
| Area excluding SRAMs | 6.71 um^2 (sequential 4.37, combinational 2.33) |

: glitch_free_n_dff_arn ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **FIFO CDC modules**: Use this for pointer synchronization
- **Reset synchronizers**: Specialized CDC for reset signals
- **Handshake synchronizers**: For complex data CDC
- **Pulse synchronizers**: For single-cycle pulse CDC

## Testing

### Verification Strategies

Functional verification:

- **Data integrity**: Verify output eventually matches input
- **Reset behavior**: Check proper reset operation
- **Latency verification**: Confirm expected delay

Metastability testing:

```systemverilog
// Stress test with rapid data changes
initial begin
    forever begin
        @(posedge source_clk);
        d <= $random();
        #($random() % 100);  // Random timing
    end
end
```

Formal verification:

- **Eventually properties**: Data will eventually propagate
- **Reset properties**: Reset behavior verification
- **No X propagation**: Ensure no unknown values propagate

### Test Suite

From the test suite (`val/cdc/test_glitch_free_n_dff_arn.py`):

- **Key test scenarios**:
  - Test runner for glitch_free_n_dff_arn module
  - The glitch_free_n_dff_arn is a parameterized N-stage synchronizer for safe
  - clock domain crossing. It reduces metastability risk by passing signals
  - through multiple flip-flop stages.
  - Test Configurations:

Run levels come from the standard grid: `REG_LEVEL=GATE|FUNC|FULL` selects the
parameter set, `TEST_LEVEL` the per-test depth. Run the whole area with
`make -C val/cdc run-all-func-parallel`, never bare pytest for suites.

## References

- Chaney, T.J., Molnar, C.E. "Anomalous Behavior of Synchronizer and Arbiter Circuits." *IEEE Transactions on Computers*, C-22(4), Apr. 1973. DOI: [10.1109/T-C.1973.223730](https://doi.org/10.1109/T-C.1973.223730) — the observation of synchronizer metastability that the flop chain exists to contain.
- Veendrick, H.J.M. "The Behaviour of Flip-Flops Used as Synchronizers and Prediction of Their Failure Rate." *IEEE Journal of Solid-State Circuits*, 15(2), Apr. 1980. DOI: [10.1109/JSSC.1980.1051359](https://doi.org/10.1109/JSSC.1980.1051359) — the exponential MTBF model behind the `FLOP_COUNT` depth trade.
- Ginosar, R. "Metastability and Synchronizers: A Tutorial." *IEEE Design & Test of Computers*, 28(5), Sept./Oct. 2011. DOI: [10.1109/MDT.2011.113](https://doi.org/10.1109/MDT.2011.113) — peer-reviewed tutorial on the N-flop synchronizer this module implements.
- Cummings, C.E. "Synthesis and Scripting Techniques for Designing Multi-Asynchronous Clock Designs." *SNUG San Jose*, 2001 — two-flop synchronizer guidelines for RTL and one-module-per-crossing partitioning.
- Harris, S.L., Harris, D. *Digital Design and Computer Architecture, RISC-V Edition*, Morgan Kaufmann, 2022, ch. 3 "Sequential Logic Design", sec. 3.5.4-3.5.6 (metastability, synchronizers, resolution time) — textbook treatment (secondary source).
- Deschamps, J.-P., Sutter, G.D., Cantó, E. *Guide to FPGA Implementation of Arithmetic Functions*, Springer (LNEE 149), 2012, ch. 5 "Electronic Aspects of Digital Design" — sec. 5.2.3 "Metastability", 5.2.3.2 MTBF — textbook treatment (secondary source).
- Indexed in `rtl/cdc/references/README.md` (local PDF: `MetastabilitySynchronizers__Ginosar2011.pdf`, `MultiAsyncClockDesign__Cummings2001.pdf`)

## Navigation

- **[← Back to rtl-common Index](index.md)**
- **[← Back to Main Documentation Index](../index.md)**
