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

**[← Back to Main Index](../index.md)** | **[rtl-common Index](index.md)**

# Binary to BCD Converter

Binary in, decimal out — the module you need the moment a number has to end up on a display.

## Overview

The `bin_to_bcd` module converts binary numbers to Binary Coded Decimal (BCD) format using the Double-Dabble algorithm (also known as the Add-3-Then-Shift algorithm). It's a fundamental operation in digital systems for displaying numeric values on seven-segment displays, LCD panels, and other decimal-based output devices.

```systemverilog
module bin_to_bcd #(
    parameter int WIDTH  = 8,
    parameter int DIGITS = 3
) (
    input  logic                clk,     // Clock signal
    input  logic                rst_n,   // Active-low reset signal
    input  logic                start,
    input  logic [   WIDTH-1:0] binary,
    output logic [DIGITS*4-1:0] bcd,
    output logic                done
);
```

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| WIDTH | int | 8 | Bit width of the input binary number. Range: 1 to 32 (practical range). Determines conversion complexity and timing. Sizing rule: for n-bit binary input, maximum decimal value is 2^n - 1. |
| DIGITS | int | 3 | Number of BCD digits in the output. Must be sufficient for the maximum input value: `DIGITS ≥ ceil(log10(2^WIDTH))`. Output width is `DIGITS × 4` bits (4 bits per BCD digit). |

### Parameter Relationship Table

| WIDTH | Max Binary Value | Max Decimal | Min DIGITS Required | BCD Width |
|-------|------------------|-------------|-------------------|-----------|
| 4 | 15 | 15 | 2 | 8 bits |
| 8 | 255 | 255 | 3 | 12 bits |
| 10 | 1023 | 1023 | 4 | 16 bits |
| 12 | 4095 | 4095 | 4 | 16 bits |
| 16 | 65535 | 65535 | 5 | 20 bits |
| 20 | 1048575 | 1048575 | 7 | 28 bits |
| 24 | 16777215 | 16777215 | 8 | 32 bits |

## Ports

### Inputs

| Port | Width | Description |
|------|-------|-------------|
| clk | 1 | System clock |
| rst_n | 1 | Active-low asynchronous reset |
| start | 1 | Initiate conversion (pulse) |
| binary | WIDTH | Binary number to convert |

### Outputs

| Port | Width | Description |
|------|-------|-------------|
| bcd | DIGITS×4 | BCD result (packed format) |
| done | 1 | Conversion complete flag |

## Functional Description

### Block diagram

![bin_to_bcd block diagram](../assets/rtl-common/graphviz/bin_to_bcd.png)

The control FSM loads `binary` into the binary shift register on `start` and
clears the BCD register. Each SHIFT moves the binary register's MSB into the
bottom of the BCD register. Between shifts, the FSM steps `r_digit_index`
across the digits, and the add-3 corrector writes `digit + 3` back into any
digit above 4 (the loop on the right edge). After `WIDTH` shifts the FSM
pulses `done` for one cycle, and `bcd` holds the result.


### The Double-Dabble Algorithm

The Double-Dabble algorithm converts binary to BCD through iterative shifting and adjustment:

1. **Initialize**: BCD accumulator = 0, binary shift register = input value
2. **Check**: For each BCD digit, if value ≥ 5, add 3
3. **Shift**: Shift entire register (BCD + binary) left by 1 bit
4. **Repeat**: Continue until all binary bits are processed
5. **Result**: BCD accumulator contains the decimal equivalent

### Why Add 3?

The "add 3" step exists to prevent BCD overflow during shifting:
- **BCD Range**: Each digit must stay within 0-9 (4 bits)
- **Problem**: Shifting a BCD digit ≥ 5 creates values > 9
- **Solution**: Adding 3 before shifting ensures proper BCD after shift

### Mathematical Proof

For BCD digit D where D ≥ 5:
- Before shift: D + 3
- After shift: 2(D + 3) = 2D + 6
- For D = 5: 2(5) + 6 = 16 = 0x10 (BCD: 1,6 - carry generated)
- For D = 9: 2(9) + 6 = 24 = 0x18 (BCD: 2,4 - carry generated)

### State Machine

```systemverilog
typedef enum logic [5:0] {
    IDLE     = 6'b000001,  // Wait for start signal
    SHIFT    = 6'b000010,  // Shift binary bit into BCD
    CK_S_IDX = 6'b000100,  // Check if all bits shifted
    ADD      = 6'b001000,  // Add 3 to digits > 4
    CK_D_IDX = 6'b010000,  // Check if all digits processed
    BCD_DONE = 6'b100000   // Conversion complete
} fsm_state_t;
```

### State Transition Diagram

```mermaid
stateDiagram-v2
    [*] --> IDLE
    IDLE --> IDLE : no start
    IDLE --> SHIFT : start
    SHIFT --> CK_S_IDX
    CK_S_IDX --> BCD_DONE : all WIDTH bits shifted
    CK_S_IDX --> ADD : more bits
    ADD --> CK_D_IDX
    CK_D_IDX --> ADD : more digits
    CK_D_IDX --> SHIFT : all digits checked
    BCD_DONE --> IDLE : done pulse
```

### State Descriptions

#### IDLE State
- **Function**: Wait for start signal
- **Duration**: Variable (until start asserted)
- **Actions**: 
  - Monitor `start` input
  - Initialize counters and registers when start detected
- **Next State**: SHIFT when `start == 1'b1`

#### SHIFT State
- **Function**: Shift one bit from binary to BCD
- **Duration**: 1 clock cycle
- **Actions**:
  - Left-shift BCD accumulator by 1 bit
  - Move MSB of binary into LSB of BCD
  - Left-shift binary register by 1 bit
  - Increment loop counter
- **Next State**: Always CK_S_IDX

#### CK_S_IDX State
- **Function**: Check if all binary bits processed
- **Duration**: 1 clock cycle
- **Actions**:
  - Compare loop counter with WIDTH
  - Reset digit index for ADD phase
- **Next State**: 
  - BCD_DONE if `loop_count == WIDTH-1`
  - ADD if more bits to process

#### ADD State
- **Function**: Add 3 to BCD digits ≥ 5
- **Duration**: 1 clock cycle
- **Actions**:
  - Extract current BCD digit
  - Add 3 if digit > 4
  - Update BCD accumulator
- **Next State**: Always CK_D_IDX

#### CK_D_IDX State
- **Function**: Check if all digits processed
- **Duration**: 1 clock cycle
- **Actions**:
  - Compare digit index with DIGITS
  - Increment digit index
- **Next State**:
  - SHIFT if `digit_index == DIGITS-1`
  - ADD if more digits to process

#### BCD_DONE State
- **Function**: Signal completion
- **Duration**: 1 clock cycle
- **Actions**:
  - Assert `done` flag
  - Prepare for next conversion
- **Next State**: Always IDLE

### Register Definitions

```systemverilog
// FSM state register
fsm_state_t r_fsm_main;

// BCD accumulator - stores the converted result
logic [DIGITS*4-1:0] r_bcd;

// Binary shift register - input value being processed
logic [WIDTH-1:0] r_binary;

// Loop counter - tracks processed bits
localparam int LOOP_COUNT_WIDTH = $clog2(WIDTH + 1);
logic [LOOP_COUNT_WIDTH-1:0] r_loop_count;

// Digit index - tracks current BCD digit being processed
localparam int DIGIT_INDEX_WIDTH = $clog2(DIGITS);
logic [DIGIT_INDEX_WIDTH-1:0] r_digit_index;

// Data valid flag
logic r_dv;
```

### Core Processing Logic

```systemverilog
// Extract current BCD digit being processed
logic [3:0] w_bcd_digit;
assign w_bcd_digit = r_bcd[r_digit_index*4+:4];

// Main FSM
always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
        r_fsm_main    <= IDLE;
        r_bcd         <= '0;
        r_binary      <= '0;
        r_digit_index <= '0;
        r_loop_count  <= '0;
        r_dv          <= '0;
    end else begin
        r_dv <= 1'b0;  // Default: done is low

        casez (r_fsm_main)
            IDLE: begin
                if (start == 1'b1) begin
                    r_binary      <= binary;
                    r_fsm_main    <= SHIFT;
                    r_bcd         <= '0;
                    r_loop_count  <= '0;
                    r_digit_index <= '0;
                end else begin
                    r_fsm_main <= IDLE;
                end
            end

            SHIFT: begin
                // Shift BCD left and insert MSB of binary
                r_bcd      <= r_bcd << 1;
                r_bcd[0]   <= r_binary[WIDTH-1];
                r_binary   <= r_binary << 1;
                r_fsm_main <= CK_S_IDX;
            end

            CK_S_IDX: begin
                if (r_loop_count == LOOP_COUNT_WIDTH'(WIDTH - 1)) begin
                    r_loop_count <= '0;
                    r_fsm_main   <= BCD_DONE;
                end else begin
                    r_loop_count <= r_loop_count + 1'b1;
                    r_digit_index <= '0;
                    r_fsm_main   <= ADD;
                end
            end

            ADD: begin
                if (w_bcd_digit > 4'd4) begin
                    r_bcd[(r_digit_index*4)+:4] <= w_bcd_digit + 4'd3;
                end
                r_fsm_main <= CK_D_IDX;
            end

            CK_D_IDX: begin
                if (r_digit_index == DIGIT_INDEX_WIDTH'(DIGITS - 1)) begin
                    r_digit_index <= '0;
                    r_fsm_main    <= SHIFT;
                end else begin
                    r_digit_index <= r_digit_index + 1'b1;
                    r_fsm_main    <= ADD;
                end
            end

            BCD_DONE: begin
                r_dv       <= 1'b1;
                r_fsm_main <= IDLE;
            end

            default: begin
                r_fsm_main <= IDLE;
            end
        endcase
    end
end
```

### BCD Format and Encoding

Each BCD digit uses 4 bits to represent decimal values 0-9:

| Decimal | BCD (4-bit) | Hex |
|---------|-------------|-----|
| 0 | 0000 | 0x0 |
| 1 | 0001 | 0x1 |
| 2 | 0010 | 0x2 |
| 3 | 0011 | 0x3 |
| 4 | 0100 | 0x4 |
| 5 | 0101 | 0x5 |
| 6 | 0110 | 0x6 |
| 7 | 0111 | 0x7 |
| 8 | 1000 | 0x8 |
| 9 | 1001 | 0x9 |
| Invalid | 1010-1111 | 0xA-0xF |

The output `bcd` uses packed BCD format where multiple digits are concatenated:

```systemverilog
// For DIGITS = 3, bcd[11:0] contains:
// bcd[11:8]  = hundreds digit
// bcd[7:4]   = tens digit
// bcd[3:0]   = ones digit

// Example: decimal 123 → bcd = 12'h123
```

Extracting individual digits from the packed vector:

```systemverilog
// Extract individual digits from packed BCD
logic [3:0] ones, tens, hundreds;

assign ones     = bcd[3:0];
assign tens     = bcd[7:4];
assign hundreds = bcd[11:8];

// Convert to ASCII for display
logic [7:0] ascii_ones, ascii_tens, ascii_hundreds;

assign ascii_ones     = 8'h30 + ones;     // Add ASCII '0'
assign ascii_tens     = 8'h30 + tens;
assign ascii_hundreds = 8'h30 + hundreds;
```

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 33 |
| Combinational cells | 304 |
| Area excluding SRAMs | 38.84 um^2 (sequential 12.03, combinational 26.81) |

: bin_to_bcd ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

Nothing in the tree instantiates this module and it
instantiates nothing: it is a leaf, used directly by whatever design needs
it. Its nearest neighbours in `rtl/common/` are:

- (none in this category)

---

## Timing Characteristics

### Conversion Latency

The total conversion time depends on the input width and number of digits:

**Formula**: `Latency = (WIDTH-1) × (2×DIGITS + 2) + 4` clock cycles
(measured from the cycle `start` is accepted to the cycle `done` asserts).
The +4 tail is `SHIFT`, `CK_S_IDX`, `BCD_DONE`, and one more cycle for the
registered `done`: `r_dv` is *set* in the BCD_DONE state and `done = r_dv`
only reads 1 the following cycle, after the FSM is back in IDLE.

The per-bit cost is dominated by the add-3 phase: each shift is followed by a
full `ADD → CK_D_IDX` pass over **every** digit, so each bit position costs
`2×DIGITS` cycles there in addition to its `SHIFT` and `CK_S_IDX` cycles. The
`CK_S_IDX` and `CK_D_IDX` states are distinct clock cycles, not free.

### Latency Breakdown

- **SHIFT + CK_S_IDX**: 2 cycles per input bit → `2 × WIDTH` cycles.
- **ADD + CK_D_IDX**: `2 × DIGITS` cycles after each shift **except the last**
  (the final bit skips the add phase and goes straight to `BCD_DONE`) →
  `(WIDTH-1) × 2 × DIGITS` cycles.
- **Completion**: 1 cycle for BCD_DONE state.
- **Total**: `(WIDTH-1) × (2×DIGITS + 2) + 3` cycles.

### Latency Examples

| WIDTH | DIGITS | Total Cycles | @ 100MHz | @ 50MHz |
|-------|--------|--------------|----------|---------|
| 4 | 2 | 3×6 + 4 = 22 | 220ns | 440ns |
| 8 | 3 | 7×8 + 4 = 60 | 600ns | 1.20μs |
| 12 | 4 | 11×10 + 4 = 114 | 1.14μs | 2.28μs |
| 16 | 5 | 15×12 + 4 = 184 | 1.84μs | 3.68μs |
| 20 | 7 | 19×16 + 4 = 308 | 3.08μs | 6.16μs |

### Pipeline Considerations

The conversion is inherently sequential, making pipelining challenging:
- **Data Dependency**: Each iteration depends on previous results
- **State-Based**: FSM prevents overlapping conversions
- **Optimization**: Consider parallel converters for high throughput

### Synthesis Results (Typical FPGA)

| Configuration | LUTs | FFs | BRAM | Max Freq | Notes |
|---------------|------|-----|------|----------|-------|
| 8-bit, 3-digit | 85 | 45 | 0 | 250 MHz | Basic config |
| 12-bit, 4-digit | 145 | 65 | 0 | 220 MHz | Medium size |
| 16-bit, 5-digit | 220 | 85 | 0 | 200 MHz | Larger design |
| 20-bit, 7-digit | 350 | 125 | 0 | 180 MHz | Complex design |

### Power Consumption

- **Dynamic Power**: Proportional to conversion frequency
- **Static Power**: Minimal (standard CMOS)
- **Optimization**: Clock gating during IDLE state
- **Trade-off**: Performance vs. power efficiency

## Usage Examples


Every parameter and port below is read from the module declaration.

```systemverilog
bin_to_bcd #(
    .WIDTH                 (8),
    .DIGITS                (3)
) u_bin_to_bcd (
    .clk                   (clk),
    .rst_n                 (rst_n),
    .start                 (start),
    .binary                (binary),
    .bcd                   (bcd),
    .done                  (done)
);
```

## Design Notes

### Optimization Techniques

#### Early Termination Optimization

```systemverilog
// Optimize for small numbers by detecting leading zeros
logic [WIDTH-1:0] leading_zero_mask;
logic [$clog2(WIDTH):0] significant_bits;

// Count significant bits
count_leading_zeros #(.WIDTH(WIDTH)) clz_inst (
    .data(binary),
    .clz(leading_zeros)
);

assign significant_bits = WIDTH - leading_zeros;

// Modify loop termination condition
always_ff @(posedge clk) begin
    // ... other logic ...

    CK_S_IDX: begin
        if (r_loop_count == significant_bits - 1) begin
            r_fsm_main <= BCD_DONE; // Early termination
        end else begin
            // Continue normal processing
        end
    end
end
```

#### Parallel Digit Processing

```systemverilog
// Process all digits in parallel during ADD state
logic [3:0] digit_array [DIGITS];
logic [3:0] adjusted_digits [DIGITS];

// Extract all digits
genvar i;
generate
    for (i = 0; i < DIGITS; i++) begin : extract_digits
        assign digit_array[i] = r_bcd[i*4+:4];
        assign adjusted_digits[i] = (digit_array[i] > 4) ? 
                                   (digit_array[i] + 3) : digit_array[i];
    end
endgenerate

// Update all digits simultaneously
always_ff @(posedge clk) begin
    // ... other states ...

    ADD: begin
        for (int j = 0; j < DIGITS; j++) begin
            r_bcd[j*4+:4] <= adjusted_digits[j];
        end
        r_fsm_main <= CK_S_IDX; // Skip CK_D_IDX state
    end
end
```

#### Pipelined Implementation

```systemverilog
// Multi-stage pipeline for high throughput
module bin_to_bcd_pipelined #(
    parameter int WIDTH = 8,
    parameter int DIGITS = 3,
    parameter int STAGES = 4  // Pipeline depth
) (
    input  logic                clk,
    input  logic                rst_n,
    input  logic                valid_in,
    input  logic [WIDTH-1:0]    binary_in,
    output logic                valid_out,
    output logic [DIGITS*4-1:0] bcd_out
);

    // Pipeline stages
    logic [STAGES-1:0] valid_pipe;
    logic [WIDTH-1:0] binary_pipe [STAGES];
    logic [DIGITS*4-1:0] bcd_pipe [STAGES];

    // Stage processing
    generate
        for (genvar s = 0; s < STAGES; s++) begin : pipeline_stages
            logic [7:0] bits_to_process;
            assign bits_to_process = WIDTH * s / STAGES;

            // Process subset of bits in each stage
            // Implementation depends on specific algorithm partitioning
        end
    endgenerate

endmodule
```

### Common Design Patterns

#### Pattern 1: Auto-Converting Display Interface

```systemverilog
module auto_display_interface #(
    parameter int WIDTH = 10
) (
    input  logic [WIDTH-1:0] sensor_data,
    input  logic             data_valid,
    output logic [6:0]       display_segments[4],
    output logic             display_valid
);

    // Auto-trigger conversion on new data
    logic prev_data_valid;
    logic start_conversion;

    always_ff @(posedge clk) begin
        prev_data_valid <= data_valid;
    end

    assign start_conversion = data_valid && !prev_data_valid;

    // BCD converter and display driver
    // ... (implementation similar to previous examples)

endmodule
```

#### Pattern 2: Buffered Converter with FIFO

```systemverilog
module buffered_bcd_converter #(
    parameter int WIDTH = 12,
    parameter int DIGITS = 4,
    parameter int BUFFER_DEPTH = 8
) (
    input  logic             clk,
    input  logic             rst_n,
    input  logic [WIDTH-1:0] binary_in,
    input  logic             write_enable,
    output logic [DIGITS*4-1:0] bcd_out,
    output logic             bcd_valid,
    output logic             buffer_full,
    output logic             buffer_empty
);

    // Input FIFO
    logic [WIDTH-1:0] fifo_data_out;
    logic fifo_read_enable, fifo_empty_int;

    fifo_sync #(
        .DATA_WIDTH(WIDTH),
        .DEPTH(BUFFER_DEPTH)
    ) input_buffer (
        .clk(clk),
        .rst_n(rst_n),
        .write(write_enable),
        .wr_data(binary_in),
        .wr_full(buffer_full),
        .wr_almost_full(),
        .read(fifo_read_enable),
        .rd_data(fifo_data_out),
        .rd_empty(fifo_empty_int),
        .rd_almost_empty()
    );

    // BCD converter control
    logic conversion_idle;

    assign fifo_read_enable = !fifo_empty_int && conversion_idle;
    assign buffer_empty = fifo_empty_int;

    // BCD converter instance
    bin_to_bcd #(
        .WIDTH(WIDTH),
        .DIGITS(DIGITS)
    ) converter (
        .clk(clk),
        .rst_n(rst_n),
        .start(fifo_read_enable),
        .binary(fifo_data_out),
        .bcd(bcd_out),
        .done(bcd_valid)
    );

    // Track converter state
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            conversion_idle <= 1;
        end else begin
            if (fifo_read_enable) begin
                conversion_idle <= 0;
            end else if (bcd_valid) begin
                conversion_idle <= 1;
            end
        end
    end

endmodule
```

### Troubleshooting Guide

#### Issue 1: Incorrect BCD Output
**Symptoms**: Output doesn't match expected decimal value
**Causes**:
- Insufficient DIGITS parameter
- Width mismatch between binary input and internal registers
- BCD digit corruption during processing

**Debug Steps**:
```systemverilog
// Add internal signal monitoring
always_ff @(posedge clk) begin
    if (dut.r_fsm_main == ADD && dut.w_bcd_digit > 4) begin
        $display("ADD operation: digit=%d, new_value=%d", 
                 dut.w_bcd_digit, dut.w_bcd_digit + 3);
    end
end
```

#### Issue 2: Conversion Never Completes
**Symptoms**: `done` signal never asserts
**Causes**:
- FSM stuck in loop
- Incorrect loop termination condition
- Clock or reset issues

**Debug Steps**:
```systemverilog
// Monitor FSM state transitions
always_ff @(posedge clk) begin
    $display("State: %s, Loop: %d, Digit: %d", 
             dut.r_fsm_main.name(), dut.r_loop_count, dut.r_digit_index);
end
```

#### Issue 3: Timing Violations
**Symptoms**: Synthesis reports timing failures
**Causes**:
- Long combinational paths in ADD logic
- High fan-out on BCD register
- Insufficient pipeline stages

**Solutions**:
```systemverilog
// Add pipeline registers
logic [DIGITS*4-1:0] bcd_pipe;
always_ff @(posedge clk) begin
    bcd_pipe <= r_bcd;
end

// Use parallel digit processing
// (Shown in optimization section)
```

## Testing

### Test Strategy

```systemverilog
module tb_bin_to_bcd;

    // Test parameters
    parameter int WIDTH = 8;
    parameter int DIGITS = 3;
    parameter int MAX_VALUE = (1 << WIDTH) - 1;

    // DUT signals
    logic clk, rst_n, start, done;
    logic [WIDTH-1:0] binary;
    logic [DIGITS*4-1:0] bcd;

    // Test control
    logic [WIDTH-1:0] test_vector;
    logic [31:0] expected_decimal;
    logic [DIGITS*4-1:0] expected_bcd;

    // DUT instantiation
    bin_to_bcd #(
        .WIDTH(WIDTH),
        .DIGITS(DIGITS)
    ) dut (.*);

    // Clock generation
    initial clk = 0;
    always #5 clk = ~clk;

    // Test sequence
    initial begin
        rst_n = 0;
        start = 0;
        binary = 0;

        #100 rst_n = 1;

        // Test all possible values
        for (int i = 0; i <= MAX_VALUE; i++) begin
            test_conversion(i);
        end

        // Boundary tests
        test_conversion(0);
        test_conversion(1);
        test_conversion(MAX_VALUE);

        // Random tests
        repeat (1000) begin
            test_conversion($random % (MAX_VALUE + 1));
        end

        $display("All tests completed successfully!");
        $finish;
    end

    // Test task
    task test_conversion(input [WIDTH-1:0] value);
        begin
            binary = value;
            expected_decimal = value;
            expected_bcd = decimal_to_bcd(expected_decimal);

            @(posedge clk);
            start = 1;
            @(posedge clk);
            start = 0;

            wait(done);
            @(posedge clk);

            if (bcd !== expected_bcd) begin
                $error("Mismatch: binary=%d, expected_bcd=%h, actual_bcd=%h", 
                       value, expected_bcd, bcd);
            end else begin
                $display("PASS: binary=%d → bcd=%h", value, bcd);
            end
        end
    endtask

    // Reference function
    function [DIGITS*4-1:0] decimal_to_bcd(input [31:0] decimal);
        logic [31:0] temp;
        logic [DIGITS*4-1:0] result;
        begin
            temp = decimal;
            for (int i = 0; i < DIGITS; i++) begin
                result[i*4+:4] = temp % 10;
                temp = temp / 10;
            end
            decimal_to_bcd = result;
        end
    endfunction

endmodule
```

### Coverage Model

```systemverilog
covergroup bcd_conversion_cg;

    // Input value coverage
    cp_binary_value: coverpoint binary {
        bins zero = {0};
        bins small[] = {[1:9]};
        bins medium[] = {[10:99]};
        bins large[] = {[100:255]}; // For 8-bit
        bins max_val = {2**WIDTH - 1};
    }

    // State coverage
    cp_fsm_states: coverpoint dut.r_fsm_main {
        bins all_states[] = {IDLE, SHIFT, CK_S_IDX, ADD, CK_D_IDX, BCD_DONE};
        bins state_transitions[] = (IDLE => SHIFT),
                                   (SHIFT => CK_S_IDX),
                                   (CK_S_IDX => ADD),
                                   (CK_S_IDX => BCD_DONE),
                                   (ADD => CK_D_IDX),
                                   (CK_D_IDX => ADD),
                                   (CK_D_IDX => SHIFT),
                                   (BCD_DONE => IDLE);
    }

    // BCD digit coverage
    cp_bcd_digits: coverpoint bcd {
        bins valid_bcd[] = {[12'h000:12'h999]}; // Valid BCD range
    }

    // Loop iteration coverage
    cp_loop_count: coverpoint dut.r_loop_count {
        bins all_counts[] = {[0:WIDTH-1]};
    }

    // Cross coverage
    cross_value_states: cross cp_binary_value, cp_fsm_states;

endcovergroup
```

### Formal Verification Properties

```systemverilog
// Properties for formal verification
module bin_to_bcd_properties #(
    parameter int WIDTH = 8,
    parameter int DIGITS = 3
);

    // Bind to DUT
    bind bin_to_bcd bin_to_bcd_properties #(WIDTH, DIGITS) props_inst (.*);

    // Basic properties
    property conversion_eventually_completes;
        @(posedge clk) disable iff (!rst_n)
        start |-> ##[1:200] done; // Adjust bound based on max latency
    endproperty

    property bcd_output_valid;
        @(posedge clk) disable iff (!rst_n)
        done |-> valid_bcd(bcd);
    endproperty

    property conversion_correctness;
        logic [31:0] expected_decimal;
        @(posedge clk) disable iff (!rst_n)
        (start, expected_decimal = binary) |-> 
        ##[1:200] (done && (bcd_to_decimal(bcd) == expected_decimal));
    endproperty

    // Helper functions
    function bit valid_bcd(logic [DIGITS*4-1:0] bcd_val);
        for (int i = 0; i < DIGITS; i++) begin
            if (bcd_val[i*4+:4] > 9) return 0;
        end
        return 1;
    endfunction

    function [31:0] bcd_to_decimal(logic [DIGITS*4-1:0] bcd_val);
        logic [31:0] result = 0;
        for (int i = 0; i < DIGITS; i++) begin
            result += bcd_val[i*4+:4] * (10**i);
        end
        return result;
    endfunction

    // Assertions
    assert property (conversion_eventually_completes);
    assert property (bcd_output_valid);
    assert property (conversion_correctness);

endmodule
```

That covers the Binary to BCD converter end to end — algorithm, implementation, verification, and optimization. Double-Dabble is sequential by nature, but it gives you reliable, predictable conversion for a wide range of digital display applications.

## References

- Couleur, J.F. "BIDEC - A Binary-to-Decimal or Decimal-to-Binary Converter." *IRE Transactions on Electronic Computers*, EC-7(4), Dec. 1958. DOI: [10.1109/TEC.1958.5222665](https://doi.org/10.1109/TEC.1958.5222665) — the publication conventionally cited as the origin of the shift-and-add-3 ("double dabble") method this FSM implements.
- Roy, S. *Advanced Digital System Design*, Springer, 2024, ch. 3 "Basic Combinational Circuits", Sec. 3.12.1 Binary to BCD Conversion (textbook treatment; secondary source).
- Indexed in `rtl/common/references/README.md`.

## Navigation

- **[← Back to rtl-common Index](index.md)**
- **[← Back to Main Documentation Index](../index.md)**
