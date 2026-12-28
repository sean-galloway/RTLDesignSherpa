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

# find_first_set

## Overview

Finds the index of the least significant bit (LSB) that's set to '1' in the input vector — a priority encoder that plays favorites with the low bits.

## Parameters

| Parameter | Default | Description |
|-----------|---------|-------------|
| `WIDTH` | 32 | Width of input data vector — the module's only parameter |

## Ports

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `data` | Input | WIDTH | Input data vector to search |
| `index` | Output | $clog2(WIDTH) | Index of the first (lowest) set bit |

## Functional Description

### Block diagram

![find_first_set block diagram](../assets/rtl-common/graphviz/find_first_set.png)

`data` enters at the top and its lowest set bit wins. That is a genuine
many-to-one pick, so it is drawn as the trapezium, with the winning index
leaving its narrow edge as `index`. There is no valid output: no bit set and
bit 0 set both give 0. `leading_one_trailing_one` adds the `valid` flag.

### Search Strategy

- **Direction**: LSB to MSB (left to right, ascending index)
- **Priority**: Lower indices have higher priority
- **First match**: Stops at the first '1' bit encountered
- **Found flag**: Prevents multiple assignments

### Truth Table Examples (WIDTH=8)

| data[7:0] | index[2:0] | Description |
|-----------|------------|-------------|
| 00000001  | 000        | Bit 0 is first set |
| 00000010  | 001        | Bit 1 is first set |
| 00000100  | 010        | Bit 2 is first set |
| 00001000  | 011        | Bit 3 is first set |
| 00010000  | 100        | Bit 4 is first set |
| 00100000  | 101        | Bit 5 is first set |
| 01000000  | 110        | Bit 6 is first set |
| 10000000  | 111        | Bit 7 is first set |
| 00000000  | 000        | No bits set - default |
| 10000001  | 000        | Multiple bits - LSB wins |
| 11111111  | 000        | All bits set - bit 0 wins |

### Key Characteristics

- **LSB priority**: Multiple bits set? You get the lowest index
- **Zero default**: Returns 0 when no bits are set
- **Deterministic**: Same input always produces same output
- **Combinational**: Immediate response to input changes

### Core Algorithm

```systemverilog
localparam int N = $clog2(WIDTH);
logic w_found;

always_comb begin
    index = {N{1'b0}}; // Default value if no bit is set
    w_found = 1'b0;

    for (int i = 0; i < WIDTH; i++) begin
        if (data[i] && !w_found) begin
            index = i[N-1:0]; // Ensure correct bit width
            w_found = 1'b1;
        end
    end
end
```

### Width Parameterization

- **Automatic sizing**: Output width calculated as `$clog2(WIDTH)`
- **Examples**:
  - WIDTH=8 → index[2:0] (3 bits)
  - WIDTH=16 → index[3:0] (4 bits)
  - WIDTH=32 → index[4:0] (5 bits)

### Found Flag Logic

```systemverilog
if (data[i] && !w_found) begin
    index = i[N-1:0];
    w_found = 1'b1;
end
```

- **Purpose**: Keeps the first found result from being overwritten
- **Mechanism**: Once `w_found` is set, no further assignments occur
- **Result**: Only the lowest index is captured

### Bit Width Handling

```systemverilog
index = i[N-1:0]; // Ensure correct bit width
```

- **Type safety**: Explicit width matching keeps synthesis warnings away
- **Truncation**: Safely handles loop variable width vs. output width

## Timing Characteristics

### Propagation Delay

- **Worst case**: Multiple LUT delays (higher bits set)
- **Average case**: Depends on typical input patterns

### Critical Path

- **Path length**: Increases with WIDTH
- **Optimization**: Modern synthesizers create efficient priority encoders
- **Scaling**: Generally logarithmic complexity in hardware

## Usage Examples

### Interrupt Processing

```systemverilog
find_first_set #(.WIDTH(8)) irq_ffs (
    .data(interrupt_pending),
    .index(lowest_priority_irq)
);
```

Process the lowest-numbered interrupt first — fair servicing of interrupt sources.

### Resource Allocation

```systemverilog
find_first_set #(.WIDTH(16)) resource_ffs (
    .data(available_resources),
    .index(allocated_resource_id)
);
```

Allocate the lowest-numbered available resource; round-robin allocation when combined with masking.

### Error Detection

```systemverilog
find_first_set #(.WIDTH(4)) error_ffs (
    .data(error_status),
    .index(first_error_type)
);
```

Report the first error condition detected, prioritizing error handling by position.

### Bit Manipulation

```systemverilog
find_first_set #(.WIDTH(32)) bit_scan (
    .data(search_pattern),
    .index(first_set_position)
);
```

Bit scanning operations, pattern analysis and parsing.

### Round-Robin Arbitration

```systemverilog
// Mask off already-serviced requests
assign masked_requests = pending_requests & ~service_mask;

find_first_set #(.WIDTH(N)) arbiter_ffs (
    .data(masked_requests),
    .index(next_grant)
);

// Update mask to exclude granted request
assign next_mask = service_mask | (1 << next_grant);
```

### Free List Management

```systemverilog
find_first_set #(.WIDTH(POOL_SIZE)) free_finder (
    .data(free_pool_bitmap),
    .index(allocated_entry)
);

// Mark entry as allocated
assign updated_bitmap = free_pool_bitmap & ~(1 << allocated_entry);
```

### Packet Classification

```systemverilog
find_first_set #(.WIDTH(NUM_RULES)) rule_matcher (
    .data(rule_match_vector),
    .index(matched_rule_id)
);
```

## Design Notes

### Algorithm Comparison

Versus find_last_set:

| Aspect | Find First Set | Find Last Set |
|--------|----------------|---------------|
| **Search direction** | LSB → MSB | MSB → LSB |
| **Priority** | Lower index wins | Higher index wins |
| **Use case** | Fair allocation | Priority allocation |

Versus a priority encoder:

| Aspect | Find First Set | Priority Encoder |
|--------|----------------|------------------|
| **Priority direction** | LSB has priority | MSB has priority |
| **Application** | Round-robin systems | Hierarchical systems |

### Design Considerations

Input validation:
- **All zeros**: Returns 0 (may need validation in application)
- **Valid range**: All input patterns handled gracefully
- **No error conditions**: Always produces a result

Performance optimization:
- **Synthesis**: Let tools optimize the priority encoding
- **Pipelining**: Consider registering for high-speed applications
- **Parallel**: Can process multiple vectors simultaneously

Width selection:
- **Power of 2**: Often most efficient for synthesis
- **Arbitrary width**: Supported but may have overhead
- **Large widths**: Consider hierarchical implementation

### Synthesis Considerations

- **LUT usage**: Typically maps to priority encoder primitives
- **Efficiency**: Good utilization for most FPGA architectures
- **Scaling**: Linear increase in resources with WIDTH
- **Critical paths**: May need pipeline registers for large WIDTH
- **Clock frequency**: Generally achieves high fmax
- **Constraints**: Standard combinational timing constraints apply

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 0 |
| Combinational cells | 147 |
| Area excluding SRAMs | 11.53 um^2 (sequential 0.00, combinational 11.53) |

: find_first_set ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **find_last_set**: MSB-first search variant
- **encoder**: Basic priority encoder
- **encoder_priority_enable**: Enhanced priority encoder with enable

## Testing

### Test Scenarios

- **Single bit**: Each bit position individually
- **Multiple bits**: Various combinations
- **All zeros**: Edge case handling
- **All ones**: Maximum case behavior

### Coverage Metrics

- **Bit coverage**: Each input bit position
- **Pattern coverage**: Representative bit combinations
- **Boundary cases**: Min/max index values

## References

- Oklobdzija, V.G. "An Algorithmic and Novel Design of a Leading Zero Detector Circuit: Comparison with Logic Synthesis." *IEEE Transactions on VLSI Systems*, 2(1), Mar. 1994. DOI: [10.1109/92.273153](https://doi.org/10.1109/92.273153) — leading-one/zero detector structure; find-first-set is the LSB-side mirror and is otherwise a standard priority scan.
- Chu, P.P. *FPGA Prototyping by SystemVerilog Examples*, Wiley, 2018, ch. 3 "RT-Level Combinational Circuit", Sec. 3.12.3 Dual-priority encoder (textbook treatment; secondary source).
- Indexed in `rtl/common/references/README.md` (local PDF: `LeadingZeroDetector__Oklobdzija1994.pdf`).

## Navigation

- **[← Back to rtl-common Index](index.md)**
- **[← Back to Main Documentation Index](../index.md)**
