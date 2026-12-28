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

# leading_one_trailing_one

## Overview

Finds both ends of your set bits at once: the position of the most significant bit (leading one) and the least significant bit (trailing one) in an input data vector. You get index outputs, one-hot vector representations of both positions, and status flags for the edge cases.

- Finds the highest set bit position (leading one)
- Finds the lowest set bit position (trailing one) 
- Provides one-hot vector outputs for both positions
- Includes validity and edge case detection
- Parameterizable width with automatic index sizing

## Parameters

| Parameter | Default | Description |
|-----------|---------|-------------|
| `WIDTH` | 8 | Width of input data vector — the module's only parameter |

## Ports

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `data` | Input | WIDTH | Input data vector to analyze |
| `leadingone` | Output | $clog2(WIDTH) | Index of the most significant set bit |
| `leadingone_vector` | Output | WIDTH | One-hot vector with leading one position marked |
| `trailingone` | Output | $clog2(WIDTH) | Index of the least significant set bit |
| `trailingone_vector` | Output | WIDTH | One-hot vector with trailing one position marked |
| `all_zeroes` | Output | 1 | High when input data is all zeros |
| `all_ones` | Output | 1 | High when input data is all ones |
| `valid` | Output | 1 | High when input data contains at least one set bit |

## Functional Description

### Block diagram

![leading_one_trailing_one block diagram](../assets/rtl-common/graphviz/leading_one_trailing_one.png)

The same `data` feeds three columns. On the left, a `find_last_set` instance
finds the leading (highest) one; on the right, a `find_first_set` instance
finds the trailing (lowest) one. Each index is expanded back into a one-hot
vector, which is all zero when `data` is zero. In the centre, the reductions
produce `all_ones`, `all_zeroes` and `valid`. The two pickers are drawn as
instance boxes; their own diagrams show the pick.

### Submodules

Internally it's two specialized finder modules working opposite ends:

1. **find_last_set**: Locates the position of the most significant set bit
   - Connected to `leadingone` output
   - Implements priority encoding from MSB to LSB

2. **find_first_set**: Locates the position of the least significant set bit
   - Connected to `trailingone` output
   - Implements priority encoding from LSB to MSB

### One-Hot Vector Generation

```systemverilog
always_comb begin
    leadingone_vector = '0;
    trailingone_vector = '0;

    // Only set vector bits if there is valid data
    if (|data) begin
        if (int'(leadingone) < WIDTH) begin
            leadingone_vector[leadingone] = 1'b1;
        end

        if (int'(trailingone) < WIDTH) begin
            trailingone_vector[trailingone] = 1'b1;
        end
    end
end
```

### Status Flag Logic

- **all_ones**: Uses reduction AND (`&data`) to detect when all bits are set
- **all_zeroes**: Uses reduction OR negation (`~(|data)`) to detect when no bits are set
- **valid**: Uses reduction OR (`|data`) to indicate presence of at least one set bit

### Special Implementation Notes

1. **Index Width Calculation**: Uses `$clog2(WIDTH)` to automatically size index outputs for any input width

2. **Bounds Checking**: Includes explicit bounds checking (`int'(leadingone) < WIDTH`) to prevent out-of-range indexing

3. **Zero Input Handling**: When input is all zeros:
   - One-hot vectors remain all zeros
   - Index values are deterministically **0** — `find_first_set`/`find_last_set`
     initialize `index = '0` and never reassign it when no bit is set (the RTL
     header documents "0 if all zeros"). They are not X/undefined.
   - `valid` flag indicates invalid state (use it to qualify the indices)

4. **Type Casting**: Uses `int'()` casting for index comparisons to ensure proper integer arithmetic

## Timing Characteristics

This module is **purely combinational** -- it contains no `always_ff` and no
latch, so it holds no state and adds no clock cycles. Its outputs settle a
propagation delay after its inputs, and it introduces no latency into a
pipeline that instantiates it.

Timing closure is therefore a question of the surrounding logic's slack, not of
this module's cycle count. No synthesis figures are quoted; none have been
measured.

---

## Usage Examples

### 8-bit Example

```
Input:  data = 8'b00101000
Output: leadingone = 3'd5
        leadingone_vector = 8'b00100000
        trailingone = 3'd3
        trailingone_vector = 8'b00001000
        all_zeroes = 1'b0
        all_ones = 1'b0
        valid = 1'b1
```

### Edge Cases

```
Input:  data = 8'b00000000
Output: leadingone = 3'd0   (deterministic, not X; qualify with valid)
        leadingone_vector = 8'b00000000
        trailingone = 3'd0   (deterministic, not X; qualify with valid)
        trailingone_vector = 8'b00000000
        all_zeroes = 1'b1
        all_ones = 1'b0
        valid = 1'b0

Input:  data = 8'b11111111
Output: leadingone = 3'd7
        leadingone_vector = 8'b10000000
        trailingone = 3'd0
        trailingone_vector = 8'b00000001
        all_zeroes = 1'b0
        all_ones = 1'b1
        valid = 1'b1
```

## Design Notes

### Applications

- Priority arbitration systems
- Bit manipulation operations
- Data compression algorithms
- Network packet processing
- Cache management systems

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 0 |
| Combinational cells | 71 |
| Area excluding SRAMs | 6.59 um^2 (sequential 0.00, combinational 6.59) |

: leading_one_trailing_one ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **find_last_set**: Locates the most significant set bit; drives the `leadingone` output
- **find_first_set**: Locates the least significant set bit; drives the `trailingone` output

## Testing

`val/common/test_leading_one_trailing_one.py` exercises this module. It collects 2 parameter cases at the default `REG_LEVEL`.

```bash
source env_python
pytest val/common/test_leading_one_trailing_one.py -v
```

## References

- Oklobdzija, V.G. "An Algorithmic and Novel Design of a Leading Zero Detector Circuit: Comparison with Logic Synthesis." *IEEE Transactions on VLSI Systems*, 2(1), Mar. 1994. DOI: [10.1109/92.273153](https://doi.org/10.1109/92.273153) — leading-one detection, the function of the leading side of this module (built on `find_last_set`).
- Chu, P.P. *FPGA Prototyping by SystemVerilog Examples*, Wiley, 2018, ch. 3 "RT-Level Combinational Circuit", Sec. 3.12.3 Dual-priority encoder (textbook treatment; secondary source).
- Indexed in `rtl/common/references/README.md` (local PDF: `LeadingZeroDetector__Oklobdzija1994.pdf`).

---

## Navigation

- **[← Back to rtl-common Index](index.md)**
- **[← Back to Main Documentation Index](../index.md)**
