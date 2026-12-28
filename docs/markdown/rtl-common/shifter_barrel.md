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

# shifter_barrel

## Overview

The `shifter_barrel` module is a combinational barrel shifter: any shift amount,
any supported mode, done in a single clock cycle. It covers logical left/right
shifts with and without wrap-around, arithmetic right shifts, and a no-shift
pass-through, all selected by a 3-bit control signal.

- Single-cycle shift operations for any shift amount
- Multiple shift modes: logical, arithmetic, and rotational
- Configurable shift amount up to data width
- Wrap-around (rotation) capabilities
- Purely combinational logic for maximum speed

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `WIDTH` | — | 8 | Width of the data bus |

## Ports

### Inputs
| Port | Width | Description |
|------|-------|-------------|
| `data` | WIDTH | Input data to be shifted |
| `ctrl` | 3 | Control signal for shift operation mode |
| `shift_amount` | $clog2(WIDTH)+1 | Number of positions to shift |

### Outputs
| Port | Width | Description |
|------|-------|-------------|
| `data_out` | WIDTH | Shifted output data |

## Functional Description

### Block diagram

![shifter_barrel block diagram](../assets/rtl-common/graphviz/shifter_barrel.png)

Data and shift amount enter at the top and feed one candidate network
that computes every result at once: rotates come from taps on the doubled
word `{data, data}` (rotate amount reduced mod `WIDTH`), and plain shifts use
`>>`, `<<` and `>>>`. The mode select picks one candidate, or the unshifted
data, according to `ctrl`; the legend at the top right gives each `ctrl` code.
Everything is combinational.

### Control Signal Encoding

The 3-bit `ctrl` signal determines the shift operation:

| ctrl | Operation | Description |
|------|-----------|-------------|
| 3'b000 | No shift | Output equals input |
| 3'b001 | Logical Right Shift (no wrap) | Fill with zeros from left |
| 3'b010 | Arithmetic Right Shift | Preserve sign bit (MSB) |
| 3'b011 | Logical Right Shift (wrap) | Rotate right |
| 3'b100 | Logical Left Shift (no wrap) | Fill with zeros from right |
| 3'b110 | Logical Left Shift (wrap) | Rotate left |
| Others | No shift | Default case |

### Shift Amount Modulation
```systemverilog
logic [$clog2(WIDTH)-1:0] w_shift_amount_trunc, w_shift_amount_mod;
assign w_shift_amount_trunc = shift_amount[$clog2(WIDTH)-1:0];
assign w_shift_amount_mod = (32'(w_shift_amount_trunc) >= WIDTH)
                          ? $clog2(WIDTH)'(32'(w_shift_amount_trunc) - WIDTH)
                          : w_shift_amount_trunc;
```
`shift_amount_mod` folds the amount into [0, WIDTH) for the wrap (rotate)
paths — **only they use it**. The fold is truncate-to-$clog2(WIDTH)-bits then
one conditional subtract of WIDTH: plain truncation is modulo a power of two,
which for non-power-of-2 widths could reach past the rotate arrays (an
out-of-bounds X before 2026-08-21; exact for all widths now). The three no-wrap paths take the RAW amount, with IEEE
saturation for amounts at or beyond the width: logical right/left by
`>= WIDTH` gives 0, arithmetic right gives all-sign-bits. (Before 2026-08-20
the no-wrap paths carried a `shift_amount_mod == 0` passthrough guard, so
shifting by exactly WIDTH returned the *input* — and the arithmetic path
shifted by the modded amount, wrong for every amount `>= WIDTH`. Found by a
doc review round, sim-confirmed, fixed with directed WIDTH-boundary tests and
an un-tautologized formal model that fails on the old RTL.)

### Wrap-Around Implementation
```systemverilog
logic [WIDTH*2-1:0] w_data_double;
assign w_data_double = {data, data};

// Generate lookup values for rotating shifts
genvar i;
generate
    for (i = 0; i < WIDTH; i++) begin : gen_unrolled_shifts
        assign w_array_rs[i] = w_data_double[WIDTH-1+i:i];      // Right shift
        assign w_array_ls[i] = w_data_double[WIDTH*2-1-i:WIDTH-i]; // Left shift
    end
endgenerate
```

### Pre-computed Rotation Arrays
Two lookup arrays do the heavy lifting for rotation:
- **w_array_rs[WIDTH]**: Pre-computed right rotation results for all possible shift amounts
- **w_array_ls[WIDTH]**: Pre-computed left rotation results for all possible shift amounts

Pre-computing means there's no barrel-shifting network to evaluate at runtime —
any rotation amount is a constant-time array lookup.

### Main Shift Logic
```systemverilog
always_comb begin
    case (ctrl)
        3'b000: // No shift
            data_out = data;

        3'b001: // Logical Right Shift (no wrap)
            data_out = data >> shift_amount;

        3'b010: // Arithmetic Right Shift (preserve sign)
            // if/else, NOT a ternary: a mixed-signedness ternary silently
            // degrades >>> to a logical shift
            if (shift_amount >= ($clog2(WIDTH)+1)'(WIDTH))
                data_out = {WIDTH{data[WIDTH-1]}};
            else
                data_out = $signed(data) >>> shift_amount;

        3'b011: // Logical Right Shift with wrap
            data_out = w_array_rs[w_shift_amount_mod];

        3'b100: // Logical Left Shift (no wrap)
            data_out = data << shift_amount;

        3'b110: // Logical Left Shift with wrap
            data_out = w_array_ls[w_shift_amount_mod];

        default:
            data_out = data;
    endcase
end
```

## Timing Characteristics

### 8-bit Examples (WIDTH=8)

#### Logical Right Shift (no wrap)
```
Input:  data = 8'b11010110, shift_amount = 3, ctrl = 3'b001
Output: 8'b00011010
```

#### Arithmetic Right Shift
```
Input:  data = 8'b11010110, shift_amount = 3, ctrl = 3'b010
Output: 8'b11111010  (sign extended)
```

#### Right Rotation
```
Input:  data = 8'b11010110, shift_amount = 3, ctrl = 3'b011
Output: 8'b11011010  (bits wrap around)
```

#### Logical Left Shift (no wrap)
```
Input:  data = 8'b11010110, shift_amount = 3, ctrl = 3'b100
Output: 8'b10110000
```

#### Left Rotation
```
Input:  data = 8'b11010110, shift_amount = 3, ctrl = 3'b110
Output: 8'b10110110  (bits wrap around)
```

## Usage Examples
Barrel shifters show up anywhere bits need to move fast. Typical homes for this one:

- ALU implementations
- Cryptographic operations
- Signal processing
- Bit manipulation engines
- Network packet processing
- Data alignment circuits

## Design Notes

### 1. Combinational Design
- All operations complete in zero clock cycles
- No state machines or sequential logic
- Suitable for high-frequency operations

### 2. Arithmetic Right Shift
The arithmetic shift uses SystemVerilog's `>>>` operator with a `$signed()` cast,
so sign extension behaves correctly for two's complement numbers.

### 4. Double-Width Concatenation
The `{data, data}` concatenation is the oldest trick in the book: paste the data
next to itself and a rotation becomes a plain slice out of a 2×-wide window. Any
rotation amount, same cost.

### 5. Generate Block Optimization
The generate block pre-computes every possible rotation at compile time, so
runtime is just a lookup. You spend a little area, you get back maximum speed.

### Area Considerations
- **Lookup Arrays**: Require WIDTH × WIDTH bits of combinational logic
- **Multiplexers**: Large mux structures for final output selection
- **Total**: Approximately O(WIDTH²) area complexity

### Speed Characteristics
- **Propagation Delay**: Constant regardless of shift amount
- **Critical Path**: Through lookup array and final output mux
- **Frequency**: Limited by combinational delay, not shift complexity

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 0 |
| Combinational cells | 222 |
| Area excluding SRAMs | 20.16 um^2 (sequential 0.00, combinational 20.16) |

: shifter_barrel ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

Read out of the RTL, not curated: these are the
modules this one instantiates and the modules that instantiate it.

**Instantiated by:**
- `math_bf16_adder`
- `math_ieee754_2008_fp32_adder`

---

## Testing

`val/common/test_shifter_barrel.py` exercises this module. It collects 3 parameter cases at the default `REG_LEVEL`.

```bash
source env_python
pytest val/common/test_shifter_barrel.py -v
```

## References

- Pillmeier, M.R., Schulte, M.J., Walters, E.G., III. "Design Alternatives for Barrel Shifters." *Proc. SPIE* 4791, Advanced Signal Processing Algorithms, Architectures, and Implementations XII, Dec. 2002. DOI: [10.1117/12.452034](https://doi.org/10.1117/12.452034) — compares mux-based, data-reversal and mask-based shift/rotate structures; this module selects rotates as fixed slices of `{data,data}` and leaves the plain shifts to synthesis.
- Chu, P.P. *FPGA Prototyping by SystemVerilog Examples*, Wiley, 2018, ch. 3 "RT-Level Combinational Circuit", Sec. 3.10.3 Barrel shifter and Sec. 3.12.1-3.12.2 multi-function / parameterized barrel shifters (textbook treatment; secondary source).
- Harris, S.L., Harris, D. *Digital Design and Computer Architecture, RISC-V Edition*, Morgan Kaufmann, 2022, Sec. 5.2.5 Shifters and Rotators (textbook treatment; secondary source).
- Indexed in `rtl/common/references/README.md`.

---

## Navigation

- **[← Back to rtl-common Index](index.md)**
- **[← Back to Main Documentation Index](../index.md)**
