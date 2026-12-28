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

# shifter_lfsr_fibonacci

## Overview

The `shifter_lfsr_fibonacci` module is a Fibonacci Linear Feedback Shift Register — the textbook form, where all the feedback funnels into a single point at the most significant bit. It's the complement to the Galois LFSR, and the two come with genuinely different implementation trade-offs.

- Fibonacci (external XOR) LFSR architecture
- Configurable tap positions and polynomial
- Right-shift operation with feedback to MSB
- Seed loading and cycle detection
- Non-zero state enforcement
- Parameterizable width and tap configuration

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `WIDTH` | — | 8 | Width of the LFSR register |
| `TAP_INDEX_WIDTH` | — | 12 | Width of each tap index |
| `TAP_COUNT` | — | 4 | Number of feedback taps |
| `TIW` | — | — | Shorthand for TAP_INDEX_WIDTH |

## Ports

### Inputs
| Port | Width | Description |
|------|-------|-------------|
| `clk` | 1 | System clock |
| `rst_n` | 1 | Active-low asynchronous reset |
| `enable` | 1 | Enable LFSR operation |
| `seed_load` | 1 | Load seed value into LFSR |
| `seed_data` | WIDTH | Seed value for LFSR initialization |
| `taps` | TAP_COUNT*TIW | Concatenated tap positions |

### Outputs
| Port | Width | Description |
|------|-------|-------------|
| `lfsr_out` | WIDTH | Current LFSR value |
| `lfsr_done` | 1 | High when LFSR returns to seed value |

## Functional Description

### Block diagram

![shifter_lfsr_fibonacci block diagram](../assets/rtl-common/graphviz/shifter_lfsr_fibonacci.png)

This is the Fibonacci form: one XOR tree OUTSIDE the shift chain folds the
tapped bits of the current register into a single feedback bit, which
enters the MSB as the register shifts right. An all-zero register is the
lock-up state and is held rather than shifted, so seed a non-zero value.
Compare the [Galois diagram](shifter_lfsr_galois.md), where the XORs sit
inside the chain instead.

### Fibonacci LFSR Characteristics
- **Feedback Location**: Single XOR gate feeding MSB
- **Data Path**: Simple right-shift with external feedback
- **XOR Gate Count**: One multi-input XOR gate
- **Critical Path**: Through feedback XOR to MSB

### Fibonacci vs Galois at a Glance

| | Fibonacci (this module) | Galois (`shifter_lfsr_galois`) |
|---|---|---|
| Where the XOR sits | one XOR tree outside the chain | one XOR per tap, inside the chain |
| Feedback bit | XOR of all tapped bits, into the MSB | bit 0 shifted out, toggles each tap |
| Critical path | through the XOR tree | one XOR between stages |

: Fibonacci vs Galois LFSR structure

### Tap Processing (Same as Standard LFSR)
```systemverilog
// Split concatenated tap positions
always_comb begin
    for (int i = 0; i < TAP_COUNT; i++) 
        w_tap_positions[i] = taps[i*TIW+:TIW];
end

// Convert to bit mask
always_comb begin
    w_taps = 'b0;
    for (int i = 0; i < TAP_COUNT; i++)
        if (w_tap_positions[i] > 0) 
            w_taps[w_tap_positions[i]-1'b1] = 1'b1;
end
```

### Fibonacci Feedback Calculation
```systemverilog
assign w_feedback = ^(r_lfsr & w_taps);
```
**Key Difference**: XOR (`^`) here, not the XNOR (`~^`) the standard LFSR module uses.

### Right-Shift with MSB Feedback
```systemverilog
always_ff @(posedge clk or negedge rst_n) begin
    if (~rst_n) begin
        r_lfsr <= 'b0;  // initialization to all 0's
    end else begin
        if (enable) begin
            if (seed_load) begin
                r_lfsr <= seed_data;  // Load seed
            end else if (|r_lfsr) begin // Only shift if we have non-zero value
                // Fibonacci LFSR: Shift right, feedback to MSB
                r_lfsr <= {w_feedback, r_lfsr[WIDTH-1:1]};
            end
        end
    end
end
```

## Timing Characteristics

### 4-bit Fibonacci LFSR Example

Configuration:
- WIDTH = 4
- Polynomial: x⁴ + x³ + 1, which **this module encodes as taps `[4,1]`** — see
  the tap-direction note under "Polynomial Examples" below
- Seed: 4'b1001

### Sequence Generation

Tap position `p` selects bit `p-1`, feedback is the XOR of the tapped bits, and
the register shifts right with the feedback entering the MSB
(`{w_feedback, r_lfsr[WIDTH-1:1]}`):

```
Cycle | LFSR | Tap bits (4,1) | Feedback | Next LFSR
------|------|----------------|----------|----------
0     | 1001 | 1,1            | 1^1=0    | 0100
1     | 0100 | 0,0            | 0^0=0    | 0010
2     | 0010 | 0,0            | 0^0=0    | 0001
3     | 0001 | 0,1            | 0^1=1    | 1000
4     | 1000 | 1,0            | 1^0=1    | 1100
5     | 1100 | 1,0            | 1^0=1    | 1110
...
```

The sequence runs the full period of 15 and returns to the seed, at which point
`lfsr_done` asserts. Reset loads all zeros, and the `|r_lfsr` guard means the
register cannot leave zero on its own — a `seed_load` is required to start it.
Getting the taps wrong costs the full period, and how it fails depends on the
seed: sweeping all 15 non-zero seeds at WIDTH=4 with `[4,3]`, three walk to zero
and freeze under the `|r_lfsr` guard (seeds 1..3), three revisit their seed so
`lfsr_done` DOES assert (seeds 6, 11, 13), and the remaining nine settle into a
cycle that never revisits the seed.

## Usage Examples
- Pseudo-random sequence generation (same maximal-length guarantees as the Galois form; the STATE SEQUENCES differ -- see the Usage Note and the Galois page)
- CRC calculation (with appropriate polynomial)
- Data scrambling and encryption
- Test pattern generation
- Spread spectrum communications
- Error detection and correction

## Design Notes

### 1. XOR vs XNOR Feedback
- **Fibonacci LFSR**: Uses XOR (`^`) for feedback calculation
- **Standard LFSR**: Uses XNOR (`~^`) for feedback calculation
- Both produce maximal-length sequences with appropriate polynomials

### 2. Non-Zero State Protection
```systemverilog
end else if (|r_lfsr) begin // Only shift if we have non-zero value
```
This guard stops the LFSR from shifting when it's sitting at all zeros — a state
it could never leave on its own. The sequence would lock at zero permanently.

### 3. Right-Shift Architecture
```systemverilog
r_lfsr <= {w_feedback, r_lfsr[WIDTH-1:1]};
```
- Feedback enters at MSB position
- Data shifts right (towards LSB)
- LSB data is discarded each cycle

### 4. Polynomial Compatibility
Your tap positions need to correspond to a primitive polynomial appropriate for
Fibonacci LFSR implementation. The polynomial form is:
```
P(x) = x^n + x^(tap1) + x^(tap2) + ... + x^(tapk) + 1
```

### 5. Reset to All Zeros
Unlike some LFSR implementations that reset to all ones, this module resets to
all zeros and relies on seed loading for proper initialization.

### Advantages of Fibonacci LFSR
- **Simpler Data Path**: Only one shift register with external feedback
- **Easy to Understand**: Classical LFSR textbook implementation
- **Single XOR Gate**: All feedback logic concentrated in one location

### Disadvantages of Fibonacci LFSR
- **Fan-out**: Feedback XOR gate may have high fan-out for many taps
- **Critical Path**: All tapped bits must route to single XOR gate
- **Timing**: May be slower than distributed Galois implementation

### When to Use Fibonacci LFSR
- **Educational Purposes**: Easier to understand and debug
- **Few Taps**: When polynomial has only 2-3 taps
- **Area Constraints**: When minimizing XOR gate count is critical
- **Legacy Compatibility**: When interfacing with existing Fibonacci LFSR systems

### Polynomial Examples for Fibonacci LFSR

> **The tap numbers below are specific to this module's shift direction.** The
> tap column published for Galois LFSRs -- and the table in the
> `shifter_lfsr.sv` header, which is XNOR feedback with a *left* shift -- encodes
> the same polynomials differently. Get it wrong and you lose the full period,
> and the failure is quiet either way. Sweeping all 15 non-zero seeds on this
> RTL at `WIDTH=4` with taps `[4,3]`: three seeds (1, 2, 3 -- including
> `4'b0001`, which reaches zero in **one** step) walk to zero and freeze under
> the `|r_lfsr` guard; three (6, 11, 13) DO revisit their seed, so `lfsr_done`
> asserts for them; the remaining nine settle into a cycle that never revisits
> the seed and never assert it. `[4,1]` runs the full period of 15 from
> every seed.

| Width | Polynomial | Tap Positions | Period |
|-------|------------|---------------|---------|
| 3 | x³+x²+1 | [3,1] | 7 |
| 4 | x⁴+x³+1 | [4,1] | 15 |
| 5 | x⁵+x³+1 | [4,1] | 31 |
| 8 | x⁸+x⁶+x⁵+x⁴+1 | [7,6,5,1] | 255 |
| 16 | x¹⁶+x¹⁵+x¹³+x⁴+1 | [16,14,5,1] | 65535 |
| 24 | x²⁴+x²³+x²²+x¹⁷+1 | [24,23,18,1] | 16777215 |
| 32 | x³²+x²²+x²+x+1 | [23,3,2,1] | 4294967295 |

The polynomials themselves are the standard primitive set; only the tap
*encoding* differs from the published one. The full 168-width table in this
module's RTL header (`rtl/common/shifter_lfsr_fibonacci.sv`) is already
converted -- use it directly.

### Why the Encoding Differs

This module computes `fb = ^(lfsr & taps)` and shifts it into the MSB, so a tap
at position `t` contributes `x^(t-1)` and the characteristic polynomial is:

```
x^WIDTH + SUM over taps of x^(tap-1)
```

For a published polynomial `x^n + x^a + x^b + 1`, the taps here are
`[a+1, b+1, 1]`. Two consequences worth remembering:

- **Tap 1 is always present** -- it supplies the constant term. A tap set
  without it cannot be maximal, and typically locks at zero.
- **`n` itself is not a tap** -- the register width supplies the leading term.

To convert any row of the standard table: drop the leading `n`, add 1 to every
remaining number, then append `1`.

### Usage Note

The same polynomial works for both Fibonacci and Galois LFSRs, and both produce
maximal-length sequences of the same period -- but the *tap numbers you pass in*
differ, and the state orderings differ. `shifter_lfsr_galois.sv` takes the
exponents directly (`[n, a, b]`); this module takes `[a+1, b+1, 1]`.

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 8 |
| Combinational cells | 301 |
| Area excluding SRAMs | 32.75 um^2 (sequential 2.92, combinational 29.83) |

: shifter_lfsr_fibonacci ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- [shifter_lfsr_galois](shifter_lfsr_galois.md) — the distributed-XOR Galois form. Same polynomials and period, but the tap numbers are **not** interchangeable with this module's, and the state orderings differ.
- [shifter_lfsr](shifter_lfsr.md) — the generic XNOR-feedback LFSR; left-shift, different tap encoding again (see the warning above).

## Testing

`val/common/test_shifter_lfsr_fibonacci.py` exercises this module. It collects 6 parameter cases at the default `REG_LEVEL`.

```bash
source env_python
pytest val/common/test_shifter_lfsr_fibonacci.py -v
```

## References

- Ward, R., Molteno, T.C.A. "Table of Linear Feedback Shift Registers." Electronics Technical Report No. 2012-1, University of Otago, 2012 (non-peer technical report) — open maximal-length tap table; note this module's Fibonacci tap numbering differs from the published Galois/XNOR columns, as the Design Notes explain.
- Moon, T.K. *Error Correction Coding*, 2nd ed., Wiley, 2021, ch. 4, Appendix 4.A "Linear Feedback Shift Registers" (textbook treatment; secondary source).
- Merrick, R. *Getting Started with FPGAs*, No Starch Press, 2024, ch. 6 "Common FPGA Modules", "The Shift Register" (including "Creating a Linear Feedback Shift Register") (textbook treatment; secondary source).
- Indexed in `rtl/common/references/README.md` (local PDF: `LfsrTapTable__Ward2012.pdf`).

---

## Navigation

- **[← Back to rtl-common Index](index.md)**
- **[← Back to Main Documentation Index](../index.md)**
