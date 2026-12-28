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

# debounce

## Overview

Kills mechanical switch bounce by sampling button inputs on a regular tick and refusing to believe a button until the same state shows up for several consecutive samples.

## Parameters

| Parameter | Default | Description |
|-----------|---------|-------------|
| `N` | 4 | Number of buttons/input signals |
| `DEBOUNCE_DELAY` | 4 | Number of consecutive stable samples required |
| `PRESSED_STATE` | 1 | Logic level when button is pressed (1 for normally open, 0 for normally closed) |

## Ports

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `clk` | Input | 1 | System clock signal |
| `rst_n` | Input | 1 | Active-low reset signal |
| `long_tick` | Input | 1 | ~10ms sampling tick signal (controls sampling rate) |
| `button_in` | Input | N | Raw button input signals to be debounced |
| `button_out` | Output | N | Debounced button output signals |

## Functional Description

### Block diagram

![debounce block diagram](../assets/rtl-common/graphviz/debounce.png)

Each button is first normalized by `PRESSED_STATE`, so a press always reads as
1. On every `long_tick`, that sample shifts into the button's
`DEBOUNCE_DELAY`-deep history register. The stable decision is an AND of the
whole history, so the output goes high only after `DEBOUNCE_DELAY` consecutive
pressed samples, and drops on the first released one. The result is
registered as `button_out`. The `N` buttons are identical, independent
channels.


### Core Algorithm

The module tracks each button's recent history in a shift register:

```systemverilog
always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
        for (int i = 0; i < N; i++) begin
            r_shift_regs[i] <= {DEBOUNCE_DELAY{1'b0}};
        end
    end else if (long_tick) begin
        for (int i = 0; i < N; i++) begin
            r_shift_regs[i] <= {
                r_shift_regs[i][DEBOUNCE_DELAY-2:0], 
                PRESSED_STATE ? button_in[i] : ~button_in[i]
            };
        end
    end
end
```

### Sampling Control

- Only samples inputs when `long_tick` fires
- Over-sampling invites false triggering — this avoids it
- Typical `long_tick` period: ~10ms

### Button Type Support

- **Normally Open (NO)**: `PRESSED_STATE = 1`
  - Button reads '0' when not pressed, '1' when pressed
- **Normally Closed (NC)**: `PRESSED_STATE = 0`
  - Button reads '1' when not pressed, '0' when pressed
- The input inversion handles NC buttons transparently

### Debounce Logic

- Keeps `DEBOUNCE_DELAY` samples per button
- The output only goes high when every sample in the shift register is '1'
- Which means the button has to sit stable in the pressed state for the whole delay

```systemverilog
always_comb begin
    for (int i = 0; i < N; i++) begin
        // Output 1 when shift register shows stable pressed state (all 1s)
        w_debounced_signals[i] = &r_shift_regs[i];
    end
end
```

### Output Registration

- The final output is registered, so transitions come out clean and glitch-free
- Resets to all zeros on system reset

## Timing Characteristics

### Debounce Delay

- **Total delay** = `DEBOUNCE_DELAY` × `long_tick` period
- **Default**: 4 × 10ms = 40ms debounce time
- **Minimum stable time**: The button has to hold steady for the full delay period

### Response Time

- **Press detection**: `DEBOUNCE_DELAY` ticks after the button stabilizes high
  (the output is `&r_shift_regs[i]`, so it needs `DEBOUNCE_DELAY` consecutive
  high samples to assert)
- **Release detection**: ~1 tick (+1 clk). The output is an AND-reduce, so the
  first `0` shifted in on release immediately clears it — release is **not**
  debounced beyond a single sample.
- **Asymmetric**: press is fully debounced; release propagates ~`DEBOUNCE_DELAY`×
  faster. Do NOT rely on symmetric debounce timing.

## Usage Examples

Every parameter and port below is taken from the module declaration.

```systemverilog
debounce #(
    .N                     (4),
    .DEBOUNCE_DELAY        (4),
    .PRESSED_STATE         (1)
) u_debounce (
    .clk                   (clk),
    .rst_n                 (rst_n),
    .long_tick             (long_tick),
    .button_in             (button_in),
    .button_out            (button_out)
);
```

---

## Design Notes

### Applications

- Mechanical pushbuttons and switches
- Rotary encoder inputs (with the delay set appropriately)
- Any digital input prone to contact bounce
- Both normally open and normally closed switch types

### Design Considerations

- **Delay tuning**: Set `DEBOUNCE_DELAY` to match your switch's characteristics
- **Tick frequency**: `long_tick` should run much slower than the bounce duration
- **Multiple buttons**: All buttons share the same debounce parameters
- **Reset behavior**: All outputs go low on reset, no matter what the buttons are doing

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 20 |
| Combinational cells | 63 |
| Area excluding SRAMs | 12.48 um^2 (sequential 7.29, combinational 5.19) |

: debounce ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

Read out of the RTL, not curated: these are the
modules this one instantiates and the modules that instantiate it.

**Instantiated by:**
- `cdc_counter_display_top`

---

## Testing

`val/common/test_debounce.py` exercises this module. It collects 4 parameter cases at the default `REG_LEVEL`.

```bash
source env_python
pytest val/common/test_debounce.py -v
```

## References

- Ganssle, J. "A Guide to Debouncing." Ganssle Group, Aug. 2004 (rev. 4, Mar. 2014), [ganssle.com/debouncing.htm](https://www.ganssle.com/debouncing.htm) — canonical non-peer measurement study of contact bounce and of the sample-until-N-consecutive-equal-readings debounce this module implements.
- LaMeres, B.J. *Introduction to Logic Circuits & Logic Design with Verilog*, Springer, ch. 7 "Sequential Logic Design", §7.3.3 "Switch Debouncing" — textbook treatment (secondary source).
- Merrick, R. *Getting Started with FPGAs*, No Starch Press, ch. 5 "Testing Your Code with Simulation", "Project #4: Debouncing a Switch" — textbook treatment (secondary source).
- Indexed in `rtl/common/references/README.md`

---

## Navigation

- **[← Back to rtl-common Index](index.md)**
- **[← Back to Main Documentation Index](../index.md)**
