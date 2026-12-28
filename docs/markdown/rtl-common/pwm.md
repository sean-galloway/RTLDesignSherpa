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

# pwm

## Overview

Generates multiple independent pulse width modulation signals with configurable duty cycles, periods, and repeat counts. Each channel runs as its own state machine with precise timing control and completion detection.

- Multiple independent PWM channels (parameterizable)
- Individual duty cycle, period, and repeat count control per channel
- Edge-triggered start control with automatic edge detection
- Completion status reporting per channel
- Support for continuous operation (infinite repeat)
- Precise timing with configurable counter width

## Parameters

| Parameter | Default | Description |
|-----------|---------|-------------|
| `WIDTH` | 8 | Bit width of counters and timing parameters |
| `CHANNELS` | 4 | Number of independent PWM channels |

## Ports

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `clk` | Input | 1 | System clock |
| `rst_n` | Input | 1 | Active-low asynchronous reset |
| `sync_rst_n` | Input | 1 | Active-low **synchronous** reset (functional — all state/counter/edge-detect blocks reset on `!sync_rst_n`). Must be driven; leaving it unconnected gives X in sim / spurious resets in hardware. |
| `start` | Input | CHANNELS | Start trigger for each channel (edge-triggered) |
| `duty` | Input | CHANNELS*WIDTH | Concatenated duty cycle values for all channels |
| `period` | Input | CHANNELS*WIDTH | Concatenated period values for all channels |
| `repeat_count` | Input | CHANNELS*WIDTH | Concatenated repeat counts (0 = infinite) |
| `done` | Output | CHANNELS | Completion status for each channel |
| `pwm_out` | Output | CHANNELS | PWM output signals for each channel |

## Functional Description

### Block diagram

![pwm block diagram](../assets/rtl-common/graphviz/pwm.png)

Each of the `CHANNELS` channels is independent; the figure shows one. A rising
edge on `start[i]` moves the channel FSM to RUNNING, and the period counter
counts 0 to `period-1` and wraps. While running, `pwm_out` is high when the
count is below `duty`. Each wrap increments the repeat counter, and when
`repeat_count` periods have run (never, if `repeat_count` is 0) the FSM moves to
DONE, which drives `done[i]` and waits for the next start edge.


### State Machine

Each PWM channel runs a 3-state finite state machine:

```systemverilog
typedef enum logic [1:0] {
    IDLE = 2'b00,     // Waiting for start trigger
    RUNNING = 2'b01,  // Actively generating PWM
    DONE = 2'b10      // Completed all repeats
} state_t;
```

### State Transitions

IDLE → RUNNING:
- **Condition**: `w_start_edge && local_period > 0`
- **Action**: Reset counters and begin PWM generation

RUNNING → DONE:
- **Condition**: `w_period_complete && w_all_repeats_done`
- **Action**: Stop PWM generation and assert done flag

DONE → RUNNING:
- **Condition**: `w_start_edge`
- **Action**: Restart PWM generation with reset counters

Any State → IDLE:
- **Condition**: System reset
- **Action**: Initialize all registers

### Per-Channel Parameter Extraction

```systemverilog
localparam int EndIdx = (i + 1) * WIDTH - 1;
assign local_duty = duty[EndIdx-:WIDTH];
assign local_period = period[EndIdx-:WIDTH];
assign local_repeat = repeat_count[EndIdx-:WIDTH];
```

### Edge Detection for Start Signal

```systemverilog
always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) r_start_prev <= 1'b0;
    else r_start_prev <= start[i];
end
assign w_start_edge = start[i] && !r_start_prev;
```

### PWM Output Generation Logic

```systemverilog
always_comb begin
    case (r_state)
        RUNNING: begin
            if (local_duty == 0) begin
                // 0% duty cycle
                pwm_out[i] = 1'b0;
            end else if (local_duty >= local_period) begin
                // 100% duty cycle (duty >= period)
                pwm_out[i] = 1'b1;
            end else begin
                // Normal case: PWM high for first 'duty' cycles
                pwm_out[i] = (r_count < local_duty);
            end
        end
        default: begin
            pwm_out[i] = 1'b0;
        end
    endcase
end
```

### Counter Management

Main counter (period timing):
- Increments each clock cycle during RUNNING state
- Resets to 0 when reaching `local_period - 1`
- Controls PWM frequency

Repeat counter:
- Increments each time a period completes
- Compared against `repeat_count` to determine completion
- Special case: `repeat_count == 0` means infinite operation

### Critical Control Signals

Period completion detection:

```systemverilog
assign w_period_complete = (r_count == local_period - 1) && (r_state == RUNNING);
```

All repeats done detection:

```systemverilog
assign w_all_repeats_done = (local_repeat == 0) ? 1'b0 :  // 0 means infinite
                            (r_repeat_value >= local_repeat - 1'b1);
```

The `- 1'b1` is load-bearing. The check fires in the same cycle that
`r_repeat_value` increments at a period boundary, so a bare
`>= local_repeat` emits `local_repeat + 1` periods — one too many. With
`local_repeat = 1`: the corrected form is done at the first boundary
(`0 >= 0`), while the bare form needs a second (`0 >= 1` false, then
`1 >= 1`). The `local_repeat == 0` branch also keeps the `- 1` from
underflowing, since 0 means infinite.

### Special Implementation Notes

1. **Edge-Triggered Start Control**
- Prevents continuous restart while start signal is held high
- Enables precise control of PWM initiation
- Each channel has independent edge detection

2. **Duty Cycle Edge Cases**
- **0% Duty**: Output permanently low during RUNNING state
- **100% Duty**: Output permanently high when `duty >= period`
- **Normal Operation**: High for first `duty` clock cycles of each period

3. **Infinite Repeat Mode**
- `repeat_count = 0` enables continuous operation
- PWM runs indefinitely. A `start` pulse while RUNNING is **ignored** — the FSM
  leaves RUNNING only on `w_period_complete && w_all_repeats_done`, which never
  fires in continuous mode — so a running channel cannot be restarted or
  stopped by `start`. Use reset, or a non-zero `repeat_count`, to end it.
- Useful for continuous motor control or LED dimming

4. **Simultaneous Multi-Channel Operation**
- All channels operate independently
- No inter-channel dependencies or conflicts
- Scalable to any number of channels via parameters

5. **Reset Behavior**
- Two resets: `rst_n` (asynchronous) and `sync_rst_n` (synchronous). Either one
  returns the channel FSM to IDLE and clears counters.
- Asynchronous reset immediately stops all PWM outputs
- All internal counters and state machines reset to IDLE
- Clean startup guaranteed after reset deassertion

## Timing Characteristics

### Single Period Example (WIDTH=8, duty=3, period=8)

```
Clock:  0 1 2 3 4 5 6 7 0 1 2 3 4 5 6 7 ...
Count:  0 1 2 3 4 5 6 7 0 1 2 3 4 5 6 7 ...
PWM:    1 1 1 0 0 0 0 0 1 1 1 0 0 0 0 0 ...
```

### Multi-Repeat Example (repeat_count=2)

```
Period: 1     2     DONE
PWM:    ____
```

## Usage Examples

### Motor Speed Control

```systemverilog
// 50% duty cycle, 1kHz frequency (assuming 1MHz clock)
// WIDTH >= 10 needed for these values (default 8 truncates silently)
duty = 500;
period = 1000; 
repeat_count = 0;  // Continuous operation
```

### LED Dimming Sequence

```systemverilog
// Fade effect with 10 brightness levels
duty = brightness_level * 10;
period = 100;
repeat_count = fade_duration;
```

### Servo Motor Control

```systemverilog
// 20ms period with 1-2ms pulse width
duty = servo_position;     // 1000-2000 for 1-2ms
period = 20000;  // needs WIDTH >= 15 -- at the default 8, 20000 truncates to 32           // 20ms at 1MHz clock
repeat_count = 1;         // Single pulse
```

## Design Notes

### Applications

- Motor speed control
- LED brightness control
- Servo motor positioning
- Audio signal generation
- Power supply switching
- Heating element control

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 80 |
| Combinational cells | 1121 |
| Area excluding SRAMs | 134.68 um^2 (sequential 29.16, combinational 105.52) |

: pwm ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

Read out of the RTL, not curated: these are the
modules this one instantiates and the modules that instantiate it.

**Instantiated by:**
- `arbiter_rr_pwm_monbus`
- `arbiter_wrr_pwm_monbus`

---

## Testing

`val/common/test_pwm.py` exercises this module. It collects 2 parameter cases at the default `REG_LEVEL`.

```bash
source env_python
pytest val/common/test_pwm.py -v
```

## References

- No peer paper — counter-compare pulse-width modulation is a standard technique with no defensible single origin (marked "standard technique" in the references index).
- Harris, D.M., Harris, S.L. *Digital Design and Computer Architecture, RISC-V Edition*, Morgan Kaufmann, ch. e9 "Embedded I/O Systems", §9.3 (PWM peripheral) — textbook treatment (secondary source).
- Indexed in `rtl/common/references/README.md`

---

## Navigation

- **[← Back to rtl-common Index](index.md)**
- **[← Back to Main Documentation Index](../index.md)**
