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

# AXI Monitor Timer

**Module:** `axi_monitor_timer.sv`
**Location:** `rtl/amba/ocelus/`
**Status:** Production Ready

**Plane:** protocol plane (latency timer; used by both full and lite monitors)

---

## Overview

The AXI Monitor Timer provides frequency-invariant timing for the AXI monitor infrastructure by generating consistent timer ticks regardless of the system clock frequency. It combines a cycle-accurate global timestamp counter with a frequency-invariant timer tick generator to support both precise latency measurement and consistent timeout detection across different clock frequencies.

Key features:

- Frequency-invariant timer tick generation
- Fixed 1 MHz (1 us) tick; the 4-bit `cfg_freq_sel` selects the **clock frequency** the divider is matched to, not the tick period
- Global timestamp counter (32-bit cycle counter)
- Uses counter_freq_invariant for portable timing
- Zero-latency timestamp (combinational output)
- Consistent timeout behavior across frequencies
- Single clock domain operation
- Minimal resource utilization

The Timer module solves a portability problem that bites every monitor architecture eventually: timeout thresholds specified in cycles become frequency-dependent, so they need reconfiguration every time the clock frequency changes. By using frequency-invariant timer ticks, timeout thresholds can be specified in abstract "ticks" that represent consistent time periods regardless of the underlying clock frequency.

The global timestamp counter provides cycle-accurate timing for latency measurement and performance analysis, while the timer tick output enables timeout detection with configurable resolution.

---

## Parameters

Runtime frequency selection is via `cfg_freq_sel`. The module also exposes elaboration parameters that size the clock-frequency-invariant (CFI) counter table:

| Parameter | Type | Default | Description |
|---|---|---|---|
| `CFI_MIN_FREQ_MHZ` | int | 5 | Minimum frequency (MHz) in the CFI table |
| `CFI_MAX_FREQ_MHZ` | int | 220 | Maximum frequency (MHz) in the CFI table |
| `CFI_NUM_FREQ_ENTRIES` | int | 16 | Number of frequency entries |
| `CFI_FREQ_STRATEGY` | int | 0 | Frequency-spacing strategy selector |

`SEL_WIDTH` is derived from `CFI_NUM_FREQ_ENTRIES` and sizes `cfg_freq_sel`.

---

## Ports

### Global Clock and Reset

| Port | Direction | Width | Description |
|---|---|---|---|
| aclk | Input | 1 | Clock signal |
| aresetn | Input | 1 | Active-low asynchronous reset |

### Timer Configuration

| Port | Direction | Width | Description |
|---|---|---|---|
| cfg_freq_sel | Input | 4 | Frequency selection for timer tick (0-15) |

### Timer Outputs

| Port | Direction | Width | Description |
|---|---|---|---|
| timer_tick | Output | 1 | Timer tick signal (frequency-invariant) |
| timestamp | Output | 32 | Global timestamp counter (cycle count) |

---

## Functional Description

### Block diagram

![axi_monitor_timer block diagram](../../assets/rtl-amba/graphviz/axi_monitor_timer.png)

Two independent outputs. The timestamp is a 32-bit register that counts
every `aclk`. The tick comes from `counter_freq_invariant` (see its diagram),
which uses `cfg_freq_sel` to pick the divider that makes the tick a fixed real
time apart whatever the clock frequency; the timeout counters advance on it.

The Timer module implements two independent timing functions that work together to support the monitor infrastructure.

### Global Timestamp Counter

The timestamp counter provides cycle-accurate time reference:

**Implementation:**

- 32-bit up-counter
- Increments every clock cycle
- Resets to zero on aresetn assertion
- Registered output (r_timestamp)

**Purpose:**

- Transaction timestamp marking (addr_timestamp, data_timestamp, resp_timestamp)
- Latency calculation (timestamp differences)
- Performance metric computation
- Event correlation across transactions

**Range and Wraparound:**

- Maximum count: 2^32 - 1 = 4,294,967,295 cycles
- At 1 GHz: ~4.3 seconds before wraparound
- At 100 MHz: ~43 seconds before wraparound
- Wraparound handled naturally in latency calculations (32-bit arithmetic)

**Usage Example:**
```systemverilog
// Transaction manager records timestamp
addr_timestamp <= timestamp;  // When address phase completes

// Later, calculate latency
latency = data_timestamp - addr_timestamp;  // Handles wraparound
```

### Frequency-Invariant Timer Tick

The timer tick provides consistent periodic signal across frequencies:

**Implementation:**

- Uses counter_freq_invariant module from rtl/common/
- Configured via cfg_freq_sel (4-bit selection: 0-15)
- Generates single-cycle pulse (timer_tick) at configured interval
- Combinational output (w_timer_tick)

**Frequency Selection:**

`cfg_freq_sel` does **not** select a tick period. The tick rate is **fixed at
1 MHz — one tick per microsecond** — and `cfg_freq_sel` indexes a lookup table
of *clock frequencies in MHz* so the divider can produce that 1 us tick from
whatever clock this instance actually runs on. That is the whole point of the
"frequency-invariant" name: a timeout of N is N microseconds on every clock.

The table is built at elaboration from `CFI_MIN_FREQ_MHZ`, `CFI_MAX_FREQ_MHZ`,
`CFI_NUM_FREQ_ENTRIES` and `CFI_FREQ_STRATEGY`. With this module's defaults
(5-220 MHz, 16 entries, LINEAR) the entries are
`freq[i] = 5 + (220 - 5) * i / 15`:

| cfg_freq_sel | Clock (MHz) | Divisor (cycles/tick) | cfg_freq_sel | Clock (MHz) | Divisor |
|---|---|---|---|---|---|
| 0 | 5 | 5 | 8 | 119 | 119 |
| 1 | 19 | 19 | 9 | 134 | 134 |
| 2 | 33 | 33 | 10 | 148 | 148 |
| 3 | 48 | 48 | 11 | 162 | 162 |
| 4 | 62 | 62 | 12 | 177 | 177 |
| 5 | 76 | 76 | 13 | 191 | 191 |
| 6 | 91 | 91 | 14 | 205 | 205 |
| 7 | 105 | 105 | 15 | 220 | 220 |

The divisor **is** the frequency in MHz, because dividing an F-MHz clock by F
gives 1 MHz. So the rule for setting it is simply: **pick the entry closest to
your actual `aclk` frequency.**

> **Instantiated through `axi_monitor_base`, the table is flat.** The base
> module defaults `CFI_MIN_FREQ_MHZ = CFI_MAX_FREQ_MHZ = 100`, so every entry
> is 100 and the tick is exactly 1 us at 100 MHz *regardless of
> `cfg_freq_sel`*. Override the CFI parameters only if the design changes
> `aclk` at runtime. A monitor running at a clock the table cannot express
> ticks at the wrong rate, and every timeout scales with it.

**Purpose:**

- Timeout detection timing base
- Consistent timeout duration across frequencies
- Periodic performance metric reporting
- Threshold comparison timing

**Tick Characteristics:**

- Single cycle pulse (asserts high for 1 cycle)
- Precise period (no jitter or drift)
- Synchronous to aclk
- Immediately reflects cfg_freq_sel changes

### Counter Freq Invariant Integration

The module instantiates counter_freq_invariant with specific configuration:

**Instance Configuration:**
```systemverilog
counter_freq_invariant #(
    .COUNTER_WIDTH    (1),                    // Only need tick output
    .MIN_FREQ_MHZ     (CFI_MIN_FREQ_MHZ),
    .MAX_FREQ_MHZ     (CFI_MAX_FREQ_MHZ),
    .NUM_FREQ_ENTRIES (CFI_NUM_FREQ_ENTRIES),
    .FREQ_STRATEGY    (CFI_FREQ_STRATEGY)
) timer_counter (
    .clk         (aclk),
    .rst_n       (aresetn),
    .sync_reset_n(1'b1),
    .freq_sel    (cfg_freq_sel),
    .tick        (w_timer_tick),
    .o_counter   ()                           // counter output unused
);
```

**Design Rationale:**

- `COUNTER_WIDTH=1`: only the tick pulse is needed, not the counter value
- The CFI_* parameters are forwarded so the frequency table is sized by this
  module's parameters rather than hard-coded
- `sync_reset_n` tied high: no need for a synchronous reset
- `o_counter` left open: only the tick matters (note the `o_` prefix — there
  is no port named `counter`)

**counter_freq_invariant Module:**

- Located in `rtl/common/counter_freq_invariant.sv`
- Divides an arbitrary clock down to a **1 MHz tick**
- `freq_sel` indexes a table of clock frequencies in MHz; the entry is used
  directly as the divisor
- Supports LINEAR (uniform) and POW2 (doubling) table spacing
- See `rtl/common/` documentation for detailed behavior

### Integration with Monitor Architecture

The Timer module provides fundamental timing services to the entire monitor infrastructure.

#### Output Integration

**To Transaction Manager (axi_monitor_trans_mgr):**

- timestamp output provides time reference
- Used to mark transaction phase completion times
- Enables latency calculation in reporter

**To Timeout Module (axi_monitor_timeout):**

- timer_tick output drives timeout detection
- Timeout module increments counters on each tick
- Enables frequency-invariant timeout thresholds

**To Reporter Module (axi_monitor_reporter):**

- Indirect use via transaction table timestamps
- Reporter calculates latencies from timestamp differences
- Performance metrics derived from timestamp data

#### Configuration Strategy

There is one rule: **set `cfg_freq_sel` to the table entry closest to your
actual `aclk` frequency.** The tick is 1 us at that setting, and every timeout
threshold is then read directly in microseconds.

| aclk | Default table (5-220 MHz, LINEAR) | Resulting tick |
|---|---|---|
| 100 MHz | `cfg_freq_sel = 4'd7` (105 MHz — nearest entry) | 1.05 us (5% long) |
| 200 MHz | `cfg_freq_sel = 4'd14` (205 MHz) | 1.025 us (2.5% long) |
| 50 MHz | `cfg_freq_sel = 4'd3` (48 MHz) | 0.96 us (4% short) |

The tick period is **divisor / f_clk** — the selected entry is a cycle count, so
a divisor above your real clock rate makes the tick (and every timeout built on
it) run *long*, and one below makes it run *short*. The residual error is the
gap between your clock and the nearest table entry;
a table built for one exact frequency (`CFI_MIN = CFI_MAX = aclk_mhz`, which is
what `axi_monitor_base` does at 100 MHz) has none.

**Sizing timeouts.** Because the tick is 1 us, the timeout counts are
microseconds directly — no cycle arithmetic:

```
cfg_addr_cnt = 100    // 100 us on the command phase
cfg_data_cnt = 500    // 500 us on the data phase
```

The counts are 16-bit, so the range is 1..65535 us (~65 ms), and `16'hFFFF` is
the conventional "effectively never" setting.

---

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

## Usage Examples

Every parameter and port below is read from the module declaration.

```systemverilog
axi_monitor_timer #(
    .CFI_MIN_FREQ_MHZ      (5),
    .CFI_MAX_FREQ_MHZ      (220),
    .CFI_NUM_FREQ_ENTRIES  (16),
    .CFI_FREQ_STRATEGY     (0)
) u_axi_monitor_timer (
    .aclk                  (aclk),
    .aresetn               (aresetn),
    .cfg_freq_sel          (cfg_freq_sel),
    .timer_tick            (timer_tick),
    .timestamp             (timestamp)
);
```

## Design Notes

### Timestamp Wraparound Handling

The 32-bit timestamp counter wraps to zero after ~4.3 seconds at 1 GHz:

**Latency Calculation:**
Latency calculations naturally handle wraparound through unsigned arithmetic:
```systemverilog
latency = end_timestamp - start_timestamp;  // Works across wraparound
```

**Example:**
```
start_timestamp = 0xFFFF_FFFF (max value)
end_timestamp   = 0x0000_0005 (after wraparound)
latency = 0x0000_0005 - 0xFFFF_FFFF = 0x0000_0006 (6 cycles)
```

**Limitations:**

- Maximum measurable latency: 2^31 cycles (half of counter range)
- Exceeding this causes incorrect results
- In practice, transaction latencies << 2^31 cycles

**Mitigation:**
If longer-term timestamps are needed, extend the timestamp to 64 bits (requires parameter addition).

### Frequency Selection Is Not a Granularity Trade-off

`cfg_freq_sel` is a **clock-matching** control, not a resolution control.
Every valid setting produces the same 1 us tick; a setting that does not match
`aclk` does not buy finer or coarser timeouts, it simply makes every timeout
wrong by the ratio between the selected entry and the real clock. There is no
power/precision trade-off to tune here.

Timeout *resolution* is fixed at 1 us. If you need finer resolution than that,
the lever is the CFI table (build it for a sub-multiple of the real clock so
the tick is shorter), not `cfg_freq_sel`.

### Dynamic Frequency Scaling

When the system clock changes at runtime (DFS):

**Timestamp counter:** keeps counting *cycles*, so latency measurements are in
cycles and their absolute-time meaning shifts with the clock.

**Timer tick:** the divisor is whatever `cfg_freq_sel` selected, so after a
clock change the tick is no longer 1 us — it is off by the ratio of the new
clock to the selected table entry, and every timeout scales with it.

**Recommendation:** re-point `cfg_freq_sel` at the table entry matching the new
frequency whenever the clock changes; this is exactly the case the CFI table
exists for, and it is why the default table spans 5-220 MHz rather than being
built for a single frequency. (`axi_monitor_base` instantiates a flat 100 MHz
table by default, which is correct for a fixed-clock design and wrong for a DFS
one — override the CFI_* parameters there.)

### Zero Timestamp on Reset

The timestamp counter resets to zero on aresetn assertion:

**Implications:**

- First transaction after reset has timestamp near zero
- Timestamps from before reset invalid after reset
- No timestamp preservation across resets

**Best Practice:**
Reset all monitors simultaneously to ensure consistent timestamp domain across the system.

### Timer Tick Duty Cycle

The timer_tick output is a single-cycle pulse:

**Characteristics:**

- High for exactly 1 cycle
- Low for (tick_period - 1) cycles
- Duty cycle = 1 / tick_period

**Usage:**
Modules should use timer_tick as an enable/trigger signal, not as a clock. It's synchronous to aclk but much slower, making it unsuitable as a clock source.

### Resource Utilization

The timer module has minimal resource cost:

**Registers:**

- 32-bit timestamp counter
- 1-bit counter in counter_freq_invariant
- Prescaler state in counter_freq_invariant

**Combinational Logic:**

- Increment logic for timestamp
- Frequency divider in counter_freq_invariant

### Multiple Timer Instances

Each monitor instance can have its own timer if needed:

**Advantages of Separate Timers:**

- Independent frequency selection per monitor
- No timing constraints between monitors
- Simpler physical design (local timing)

**Advantages of Shared Timer:**

- Single timestamp domain across monitors
- Easier event correlation
- Reduced resource utilization

**Recommendation:**
Use shared timer unless monitors operate at different frequencies or in different clock domains.

---

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 54 |
| Combinational cells | 308 |
| Area excluding SRAMs | 46.64 um^2 (sequential 19.68, combinational 26.96) |
| Memories built from flops | 16x8 (1R0W, async read) |

: axi_monitor_timer ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

**Used by:**

- axi_monitor_base.sv (primary user)
- axi_monitor_filtered.sv (via axi_monitor_base)
- All AXI/AXIL monitor variants

**Uses:**

- counter_freq_invariant.sv (from rtl/common/)
- Provides frequency-invariant counting capability

**Critical interfaces:**

- **To axi_monitor_trans_mgr:**
  - timestamp output (32-bit time reference)
- **To axi_monitor_timeout:**
  - timer_tick output (timeout trigger)

**Related infrastructure:**

- axi_monitor_trans_mgr.sv (timestamp consumer)
- axi_monitor_timeout.sv (timer tick consumer)
- axi_monitor_reporter.sv (indirect via timestamps)

---

## Testing

**No dedicated testbench for this module.** It has no
`val/**/test_axi_monitor_timer.py`. It is exercised indirectly, through the tests of
modules that instantiate it (directly or further up):

- `axi4_master_rd_mon` -- `val/**/test_axi4_master_rd_mon.py`
- `axi4_master_wr_mon` -- `val/**/test_axi4_master_wr_mon.py`
- `axi4_slave_rd_mon` -- `val/**/test_axi4_slave_rd_mon.py`
- `axi4_slave_wr_mon` -- `val/**/test_axi4_slave_wr_mon.py`
- `axi5_master_rd_mon` -- `val/**/test_axi5_master_rd_mon.py`

Indirect coverage exercises this module only in the configurations those
parents elaborate. A parameter or mode no parent uses is untested.

Treat any behaviour described on this page as unverified by simulation.

---

## References

### Related work and specifications

The Ocelus is an original design of this repository. The papers and standards below are related work for comparison, not sources of the design; protocol specifications define the rules the monitor observes.

- IEEE-ISTO 5001-2003. *The Nexus 5001 Forum Standard for a Global Embedded Processor Debug Interface*, Version 2.0, IEEE Industry Standards and Technology Organization, Dec. 2003 (defining non-peer standard). — §4.11 timestamping: a comparable optional timestamp in a debug standard. The 1 us prescaler (`counter_freq_invariant`) is a standard technique, indexed as such in `rtl/common/references/README.md`.
- Indexed in `rtl/amba/references/README.md` (local PDF: `DebugTraceInterfaceStandard__IeeeIsto2003.pdf`)

### Specifications
- Base Module: [axi_monitor_base.md](axi_monitor_base.md)
- Timeout Module: [axi_monitor_timeout.md](axi_monitor_timeout.md)
- Transaction Manager: [axi_monitor_trans_mgr.md](axi_monitor_trans_mgr.md)

### Source Code
- RTL: `rtl/amba/ocelus/axi_monitor_timer.sv`
- Counter: `rtl/common/counter_freq_invariant.sv`
- Documentation: `docs/markdown/rtl-common/counter_freq_invariant.md`
- Tests: `val/amba/test_axi4_master_rd_mon.py` (integration)

### Configuration Guides
- [Monitor Base Configuration](./axi_monitor_base.md) - Timeout configuration
- `docs/markdown/rtl-amba/index.md` - Subsystem requirements

---

**Last Updated:** 2025-10-24

---

## Navigation

- **[Back to axi_monitor_base](axi_monitor_base.md)**
- **[Previous: axi_monitor_timeout](axi_monitor_timeout.md)**
- **[Back to Shared Infrastructure Index](../_book_monitor_index.md)**
- **[Back to rtl-amba Index](../index.md)**
