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

# gaxi_skid_buffer

**Module:** `gaxi_skid_buffer.sv`
**Location:** `rtl/amba/gaxi/`
**Status:** Production Ready

---

## Overview

The skid buffer is the simplest useful elastic buffer: it decouples a producer from a consumer and absorbs backpressure so neither side has to stall the other. Storage is a shift register and the output is registered, so the minimum latency is one clock.

### Key Features

- **Registered Output:** Data appears one clock after an accepted write
- **Elastic Buffering:** Depth 2-8 entries prevent pipeline stalls
- **Single Clock Domain:** Synchronous design for simplicity
- **Parameterized:** Configurable data width and depth
- **Efficient:** Shift register implementation, minimal logic

---

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `DATA_WIDTH` | int | 32 | Data bus width in bits |
| `DEPTH` | int | 2 | Buffer depth: 2..8 inclusive (odd depths are legal), or 0 for a combinational pass-through (no register: `wr_ready = rd_ready`, `rd_valid = wr_valid`, `rd_data = wr_data`, counts read 0). Elaboration fails on 1 and above 8. Depth 0 serves the bridge's per-port latency modes. |
| `DATA_RST` | bit | 0 | Slot storage reset style (memory-controllers MC-004). `0`: the slots are written in a reset-free `always_ff` gated only by the load/shift conditions and a vacated slot is not cleared, so `rd_data` holds stale data while `rd_valid` is low; the head slot is one 2:1 mux per bit and every other slot a clock-enabled flop (about 0.5 LUT per data flop on Artix-7). `1`: the pre-MC-004 storage, every slot async-reset to zero and the vacated tail cleared to zero (about 1 LUT per data flop). The handshake outputs and `count` are identical in both styles; only `rd_data` while `rd_valid` is low differs. |

**Derived Parameters:**
- `DW` = DATA_WIDTH
- `BUF_WIDTH` = DATA_WIDTH × DEPTH (total buffer storage)
- `BW` = BUF_WIDTH

---

## Ports

```systemverilog
module gaxi_skid_buffer #(
    parameter int DATA_WIDTH = 32,
    parameter int DEPTH = 2,        // 2..8 inclusive, or 0 = pass-through
    parameter bit DATA_RST = 1'b0,  // 0 = reset-free slots (FPGA), 1 = legacy reset + clear
    parameter int DW = DATA_WIDTH,
    parameter int BUF_WIDTH = DATA_WIDTH * DEPTH,
    parameter int BW = BUF_WIDTH
) (
    // Global Clock and Reset
    input  logic          axi_aclk,
    input  logic          axi_aresetn,

    // Write Interface (Input Side)
    input  logic          wr_valid,
    output logic          wr_ready,
    input  logic [DW-1:0] wr_data,

    // Read Interface (Output Side)
    output logic          rd_valid,
    input  logic          rd_ready,
    output logic [DW-1:0] rd_data,

    // Status/Monitoring
    output logic [3:0]    count,     // Current buffer occupancy
    output logic [3:0]    rd_count   // Same as count (for compatibility)
);
```

### Clock and Reset

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `axi_aclk` | input | 1 | Clock |
| `axi_aresetn` | input | 1 | Active-low asynchronous reset |

### Write Interface

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `wr_valid` | input | 1 | Write data valid |
| `wr_ready` | output | 1 | Ready to accept write |
| `wr_data` | input | DATA_WIDTH | Write data |

### Read Interface

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `rd_valid` | output | 1 | Read data valid |
| `rd_ready` | input | 1 | Ready to accept read |
| `rd_data` | output | DATA_WIDTH | Read data |

### Status

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `count` | output | 4 | Current buffer occupancy (0 to DEPTH) |
| `rd_count` | output | 4 | Same as count (for compatibility) |

---

## Functional Description

### Block diagram

![gaxi_skid_buffer block diagram](../../assets/rtl-amba/graphviz/gaxi_skid_buffer.png)

Write beats drop down the left into the slot shift register; the head slot (slot 0) goes back up the right as `rd_data`. A write lands at the tail (slot `count`), a read shifts every slot down by one, and a simultaneous write and read shifts and loads slot `count-1`. The center block holds the slot count and computes `wr_ready` and `rd_valid` one cycle ahead, so both handshake outputs are registered.

### Operation Modes

The skid buffer operates in different modes based on occupancy:

#### 1. Empty Mode (count = 0)

**One-Cycle Fill:**
- A write accepted at cycle N appears on `rd_data` at cycle N+1
- `rd_valid` asserts the cycle after `wr_valid` is accepted
- There is no combinatorial `wr_data` → `rd_data` path

Both storage and valid are registered:

```systemverilog
assign rd_data = r_data[0];   // r_data written only inside ALWAYS_FF_RST
rd_valid <= (r_data_count >= 2) ||
            (r_data_count == 4'b0001 && (~w_rd_xfer || w_wr_xfer)) ||
            (r_data_count == 4'b0000 && w_wr_xfer);
```

![Streaming read/write](../../assets/WAVES/gaxi_skid_buffer/zero_latency_bypass_001.png)

**WaveJSON:** [zero_latency_bypass_001.json](../../assets/WAVES/gaxi_skid_buffer/zero_latency_bypass_001.json)

**Key Observations:**
- Write at cycle N → read valid at cycle N+1
- Minimum latency is 1 clock, not 0
- `count` increments when write occurs without simultaneous read

> The waveform file is still named `zero_latency_bypass` from the pre-refactor
> design and captures a partially-filled buffer streaming, not an empty-buffer
> bypass. The name is stale; the RTL it was captured from is current.

#### 2. Partially Full Mode (0 < count < DEPTH)

**Elastic Storage:**
- Data buffered in shift register
- Both write and read can occur simultaneously
- `count` tracks occupancy

![Simultaneous Read/Write](../../assets/WAVES/gaxi_skid_buffer/simultaneous_rdwr_001.png)

**WaveJSON:** [simultaneous_rdwr_001.json](../../assets/WAVES/gaxi_skid_buffer/simultaneous_rdwr_001.json)

**Key Observations:**
- Simultaneous operations: count stays constant
- Write-only: count increments
- Read-only: count decrements

#### 3. Nearly Full Mode (count = DEPTH - 1)

**Smart Backpressure:**
- `wr_ready` stays high if read occurring
- Prevents false stalls

#### 4. Full Mode (count = DEPTH)

**Backpressure Applied:**
- `wr_ready` = 0 (cannot accept more writes)
- Must read to make space

![Burst Write Until Full](../../assets/WAVES/gaxi_skid_buffer/burst_write_full_001.png)

**WaveJSON:** [burst_write_full_001.json](../../assets/WAVES/gaxi_skid_buffer/burst_write_full_001.json)

**Key Observations:**
- `wr_ready` deasserts when buffer full
- Subsequent writes blocked until space available
- Reading creates space, `wr_ready` reasserts

### Internal State Machine

The module implements a shift register for data storage:

```systemverilog
// Data storage: shift register
logic [DATA_WIDTH-1:0] r_data [DEPTH];  // unpacked array, shifts on read
logic [3:0]           r_data_count;  // Current occupancy

// Transfer detection
logic w_wr_xfer = wr_valid & wr_ready;
logic w_rd_xfer = rd_valid & rd_ready;
```

**State Transitions:**

| Condition | wr_xfer | rd_xfer | Action | count Change |
|-----------|---------|---------|--------|--------------|
| Write only | 1 | 0 | Shift data in | +1 |
| Read only | 0 | 1 | Shift data out | -1 |
| Simultaneous | 1 | 1 | Shift data in/out | 0 |
| Idle | 0 | 0 | No change | 0 |

### Ready/Valid Logic

```systemverilog
// Write ready conditions
wr_ready <= (count <= DEPTH-2) ||
            (count == DEPTH-1 && (~wr_xfer || rd_xfer)) ||
            (count == DEPTH && rd_xfer);

// Read valid conditions
rd_valid <= (count >= 2) ||
            (count == 1 && (~rd_xfer || wr_xfer)) ||
            (count == 0 && wr_xfer);
```

---

## Timing Characteristics

### Latency

| Condition | Latency | Cycles |
|-----------|---------|--------|
| Empty → Read | 1 | One clock (registered output) |
| Write → Read (buffered) | 1 | One clock cycle |
| Backpressure response | 1 | One clock after full |

### Throughput

- **Maximum:** 1 transfer per clock cycle
- **Sustained:** 1 transfer per clock (with proper flow control)

### Critical Paths

- **Write → Read (empty):** One clock. The path from `r_data[0]` to the consumer is the one to close, not a write-to-read bypass -- there is none.
- **Ready/Valid Logic:** Single-cycle registered

---

## Waveforms

Six captured scenarios cover the interesting corners. Each links its WaveJSON so you can re-render or zoom.

### Scenario 1: Streaming Read/Write

A partially-filled buffer streaming, with `rd_data` trailing `wr_data`:

![Streaming read/write](../../assets/WAVES/gaxi_skid_buffer/zero_latency_bypass_001.png)

**WaveJSON:** [zero_latency_bypass_001.json](../../assets/WAVES/gaxi_skid_buffer/zero_latency_bypass_001.json)

### Scenario 2: Burst Write Until Full

Demonstrates backpressure behavior:

![Burst Write Full](../../assets/WAVES/gaxi_skid_buffer/burst_write_full_001.png)

**WaveJSON:** [burst_write_full_001.json](../../assets/WAVES/gaxi_skid_buffer/burst_write_full_001.json)

### Scenario 3: Simultaneous Read/Write

Pass-through operation with constant occupancy:

![Simultaneous R/W](../../assets/WAVES/gaxi_skid_buffer/simultaneous_rdwr_001.png)

**WaveJSON:** [simultaneous_rdwr_001.json](../../assets/WAVES/gaxi_skid_buffer/simultaneous_rdwr_001.json)

### Scenario 4: Burst Read Until Empty

Draining the buffer:

![Burst Read Empty](../../assets/WAVES/gaxi_skid_buffer/burst_read_empty_001.png)

**WaveJSON:** [burst_read_empty_001.json](../../assets/WAVES/gaxi_skid_buffer/burst_read_empty_001.json)

### Scenario 5: Fill Then Drain Pattern

Complete fill phase followed by drain:

![Fill Then Drain](../../assets/WAVES/gaxi_skid_buffer/fill_then_drain_001.png)

**WaveJSON:** [fill_then_drain_001.json](../../assets/WAVES/gaxi_skid_buffer/fill_then_drain_001.json)

### Scenario 6: Alternating Read/Write

Continuous interleaved operations:

![Alternating R/W](../../assets/WAVES/gaxi_skid_buffer/alternating_rdwr_001.png)

**WaveJSON:** [alternating_rdwr_001.json](../../assets/WAVES/gaxi_skid_buffer/alternating_rdwr_001.json)

---

## Usage Examples

### Example 1: Basic Pipeline Stage

```systemverilog
// Break long combinatorial path
gaxi_skid_buffer #(
    .DATA_WIDTH(64),
    .DEPTH(4)
) u_pipeline_stage (
    .axi_aclk    (clk),
    .axi_aresetn (rst_n),
    .wr_valid    (stage1_valid),
    .wr_ready    (stage1_ready),
    .wr_data     (stage1_data),
    .rd_valid    (stage2_valid),
    .rd_ready    (stage2_ready),
    .rd_data     (stage2_data),
    .count       (stage_occupancy),
    .rd_count    ()
);
```

### Example 2: Backpressure Absorption

```systemverilog
// Absorb temporary backpressure from downstream
gaxi_skid_buffer #(
    .DATA_WIDTH(128),
    .DEPTH(8)               // Larger depth for more buffering
) u_backpressure_buffer (
    .axi_aclk    (clk),
    .axi_aresetn (rst_n),
    .wr_valid    (continuous_valid),  // Always producing
    .wr_ready    (continuous_ready),
    .wr_data     (continuous_data),
    .rd_valid    (bursty_valid),      // Intermittent consumer
    .rd_ready    (bursty_ready),
    .rd_data     (bursty_data),
    .count       (buffer_level),
    .rd_count    ()
);

// Monitor buffer level for flow control
assign almost_full = (buffer_level >= 6);  // Threshold
```

### Example 3: Monitoring Occupancy

```systemverilog
gaxi_skid_buffer #(
    .DATA_WIDTH(32),
    .DEPTH(4)
) u_monitored (
    .axi_aclk    (clk),
    .axi_aresetn (rst_n),
    .wr_valid    (wr_valid),
    .wr_ready    (wr_ready),
    .wr_data     (wr_data),
    .rd_valid    (rd_valid),
    .rd_ready    (rd_ready),
    .rd_data     (rd_data),
    .count       (fifo_count),
    .rd_count    ()
);

// Performance monitoring
always_ff @(posedge clk) begin
    if (fifo_count > max_count_seen)
        max_count_seen <= fifo_count;

    if (fifo_count == 4'h0 && wr_valid && wr_ready)
        bypass_events <= bypass_events + 1;  // Track bypass usage
end
```

---

## Design Notes

### Depth Selection

| DEPTH | Use Case | Latency | Buffering |
|-------|----------|---------|-----------|
| 2 | Minimal buffering, tight timing | 1 cycle | Limited backpressure tolerance |
| 4 | Standard pipeline stage | 1 cycle | Moderate backpressure tolerance |
| 6 | Heavier buffering needs | 1 cycle | Good backpressure tolerance |
| 8 | Maximum buffering | 1 cycle | Excellent backpressure tolerance |

**Recommendation:** Use DEPTH=4 for most cases - good balance of buffering and resource usage.

### Timing Closure

If the memory-to-output path creates timing violations:

**Option 1:** Add pipeline stage after skid buffer
```systemverilog
// Skid buffer (registered read)
gaxi_skid_buffer #(.DATA_WIDTH(32), .DEPTH(4)) u_skid (...);

// Additional register stage
always_ff @(posedge clk) begin
    if (skid_rd_valid && skid_rd_ready) begin
        final_data <= skid_rd_data;
        final_valid <= 1'b1;
    end else if (final_ready) begin
        final_valid <= 1'b0;
    end
end
```

**Option 2:** Use FIFO with REGISTERED=1 instead (see [gaxi_fifo_sync](gaxi_fifo_sync.md))

### Area vs. Performance Trade-offs

| Metric | DEPTH=2 | DEPTH=4 | DEPTH=8 |
|--------|---------|---------|---------|
| Flops | 2×DW | 4×DW | 8×DW |
| LUTs | ~40 | ~50 | ~70 |
| Minimum Latency | 1 cycle | 1 cycle | 1 cycle |
| Backpressure Tolerance | Low | Moderate | High |

### Error Checking

**The module contains no assertions.** The 2026-04-23 storage refactor removed
the checks this section used to quote, and the quoted code would not have
caught anything anyway — both `if` bodies were empty.

Protocol violations are caught in verification instead, not by the RTL:

- `val/amba/test_gaxi_skid_buffer.py` drives the handshake through the GAXI
  BFMs, which flag a transfer asserted against a deasserted `ready`
- Occupancy is checked against a model on every beat

If you want in-RTL checking, add it at the integration level where a failure
can be tied to a specific producer or consumer.

### Issue 1: Timing Violation on the Read Path

**Symptom:** Setup time violation into the consumer's capture flop

**Solution:**
```systemverilog
// Add register stage after skid buffer
gaxi_skid_buffer #(...) u_skid (...);

always_ff @(posedge clk) begin
    registered_data <= skid_rd_data;
    registered_valid <= skid_rd_valid;
end
```

### Issue 2: Buffer Overflow

**Symptom:** Data loss, `count` exceeds DEPTH

**Debug:**
1. Check write logic respects `wr_ready`
2. Verify DEPTH parameter is sufficient
3. Monitor `count` signal - should never exceed DEPTH

### Issue 3: Unexpected Latency

**Symptom:** Data takes multiple cycles to appear at output

**Debug:**
1. Check buffer was empty when write occurred
2. Verify `rd_ready` is asserted (prevents data from appearing)
3. Look at `count` - if non-zero, data is buffered

---

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 70 |
| Combinational cells | 470 |
| Area excluding SRAMs | 65.41 um^2 (sequential 25.52, combinational 39.89) |
| Memories built from flops | 2x32 (2R3W, async read) |

: gaxi_skid_buffer ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- [gaxi_fifo_sync](gaxi_fifo_sync.md) - Larger depth, optional registered output
- [gaxi_fifo_async](../../rtl-cdc/gaxi_fifo_async.md) - Clock domain crossing
- [gaxi_skid_buffer_async](../../rtl-cdc/gaxi_skid_buffer_async.md) - Async version

---

## Testing

**Test File:** `val/amba/test_gaxi_skid_buffer.py`

**Test Modes:**
- `mode='skid'` → Tests this module specifically
- `mode='fifo_mux'` → Tests gaxi_fifo_sync with REGISTERED=0
- `mode='fifo_flop'` → Tests gaxi_fifo_sync with REGISTERED=1

**WaveDrom Test:** `val/amba/test_gaxi_wavedrom_example.py` — generates comprehensive timing diagrams showing all 6 scenarios.

### Running Tests

```bash
# Functional test (skid buffer mode)
pytest val/amba/test_gaxi_skid_buffer.py -k "skid" -v

# Generate waveforms
pytest val/amba/test_gaxi_wavedrom_example.py -v
cd val/amba && bash wd_cmd.sh
```

---

## References

- Arm. *AMBA AXI and ACE Protocol Specification*, ARM IHI 0022, Issue H, 2020. [developer.arm.com/documentation/ihi0022/h](https://developer.arm.com/documentation/ihi0022/h), sec. A3.2.1 "Handshake process" and A3.3.1 "Dependencies between channel handshake signals" — the valid/ready contract on both ports.
- Carloni, L.P., McMillan, K.L., Sangiovanni-Vincentelli, A.L. "Theory of Latency-Insensitive Design." *IEEE Trans. Computer-Aided Design of Integrated Circuits and Systems*, 20(9):1059–1076, Sept. 2001. DOI: [10.1109/43.945302](https://doi.org/10.1109/43.945302) — relay stations (Sec. IV-B): the registered stage that lets a valid/ready channel be cut without changing behaviour.
- Cortadella, J., Kishinevsky, M., Grundmann, B. "Synthesis of Synchronous Elastic Architectures." *Proc. 43rd Design Automation Conference (DAC)*, pp. 657–662, 2006. DOI: [10.1145/1146909.1147077](https://doi.org/10.1145/1146909.1147077) — Property 3.1 (capacity >= forward + backward latency) is why a buffer with registered `rd_valid` and registered `wr_ready` needs `DEPTH >= 2` for one transfer per clock.
- Chipressian. *Crack the Hardware Interview - from RTL Designers' Perspective*, ch. 2 "Handshake Protocols" (forward and backward register slices) — textbook treatment (secondary source).
- Dally, W.J., Towles, B. *Principles and Practices of Interconnection Networks*, Morgan Kaufmann, 2004, ch. 13 "Buffered Flow Control", sec. 13.3 "Buffer Management and Backpressure" — textbook treatment (secondary source).
- Indexed in `rtl/amba/references/README.md` (local PDF: `LatencyInsensitiveDesign__Carloni2001.pdf`, `ElasticBuffer__Cortadella2006.pdf`)

- **Tutorial:** [GAXI WaveDrom Tutorial](../../TestTutorial/wavedrom_gaxi_example.md)
- **Overview:** [GAXI Index](index.md)
- **Source:** `rtl/amba/gaxi/gaxi_skid_buffer.sv`
- **Tests:** `val/amba/test_gaxi_skid_buffer.py`, `val/amba/test_gaxi_wavedrom_example.py`

---

**Version:** 1.0
**Last Updated:** 2025-10-06
**Maintained By:** RTL Design Sherpa Project

---

## Navigation

- **[← Back to GAXI Index](README.md)**
- **[← Back to rtl-amba Index](../index.md)**
