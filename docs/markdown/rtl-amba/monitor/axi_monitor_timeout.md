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

# AXI Monitor Timeout

**Module:** `axi_monitor_timeout.sv`
**Location:** `rtl/amba/ocelus/`
**Category:** Core Infrastructure
**Status:** Production Ready

**Plane:** protocol plane (timeout detector; used by both full and lite monitors)

---

## Overview

The `axi_monitor_timeout` module provides configurable timeout detection for stuck transactions — the block that notices when a protocol phase stops making progress.

This is a **shared infrastructure module** used internally by the AXI/AXIL monitors. You won't instantiate it directly, but it's central to how the monitor catches hung traffic.

Key features:

- Per-phase timeout detection (AR/AW, R/W, B)
- Configurable timeout thresholds
- Frequency scaling for timeout counts
- Timeout event reporting with transaction ID
- Active transaction tracking
- Timeout clear on transaction completion

What it's for:

1. **Per-Phase Monitoring:** separate timeouts for AR/AW, R/W, B channels
2. **Configurable Thresholds:** adjustable timeout values per phase
3. **Event Reporting:** generates timeout packets with transaction details
4. **Active Tracking:** monitors all outstanding transactions
5. **Frequency Scaling:** adapts timeout counts to system clock frequency

---

## Parameters

| Parameter | Type | Default | Description |
|---|---|---|---|
| `MAX_TRANSACTIONS` | int | 16 | Number of transactions to monitor |
| `ADDR_WIDTH` | int | 32 | Address width for reporting |
| `IS_READ` | bit | 1 | 1 = read channel, 0 = write channel |

---

## Ports

### Clock and Reset

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| `aclk` | 1 | Input | Monitor clock |
| `aresetn` | 1 | Input | Active-low asynchronous reset |

### Transaction Table

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| `trans_table` | `bus_transaction_t` x `MAX_TRANSACTIONS` | Input | The transaction manager's table, read directly as an unpacked array. This module only reads it; `axi_monitor_trans_mgr` owns the entries. |

### Timer

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| `timer_tick` | 1 | Input | One-cycle pulse from the frequency-invariant timer. Every threshold below counts these, not `aclk` cycles, so a timeout means the same wall-clock interval at any bus frequency. |

### Timeout Configuration

Each threshold is a count of `timer_tick` pulses for one phase of a transaction.

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| `cfg_addr_cnt` | 16 | Input | Address-phase timeout threshold |
| `cfg_data_cnt` | 16 | Input | Data-phase timeout threshold |
| `cfg_resp_cnt` | 16 | Input | Response-phase timeout threshold |
| `cfg_timeout_enable` | 1 | Input | Master enable for timeout detection. Low does not merely mask the output: the per-phase timers and all recorded detections are flushed, so the block is inert rather than holding stale state. A detection registered while disabled would resurface the instant the enable returned -- a detection with no `timer_tick` behind it, which the formal property `ap_no_set_without_tick` rejects. |

### Outputs

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| `timeout_detected` | `MAX_TRANSACTIONS` | Output | One bit per table slot, high for a transaction that has timed out. Consumed by the transaction manager to retire the entry. |

---

## Functional Description

### Block diagram

![axi_monitor_timeout block diagram](../../assets/rtl-amba/graphviz/axi_monitor_timeout.png)

For every table entry, three phase counters (address, data and, for writes,
response) advance on each timer tick while that phase is still open, and
clear when it is not. When a pending phase's counter reaches its configured
limit, the entry's timeout flag sets and stays set until the entry retires.
The flags go to the transaction manager, which makes the entry terminal, and
to the reporter, which turns it into a timeout packet.

### Architecture

Each transaction has 3 independent timeout counters for different phases. The
timers are dedicated per-slot state owned by this module (`r_addr_timer` /
`r_data_timer` / `r_resp_timer`, **16-bit** each — `TIMER_W = 16`, sized to hold the full microsecond threshold); the rest of the transaction
record is read live off `trans_table`. Timers count `timer_tick` events (from
the frequency-invariant timer, scaled by `cfg_freq_sel`) while their phase is
pending, and fire at `timer >= cfg_addr_cnt / cfg_data_cnt / cfg_resp_cnt`.

### Detection Semantics

The per-phase "still waiting" conditions, read straight off the live table:

| Phase | Condition |
|---|---|
| Address | `valid && state == TRANS_ADDR_PHASE && !cmd_received` (command issued, not yet accepted) |
| Data | `valid && state in {TRANS_ADDR_PHASE, TRANS_DATA_PHASE} && cmd_received && !data_completed` |
| Response | write monitors only: `valid && state == TRANS_DATA_PHASE && data_completed && !resp_received` |

Notable, deliberate properties:

- **"Command accepted, first beat never arrives" is detectable.** The data
  condition intentionally does NOT require `data_started`. With that term (the
  pre-`cb29e226` behavior) this stall class could never fire: the entry sat in
  `TRANS_ADDR_PHASE` forever, pinned its table slot, and enough of them held
  `block_ready` low permanently. A transaction whose command just handshook
  gets the full `cfg_data_cnt` window for its first beat, same as every later
  beat.
- **Runtime disable flushes state.** When `cfg_timeout_enable` is 0, all
  timers and detection flags are cleared, not merely masked. A stale
  detection computed against old timer state can therefore never resurface
  the instant the enable comes back (enforced by the `ap_no_set_without_tick`
  formal property). Disable means inert.
- **Detection is sticky until the slot retires** — the flag is held through
  `TRANS_ERROR` on purpose (that is the state a detected timeout puts the
  transaction into, and the reporter uses this vector to split timeout
  packets from genuine-error packets); it clears when the slot empties or
  reaches `TRANS_COMPLETE`.
- **This module cannot modify the table.** It exports `timeout_detected` per
  slot; `axi_monitor_trans_mgr` consumes that vector (its
  `i_timeout_detected` input) and moves the entry to `TRANS_ERROR` with
  `EVT_CMD_TIMEOUT` / `EVT_DATA_TIMEOUT` / `EVT_RESP_TIMEOUT` so it becomes
  cleanup-eligible.

---

## Timing Characteristics
| Metric | Value | Notes |
|---|---|---|
| Latency | 1-2 cycles | Typical processing delay |
| Throughput | 1 operation/cycle | Maximum rate |

---

## Usage Examples
This module is instantiated automatically within higher-level monitor modules — `axi_monitor_base` owns it, and users configure behavior through top-level monitor parameters. See the individual monitor documentation for configuration examples.

---

## Design Notes

**These are phase DURATION limits, not stall detectors.** Each timer is zeroed
only while its phase is not pending (`if (!w_data_pending[idx]) r_data_timer[idx] <= '0;`);
a beat handshake does not reset it. A long burst that is making steady progress
still trips `EVT_DATA_TIMEOUT` once the phase as a whole exceeds the threshold.
Size `cfg_timeout_cycles` for your longest legitimate burst, not for your worst
tolerable inter-beat gap.

**The thresholds are microseconds, not clocks.** `timer_tick` comes from
`counter_freq_invariant`, so a timeout means the same wall-clock time at any
`aclk` -- provided `ACLK_MHZ` matches the real frequency. Leave it at 100 on a
90 MHz part and every timeout is wrong, silently.

**`TIMER_W` is 16 deliberately.** These counters were 4 bits, and every wrapper
squashed the host's 16-bit request into them with a saturating truncation, so
any value >= 16 became 15 and the entire configurable range collapsed onto
1..15 us.

---

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 528 |
| Combinational cells | 8103 |
| Area excluding SRAMs | 891.99 um^2 (sequential 192.46, combinational 699.53) |

: axi_monitor_timeout ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **[axi_monitor_base](./axi_monitor_base.md)**

**Used by:**

- **axi_monitor_base**

**See also:**

- **Monitor Architecture:** `docs/markdown/rtl-amba/overview.md`
- **Monitor Configuration Guide:** [Monitor Base Configuration](./axi_monitor_base.md)
- **Packet Format Specification:** `docs/markdown/rtl-amba/includes/ocelus_package_spec.md`

---

## Testing

- Functional correctness of core logic
- Boundary conditions (min/max values)
- Error handling and recovery
- Interface protocol compliance

**See:** `val/amba/test_axi_monitor_trans_mgr.py` (timeout-to-terminal
transitions) and the `*_mon` wrapper suites for verification tests

## References

The Ocelus is an original design of this repository. The papers and standards below are related work for comparison, not sources of the design; protocol specifications define the rules the monitor observes.

- Arm. *AMBA AXI Protocol Specification*, ARM IHI 0022, Issue L, Aug. 2025. [developer.arm.com/documentation/ihi0022/l](https://developer.arm.com/documentation/ihi0022/l). — the specification defines no transaction timeout, so the window is a monitor policy; per-transaction watchdogs are a standard technique with no paper.
- Vermeulen, B. "Functional Debug Techniques for Embedded Systems." *IEEE Design & Test of Computers*, 25(3):208-215, May/June 2008. DOI: [10.1109/MDT.2008.66](https://doi.org/10.1109/MDT.2008.66). — survey of functional silicon debug, for context on detecting hangs.
- Indexed in `rtl/amba/references/README.md` (Monitor subsystem family; citation only)

---

## Navigation

- **[Back to Shared Infrastructure Index](../_book_monitor_index.md)**
- **[Back to rtl-amba Index](../index.md)**
- **[Back to Main Documentation Index](../../index.md)**
