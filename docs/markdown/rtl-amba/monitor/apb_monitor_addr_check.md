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

# apb_monitor_addr_check

**Module:** `apb_monitor_addr_check.sv`
**Location:** `rtl/amba/ocelus/`
**Status:** Production Ready

**Plane:** protocol plane (APB address-range filter; used by both full and lite monitors)

---

## Overview

A configurable N-range address-violation filter for the APB monitor pipeline —
the APB mirror of `axi_monitor_addr_check`. It watches the
`cmd_valid`/`cmd_ready` handshake the `apb4_monitor` already snoops, and when an
accepted command's `paddr` falls inside any of N configured `[low, high]`
inclusive ranges it emits a `PktTypeError` MonBus packet with event code
`APB_ERR_ADDR_RANGE` (`8'h08`).

APB peripherals tend to grow reserved or protected address windows that
software must never touch, and flagging those accesses is the whole point of
this block. It adds no logic to the APB datapath itself: it snoops the command
handshake the monitor already observes, compares the accepted address against
the programmed ranges, and reports which range was hit, the offending address,
and whether the access was a read or a write.

- Up to N configurable inclusive `[low, high]` address ranges (default 4, up to 16 usable via the 4-bit range index)
- Per-range enable plus a global `cfg_addr_check_enable`
- Emits a standard MonBus error packet with the offending address, range index, and direction
- Preserves an `is_read` bit (APB has no separate AR/AW channels, so direction must be carried explicitly)
- Per-range pending mask latches hits and drains them one packet at a time under backpressure; repeat hits on one range coalesce newest-wins (see Operation)
- Side-band timestamp captured from the broadcast free-running counter on emission
- Exact-match support by setting a range's `low == high`

Typical uses: flagging accesses to reserved/protected APB register windows,
security or safety guard-banding of peripheral address maps, debug tripwires on
unexpected address regions during bring-up, and exact-address watchpoints
(`low == high`). In short: programmable, per-range address-violation reporting
on the MonBus that mirrors the AXI variant while carrying the APB-specific
read/write direction bit.

---

## Parameters

| Parameter | Type | Default | Description |
|---|---|---|---|
| N_ADDR_RANGES | int | 4 | Number of configurable `[low, high]` ranges |
| ADDR_WIDTH | int | 32 | APB address width |
| UNIT_ID | logic [7:0] | 8'h00 | Unit id stamped into emitted packets |
| AGENT_ID | logic [15:0] | 16'h0000 | Agent id stamped into emitted packets |
| PROTOCOL | logic [3:0] | PROTOCOL_APB | Protocol tag on the emitted packet. `wb4_monitor` reuses the checker on its command queue with `PROTOCOL_WB`; the event code `8'h08` is `*_ERR_ADDR_RANGE` in both packages |
| M | int | ADDR_WIDTH | Internal address-width alias |

---

## Ports

### Clock and Reset

| Port | Direction | Width | Description |
|---|---|---|---|
| clk | input | 1 | Clock |
| aresetn | input | 1 | Active-low asynchronous reset |

### Timestamp

| Port | Direction | Width | Description |
|---|---|---|---|
| i_mon_time | input | monbus_timestamp_t | Free-running counter broadcast by the monbus_group family; sampled on emission |

### Snooped APB Command Stream

| Port | Direction | Width | Description |
|---|---|---|---|
| cmd_paddr | input | M | Command address (APB `paddr`) |
| cmd_pwrite | input | 1 | Command direction (1 = write, 0 = read) |
| cmd_valid | input | 1 | Command valid (from the monitor's snoop of the APB handshake) |
| cmd_ready | input | 1 | Command ready; `valid && ready && enable` marks an accepted command |

### Range Configuration

| Port | Direction | Width | Description |
|---|---|---|---|
| cfg_addr_check_enable | input | 1 | Global enable for the checker (also gates output valid) |
| cfg_addr_range_enable | input | N_ADDR_RANGES | Per-range enable mask |
| cfg_addr_range_low | input | N_ADDR_RANGES × M | Per-range inclusive lower bound |
| cfg_addr_range_high | input | N_ADDR_RANGES × M | Per-range inclusive upper bound |

### Outgoing MonBus Packet

| Port | Direction | Width | Description |
|---|---|---|---|
| addr_pkt_valid | output | 1 | Packet valid (a pending violation is ready to emit) |
| addr_pkt_ready | input | 1 | Downstream ready; `valid && ready` accepts the packet |
| addr_pkt_data | output | monitor_packet_t | Assembled MonBus error packet |
| addr_pkt_timestamp | output | monbus_timestamp_t | Timestamp side-band (`i_mon_time`) |

---

## Functional Description

### Block diagram

![apb_monitor_addr_check block diagram](../../assets/rtl-amba/graphviz/apb_monitor_addr_check.png)

Each accepted APB address is compared against every range at once; a hit in
any enabled range is a violation. Each range has a pending slot where the
latest hit wins. One packet drains per cycle, lowest range first, held stable
while the bus stalls; the packet carries the range index, the direction and
the address.

### Combinational Range Hits

A command "fires" when `cmd_valid && cmd_ready && cfg_addr_check_enable`. For each range `i`, a one-hot hit is asserted when the range is enabled, the command fires, and `cmd_paddr` lies within `[cfg_addr_range_low[i], cfg_addr_range_high[i]]` inclusive. Setting a range's low and high equal yields exact-match (watchpoint) semantics.

### Pending Mask and Latched Snapshot

Each range has a pending bit. On a hit, the range's pending bit sets and its address and direction are latched (`r_lat_addr[i] = cmd_paddr`, `r_lat_is_read[i] = !cmd_pwrite`). This decouples detection from emission so a range with a pending violation keeps its slot while the MonBus is backpressured. It does NOT preserve every violation: there is one latch per range, so repeated hits on the SAME range coalesce and the newest address wins. Two hits on range 0 during a stall yield one packet carrying the second address; the first address is not reported. This is the same lossy-but-honest behaviour the AXI sibling documents for its DEBUG ranges. Distinct ranges do not coalesce with each other. A first-match priority encoder over `r_pending` selects the range to emit (`emit_oh` / `emit_idx`); `addr_pkt_valid` asserts when any range is pending and the checker is enabled. When the packet is accepted (`addr_pkt_valid && addr_pkt_ready`), the emitted range's pending bit clears. If a fresh hit and an accept collide on the same range in one cycle, the hit wins (the pending bit stays set), so a back-to-back violation is not dropped.

### Packet Encoding

The emitted packet is the standard 128-bit MonBus format with a 64-bit `event_data` field, assembled via `create_monitor_packet`:

- **packet_type** = `PktTypeError` (`4'h0`)
- **protocol** = `PROTOCOL` parameter: `PROTOCOL_APB` (`4'h2`) by default, `PROTOCOL_WB` (`4'h5`) inside `wb4_monitor`
- **event_code** = `APB_ERR_ADDR_RANGE` (`8'h08`)
- **channel_id** = 0 (APB has no ID concept)
- **unit_id** = `UNIT_ID`, **agent_id** = `AGENT_ID`
- **event_data[63:60]** = range index (4 bits → up to 16 ranges)
- **event_data[59]** = `is_read` (1 = read, 0 = write)
- **event_data[58:0]** = offending `cmd_paddr` (zero-padded if `M < 59`, or its low 59 bits if `M >= 59`)

### The is_read Carve-Out

The AXI variant drops the direction bit because AR and AW are separate channels — direction is implied by which monitor (read vs write) emitted the packet. APB has no such split: the same monitor sees both directions, so this block preserves an explicit `is_read` bit (carved out of the 60-bit address slot) so consumers can disambiguate read from write.

### Timestamp Side-Band

Exactly as in the AXI variant, `i_mon_time` (the free-running counter broadcast by the `monbus_group` family) is driven straight out on `addr_pkt_timestamp`, so the consuming group can stamp the violation with a bus-consistent time.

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
```systemverilog
// Guard two reserved APB windows; report violations on the MonBus.
apb_monitor_addr_check #(
    .N_ADDR_RANGES  (4),
    .ADDR_WIDTH     (32),
    .UNIT_ID        (8'h10),
    .AGENT_ID       (16'h0001)
) u_apb_addr_check (
    .clk                    (pclk),
    .aresetn                (presetn),
    .i_mon_time             (mon_time),         // from the monbus group

    // Snooped APB command handshake (from apb4_monitor)
    .cmd_paddr              (apb_paddr),
    .cmd_pwrite             (apb_pwrite),
    .cmd_valid              (cmd_valid),
    .cmd_ready              (cmd_ready),

    // Range config (range 0 = a window, range 1 = an exact watchpoint).
    //
    // cfg_addr_range_low/high are PACKED 2D arrays, so an assignment pattern
    // fills left-to-right starting at the HIGHEST index -- exactly like a
    // concatenation. The leftmost item is range 3, the rightmost is range 0.
    // Getting this backwards silently programs the wrong ranges: the enable
    // mask lights up ranges 0-1 while the intended bounds sit on 3-2.
    //                            {  r3,       r2,       r1,              r0            }
    .cfg_addr_check_enable  (1'b1),
    .cfg_addr_range_enable  (4'b0011),
    .cfg_addr_range_low     ('{32'h0, 32'h0, 32'h0000_2000, 32'h0000_1000}),
    .cfg_addr_range_high    ('{32'h0, 32'h0, 32'h0000_2000, 32'h0000_1FFF}),

    // MonBus output (connect to the group's error-drain path)
    .addr_pkt_valid         (addr_pkt_valid),
    .addr_pkt_ready         (addr_pkt_ready),
    .addr_pkt_data          (addr_pkt_data),
    .addr_pkt_timestamp     (addr_pkt_timestamp)
);
```

---

## Design Notes

### Mirror of the AXI Variant

The block shares `axi_monitor_addr_check`'s *structure* -- timestamp handling,
the pending-mask/priority-encoder emission path, and the range-index/address
packet layout -- but it is **not** a behavioural mirror. The differences are
load-bearing:

| | `apb_monitor_addr_check` | `axi_monitor_addr_check` |
|---|---|---|
| **Range meaning** | **Blocklist** — an in-range **hit** raises `APB_ERR_ADDR_RANGE` | **Allowlist** — a **miss** (outside every enabled error range) raises `AXI_ERR_ADDR_RANGE` |
| Packet classes | Error only | Error *and* `PktTypeAddrMatch` |
| Per-range flavor | none | `ADDR_RANGE_IS_ERROR` selects DEBUG vs ERROR per range |
| Enable gating | `cfg_addr_check_enable` | plus `cfg_debug_enable` / `cfg_error_enable` per path |
| Channel id | hardwired `9'h0` (APB has no ID) | from `cmd_id` |
| `is_read` | preserved in the payload | dropped (recovered from `IS_READ` + unit/agent id) |

> **The polarity inversion is the one that bites.** Programming the APB ranges
> as if they were an allowlist — the AXI convention — flags every access
> *inside* your intended-legal window as a violation and lets everything
> outside it pass silently. On APB, a configured range is a region you want to
> be told about.

### Backpressure Safety

Detection latches into `r_pending` and emission drains one range per accepted packet, so a pending RANGE survives downstream backpressure -- though repeat hits on that range coalesce to the newest address, so the count of packets is not the count of violations. The hit-versus-accept collision rule keeps the pending bit set when a new hit lands on a range being drained the same cycle.

A hit landing on a range whose beat is already being presented goes to a per-range **shadow slot** rather than overwriting the latched payload, and is installed when that beat is accepted. Rewriting a beat already on the bus would change the payload under a held valid, which the MonBus valid/ready contract forbids; the shadow keeps newest-wins for every beat except the one on the wire. The AXI sibling carries the same guard for the same reason.

### Address Field Width

For `ADDR_WIDTH >= 59` the low 59 bits of the address are carried; for narrower buses the address is zero-extended into the 59-bit payload slot. The upper four `event_data` bits are always the range index.

### Exact-Match Watchpoints

Program `cfg_addr_range_low[i] == cfg_addr_range_high[i]` to turn a range into a single-address watchpoint.

---

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 277 |
| Combinational cells | 3042 |
| Area excluding SRAMs | 361.69 um^2 (sequential 100.97, combinational 260.72) |

: apb_monitor_addr_check ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

**Used by:** the `apb4_monitor` pipeline (address-range violation reporting).

**Uses:** `ocelus_common_pkg` (`PktTypeError`, `PROTOCOL_APB`, `monbus_timestamp_t`, `create_monitor_packet`); `ocelus_amba4_pkg` (`APB_ERR_ADDR_RANGE` event code); `reset_defs.svh` (`ALWAYS_FF_RST` / `RST_ASSERTED` reset macros).

**See also:** `axi_monitor_addr_check.sv` (AXI-side equivalent, no `is_read` bit); `apb4_monitor.sv` (the APB monitor this checker plugs into).

---

## Testing

`val/amba/test_apb_monitor_addr_check.py` exercises this module. It collects 1 parameter cases at the default `REG_LEVEL`.

```bash
source env_python
pytest val/amba/test_apb_monitor_addr_check.py -v
```

---

## References

The Ocelus is an original design of this repository. The papers and standards below are related work for comparison, not sources of the design; protocol specifications define the rules the monitor observes.

- Arm. *AMBA APB Protocol Specification*, ARM IHI 0024E, Feb. 2023. [developer.arm.com/documentation/ihi0024/e](https://developer.arm.com/documentation/ihi0024/e). — §3.4 "Error response" (PSLVERR); the range check here is a monitor policy on PADDR, not a rule of the specification.
- Boulé, M., Zilic, Z. "Efficient Automata-Based Assertion-Checker Synthesis of SEREs for Hardware Emulation." *Proc. Asia and South Pacific Design Automation Conf. (ASP-DAC 2007)*, pp. 324-329, Jan. 2007. DOI: [10.1109/ASPDAC.2007.358006](https://doi.org/10.1109/ASPDAC.2007.358006). — related work: checker circuits built in hardware for emulation and silicon; this checker is a hand-written parallel range compare.
- IEEE-ISTO 5001-2003. *The Nexus 5001 Forum Standard for a Global Embedded Processor Debug Interface*, Version 2.0, IEEE Industry Standards and Technology Organization, Dec. 2003 (defining non-peer standard). — §4.8 "Breakpoints/Watchpoints": a comparable address-match event in a processor debug standard.
- Herveille, R. (ed.). *Wishbone B4: WISHBONE System-on-Chip (SoC) Interconnection Architecture for Portable IP Cores*, OpenCores, 2010. — ch. 3 bus cycles; `wb4_monitor` reuses this checker on its command queue.
- RTL: `rtl/amba/ocelus/apb_monitor_addr_check.sv`
- Packet format: `docs/markdown/rtl-amba/includes/ocelus_package_spec.md`
- Architecture: `docs/markdown/rtl-amba/shared/README.md`
- Design Guide: `docs/markdown/rtl-amba/index.md`
- Indexed in `rtl/amba/references/README.md` (local PDF: `HardwareAssertionCheckers__Boule2007.pdf`, `DebugTraceInterfaceStandard__IeeeIsto2003.pdf`, `WishboneB4Spec__OpenCores2010.pdf`)

---

**Last Updated:** 2026-07-15

---

## Navigation

- **[← Back to Shared Infrastructure Index](../_book_monitor_index.md)**
- **[← Back to rtl-amba Index](../index.md)**
- **[← Back to Main Documentation Index](../../index.md)**
