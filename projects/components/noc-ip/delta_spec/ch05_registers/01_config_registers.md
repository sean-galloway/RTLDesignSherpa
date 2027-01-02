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

# 1. Configuration Register Bank

## 1.1 Register Map

Each router/tile has configuration registers:

```
Base + 0x00: MODE_SELECT       (RO) - Active context [1:0]
Base + 0x04: ACTIVE_BANK       (RO) - Route table bank in use [0]
Base + 0x08-0x1C: Reserved
Base + 0x20: FILTER_ENABLE     (RW) - Enable packet type filtering
Base + 0x24: ALLOWED_TYPES     (RW) - Permitted TUSER values (bitmask)
Base + 0x28: RATE_LIMIT        (RW) - Max injection rate (pkts/1000 cyc)
Base + 0x2C: STATUS            (RO) - Router state, buffer occupancy
Base + 0x30: ERROR_FLAGS       (RW1C) - Protocol violations, overflows
Base + 0x34: PKT_COUNT_TX      (RO) - Packets transmitted (this tile)
Base + 0x38: PKT_COUNT_RX      (RO) - Packets received (this tile)
Base + 0x3C: VC0_CREDITS       (RO) - Available VC0 credits
Base + 0x40: VC1_CREDITS       (RO) - Available VC1 credits
Base + 0x44: ARB_CONFIG        (RW) - VC weights and starvation threshold
Base + 0x48: PATH_TIMEOUT      (RW) - cfg_path_timeout in cycles (0 = off)
Base + 0x4C: PORT_BLOCKED      (RO) - Blocked ports [3:0] = W,E,S,N
Base + 0x50: PROBE_TIMEOUT     (RW) - cfg_probe_timeout in cycles, 16 bits, reset 64
```

## 1.2 MODE_SELECT Register (Offset 0x00)

```
Bits [1:0]: context_id
  00 = Mesh (XY routing)
  01 = Systolic (nearest-neighbor)
  10 = Tree (reduction topology)
  11 = Custom (user-defined)

Bits [31:2]: Reserved (write 0)
```

**Change:** only through SET_ROUTING_MODE and CONFIG_COMMIT
**Read:** Returns current context ID

## 1.3 Route Tables

Route tables are not mapped as registers. They are written into the shadow bank
with UPDATE_ROUTE_TABLE; see [Dynamic Rerouting](../ch02_blocks/06_dynamic_rerouting.md).

## 1.4 FILTER_ENABLE Register (Offset 0x20)

```
Bit [0]: enable_filter
  0 = Accept all packet types
  1 = Filter based on ALLOWED_TYPES register

Bits [31:1]: Reserved
```

## 1.5 ALLOWED_TYPES Register (Offset 0x24)

```
Bit [0]: allow_PKT_DATA
Bit [1]: allow_PKT_DESC
Bit [2]: allow_PKT_CONFIG
Bit [3]: allow_PKT_STATUS
Bits [31:4]: Reserved

Default: 0xF (allow all)
```

**Note:** FILTER_ENABLE must be 1 for this to take effect

## 1.6 ARB_CONFIG Register (Offset 0x44)

```
Bits [7:0]:   vc0_weight     (reset 4)
Bits [15:8]:  vc1_weight     (reset 1)
Bits [31:16]: starve_thresh  (reset 64; 0 = pure strict priority)
```

Same layout as the SET_PRIORITY_WEIGHTS payload.

---

**Next:** [Router Status Registers](02_status_registers.md)
