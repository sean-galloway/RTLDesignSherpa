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

# Appendix B: Configuration Commands

## B.1 Command Code Reference

| Code | Command | Payload | Description |
|------|---------|---------|-------------|
| 0x0001 | SET_ROUTING_MODE | context_id[1:0], bank | Set the routing context taken up at the next commit |
| 0x0002 | UPDATE_ROUTE_TABLE | bank, in_port[2:0], 18 ports | Write one input port's row of the shadow table |
| 0x0004 | SET_PRIORITY_WEIGHTS | vc0_wt[7:0], vc1_wt[7:0], thresh[15:0] | Set VC weights and starvation threshold |
| 0x0008 | FLUSH_BUFFERS | none | Last resort: discard everything in flight |
| 0x0010 | RESET_STATISTICS | none | Clear packet counters |
| 0x0020 | SET_CONGESTION_THRESHOLD | threshold[7:0] | Set buffer occupancy threshold for congestion flag |
| 0x0040 | CONFIG_PREPARE | none | Stop injection before a drain |
| 0x0080 | CONFIG_ACTIVATE | none | Resume injection |
| 0x0100 | ENABLE_FILTER | types[3:0] | Enable packet type filtering |
| 0x0200 | DISABLE_FILTER | none | Disable packet type filtering |
| 0x0400 | DRAIN_COUNT | none | Collect created and retired packet counts |
| 0x0800 | CONFIG_COMMIT | bank | Make the named bank active |
| 0x1000 | FENCE_PORT | router[3:0], port[2:0] | Fence a link and close open packets from it |
| 0x2000 | UNBLOCK_PORT | router[3:0], port[2:0] | Return a port to arbitration |
| 0x4000 | READ_RX_COUNT | channel[3:0] | Read a receiver's byte count |
| 0x4001 | CANCEL_RX | channel[3:0] | Reset a receiver before a retry |
| 0x4002 | RESEND | destination[4:0] | Ask a tile to send a transfer again |
| 0x4003 | READ_TX_COUNT | channel[3:0] | Read a source's byte count |
| 0x4004 | SELECT_ATTACHMENT | A or B | Choose the RAPIDS attachment |

## B.2 Broadcast vs Unicast

**Broadcast (tile_mask = 0xFFFF):**
- Reaches all 16 tiles
- Used for global configuration (weights, reset stats)

**Multicast (tile_mask = subset):**
- Reaches specific tiles
- Example: Configure row 2 only (mask = 0x0F00)

**Unicast (tile_mask = single bit):**
- Reaches one tile
- Example: Set congestion threshold on tile 7 (mask = 0x0080)

## B.3 Command Examples

### Example 1: Global Context Switch

Use the sequence in [Drain and Reconfiguration](ch04_programming_models/02_context_switching.md);
`SET_ROUTING_MODE` alone changes nothing until `CONFIG_COMMIT`.

### Example 2: VC Arbitration for Row 2

```c
// After VC1 waits 32 cycles, run a round of 8 VC0 and 2 VC1 flits
pkt_config_t cmd;
cmd.tile_mask = 0x0F00;              // Tiles 8-11 (row 2)
cmd.command = CMD_SET_PRIORITY_WEIGHTS;
cmd.payload = (32 << 16) | (2 << 8) | 8;  // thresh=32, VC1=2, VC0=8
send_config_packet(&cmd);
```

### Example 3: Update Routes on Tile 7

```c
// Row of the shadow table for packets arriving from the local port (4).
// 18 ports of 3 bits, one per destination.
uint64_t body = (uint64_t)shadow_bank | (4u << 1);
for (int dest = 0; dest < 18; dest++)
    body |= (uint64_t)port_for[dest] << (4 + 3 * dest);
flood_to(CMD_UPDATE_ROUTE_TABLE, 7, body);   // control channel, router 7
```

---

**Back to:** [Index](delta_index.md)
