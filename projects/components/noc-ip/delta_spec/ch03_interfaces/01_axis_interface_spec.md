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

# 1. AXIS Interface Specification

## 1.1 AXIS Signal Mapping

All network links use AXIS with these signals:

```verilog
// 128-bit data path
logic [127:0] TDATA;   // Payload (flit data)
logic [15:0]  TKEEP;   // Byte enables (usually all 1's)
logic         TLAST;   // End of packet marker
logic [1:0]   TUSER;   // Packet type (PKT_DATA/DESC/CONFIG/STATUS)
logic [3:0]   TID;     // Source tile ID (for PKT_DATA) or priority/sequence
logic [4:0]   TDEST;   // Destination tile (0-17)
logic         TVALID;  // Data valid
logic         TREADY;  // Receiver ready (backpressure)
```

**Router-to-router links** use credits instead of TREADY. Each link direction has
two return wires, `credit_vc0` and `credit_vc1`, each a one-cycle pulse per slot
freed. TREADY applies to injection and delivery ports.

**Injection ports** also carry `xfer_open` from the source, high from the first
beat of a transfer to its last
([reconfiguration](../ch04_programming_models/02_context_switching.md)).

## 1.2 TID Field Usage

**CRITICAL:** The TID field serves different purposes based on packet type:

| Packet Type | TID Meaning | Set By | Preserved By Router |
|-------------|-------------|--------|---------------------|
| PKT_DATA (from a tile) | Source Tile ID (0-15) | Tile NI (enforced) | Yes - never modified |
| PKT_DATA (from RAPIDS) | Priority/Sequence | RAPIDS MM2S | Yes |
| PKT_DESC | Priority Level | HIVE-C | Yes |
| PKT_CONFIG | Broadcast ID | HIVE-C/SERV | Yes |
| PKT_STATUS | Reporting Tile ID | SERV (= MY_TILE_ID) | Yes |

### Router TID Handling

Routers NEVER modify TID field - it flows end-to-end from source to destination:

```verilog
// Routers NEVER modify TID field
// It flows end-to-end from source to destination
always_ff @(posedge clk) begin
    if (input_valid && output_ready) begin
        output_tid <= input_tid;  // Pass through unchanged
    end
end
```

## 1.3 Multi-Flit Packets

### Single-Flit Packet (<=128 bits)

```
Beat 0: TDATA[127:0] = payload
        TLAST = 1
        TUSER = packet type
        TDEST = destination
```

### Multi-Flit Packet (>128 bits)

```
Beat 0: TDATA[127:0] = payload[127:0]
        TLAST = 0

Beat 1: TDATA[127:0] = payload[255:128]
        TLAST = 0

Beat N: TDATA[127:0] = payload[...]
        TLAST = 1  (final beat)

TUSER, TDEST and TID are held on every beat. Flits of the two virtual
channels share a link, and TUSER tells them apart. A packet is at most
MAX_PKT_FLITS (64) flits.
```

## 1.4 AXIS Handshaking

Standard AXIS ready/valid protocol:

```verilog
// Transfer occurs when both valid and ready are high
always_ff @(posedge clk) begin
    if (tvalid && tready) begin
        // Data transfer completes
        // Receiver captures tdata, tuser, tdest, etc.
    end
end

// Backpressure: Receiver asserts tready=0 to stall
// Source must hold tvalid=1 and all data stable until tready=1
```

## 1.5 Timing Diagram

### Figure 3.1: AXIS Handshake With One Stall Cycle

![AXIS Handshake With One Stall Cycle](../assets/graphviz/delta_axis_handshake.png)

---

**Next:** [Packet Format and Framing](02_packet_format.md)
