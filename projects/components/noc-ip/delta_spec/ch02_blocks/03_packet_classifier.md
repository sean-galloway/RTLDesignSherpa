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

# 3. Packet Classifier

## 3.1 Purpose

The Packet Classifier examines packet headers (TUSER, TDEST) and determines the appropriate output port based on the configured routing algorithm.

## 3.2 Classification Flow

```
Packet arrives at input buffer
         |
         v
+------------------+
| Extract Header   |
| - TUSER[1:0]     |
| - TDEST[4:0]     |
| - TID[3:0]       |
+--------+---------+
         |
         v
+------------------+
| Decode Pkt Type  |
| PKT_DATA    (00) |
| PKT_DESC    (01) |
| PKT_CONFIG  (10) |
| PKT_STATUS  (11) |
+--------+---------+
         |
         v
+------------------+
| Route by Type    |
| See logic below  |
+--------+---------+
         |
         v
    Output Port
   (N/S/E/W/L)
```

## 3.3 Routing Logic by Packet Type

### PKT_DATA (0b00)

Route to compute tile or RAPIDS based on TDEST:

```verilog
if (pkt_tdest == 5'd16) begin
    // Destination: RAPIDS DMA (virtual tile 16)
    route_to_virtual_tile(16);  // Via tile 12 south port
end else if (pkt_tdest < 5'd16) begin
    // Destination: Physical tile 0-15
    route_via_xy_algorithm(current_tile, pkt_tdest[3:0]);
end else begin
    // Invalid destination
    drop_packet();
    set_error_flag(ERR_INVALID_DEST);
end
```

### PKT_DESC (0b01)

Always route to RAPIDS (only valid destination):

```verilog
// PKT_DESC always goes to RAPIDS (virtual tile 16)
route_to_virtual_tile(16);
```

### PKT_CONFIG (0b10) and Multicast

Proposed. PKT_CONFIG is the only multicast packet. It is always a single flit on
VC0, and TDATA[15:0] names the tiles it is for. TDEST is ignored.

Each router splits the mask by output port, using the same route table row that
unicast packets from that input use, and sends one copy per port. A copy carries
only the tiles reached through its port, so every named tile receives exactly
one copy. The local port is one of the ports.

```verilog
// Per VC0 input FIFO, for a PKT_CONFIG flit at its front.
// port_of[d]: this input port's active table entry for tile d
//             (0=N, 1=S, 2=E, 3=W, 4=L, 7=no route).
// granted[o]: output o takes its copy this cycle.
logic [15:0] mask, dests [5], out_mask [5];
logic [4:0]  branch, want, blocked, granted, sent;
logic        head_valid, pop;

always_comb begin
    for (int o = 0; o < 5; o++) begin
        for (int d = 0; d < 16; d++)
            dests[o][d] = (port_of[d] == 3'(o));
        out_mask[o] = mask & dests[o];          // mask carried by that copy
        branch[o]   = |out_mask[o];
        want[o]     = head_valid && branch[o] && !sent[o] && !blocked[o];
    end
    pop = head_valid && &(~branch | sent | granted | blocked);
end

always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n)   sent <= '0;
    else if (pop) sent <= '0;
    else          sent <= sent | granted;
end
```

- **Each branch arbitrates on its own.** `want[o]` is this FIFO's VC0 request to
  output `o` in [output arbitration](05_crossbar_switch.md). Branches may leave
  in different cycles, and no branch waits for another. The flit leaves the FIFO
  when all have gone.
- **Delivery.** The local branch hands the flit to the tile's network interface.
- **Lost branches.** A branch to a blocked port is discarded. A tile with no
  route is dropped from the mask.
- **Drain counters.** When the flit reaches the front of the FIFO, `created`
  rises by the number of branches less one. `retired` rises by one for each
  branch delivered or discarded, or by one if there are no branches.
- **Ordering.** Two commands from one source to one tile take the same path and
  stay in order. Arrival times at different tiles are unrelated.
- **Deadlock.** Each branch is a legal unicast step, and the whole packet sits in
  one FIFO slot. So multicast adds no channel dependency that XY or up\*/down\*
  unicast does not already have.
- **Cost of a slow branch.** VC0 traffic behind the flit in that FIFO waits for
  the slowest branch.

Multicast of PKT_DATA, for example one weight set to many tiles, is not
supported. A multi-flit copy would need either room for the whole packet in each
FIFO or a deadlock rule for branches that hold several outputs at once.

### PKT_STATUS (0b11)

Always route to HIVE-C monitoring aggregator:

```verilog
// PKT_STATUS always goes to HIVE-C (virtual tile 17)
route_to_virtual_tile(17);
```

## 3.4 XY Routing Implementation

```verilog
function [2:0] xy_route(
    input [3:0] current,
    input [3:0] destination
);
    logic [1:0] curr_x, curr_y;
    logic [1:0] dest_x, dest_y;

    // Extract coordinates
    curr_x = current[1:0];     // Column
    curr_y = current[3:2];     // Row

    dest_x = destination[1:0]; // Dest column
    dest_y = destination[3:2]; // Dest row

    // X-dimension first (deadlock-free)
    if (dest_x < curr_x) begin
        return PORT_WEST;
    end else if (dest_x > curr_x) begin
        return PORT_EAST;
    end else if (dest_y < curr_y) begin
        return PORT_NORTH;
    end else if (dest_y > curr_y) begin
        return PORT_SOUTH;
    end else begin
        return PORT_LOCAL;  // Arrived
    end
endfunction
```

## 3.5 Virtual Tile Handling

Special logic for virtual tiles (RAPIDS=16, HIVE-C=17):

```verilog
function [2:0] route_to_virtual_tile(
    input [4:0] virtual_id
);
    if (virtual_id == 16) begin
        // RAPIDS: Route to tile 12, then south
        if (MY_TILE_ID == 12) begin
            return PORT_SOUTH;  // Exit to RAPIDS
        end else begin
            return xy_route(MY_TILE_ID, 12);  // Route to tile 12
        end
    end else if (virtual_id == 17) begin
        // HIVE-C: Route to tile 3, then north
        if (MY_TILE_ID == 3) begin
            return PORT_NORTH;  // Exit to HIVE-C
        end else begin
            return xy_route(MY_TILE_ID, 3);  // Route to tile 3
        end
    end
endfunction
```

## 3.6 Performance

- **Classification latency:** 1 cycle (combinational + 1 FF stage)
- **Complexity:** O(1) - constant time for all packet types
- **Resources:** ~200 LUTs, ~150 FFs per router

---

**Next:** [Virtual Channel Allocator](04_virtual_channel_allocator.md)
