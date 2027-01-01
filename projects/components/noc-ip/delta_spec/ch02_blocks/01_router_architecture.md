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

# 1. Router Architecture

## 1.1 Five-Port Router Design

```
         North (to tile i-4)
            ^
            |
West <------+------> East
  (i-1)     |       (i+1)
            |
            v
         South (to tile i+4)

            |
            v
        Local Port
    (to compute tile i)
```

## Port Functions

- **North/South/East/West:** Inter-router links (128-bit AXIS)
- **Local:** Connection to tile's Network Interface (NI)

## 1.2 Router Block Diagram

```
+------------------------------------------------------------+
|                  Router i                                  |
|                                                            |
|  +----------+  +----------+  +----------+    (×5 ports)    |
|  |  Input   |  |  Input   |  |  Input   |                 |
|  | VC0, VC1 |  | VC0, VC1 |  | VC0, VC1 |                 |
|  |  FIFOs   |  |  FIFOs   |  |  FIFOs   |                 |
|  +-----+----+  +-----+----+  +-----+----+                 |
|        |             |             |                       |
|        +-------------+-------------+                       |
|                      v                                     |
|           +----------------------+                         |
|           |  Packet Classifier   |                         |
|           |  - Reads TUSER[1:0]  |                         |
|           |  - Reads TDEST[4:0]  |                         |
|           |  - Computes next hop |                         |
|           +----------+-----------+                         |
|                      v                                     |
|           +----------------------+                         |
|           |  Virtual Channel     |                         |
|           |  Allocator           |                         |
|           |  - 2 VCs per port    |                         |
|           |  - Credit-based FC   |                         |
|           +----------+-----------+                         |
|                      v                                     |
|           +----------------------+                         |
|           |   Crossbar Switch    |                         |
|           |   10×5, per output   |                         |
|           +----------+-----------+                         |
|                      |                                     |
|        +-------------+-------------+                       |
|        v             v             v                       |
|  +----------+  +----------+  +----------+    (×5 ports)    |
|  |  Output  |  |  Output  |  |  Output  |                 |
|  | Register |  | Register |  | Register |                 |
|  | (1 flit) |  | (1 flit) |  | (1 flit) |                 |
|  +----+-----+  +----+-----+  +----+-----+                 |
|       |            |            |                          |
+-------+------------+------------+-------------------------+
        |            |            |
       AXIS         AXIS         AXIS
     (to next)    (to next)    (to next)
```

## 1.3 XY Routing Algorithm

```verilog
function [2:0] compute_output_port(
    input [4:0] current_tile,  // 0-15: a router is always a physical tile
    input [4:0] dest_tile,     // 0-15 mesh, 16=RAPIDS, 17=HIVE-C
    input [1:0] pkt_type
);
    // Signed, 4 bits: virtual tiles sit at row 4 and row -1
    logic signed [3:0] curr_x, curr_y;
    logic signed [3:0] dest_x, dest_y;

    // Extract coordinates (4x4 mesh)
    curr_x = $signed({2'b00, current_tile[1:0]});  // Column
    curr_y = $signed({2'b00, current_tile[3:2]});  // Row

    // Handle virtual tiles
    if (dest_tile == 16) begin  // RAPIDS
        dest_x = 4'sd0;  // Column 0
        dest_y = 4'sd4;  // Virtual row 4 (south of row 3)
    end else if (dest_tile == 17) begin  // HIVE-C
        dest_x = 4'sd3;  // Column 3
        dest_y = -4'sd1; // Virtual row -1 (north of row 0)
    end else begin
        dest_x = $signed({2'b00, dest_tile[1:0]});
        dest_y = $signed({2'b00, dest_tile[3:2]});
    end

    // XY routing: X-dimension first
    if (dest_x < curr_x) begin
        return PORT_WEST;
    end else if (dest_x > curr_x) begin
        return PORT_EAST;
    end else if (dest_y < curr_y) begin
        return PORT_NORTH;
    end else if (dest_y > curr_y) begin
        return PORT_SOUTH;
    end else begin
        return PORT_LOCAL;  // Arrived at destination
    end
endfunction
```

This is the boot routing. [Route tables](06_dynamic_rerouting.md) replace it
when software reroutes.

## 1.4 Routing Latency

**Single-hop latency:**
- Input buffering: 1 cycle
- Routing decision: 1 cycle
- Crossbar traversal: 1 cycle
- Output register: 1 cycle
- **Total: 3-4 cycles per hop**

**Multi-hop examples (4×4 mesh):**
| Source -> Dest | Hops | Latency (cycles) |
|----------------|------|------------------|
| T0 -> T1 | 1 | 3-4 |
| T0 -> T5 | 2 | 6-8 |
| T0 -> T15 | 6 | 18-24 (worst case) |
| Any -> RAPIDS (avg) | 4.0 | 12-16 |
| Any -> HIVE-C (avg) | 4.0 | 12-16 |

---

**Next:** [Network Interface](02_network_interface.md)
