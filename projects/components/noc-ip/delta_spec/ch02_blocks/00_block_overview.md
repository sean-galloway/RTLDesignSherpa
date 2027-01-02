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

# Chapter 2: Block Overview

DELTA's 4x4 mesh consists of 16 router/tile combinations, each containing several functional blocks working together to route packets and execute computation.

## Block Hierarchy

```
Per-Tile Architecture
+---------------------------------------------------------------+
|                       Tile i                                  |
|                                                               |
|  +---------------------------+  +-------------------------+   |
|  |     Router Block          |  |   Compute Element       |   |
|  |  - Input Buffers (5×8)    |  |   - Processing logic    |   |
|  |  - Packet Classifier      |  |   - Local memory        |   |
|  |  - VC Allocator           |  |   - Instruction decode  |   |
|  |  - Crossbar Switch (10×5) |  +------------+------------+   |
|  |  - Output Registers (5)   |               |                |
|  +------------+--------------+               |                |
|               |                              |                |
|               |        +---------------------+                |
|               |        |                                      |
|  +------------v--------v----------+  +--------------------+   |
|  |   Network Interface (NI)       |  |   SERV Monitor     |   |
|  |   - Injection Port             |  |   - Traffic stats  |   |
|  |   - Reception Port             |  |   - Error detect   |   |
|  |   - Packet Filter & Validator  |  |   - Status report  |   |
|  +--------------------------------+  +--------------------+   |
|               |  AXIS (128-bit)                               |
+---------------+-----------------------------------------------+
                |
                v
        To North/South/East/West neighbors
```

## Major Functional Blocks

### 1. Router Block
- **Purpose**: Route packets between five ports (N/S/E/W/Local)
- **Key Components**:
  - Input FIFOs per port: 4 flits for VC0, 8 for VC1
  - Packet classifier (TUSER/TDEST decode)
  - Virtual channel allocator (2 VCs per link)
  - 10×5 crossbar with per-output arbitration
  - One output register per port
- **Details**: [Router Architecture](01_router_architecture.md)

### 2. Network Interface (NI)
- **Purpose**: Connect compute element to router
- **Key Functions**:
  - Packetization of local data
  - Injection rate control
  - Packet type enforcement
  - Reception filtering
- **Details**: [Network Interface](02_network_interface.md)

### 3. Packet Classifier
- **Purpose**: Determine routing based on packet type and destination
- **Key Functions**:
  - Read TUSER[1:0] (packet type)
  - Read TDEST[4:0] (destination tile)
  - Compute output port via XY routing
  - Handle virtual tile mapping
- **Details**: [Packet Classifier](03_packet_classifier.md)

### 4. Virtual Channel Allocator
- **Purpose**: Arbitrate between virtual channels for output port access
- **Key Functions**:
  - Manage credit-based flow control
  - Prioritize control traffic (VC0) over data (VC1), with a starvation bound
  - Prevent deadlock via VC separation
- **Details**: [Virtual Channel Allocator](04_virtual_channel_allocator.md)

### 5. Crossbar Switch
- **Purpose**: Connect any input port to any output port
- **Key Functions**:
  - 10×5 routing, one input per VC FIFO
  - Single-cycle traversal
  - Conflict-free simultaneous transfers
- **Details**: [Crossbar Switch](05_crossbar_switch.md)

## Block Interaction Flow

```
Packet arrives at tile 1's West input port:

1. Input Buffer receives packet
   - Stores into the VC1 FIFO (8 flits)
   - Sends credit back to upstream

2. Packet Classifier examines header
   - Reads TUSER = PKT_DATA
   - Reads TDEST = 6 (tile 6)
   - Computes: current tile = 1, dest = 6
   - XY routing: go East (column 1 -> 2)

3. VC Allocator checks East output
   - PKT_DATA uses VC1
   - Credits available for VC1? Yes (6/8)
   - Grant packet to crossbar

4. Crossbar routes West -> East
   - Single cycle transfer
   - No conflicts with other ports

5. Output register stages the flit
   - Loads from the West input FIFO
   - Sends to East neighbor
   - Returns credit to West input
```

## Resource Budget (Per Router)

Unvalidated estimates: nothing here has been synthesized from this draft.

| Component | LUTs | FFs | BRAM (36Kb) |
|-----------|------|-----|-------------|
| Input Buffers (5×8 flits) | 2,000 | 1,600 | 64 bits |
| Packet Classifier | 200 | 150 | 0 |
| VC Allocator | 150 | 100 | 0 |
| Crossbar (5×5) | 400 | 200 | 0 |
| Output Buffers (5×4 flits) | 800 | 600 | 32 bits |
| **Total per router** | **~3,550** | **~2,650** | **~2** |

**Full 4×4 Network (16 routers):**
- 16 × 3,550 = 56,800 LUTs
- 16 × 2,650 = 42,400 FFs
- 16 × 2 = 32 BRAM blocks

---

**Next:** [Router Architecture](01_router_architecture.md)
