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

# Bridge: AXI4 Full Crossbar Generator - Product Requirements Document

**Project:** Bridge
**Version:** 2.2
**Status:** Phase 2 Complete - Simplified Architecture with Hard Limits
**Created:** 2025-10-18
**Last Updated:** 2026-09-13

---

## Executive Summary

**Bridge** is a Python-based AXI4 crossbar generator that produces simple, performant SystemVerilog RTL for connecting multiple AXI4 masters to multiple AXI4 slaves. The name follows the infrastructure theme - bridges connect different regions, enabling communication across divides, just like crossbars connect masters and slaves.

**Design Philosophy:** A simple AMBA fabric that is performant, but makes no attempt to support all features. ID and address widths are PER PORT, set in the TOML (`id_width`, `addr_width`) -- see §5.3, "Configuration Is Generation-Time, Not Parameters". An earlier revision of this line claimed hard 8-bit/64-bit limits; the generator has never enforced them, and the shipped configs use 2-, 4- and 8-bit IDs.

**Key Differentiator from Delta:**
- **Delta:** AXI-Stream crossbar (streaming data, single channel, simple routing)
- **Bridge:** AXI4 full crossbar (memory-mapped, 5 channels, burst support, `bridge_id` sideband routing)

**Key Differentiator from Commercial IP:**
- **Commercial AXI4 Crossbars:** Feature-complete, support every AXI4 edge case, complex configurability
- **Bridge:** Simple and performant, supports common use cases, hard limits for simplicity

**Target Use Case:** High-performance memory-mapped interconnects for multi-core processors, accelerators, and memory controllers where simplicity and performance matter more than spec compliance.

---

## Design Philosophy

**Vision:** A simple AMBA fabric that is performant, but makes no attempt to support all features.

### Core Principles

**1. Simplicity Over Completeness**
- Focus on common use cases, not edge cases
- Implement what's needed for real hardware, not AXI4 spec compliance theater
- Prefer straightforward implementations over complex feature sets

**2. Performance First**
- Direct connections where possible (matching widths = zero overhead)
- Minimal conversion logic in critical paths
- Optimize for throughput and latency, not feature count

**3. Hard Limits for Simplicity**

We enforce uniform widths on certain parameters to eliminate complexity:

| Parameter | Hard Limit | Rationale |
|-----------|-----------|-----------|
| **ID Width** | Per port, set at generation | NOT fixed at 8. The TOML sets `id_width` per port and the generated bridge bakes it in -- `bridge_2x2_rw` has 4-bit IDs. This row previously said "8 bits (fixed)", which the generator has never enforced. |
| **Address Width** | Per port, set at generation | NOT fixed at 64. `bridge_2x2_rw` is a 32-bit-address bridge. Same correction as the row above. |
| **Data Width** | Variable (32b-512b) | Width converters ONLY for data. Commonly needed for bandwidth optimization. |

**Why This Works:**
- ID width conversion adds complexity with minimal benefit (nobody needs >256 outstanding transactions per master)
- Address width conversion is rarely needed (peripheral addresses fit in 32-bit, but using 64-bit everywhere is simpler)
- Data width conversion is the ONLY width conversion that provides real value (bandwidth matching)

**4. What We DON'T Support (By Design)**

Features intentionally excluded for simplicity:
- (Both of these WERE excluded once and no longer are: ID width and address
  width are per-port generation inputs. Left here as history because the
  "design differentiator" argument above still cites them.)
- ~~No AXI4-Lite protocol variant~~ -- `axil` and `axil5` ARE supported, as slave protocols (converted at the boundary by `axi4_to_axil4_{rd,wr}` / `axi4_to_axil5_{rd,wr}`) and, since bridge TASK-004 (was BRIDGE-014), as master protocols (tied-off promotion plus the AXI5-Lite sideband surface). `apb` / `apb5` likewise work on both sides (`axi4_to_apb{4,5}_shim` at a slave, `apb{4,5}_to_axi4` at a master), Wishbone B4 since bridge TASK-008 (was BRIDGE-019) (`axi4_to_wb4` / `wb4_to_axi4`), and AXI3 (`axi4_to_axi3` at a slave, `axi3_to_axi4` at a master).
- No ACE protocol extensions (cache coherency)
- ~~No AXI5 features~~ -- interop-mode AXI5 sideband, native sideband through the structs, atomics of every class and APB5/AXI5-Lite ports were delivered by bridge TASK-002 (was BRIDGE-002); what is NOT built is a fabric that is itself AXI5 (bridge TASK-007, was BRIDGE-018)
- QoS, Region and REQUEST-side User (AWUSER/ARUSER/WUSER) are routed since
  `c2955863`/`2b229516`. RESPONSE-side User is not: `BUSER`/`RUSER` exist as
  ports but the master adapters tie them to zero (`.fub_axi_buser(1'b0)`,
  `.fub_axi_ruser(1'b0)`), so a slave's response User never reaches its
  master. An earlier correction of this line said "end to end", which was
  true only of the request side.

**5. What We DO Support**

Core AXI4 features that matter:
- Full 5-channel AXI4 protocol (AW, W, B, AR, R)
- Burst transactions (INCR, WRAP, FIXED)
- In-order completion. Responses are routed by a per-master `bridge_id`
  sideband and an in-order FIFO, NOT by matching AXI IDs -- see FR-2.
- Per-port latency modes: `latency = "cut_all" | "cut_ax" | "cut_none"` on
  axi4/axi5 ports, and the TOML skid depths now take effect -- fixed
  limitation, GitHub #119 L7.
- Plain-crossbar mode: `[bridge] preset = "xbar"` -- no registered stage at
  any same-clock axi4/axi5 port, no rate buffer, no ID remap (`id_remap =
  false`, also settable on its own). 0 cycles master to slave on a direct
  path, measured by `test_bridge_2x2_rw_xbar_preset`. For users who need
  a simple crossbar rather than the full adapter set.
- Outstanding limits per port: `max_outstanding` (power of two 2..64, default
  16 from `[bridge].max_outstanding`) sizes every master and slave tracker --
  fixed limitation, GitHub #119 L5 (was a hard 16).
- Multiple outstanding transactions per master, **to several slaves at
  once** -- fixed limitation, GitHub #119 L1 (2026-10-15). The master adapter tracks per ID
  (`[bridge].id_track_bits`, default 4): a new AW/AR waits only when its ID is
  already in flight to a DIFFERENT slave, which is AXI's same-ID ordering rule.
  A new AW also waits while W is still owed to a different slave (W carries no
  ID). Responses from different slaves return in whatever order they arrive.
  Read-return-atomic and trace-echo ports included (GitHub #119 L1b).
- Transaction IDs remapped to slots (bridge TASK-018, 2026-10-19): a master
  whose ID is wider than `$clog2(max_outstanding)` bits gets a remap table
  per direction in its adapter. A request's ID reuses its live slot or takes
  a free one, the fabric ID is `{master index, slot}`, and the slot in a
  response restores the ID. Slave-side IDs, and every per-ID structure in the
  fabric, are sized by outstanding requests rather than by the masters' ID
  widths: five 8-bit masters at 16 outstanding give 7-bit IDs at the slaves,
  not 11. A master no wider than a slot, or a read-return-atomic port, keeps
  its own ID.
- Channel-specific masters (write-only, read-only, read-write)
- Data width conversion (32b ↔ 64b ↔ 128b ↔ 256b ↔ 512b)
- Configurable M×N topology (1-32 masters, 1-256 slaves)
- Fair round-robin arbitration per slave

### Architecture Philosophy

**Delivered:** Intelligent width-aware routing, not a fixed-width crossbar.
The generated adapters carry per-width paths and convert only at a mismatch.

**OLD Approach (What We're Moving Away From):**
```
Master (64b) → Upsize(64→256) → Fixed 256b Crossbar → Downsize(256→64) → Slave (64b)
```
- Two conversions for same-width connections (wasteful!)
- Artificial bandwidth bottleneck
- Unnecessary logic and latency

**NEW Approach (Target Architecture):**
```
Master (64b) → Direct Connection → Slave (64b)    [0 conversions!]
Master (512b) → Conv(512→64) → Slave (64b)         [1 conversion]
```
- Per-master paths to each unique slave width it connects to
- Direct paths where widths match (zero overhead)
- Converters only where actually needed
- Router selects appropriate path based on address decode

**Result:** Minimal conversion logic, maximum performance, pragmatic simplicity.

---

## CRITICAL: RTL Regeneration Requirements

**ALL generated RTL files MUST be deleted and regenerated together whenever ANY generator code changes.**

**Why This Matters:**
- Generated RTL files may have interdependencies (bridges, wrappers, integrators)
- Generator code changes can create version mismatches between files
- Partial regeneration creates subtle incompatibilities that cause test failures
- Even "small innocuous" generator changes can have cascading effects

**The Rule:**
```bash
# WRONG - Partial regeneration
./bridge_generator.py --masters 5 --slaves 3 --output ../rtl/
# Only regenerates bridge_axi4_flat_5x3.sv
# Other files (wrappers, integrators) now mismatched!

# CORRECT - Full regeneration
cd bin
make clean                               # Delete ALL generated bridges (rtl/generated/)
make all                                 # Regenerate everything from bridge_batch.csv
```

**Generator Files That Trigger Full Regeneration:**
- `bin/bridge_generator.py` - Main bridge generator (CSV/TOML driven)
- Any Python file in `bin/bridge_pkg/` (components/, generators/, config, csv_parser, ...)
- Any Jinja template in `bin/bridge_pkg/jinja_templates/`
- `bridge_wrapper_generator.py` - Wrapper generation
- **Any** Python file in `projects/components/fabric-gen-ip/bridge/bin/`

**Symptoms of Version Mismatch:**
- Tests that previously passed now fail
- Simulation errors about missing signals
- Mismatched port widths or counts
- Address decode routing to wrong slaves

**Think of Generated RTL Like Compiled Code:**
When you update a compiler, you don't selectively recompile - you rebuild everything.
When you update a generator, you don't selectively regenerate - you regenerate everything.

---

## 1. Product Overview

### 1.1 Purpose

Bridge automates generation of AXI4 crossbar infrastructure:
- **Python code generation** - Parameterized RTL generation (similar to APB/Delta)
- **Performance modeling** - Analytical + simulation validation
- **Flat topology** - Full M×N interconnect matrix
- **`bridge_id` sideband routing** - in-order response return (see FR-2)
- **Burst optimization** - Pipelined burst transfers

### 1.2 Target Audience

**Primary Users:**
- RTL designers building SoC interconnect
- System architects evaluating interconnect topologies
- Verification engineers needing crossbar testbenches
- Students learning AXI4 protocol and interconnects

**Educational Focus:**
- Demonstrates AXI4 protocol complexity
- Shows arbitration strategies for memory-mapped busses
- Teaches ID-based transaction tracking
- Illustrates burst optimization techniques

### 1.3 Success Criteria

**Functional:**
- [x] Generates working AXI4 crossbar RTL (bridge_generator.py)
- [x] Generates CSV/TOML-configured bridges (bridge_generator.py + bridge_pkg/; the earlier separate bridge_csv_generator.py was merged in)
- [x] Passes Verilator lint
- [x] Supports 1-32 masters, 1-256 slaves
- [x] Handles out-of-order completion via IDs: a multi-master AXI3/AXI4/AXI5
  slave (or any `enable_ooo` slave) routes each response by the master index
  in its ID, so it may complete IDs in any order (bridge BUG-012; by ID bits
  since bridge W12, 2026-10-18).
- [x] Supports burst lengths 1-256 beats
- [x] Channel-specific masters (wr/rd/rw) for resource optimization (Phase 2)
- [x] APB converter integration -- DELIVERED. `axi4_to_apb4_shim` is
      instantiated by `apb_periph_adapter.sv` in every mixed config, and
      `bridge_1x2_rw_apb5`, `bridge_1x2_rw_apb5_mon` and the four `mix_*`
      bridges ship with APB slaves.
- [x] AXI3 converter integration -- DELIVERED. `axi4_to_axi3` and `axi3_to_axi4`
      boundary converters are emitted for `protocol = "axi3"` slave and master
      ports; `bridge_1x2_axi3`, `bridge_2x2_axi3_masters`, `bridge_2x2_axi3_slaves`
      and `bridge_mix_e` ship as validation fixtures.

**Performance:**
- [x] Latency: 2 cycles each way, 4 round trip, for a direct AXI4 path
  (bridge-added, zero-wait slave). Re-baselined 2026-10-22 from the original
  "<= 3 cycles": that figure described a wrapperless flat crossbar, and the
  generated bridge is not one -- its adapters carry per-ID tracking, ID
  remap, width conversion and by-ID response routing behind a skid each side. The
  Micro Architect accepted 4 on that basis. Measured, and asserted exactly by
  `test_bridge_2x2_rw_latency` (HAS Table 5.7); `xbar_pipeline = true` makes
  it 3 each way (`test_bridge_2x2_rw_pipe_latency`); `preset = "xbar"` makes
  it 0 (`test_bridge_2x2_rw_xbar_preset`). Width converters and the
  APB/AXIL shims add stages on their paths.
- [x] Throughput: a master may have transactions in flight at several slaves at once (per-ID tracking, `aw_gate_ok`/`ar_gate_ok`); the old one-target-per-master rule was lifted 2026-10-15 (limitation fixed, GitHub #119 L1). Exceptions: rr_atomic and trace-echo ports, see MAS 2.1. Measured against offered load under uniform, permutation and hot-spot traffic (bridge TASK-014, HAS 5.1); the one loss found, head-of-line blocking at a shared slave's in-order R output under uniform traffic past saturation (0.67 of capacity at 2x on `bridge_2x2_rw`), is removed by `[bridge] r_queue_depth` (bridge TASK-021: 1.00 at every load point with 8 beats; default 0, the minimal fabric).
- [x] Performance models implemented (bridge_model.py - V1 Flat; in `deprecated/` since 2026-10-18, superseded by the measured perf suite)
- [x] Fmax ≥ 300 MHz on UltraScale+ FPGAs: measured 2026-10-23 on a Zynq US+ ZU7EV -2, ~375 MHz for the fabric-benchmark 4 x 4 and ~425-450 MHz for the same bridge as `preset = "xbar"` (4.2)

**Quality:**
- [x] Complete specifications (PRD) before code
- [x] Performance models validate requirements (bridge_model.py, now `deprecated/`; `dv/tests/test_bridge_perf_char.py` measures them)
- [x] All generated RTL Verilator verified
- [x] Integration examples provided (CSV examples)
- [x] Comprehensive documentation (bin/GENERATOR_ARCHITECTURE.md, docs/bridge_has/, docs/bridge_mas/)

### 1.4 Implementation Status and Phases

**Unified Generator (bridge_generator.py):**

The bridge generator now supports both TOML/CSV configuration and legacy array-indexed modes:

**Configuration Modes:**
1. **TOML/CSV Mode (Preferred)**
   - TOML port configuration (`bridge_name.toml`)
   - CSV connectivity matrix (`bridge_name_connectivity.csv`)
   - Custom port prefixes (`rapids_m_axi_`, `cpu_m_axi_`, etc.)
   - Interface wrapper integration (timing isolation)
   - Mixed protocols (AXI4 + AXI3 + APB + AXI4-Lite slaves)
   - Channel-specific masters (wr/rd/rw)
   - Status: Phase 2 complete, Phase 3 pending

2. **Legacy CSV Mode (Backwards Compatible)**
   - Separate `ports.csv` and `connectivity.csv` files
   - Migration path to TOML format
   - See `bin/test_configs/README.md` for conversion guide

**Phase Status:**

**Phase 1: CSV Configuration COMPLETE**
- CSV parser (ports.csv, connectivity.csv)
- Port generation with custom prefixes
- Converter identification logic
- Basic crossbar instantiation

**Phase 2: Channel-Specific Masters COMPLETE (2025-10-26)**
- Added `channels` field to PortSpec (rw/wr/rd)
- Conditional port generation based on channels
- **Resource Optimization:**
  - wr (write-only): AW, W, B channels only → 39% port reduction
  - rd (read-only): AR, R channels only → 61% port reduction
  - rw (full): All 5 channels
- Width converter awareness (only generate needed converters)
- Example: 4-master bridge saves 35% signals with optimized channels

**Phase 3: APB Converter Integration -- DELIVERED**
- AXI2APB converter module: `axi4_to_apb4_shim`, emitted by
  `axi4_to_apb4_shim_component.py`
- APB signal packing/unpacking: in the shim
- APB converter instantiation in generated bridges: `apb_periph_adapter.sv`
  and the `periph5_adapter.sv` variants
- Width converter + APB converter chaining: the `*_mon` builds chain the AXI4
  timing wrapper into the shim
- End-to-end testing with APB slaves: `test_bridge_1x2_rw_apb5*` and the
  `mix_*` suites, all in the 72-test FULL regression
- The "placeholders with TODO comments" status was stale. This block said
  PENDING while the shim it describes was shipping in six configurations.

**Additional Resources:**
- `deprecated/models/bridge_model/bridge_model.py` - analytical performance model (V1 Flat), unused
- `deprecated/rtl/bridge_cam.sv` - hand-written per-ID CAM. Not instantiated by any
  generated module since bridge W12 (2026-10-18): by-ID slaves read the
  master index off the ID instead.
- See `bin/GENERATOR_ARCHITECTURE.md` for the generator/build mechanics
- See `docs/bridge_has/` and `docs/bridge_mas/` for architecture diagrams and specs
  (the older BRIDGE_CURRENT_STATE.md / BRIDGE_ARCHITECTURE_DIAGRAMS.md were superseded)

---

## 2. Architecture Overview

### 2.1 AXI4 vs AXIS vs APB

| Feature | APB | AXI-Stream (Delta) | AXI4 (Bridge) |
|---------|-----|-------------------|---------------|
| **Protocol Type** | Simple register bus | Streaming data | Memory-mapped burst |
| **Channels** | 1 (address + data) | 1 (data stream) | 5 (AW, W, B, AR, R) |
| **Request Generation** | Address range decode | TDEST decode | Address range decode |
| **Arbitration** | Per-slave, per-cycle | Per-slave, packet-locked | Per-slave, per-address-phase |
| **Out-of-Order** | No (sequential) | No (streaming order) | No (in-order, `bridge_id` routed) |
| **Burst Support** | No | Packet (via TLAST) | Yes (AWLEN/ARLEN) |
| **Complexity** | Low | Medium | **High** |
| **Latency** | 1-2 cycles | 2 cycles | 2 cycles each way (measured; HAS Table 5.7) |
| **Use Case** | Control registers | Data streaming | Memory-mapped I/O |

**Bridge Complexity Sources:**
1. **5 independent channels**, of which TWO are arbitrated. The crossbar
   instantiates a round-robin arbiter per slave for AW and AR only; W, R and B
   follow the selection recorded at the address handshake, so they are routed,
   not arbitrated.
2. **`bridge_id` sideband routing**, in-order (the AXI ID is not used for routing)
3. **Burst handling** with interleaving constraints
4. **Write response tracking** (match AW with B channel)
5. **Address decode + ID muxing** for response routing

### 2.2 Block Diagram

![Bridge block diagram (from the bridge HAS)](docs/bridge_has/assets/graphviz/bridge_block_diagram.png)

### 2.3 Key Components

**1. Request Generation**
- Address range decode for each slave
- Generates M×S request matrix per channel (AW, AR)
- Similar to APB but more complex (2 address channels)

**2. Per-Slave Arbitration**
- **2 arbiters per slave**, not five:
  - AW channel arbiter (write address)
  - AR channel arbiter (read address)
  - W has no arbiter -- a W-owner FIFO gives the channel to whichever master's
    AW the slave accepted first.
  - B and R: a response arbiter per master width path picks among the
    slaves whose response is for that master (round robin; the grant holds
    while the response is offered and not taken, and is re-arbitrated
    every beat, so R bursts from different slaves may interleave). One
    slave on a path needs no arbiter.
- Round-robin, grant held to the ADDRESS handshake -- NOT to xlast. The generated arbiters read `lock until handshake`.
- Separate read/write paths (no head-of-line blocking)

**3. Data Multiplexing**
- Mux master signals to selected slave
- ID-based response routing (B, R channels)
- Burst tracking (grant held to the ADDRESS handshake, not to xlast -- the
  generated arbiters read `lock until handshake`; see FR-6)

**4. Transaction Tracking**
- In-order `bridge_id` FIFO per slave adapter (`Bridge ID Tracking - FIFO Mode
  (In-Order)`), popped in AW/AR order
- Track the originating master in a per-slave in-order FIFO, popped on the
  response. There is no {Master ID, Transaction ID} map -- routing is by FIFO
  POSITION and the AXI ID is not consulted.
- Required for routing B/R channels back to correct master
- Out-of-order support needs no ID table: the master index is in every
  fabric ID, and a by-ID slave adapter reads it back off BID / RID

**5. ~~Optional Performance Counters~~** -- NOT implemented, and no config key enables them
- Transaction counts per master/slave
- Arbitration conflict counts
- Latency histograms

---

## 3. Functional Requirements

### 3.1 AXI4 Protocol Compliance

**FR-1: Full AXI4 Protocol Support**
- Support all 5 AXI4 channels: AW, W, B, AR, R
- Comply with AMBA AXI4 specification (ARM IHI 0022)
- Support burst lengths: 1-256 beats (AWLEN/ARLEN = 0-255)
- Support burst types: INCR, WRAP, FIXED
- Support burst sizes: 1-128 bytes (AWSIZE/ARSIZE = 0-7)

**FR-2: Response Routing (in-order)**
- Responses are routed by the `bridge_id` sideband, a static per-master tag,
  popped from an in-order FIFO. The AXI ID plays no part in routing.
- Master IDs pass through unchanged -- there is no ID extension. `cpu_adapter`
  drives `cpu_32b_aw.id = fub_axi_awid`, 4 bits in, 4 bits out.
- **Constraint this imposes:** the slave must return responses in the order its
  requests were accepted. A reordering slave misroutes -- the FIFO head names
  the wrong master, so one master receives another's beats and the second
  starves. Nothing detects this.
- Two masters never alias an ID at a slave: inside the fabric every ID is
  `{master index, master-local id}` (bridge TASK-005, was BRIDGE-016), so a slave port carries
  the widest master-local ID plus `$clog2(NUM_MASTERS)` bits. The local id is
  a remap slot, `$clog2(max_outstanding)` bits, for a master whose own ID is
  wider (bridge TASK-018), so 8-bit masters at 16 outstanding behind a
  16-master bridge give 8-bit IDs at the slaves, not 12. On a
  FIFO-tracked slave the `bridge_id` sideband still routes responses; on
  every real AXI slave of a multi-master bridge the prefix itself does: it is
  tracked by ID (bridge BUG-012, was BRIDGE-015; the master index read off
  the ID since bridge W12). Single-master bridges add no
  prefix and keep the in-order FIFO.

**FR-3: Atomic Operations** (the bridge does NOT implement a monitor -- see below)
- Pass AWLOCK/ARLOCK through to the slave. **The bridge implements no
  exclusive monitor**: there is no per-slave exclusive tracking and no EXOKAY
  generation anywhere in the generated RTL -- `awlock` is muxed to the granted
  slave and nothing more. Exclusives work only if the attached slave
  implements the monitor itself. 13.1 correctly lists the monitor as future
  work; this requirement previously read as though the bridge provided it.
- ~~Track exclusive monitor per slave~~ -- NOT implemented; see the corrected bullet above
- ~~Generate BRESP/RRESP errors for failed exclusives~~ -- NOT implemented

### 3.2 Address Decoding

**FR-4: Configurable Address Map**
- Support M masters × S slaves
- Each slave has base address and size
- Non-overlapping address ranges (verified at generation)
- Default slave for unmapped addresses (optional)

**FR-5: Address Range Configuration**
```python
# Example address map
address_map = {
    0: {'base': 0x00000000, 'size': 0x40000000, 'name': 'DDR'},      # 1GB
    1: {'base': 0x40000000, 'size': 0x00100000, 'name': 'SRAM'},     # 1MB
    2: {'base': 0x50000000, 'size': 0x01000000, 'name': 'PCIE'},     # 16MB
    3: {'base': 0x60000000, 'size': 0x00010000, 'name': 'Peripherals'} # 64KB
}
```

### 3.3 Arbitration Strategy

**FR-6: Round-Robin Arbitration**
- Fair bandwidth allocation (no starvation)
- Separate arbiters for AW and AR channels
- Grant is locked only until the ADDRESS handshake (`awvalid && awready`),
  not until xlast. The RTL comment reads "lock until handshake". Back-to-back
  AWs from different masters can therefore be accepted and their W bursts
  sequenced by the W-owner FIFO.
- Policy per fabric, `[bridge].arbitration`: `"rr"` (default), `"qos"` (AxQOS + aging,
  round-robin among equals, bridge TASK-006) or `"matrix"` (least recently served,
  bridge TASK-015). Decision 2026-10-24: `rr` stays the default -- on ASAP7 the matrix
  arbiter wins 5-11 percent of the crossbar's worst path only at four masters and is a wash
  at two, on the Kintex-7 the two are identical to within 0.1 percent of LUTs, and every
  board build is tuned to round-robin timing (HAS 5.3, MAS 2.4). Until 2026-10-11 this line read "HARD-CODED"; the key
  has existed since TASK-006.

**FR-6a: Buffer Sizing (bridge TASK-016, 2026-10-24)**
- Every depth is a TOML key (`max_outstanding`, `rate_buffer`, `skid_depths`)
  and every default is the sizing rule's minimum: `max_outstanding` =
  `pow2(1 + latency_cycles + round_trip)` per port over its paths, the round
  trip modelled from the stages the generator builds; `rate_buffer` =
  `pow2(max_burst_beats / ratio)` on an upsized shared path; skid stages 2.
  Inputs the generator cannot know are hints: a slave's `latency_cycles`
  (default 0), a master's `max_burst_beats` (default 16).
- A pinned value under the rule is a warning with the cost stated, never an
  error. The derivation never switches ID remapping on by itself (floor
  `2**id_width`), and never silently changes a measured board fabric: the
  board TOMLs pin what they were measured with.
- The rule's record is `<bridge>_sizing.json` beside the RTL; its proof is
  `test_bridge_perf_sizing.py` (HAS 5.1).

**FR-7: Read/Write Independence**
- Separate read and write paths
- No head-of-line blocking between read/write
- Concurrent read and write to same slave (if slave supports)

### 3.4 Burst Handling

**FR-8: Burst Optimization**
- Pipelined burst transfers (overlap address and data)
- No artificial burst splitting
- Full AXI4 burst protocol support

**FR-9: Interleaving Constraints**
- W channel follows the AW owner via a per-slave W-owner FIFO (not a held grant)
- B and R are routed by the issuing master's index: the returned BID/RID's prefix bits for an AXI3/AXI4/AXI5 slave of a multi-master bridge (or any `enable_ooo` slave), or the head of an in-order FIFO of the `bridge_id` recorded at the address handshake otherwise. Fabric IDs are `{BRIDGE_ID, id}`, so a slave port's ID is wider than a master's.
- A by-ID slave may complete bursts out of order across IDs; a FIFO-tracked slave must return B/R in request order across all IDs (bridge BUG-008, was BRIDGE-010).
- Beat-level R interleaving across IDs IS supported (2026-10-18): a slave may interleave R beats of different IDs, as AXI4 allows; beats of one ID stay in order. The per-master-path R arbiters re-arbitrate every beat rather than holding through RLAST, and the read width converters convert each beat per ID as it arrives (`R_INTERLEAVE = 1`, converters MAS 2.6.9). A held arbiter could deadlock two slaves that each interleave toward two masters; `test_bridge_2x2_rw_r_interleave` reproduces that against the old arbiter.

---

## 4. Non-Functional Requirements

### 4.1 Performance

**NFR-1: Latency**
- **Single-beat read and write:** 2 cycles request, 2 cycles response (4 round
  trip) on a direct AXI4 path; was "<= 3 cycles", re-baselined 2026-10-22, see
  the Performance checklist in 1.3
- **Burst transfer:** No additional latency per beat (pipelined)

**NFR-2: Throughput**
- **Concurrent transfers:** different masters to different slaves, yes; ONE master to several slaves, no -- see 1.3
- **Burst efficiency:** Line-rate data transfer after address phase
- **No artificial stalls:** Crossbar adds no wait states beyond arbitration

**NFR-3: Fmax**
- **Target:** 300-400 MHz on Xilinx UltraScale+ -- met: ~375 MHz for the
  128-bit 4 x 4 of the fabric benchmark, ~425-450 MHz with `preset = "xbar"` (4.2)
- **Registered outputs:** All slave outputs registered for timing closure
- **Pipelineable:** Optional pipeline stages for >400 MHz

### 4.2 Resource Usage (Measured)

Post-route, out of context, Vivado 2025.1 (HAS 6.4 flow; full tables in
HAS 5.3):

| Bridge | Part | LUTs | FFs | BRAM / DSP | Timing |
|--------|------|-----:|----:|-----------|--------|
| `bridge_2x2_rw` (2 x 2, 32-bit AXI4) | Artix-7 100T -1 @ 10 ns | 4,615 | 3,253 | 0 / 0 | met, +0.12 ns |
| `bridge_2x2_rw_pipe` (registered crossbar) | Artix-7 100T -1 @ 10 ns | 5,646 | 4,227 | 0 / 0 | met, +1.27 ns |
| `bridge_2x2_axi5_native` (128-bit, MTE + chunking) | Artix-7 100T -1 @ 10 ns | 8,007 | 6,213 | 0 / 0 | met, +0.04 ns |
| `bridge_4x4_rw` (4 x 4, 32..256-bit) | Kintex-7 325T -2 @ 6.667 ns | 29,719 | 29,508 | 0 / 0 | met, +0.28 ns |
| `bridge_fb_data` (4 x 4, 128-bit AXI4; fabric-benchmark leg A) | Kintex-7 325T -2 @ 4 ns | 7,942 | 6,723 | 0 / 0 | -0.001 ns, ~250 MHz |
| `bridge_fb_data` | Zynq US+ ZU7EV -2 @ 2.7 ns | 7,986 | 6,721 | 0 / 0 | met, +0.06 ns; misses 2.5 ns by 0.19 ns: ~375 MHz |
| `bridge_fb_data_plain` (the same, `preset = "xbar"`; leg A2) | Kintex-7 325T -2 @ 4 ns | 2,406 | 1,117 | 0 / 0 | met, +0.07 ns, ~254 MHz |
| `bridge_fb_data_plain` | Zynq US+ ZU7EV -2 @ 2.35 ns | 2,293 | 1,117 | 0 / 0 | met, +0.13 ns; misses 2.2 ns by 0.28 ns: ~425-450 MHz |

The `bridge_fb_data` rows are the fabric benchmark's OOC flow
(`projects/fpga-systems/Genesys2/fabric-benchmark`, `make ooc`, with `PART=`
for the UltraScale+ part; reports under `reports/ooc/`), on its
`fb_data_fabric` wrapper, which adds only ID zero-extension on leg A. The
`bridge_fb_data_plain` rows are the benchmark's leg A2: the same TOML with
`preset = "xbar"` added, derived by its `bin/regen.sh`, with the masters'
full 8-bit IDs reaching the slaves. Against the Xilinx AXI Crossbar on the
same port set (benchmark PRD 8) it is 1.07x the LUTs and 0.51x the flops at
~254 vs ~256 MHz, with equal bandwidth and fairness on the board. ZU7EV is
the UltraScale+ part this Vivado install carries (the programmable logic is
the same fabric as Kintex UltraScale+). The worst paths are
routing-dominated (67-81% of the delay): the AW skid enables into the
crossbar slots for the 4 x 4, the write adapters' W tracking and per-ID
tables for the preset.

No configuration uses block RAM or DSPs: the per-slave bridge_id FIFOs are
LUT arrays and the by-ID trackers are counters. Data width sets the cost -- the 4 x 4 with width
converters is six times the 2 x 2 -- and on the Artix-7 at 100 MHz any
configuration beyond a plain 2 x 2 needs `xbar_pipeline = true` to close.

### 4.3 Quality Requirements

**NFR-4: Code Generation Quality**
- Lint-clean SystemVerilog (Verilator)
- Synthesizable (Vivado, Yosys, Design Compiler)
- No vendor-specific primitives (technology-agnostic)
- Clear structure (commented, readable)

**NFR-5: Verification**
- CocoTB testbench framework
- Transaction-level verification
- ~~Out-of-order test scenarios~~ -- not applicable; ordering is structural (see FR-9)
- Burst interleaving tests
- >95% functional coverage

---

## 5. Interface Specifications

### 5.1 AXI4 Master Interfaces (M × 5 channels)

**Write Address Channel (AW):**
```systemverilog
input  logic [ADDR_WIDTH-1:0]   s_axi_awaddr  [NUM_MASTERS];
input  logic [ID_WIDTH-1:0]     s_axi_awid    [NUM_MASTERS];
input  logic [7:0]              s_axi_awlen   [NUM_MASTERS];  // Burst length-1
input  logic [2:0]              s_axi_awsize  [NUM_MASTERS];  // Burst size
input  logic [1:0]              s_axi_awburst [NUM_MASTERS];  // INCR/WRAP/FIXED
input  logic                    s_axi_awlock  [NUM_MASTERS];  // Exclusive access
input  logic [3:0]              s_axi_awcache [NUM_MASTERS];  // Cache attributes
input  logic [2:0]              s_axi_awprot  [NUM_MASTERS];  // Protection type
input  logic [3:0]              s_axi_awqos   [NUM_MASTERS];  // QoS -- routed, not arbitrated on
input  logic [3:0]              s_axi_awregion[NUM_MASTERS];  // Region -- passed through
input  logic [UW-1:0]           s_axi_awuser  [NUM_MASTERS];  // USER -- passed through
input  logic                    s_axi_awvalid [NUM_MASTERS];
output logic                    s_axi_awready [NUM_MASTERS];
```

**Write Data Channel (W):**
```systemverilog
input  logic [DATA_WIDTH-1:0]   s_axi_wdata  [NUM_MASTERS];
input  logic [DATA_WIDTH/8-1:0] s_axi_wstrb  [NUM_MASTERS];  // Byte strobes
input  logic                    s_axi_wlast  [NUM_MASTERS];  // Last beat
input  logic [UW-1:0]           s_axi_wuser  [NUM_MASTERS];  // USER -- passed through
input  logic                    s_axi_wvalid [NUM_MASTERS];
output logic                    s_axi_wready [NUM_MASTERS];
```

**Write Response Channel (B):**
```systemverilog
output logic [ID_WIDTH-1:0]     s_axi_bid    [NUM_MASTERS];
output logic [1:0]              s_axi_bresp  [NUM_MASTERS];  // OKAY/SLVERR/DECERR (EXOKAY never generated -- no exclusive monitor)
output logic [UW-1:0]           s_axi_buser  [NUM_MASTERS];  // USER -- returned to the master
output logic                    s_axi_bvalid [NUM_MASTERS];
input  logic                    s_axi_bready [NUM_MASTERS];
```

**Read Address Channel (AR):**
```systemverilog
input  logic [ADDR_WIDTH-1:0]   s_axi_araddr  [NUM_MASTERS];
input  logic [ID_WIDTH-1:0]     s_axi_arid    [NUM_MASTERS];
input  logic [7:0]              s_axi_arlen   [NUM_MASTERS];
input  logic [2:0]              s_axi_arsize  [NUM_MASTERS];
input  logic [1:0]              s_axi_arburst [NUM_MASTERS];
input  logic                    s_axi_arlock  [NUM_MASTERS];
input  logic [3:0]              s_axi_arcache [NUM_MASTERS];
input  logic [2:0]              s_axi_arprot  [NUM_MASTERS];
input  logic [3:0]              s_axi_arqos   [NUM_MASTERS];  // QoS -- routed, not arbitrated on
input  logic [3:0]              s_axi_arregion[NUM_MASTERS];  // Region -- passed through
input  logic [UW-1:0]           s_axi_aruser  [NUM_MASTERS];  // USER -- passed through
input  logic                    s_axi_arvalid [NUM_MASTERS];
output logic                    s_axi_arready [NUM_MASTERS];
```

**Read Data Channel (R):**
```systemverilog
output logic [DATA_WIDTH-1:0]   s_axi_rdata  [NUM_MASTERS];
output logic [ID_WIDTH-1:0]     s_axi_rid    [NUM_MASTERS];
output logic [1:0]              s_axi_rresp  [NUM_MASTERS];
output logic                    s_axi_rlast  [NUM_MASTERS];
output logic [UW-1:0]           s_axi_ruser  [NUM_MASTERS];  // USER -- returned to the master
output logic                    s_axi_rvalid [NUM_MASTERS];
input  logic                    s_axi_rready [NUM_MASTERS];
```

### 5.2 AXI4 Slave Interfaces (S × 5 channels)

Mirror of master interfaces, with M → S direction reversed.

### 5.3 Configuration Is Generation-Time, Not Parameters

**The generated bridge exposes no parameters.** Everything below is fixed when
the generator runs and reaches the module through its package:

```systemverilog
module bridge_2x2_rw
    import bridge_2x2_rw_pkg::*;
(
    input logic aclk, ...
```

Geometry and widths come from the TOML, per port, and appear inside the
generated modules as localparams (`localparam ADDR_WIDTH = 32;`,
`localparam ID_WIDTH = 4;` in `cpu_adapter`). To change any of them,
regenerate -- there is nothing to override at elaboration.

An earlier revision of this section listed a parameter block including
`MAX_BURST_LEN`, `PIPELINE_OUTPUTS` and `ENABLE_COUNTERS`. **None of those
three exist in any generated module**, and neither do the performance counters
that `ENABLE_COUNTERS` implied -- there is no counter logic anywhere in the
generated set.

---

## 6. Performance Modeling

### 6.1 Analytical Model

**Latency Components (Flat Crossbar):**

```
Single-Beat Read Latency:
  1. Address Decode:      0 cycles (combinatorial)
  2. Arbitration:         1 cycle  (AR arbiter decision)
  3. Address Mux:         0 cycles (combinatorial)
  4. Slave Access:        (slave-dependent, not crossbar)
  5. Response Mux:        1 cycle  (R channel ID lookup + mux)
  6. Output Register:     1 cycle  (optional, for timing closure)

  Total (no pipeline):    2 cycles
  Total (pipelined):      3 cycles
```

**Burst Transfer Throughput:**
```
After address phase completes, data transfer is line-rate:
  - W channel: 1 beat/cycle (routed by the W-owner FIFO)
  - R channel: 1 beat/cycle (ID-routed from slave)

Example: 256-beat burst
  Address phase:  2 cycles (measured, one-time)
  Data phase:     256 cycles (line-rate)
  Total:          258-259 cycles
  Efficiency:     98.8%
```

**Concurrent Throughput:**
```
Maximum concurrent transfers (4×4 crossbar):
  - Read:  4 concurrent (one per master-slave pair)
  - Write: 4 concurrent (one per master-slave pair)
  - Total: 8 concurrent read+write (separate paths)

Throughput @ 100 MHz, 512-bit data:
  Per path:   100 MHz × 512 bits = 51.2 Gbps
  Total:      8 paths × 51.2 Gbps = 409.6 Gbps theoretical
```

### 6.2 Resource Scaling

**LUT Usage Formula (empirical):**
```
LUTs ≈ 500 (base) + 150 × M × S + 20 × FIFO_DEPTH × BRIDGE_ID_WIDTH
```

**Example (4×4 crossbar, ID_WIDTH=4, bridge_id FIFO depth 16 per slave):**
```
LUTs ≈ 500 + 150 × 16 + 20 × 16 × 4
     ≈ 500 + 2,400 + 1,280
     ≈ 4,180 LUTs
```

### 6.3 Comparison with Other Crossbars

| Crossbar Type | Latency | Throughput | Complexity | Use Case |
|---------------|---------|------------|------------|----------|
| **APB** | 1-2 cycles | Low (serialized) | Low | Control registers |
| **AXI-Stream (Delta)** | 2 cycles | High (streaming) | Medium | Data streaming |
| **AXI4 (Bridge)** | 2 cycles each way | High (burst) | **High** | Memory-mapped I/O |
| **AXI4 + Slices** | 4-6 cycles | High (burst) | Very High | >400 MHz designs |

**Bridge Sweet Spot:** memory-mapped interconnects that need burst efficiency and mixed protocols. NOT a fit where out-of-order completion matters -- the fabric is in-order by construction (FR-9, bridge BUG-008 (was BRIDGE-010)).

---

## 7. Generator Architecture

### 7.1 Python Generator Structure

```python
class BridgeGenerator:
    """AXI4 crossbar RTL generator"""

    def __init__(self, config):
        self.num_masters = config.num_masters
        self.num_slaves = config.num_slaves
        self.data_width = config.data_width
        self.addr_width = config.addr_width
        self.id_width = config.id_width
        self.address_map = config.address_map

    def generate_address_decode(self) -> str:
        """Generate address range decode logic"""
        # For each master × slave, check if address in range
        # More complex than AXIS (uses address), simpler than full decode

    def generate_aw_arbiter(self, slave_idx) -> str:
        """Generate write address channel arbiter for one slave"""
        # Round-robin arbiter
        # Grant held to the ADDRESS handshake, not to the B response.
        # (This pseudocode described an abandoned lock-until-response design.)

    def generate_ar_arbiter(self, slave_idx) -> str:
        """Generate read address channel arbiter for one slave"""
        # Round-robin arbiter
        # Grant held to the ADDRESS handshake, not to RLAST.

    def generate_w_channel_mux(self, slave_idx) -> str:
        """Generate write data channel multiplexer"""
        # W channel follows the AW owner recorded in the per-slave W-owner
        # FIFO. The arbiter grant itself released at the ADDRESS handshake.

    def generate_b_channel_demux(self, slave_idx) -> str:
        """Generate write response channel demultiplexer"""
        # Route by FIFO POSITION: pop the per-slave bridge_id FIFO.
        # The returned BID is NOT consulted (see 4.2).

    def generate_r_channel_demux(self, slave_idx) -> str:
        """Generate read data channel demultiplexer"""
        # Route by FIFO POSITION: pop the per-slave bridge_id FIFO on RLAST.
        # The returned RID is NOT consulted (see 4.2).

    def generate_bridge_id_fifo(self, slave_idx) -> str:
        """Generate transaction ID tracking table"""
        # Maps {slave, transaction_id} → master_id
        # Indexed on AW/AR grant, looked up on B/R response

    def generate_crossbar(self) -> str:
        """Generate complete crossbar module"""
        # Instantiate all arbiters, muxes, demuxes and the per-slave
        # bridge_id FIFOs (there are no ID tables)
```

### 7.2 Address Map Configuration

**Python Configuration:**
```python
bridge_config = {
    'num_masters': 4,
    'num_slaves': 4,
    'data_width': 512,
    'addr_width': 64,
    'id_width': 4,
    'address_map': {
        0: {'base': 0x00000000, 'size': 0x40000000, 'name': 'DDR'},
        1: {'base': 0x40000000, 'size': 0x00100000, 'name': 'SRAM'},
        2: {'base': 0x50000000, 'size': 0x01000000, 'name': 'PCIE'},
        3: {'base': 0x60000000, 'size': 0x00010000, 'name': 'Peripherals'}
    },
    # NOTE: 'pipeline_outputs' and 'enable_counters' are NOT real config
    # keys -- config_validator rejects unknown keys, and 5.3 says the
    # counters do not exist. Removed from this example rather than left
    # for someone to copy.
}
```

**Generated Address Decode:**
```systemverilog
// Address decode for each master
always_comb begin
    for (int s = 0; s < NUM_SLAVES; s++)
        aw_request_matrix[s] = '0;

    for (int m = 0; m < NUM_MASTERS; m++) begin
        if (s_axi_awvalid[m]) begin
            // Slave 0: DDR (0x00000000 - 0x3FFFFFFF)
            if (s_axi_awaddr[m] >= 64'h00000000 &&
                s_axi_awaddr[m] < 64'h40000000)
                aw_request_matrix[0][m] = 1'b1;

            // Slave 1: SRAM (0x40000000 - 0x400FFFFF)
            if (s_axi_awaddr[m] >= 64'h40000000 &&
                s_axi_awaddr[m] < 64'h40100000)
                aw_request_matrix[1][m] = 1'b1;

            // ... slaves 2-3 ...
        end
    end
end
```

---

## 8. Comparison with APB and Delta

### 8.1 Code Reuse from APB Generator

**Similar Components (~70% reuse):**
- Address range decode logic (same pattern, different signals)
- Round-robin arbiter (same algorithm)
- Data multiplexing pattern (same approach)
- Backpressure handling (similar to PREADY)

**New Components for Bridge:**
- **2 arbiters per slave** (AW and AR), plus a B and an R response arbiter
  per master width path that reaches more than one slave. W is owned via a
  FIFO.
- **`bridge_id` sideband routing** (B and R channel demuxing)
- **In-order transaction tracking** (a FIFO per direction, not an ID table)
- **Burst handling** (grant locked to the ADDRESS handshake, not xlast)

**Migration Effort from APB:**
- ~120 minutes (vs ~75 min for AXIS, due to higher complexity)
- Most time: response demuxing and the bridge_id FIFOs

### 8.2 Code Reuse from Delta Generator

**Similar Components (~60% reuse):**
- Python generation framework
- Command-line interface
- Performance modeling structure
- Arbitration pattern (round-robin with locking)

**Key Differences:**
- **5 channels** vs 1 channel (Delta only has TDATA/TVALID/TREADY/TLAST)
- **`bridge_id` sideband routing** vs TDEST-based routing
- **Address decode** vs TDEST decode (Bridge more complex)
- **Transaction tracking** vs packet atomicity (different mechanisms)

### 8.3 Complexity Comparison

| Metric | APB Crossbar | Delta (AXIS) | Bridge (AXI4) |
|--------|--------------|--------------|---------------|
| **Channels to arbitrate** | 1 | 1 | 5 |
| **Request generation** | Address ranges | TDEST decode | Address ranges |
| **Response routing** | Grant-based | Grant-based | ID-based |
| **Burst support** | No | Packet (TLAST) | Yes (AWLEN/ARLEN) |
| **Out-of-order** | No | No | Yes -- by ID on multi-master slaves, in-order `bridge_id` FIFO otherwise |
| **Transaction tracking** | No | No | Yes |
| **Lines of Python** | ~500 | ~697 | **~900** (est.) |
| **Lines of generated SV** | ~200 (4×4) | ~250 (4×4) | **~400** (4×4) (est.) |

= Additional complexity in Bridge

---

## 9. Use Cases

### 9.1 Multi-Core Processor Interconnect

**Scenario:** 4 CPU cores + GPU accessing DDR + SRAM + Peripherals

```
Configuration:
  Masters:  5 (4 CPUs, 1 GPU)
  Slaves:   3 (DDR, SRAM, Peripherals)
  Data:     512-bit (cache line width)
  Address:  64-bit (large memory space)
  ID:       4-bit (up to 16 outstanding per master)
```

**Benefits:**
- Concurrent access to all slaves
- in-order completion (see FR-9 -- out-of-order is NOT implemented)
- Burst transfers for cache line fills
- Separate read/write paths (no head-of-line blocking)

### 9.2 DMA + Accelerator System

**Scenario:** DMA engine + 4 accelerators accessing shared memory

```
Configuration:
  Masters:  5 (1 DMA, 4 accelerators)
  Slaves:   2 (DDR, Control registers)
  Data:     512-bit (high-bandwidth DMA)
  Address:  32-bit (limited address space)
  ID:       2-bit (simple ID space)
```

**Benefits:**
- High-bandwidth memory access for DMA
- Fair arbitration prevents accelerator starvation
- Control register access doesn't block data transfers

### 9.3 FPGA System Integration

**Scenario:** MicroBlaze CPU + custom accelerators + memory controllers

```
Configuration:
  Masters:  8 (1 CPU, 7 accelerators)
  Slaves:   4 (DDR, BRAM, AXI GPIO, AXI DMA)
  Data:     128-bit (AXI4 standard width)
  Address:  32-bit (standard FPGA address space)
  ID:       4-bit (moderate outstanding transactions)
```

**Benefits:**
- Standard AXI4 interfaces (Xilinx IP compatibility)
- Scalable to many masters/slaves
- Performance counters for profiling. **NOT IMPLEMENTED** -- no counter logic exists in any generated module.

---

## 10. Testing Strategy

### 10.1 FUB (Functional Unit Block) Tests

**Address Decode Tests:**
- Verify all address ranges correctly decoded
- Test boundary conditions (base, base+size-1)
- Test unmapped addresses (error response)

**Arbiter Tests:**
- Round-robin fairness (all masters get turns)
- Grant locking to the ADDRESS handshake (not xlast -- see FR-6)
- Starvation prevention

**bridge_id FIFO Tests:**
- Correct ID → master mapping
- ~~Out-of-order transaction handling~~ -- not implemented; see FR-9
- Table full condition

**Mux/Demux Tests:**
- Data integrity through crossbar
- Response routing to correct master
- Concurrent transfers don't interfere

### 10.2 Integration Tests

**Single-Master, Single-Slave:**
- Basic read/write transactions
- Burst transfers (various lengths)
- ~~Out-of-order completions~~ -- not applicable (in-order fabric)

**Multi-Master, Single-Slave:**
- Arbitration correctness
- Fairness verification
- Burst interleaving (if supported)

**Multi-Master, Multi-Slave:**
- Concurrent transfers
- No crosstalk between paths
- Full M×S matrix coverage

**Stress Tests:**
- All masters active simultaneously
- Maximum burst lengths
- Full ID space utilization
- Back-to-back bursts

### 10.3 Performance Validation

**Latency Measurement:**
- Single-beat read: measure actual vs analytical
- Single-beat write: measure actual vs analytical
- Compare with specification (≤3 cycles)

**Throughput Measurement:**
- Burst transfer efficiency (should be ~98%)
- Concurrent path throughput (should be line-rate × M×S)
- Compare with theoretical maximum

**Resource Validation:**
- Synthesize for Xilinx UltraScale+
- Compare LUT/FF usage with estimates
- Verify Fmax ≥ 300 MHz

---

## 11. Documentation Plan

### 11.1 Specifications (Before Code)

- [x] **PRD.md** - This document (complete requirements)
- [ ] **README.md** - User guide with quick start
- [ ] **BRIDGE_VS_APB_GENERATOR.md** - Migration guide from APB
- [ ] **BRIDGE_VS_DELTA_GENERATOR.md** - Comparison with Delta
- [ ] **AXI4_PROTOCOL_GUIDE.md** - AXI4 primer for students

### 11.2 Performance Analysis (Before Implementation)

- [x] **models/bridge_model/bridge_model.py** (now `deprecated/models/`) - Analytical model (V1 Flat implemented)
  - Latency calculations (single-beat, burst)
  - Throughput estimates (concurrent paths)
  - Resource estimates (LUT/FF scaling)
- [ ] **bridge simulator** - Discrete event simulation (optional, not implemented)
  - Cycle-accurate modeling
  - Traffic pattern support
  - Validation against RTL

### 11.3 Code Generation

- [ ] **bin/bridge_generator.py** - Main RTL generator
  - Command-line interface
  - Address map configuration
  - Generated RTL output

### 11.4 Verification

- [ ] **dv/tests/** - CocoTB testbenches
  - FUB tests (individual blocks)
  - Integration tests (multi-block)
  - Stress tests (corner cases)

---

## 12. Success Metrics

### 12.1 Functional Completeness

- [ ] Generates working AXI4 crossbar RTL
- [ ] Passes all CocoTB tests
- [ ] Verilator lint clean
- [ ] Xilinx Vivado synthesis clean

### 12.2 Performance Targets

- [x] Latency 2 + 2 cycles round trip, direct AXI4 path (measured; was <= 3, re-baselined 2026-10-22)
- [ ] Throughput = line-rate × M×S paths (measured)
- [x] Fmax ≥ 300 MHz (post-route, UltraScale+ -2: ~375 MHz, ~425-450 MHz as `preset = "xbar"`; 4.2)

### 12.3 Educational Value

- [ ] Complete specifications demonstrating rigor
- [ ] Performance models validate requirements
- [ ] Clear code structure (readable generated RTL)
- [ ] Integration examples provided

### 12.4 Reusability

- [ ] ~70% code reuse from APB generator (measured by LOC)
- [ ] Similar patterns to Delta generator
- [ ] Can be extended (weighted arbitration, QoS, etc.)

---

## 12.2 PDF Generation Location

**IMPORTANT: PDF files should be generated in the docs directory:**
```
projects/components/fabric-gen-ip/bridge/docs/
```

**Quick Commands:** Use the provided shell scripts:
```bash
cd projects/components/fabric-gen-ip/bridge/docs
./generate_has_pdf.sh   # Bridge_HAS_v<rev>.docx/.pdf
./generate_mas_pdf.sh   # Bridge_MAS_v<rev>.docx/.pdf
```

The shell scripts will automatically:
1. Use the md_to_docx.py tool from bin/
2. Process the bridge_has/bridge_mas index files
3. Generate both DOCX and PDF files in the docs/ directory
4. Create table of contents and title page

**See:** `bin/md_to_docx.py` for complete implementation details

---

## 13. Future Enhancements

### 13.1 Short-Term (Post-Initial Release)

- [ ] **Optional pipeline stages** - For Fmax >400 MHz
- [ ] **Weighted arbitration** - QoS support
- [x] **Default slave** - unmapped address handling. Built 2026-09-07: a subtractive catch-all answers DECERR + 0xDEADBEEF, with a sticky status/IRQ cleared by the `unmapped_clear` INPUT PIN. There is no APB access to it -- the pin is the whole interface, and wiring it to a register is the integrator's job. See HAS 4.5 and bridge BUG-007 (was BRIDGE-009).
- [ ] **Exclusive monitor** - Full atomic operation support

### 13.2 Long-Term

- [ ] **Tree topology** - Hierarchical crossbar (like Delta)
- [ ] **AXI4-Lite variant** - Simplified for control registers
- [ ] **ACE support** - Coherent cache interconnect
- [ ] **GUI configurator** - Visual address map setup

---

## 14. Risk Assessment

| Risk | Probability | Impact | Mitigation |
|------|-------------|--------|------------|
| ~~ID table complexity~~ | -- | -- | Moot: no ID tables were built. The realised risk was the opposite -- the DOCS described tables for months while the RTL used an in-order FIFO. |
| **Response-ordering assumption** | High | High | The fabric REQUIRES each slave to return B/R in request order across IDs and does not check it. Assert on a returned BID/RID that does not match the FIFO head -- see bridge BUG-008 (was BRIDGE-010). |
| **Fmax below target** | Low | Medium | Optional pipeline stages for timing closure |
| **Resource usage exceeds** | Low | Low | Empirical formulas guide expectations |
| **Burst interleaving bugs** | Medium | High | Separate test suite for burst scenarios |

---

## 15. Project Timeline (Estimated)

**Week 1: Specifications and Models**
- [x] Day 1-2: PRD.md (complete)
- [ ] Day 3-4: Performance modeling (analytical)
- [ ] Day 5-7: README.md, migration guides

**Week 2-3: Core Implementation**
- [ ] Day 1-3: Address decode + arbiter generation
- [ ] Day 4-5: Data mux/demux generation
- [x] Day 6-8: response tracking (delivered as a per-slave in-order bridge_id FIFO, not ID tables)
- [ ] Day 9-10: Integration and testing

**Week 4: Verification and Examples**
- [ ] Day 1-5: CocoTB testbenches
- [ ] Day 6-7: Integration examples

---

## 16. Glossary

- **AXI4:** Advanced eXtensible Interface version 4 (AMBA standard)
- **Burst:** Multi-beat transaction (AWLEN/ARLEN > 0)
- **Crossbar:** Full M×N interconnect matrix
- **ID:** AXI transaction identifier. Passed through this bridge unchanged; it is NOT used for response routing here.
- **Out-of-order:** responses returning in a different order than requested. AXI4 permits it between IDs; **this bridge does not support it** and does not detect a slave that does (bridge BUG-008, was BRIDGE-010).
- **xlast:** WLAST (write) or RLAST (read) - last beat indicator

---

**Version:** 2.1
**Status:** Specification Complete - Ready for Implementation
**Next Steps:** Create performance models, then implement generator

**Project Bridge - Connecting masters and slaves across the divide**

---

## References

* Dally & Towles, *Principles and Practices of Interconnection Networks*, Morgan Kaufmann 2004 — backs the design philosophy (simple-performant, hard limits; class cost discussions and the observation that a full crossbar with buffering is costly), per-slave/channel arbitration as a degenerate separable allocator (ch18 §19.3), round-robin as a starvation-free baseline (ch17 §18.4.2), skid buffers as buffered flow control (ch12), and weighted-arbiter starvation bounds (ch17). ([Reference archive](./references/README.md))
* Duato/Yalamanchili/Lionel, *Interconnection Networks*, Morgan Kaufmann 2003 — backs independent read/write paths that avoid head-of-line blocking (ch4), deterministic single-stage crossbar deadlock-freedom (ch3), and the need for explicit ID-keyed tables/CAMs to route out-of-order responses correctly (ch3/4 ordering material). ([Reference archive](./references/README.md))
* Jantsch & Tenhunen (eds.), *Networks on Chip*, Kluwer 2003 — backs the QoS-plus-aging arbitration policy and its bounded starvation argument (ch13). ([Reference archive](./references/README.md))
* Maaref, *Architecting and Building High-Speed SoCs*, Packt 2022 — backs the AMBA-suite context for read/write channel independence and the AXI ID ordering rules that Bridge's in-order FIFO simplifies (ch3 §4.2). ([Reference archive](./references/README.md))
* Roy, *Advanced Digital System Design*, Springer 2023 — backs AXI's independent read/write channels (§18.2.2.1) and the decoupling of W from AW with B correlated through the stored transaction ID (§18.2.3). ([Reference archive](./references/README.md))
* Eschemann, *The FPGA Programming Handbook*, Packt 2023 — backs the secondary, educational framing of AXI4 channel structure and the cost warning that a full crossbar with buffering can become expensive (ch8). ([Reference archive](./references/README.md))
* ARM, *AMBA AXI and ACE Protocol Specification*, ARM IHI 0022E — the AXI4 protocol authority; backs the ordering rules that permit out-of-order completion across IDs and therefore motivate the by-ID response routing of multi-master slaves. ([Reference archive](./references/README.md))
