<table>
<tr>
<td width="220">
  <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa Logo" width="200">
</td>
<td>
  <h1>RTL Design Sherpa</h1>
  <p><em>Learning Hardware Design Through Practice</em></p>
  <p>
    <img src="https://img.shields.io/badge/SystemVerilog-RTL_Design-0066cc?style=flat-square&logo=v&logoColor=white" alt="SystemVerilog">
    <img src="https://img.shields.io/badge/CocoTB-Verification-00aa55?style=flat-square&logo=python&logoColor=white" alt="CocoTB">
    <img src="https://img.shields.io/badge/Verilator-Simulation-ff6600?style=flat-square" alt="Verilator">
  </p>
  <p>
    <img src="https://img.shields.io/badge/RTL_Modules-350+-blue?style=flat-square" alt="RTL Modules">
    <img src="https://img.shields.io/badge/Components-25+-orange?style=flat-square" alt="Components">
    <img src="https://img.shields.io/badge/License-MIT-green?style=flat-square" alt="License">
    <img src="https://img.shields.io/badge/Open_Source-Tools-purple?style=flat-square" alt="Open Source">
  </p>
</td>
</tr>
</table>

*A progressive learning framework for RTL development using open-source tools*

**[Documentation Index](docs/DOCUMENTATION_INDEX.md)** - Complete guide to all documentation, organized by type

**PDF Libraries** (latest revision of every book/document): [Docs Library](docs/docs-library.md) · [Components Library](projects/components/components-library.md) · [FPGA Systems Library](projects/fpga-systems/fpga-library.md) — source markdown books: [Books Library](docs/books-library.md)

---

## Project Mission

**RTL Design Sherpa guides you through digital hardware design with
hands-on learning from first principles.**

We start with fundamental building blocks (adders, multipliers, FIFOs),
progress to protocol-specific modules (AXI, DMA engines), and culminate
in complete FPGA-ready systems. Every module is both educational and
production-quality - meeting real timing and resource constraints.

**What makes RTL Design Sherpa different:**

- **From scratch**: Python generators → SystemVerilog → synthesis.
  No black boxes, every design decision explained.

- **Safety net for exploration**: Comprehensive test suites at every
  level (unit, integration, formal) let you experiment with confidence.
  Try different optimizations - the tests catch regressions.

- **Performance-driven**: Multiple implementations of key modules,
  with measured area/speed tradeoffs. SimPy models predict behavior
  before writing RTL.

- **Industry practices**: Open-source tools (cocotb, Verilator, Yosys)
  demonstrating verification methodologies used in production.

- **Complete transparency**: Build systems, Makefiles, debugging
  sessions - all the "hidden knowledge" made visible.

Whether you're learning your first Verilog module or optimizing a
high-speed interconnect, RTL Design Sherpa provides the detailed
explanations, working examples, and verification infrastructure to
build understanding from the ground up.

### Learning Path

Guided progression from primitives to systems. Each level links to the corresponding section in [Browse by Class](#browse-by-class) below — every entry is a real link (works on mobile and desktop alike).

- **Level 1 — [Common Building Blocks](rtl/common/)** + **[Math Library](rtl/math/)** · ~230 modules · counters, FIFOs, arbiters, data integrity, clock utilities (common) + integer and floating-point math (math)
- **Level 2 — [AMBA Protocol Infrastructure](rtl/amba/)** · 155 modules · [AXI4](rtl/amba/axi4/) · [AXI5](rtl/amba/axi5/) · [AXI4-Lite](rtl/amba/axil4/) · [APB](rtl/amba/apb4/) · [APB5](rtl/amba/apb5/) · [AXIS4](rtl/amba/axis4/) · [AXIS5](rtl/amba/axis5/) · [Monitors + MonBus](rtl/amba/ocelus/) · [Shared observation](rtl/amba/shared/)
- **Level 3 — [Production Components](projects/components/)** · [STREAM](projects/components/dma-ip/stream/) · [RAPIDS](projects/components/dma-ip/rapids/) · [Bridge](projects/components/fabric-gen-ip/bridge/) · [APB xbar](projects/components/fabric-gen-ip/lattice-apbx-xbar/) · [Delta](projects/components/fabric-gen-ip/delta/) · [Memory controllers](projects/components/mem-ctrl-ip/) · [Reed-Solomon](projects/components/ecc-ip/reed-solomon/) · [BCH](projects/components/ecc-ip/bch/) · [kestrel](projects/components/riscv-ip/kestrel-rv32i/) · [amber](projects/components/cache-ip/amber-mesi-l1/) · [Retro legacy](projects/components/legacy-ip/retro_legacy_blocks/) · [Converters](projects/components/utility-ip/converters/)
- **Level 4 — [FPGA Projects](projects/fpga-systems/)** · Nexys A7: [cdc_counter_display](projects/fpga-systems/NexysA7/misc-ip/cdc_counter_display/) · [pumice](projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/) · [bch loopback (small profile)](projects/fpga-systems/NexysA7/ecc-ip/bch/) · [reed-solomon loopback (small profile)](projects/fpga-systems/NexysA7/ecc-ip/reed-solomon/) · Genesys 2: [bch loopback](projects/fpga-systems/Genesys2/ecc-ip/bch/) · [reed-solomon loopback](projects/fpga-systems/Genesys2/ecc-ip/reed-solomon/) · [stream](projects/fpga-systems/Genesys2/dma-ip/stream/) · [rapids](projects/fpga-systems/Genesys2/dma-ip/rapids/) · [scoria](projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/) · [asic-trials](projects/asic-trials/timing_characterization/) — the ECC loopbacks share one harness per codec; the Nexys A7 entry points forward to it with the small profile preset (`BCH_PROFILE=small` → BCH(248,224) t=3, `RS_PROFILE=small` → RS(64,56) t=4, both at 50 MHz)

<details>
<summary>Visual diagram (Mermaid — desktop browsers only)</summary>

```mermaid
graph TD
    L1[Level 1: Common Building Blocks<br/>~224 modules] --> L2[Level 2: AMBA Protocol Infrastructure<br/>155 modules]
    L2 --> L4[Level 3: Production Components<br/>10+ components]
    L4 --> L5[Level 4: Complete FPGA Projects]

    L1 -.- L1D[Counters, FIFOs, Arbiters<br/>Math, Floating-Point, Data Integrity]
    L2 -.- L2D[AXI4, AXI5, AXI4-Lite, APB, APB5<br/>AXIS4, AXIS5, Shared monitor/observation]
    L4 -.- L4D[STREAM, RAPIDS, Bridge, Converters<br/>Retro Legacy Blocks, Memory controllers]
    L5 -.- L5D[Nexys A7 + Genesys 2 boards<br/>cdc_counter, pumice<br/>stream, rapids, scoria]

    click L1 "rtl/common/" "Common Building Blocks"
    click L2 "rtl/amba/" "AMBA Protocol Infrastructure"
    click L4 "projects/components/" "Production Components"
    click L5 "projects/fpga-systems/" "FPGA Projects"
```

</details>

---

## Browse by Class

Fast lookup. Each row is a class of things; the deep-dive link goes to its index/spec. For a guided tour through the levels, see [Progressive Learning Approach](#progressive-learning-approach) further down.

> Counts are approximate as of 2026-06-24; subsystem READMEs are authoritative.

### 1. Common Building Blocks — [`rtl/common/`](rtl/common/)

Reusable primitives, technology-agnostic. **~230 modules across [`rtl/common/`](rtl/common/) and [`rtl/math/`](rtl/math/)** (math modules were split out of common into their own library). Click any class name for its overview (when to use, picking guide, members table); click *RTL* for source.

| Class (overview) | ~Count | RTL | Examples |
|---|---|---|---|
| **Counters** | 5 | [`rtl/common/`](rtl/common/) (`counter_*.sv`) | [`counter_bin`](rtl/common/counter_bin.sv), [`counter_bin_load`](rtl/common/counter_bin_load.sv), [`counter_load_clear`](rtl/common/counter_load_clear.sv), [`counter_ring`](rtl/common/counter_ring.sv), [`counter_freq_invariant`](rtl/common/counter_freq_invariant.sv). The CDC-pointer counters (`counter_bingray`, `counter_johnson`) moved to [`rtl/cdc/`](rtl/cdc/). |
| **Arbiters** | 5 | [`rtl/common/`](rtl/common/) (`arbiter_*.sv`) | [`arbiter_round_robin`](rtl/common/arbiter_round_robin.sv), [`arbiter_round_robin_weighted`](rtl/common/arbiter_round_robin_weighted.sv), PWM variants |
| **FIFOs** | 2 | [`rtl/common/`](rtl/common/) (`fifo_*.sv`) | [`fifo_sync`](rtl/common/fifo_sync.sv), [`fifo_control`](rtl/common/fifo_control.sv). The async FIFOs live in [`rtl/cdc/`](rtl/cdc/). |
| **Shift / LFSR** | 6 | [`rtl/common/`](rtl/common/) (`shifter_*.sv`) | Fibonacci LFSR, Galois LFSR, universal shifters |
| **Math — integer arithmetic** | 40+ | [`rtl/math/`](rtl/math/) (`math_adder_*`, `math_mult_*`, `math_div_*`) | Han-Carlson prefix adders (16/22/32/44/48/72-bit), Dadda 4:2 compressor mults (8/11/24-bit), leading-zero count, parity |
| **Math — floating point** | 120+ | [`rtl/math/`](rtl/math/) (`math_float_*`) | BF16, FP16, FP32, FP8 (E4M3/E5M2): adder, multiplier, FMA, recip, divide, sqrt; cross-format converters |
| **Data integrity** | 7 | [`rtl/common/`](rtl/common/) (`dataint_*.sv`) | `dataint_crc` (300+ standards), `dataint_ecc_hamming` (SECDED), `dataint_parity` |
| **Clock utilities** | 3 | [`rtl/common/`](rtl/common/) (`clock_*.sv`) | [`clock_divider`](rtl/common/clock_divider.sv), [`clock_gate_ctrl`](rtl/common/clock_gate_ctrl.sv), [`clock_pulse`](rtl/common/clock_pulse.sv) |
| **Encoders / decoders** | 3 | [`rtl/common/`](rtl/common/) (`{encoder,decoder}*.sv`) | priority encoder, address decoder |
| **Reset** | 1 | [`rtl/cdc/reset_sync.sv`](rtl/cdc/reset_sync.sv) (moved to rtl/cdc 2026-10-04) | async-assert / sync-deassert reset bridge |

**Deep dive:** [docs/markdown/rtl-common/index.md](docs/markdown/rtl-common/index.md) (per-module specs) · [rtl/common/CLAUDE.md](rtl/common/CLAUDE.md)

**Interactive drills:** the [FIFO Depth Calculator](https://sean-galloway.github.io/RTLDesignSherpa/fifo/) and [FIFO Flag Generator](https://sean-galloway.github.io/RTLDesignSherpa/fifo_flags/) apps size the FIFOs above ([`bin/apps/fifo_depth/`](bin/apps/fifo_depth/) · [`bin/apps/fifo_flags/`](bin/apps/fifo_flags/)); the [CRC Calculator](https://sean-galloway.github.io/RTLDesignSherpa/crc_calc/) app ([`bin/apps/crc_calc/`](bin/apps/crc_calc/)) shifts bits against the same `dataint_crc` parameters; [Slack & Pipelining Explorer](https://sean-galloway.github.io/RTLDesignSherpa/slack_explorer/) and [Q-Format Explorer](https://sean-galloway.github.io/RTLDesignSherpa/qformat_explorer/) cover timing slack and fixed-point fundamentals.

### 2. AMBA Protocols — [`rtl/amba/`](rtl/amba/)

Production-ready AXI/APB/AXIS infrastructure with built-in monitor + observation. **155 modules across 8 protocol dirs + 48 shared.** Click any protocol name for its overview (features, modules, picking guide); click *RTL* for source.

| Protocol (overview) | Modules | RTL | Notes |
|---|---|---|---|
| [AXI4](docs/markdown/rtl-amba/axi4/README.md) | 16 | [`rtl/amba/axi4/`](rtl/amba/axi4/) | masters/slaves, RD/WR, `_mon` + `_cg` variants |
| [AXI5](docs/markdown/rtl-amba/axi5/README.md) | 16 | [`rtl/amba/axi5/`](rtl/amba/axi5/) | AXI5 extensions |
| [AXI4-Lite](docs/markdown/rtl-amba/axil4/README.md) | 16 | [`rtl/amba/axil4/`](rtl/amba/axil4/) | **Dedicated** `axil4_*_mon.sv` (not the legacy `IS_AXI=0`) |
| [APB](docs/markdown/rtl-amba/apb4/README.md) | 9 | [`rtl/amba/apb4/`](rtl/amba/apb4/) | masters, slaves, slave_cdc + `_cg` |
| [APB5](docs/markdown/rtl-amba/apb5/README.md) | 9 | [`rtl/amba/apb5/`](rtl/amba/apb5/) | APB5 extensions |
| [AXI-Stream (AXIS4)](docs/markdown/rtl-amba/axis4/README.md) | 4 | [`rtl/amba/axis4/`](rtl/amba/axis4/) | master / slave |
| [AXI-Stream (AXIS5)](docs/markdown/rtl-amba/axis5/README.md) | 4 | [`rtl/amba/axis5/`](rtl/amba/axis5/) | AXIS5 extensions |
| [Shared infrastructure](docs/markdown/rtl-amba/shared/README.md) | 48 | [`rtl/amba/shared/`](rtl/amba/shared/) | monitor core, monbus, observation, sdpram, CDC, arbiters |
| [GAXI generic](docs/markdown/rtl-amba/gaxi/README.md) | 8 | [`rtl/amba/gaxi/`](rtl/amba/gaxi/) | sync/async FIFOs and skid buffers |
| [Packages](docs/markdown/rtl-amba/includes/README.md) | 8 | [`rtl/amba/includes/`](rtl/amba/includes/) | shared `.svh`/types |

**Deep dive:** [docs/markdown/rtl-amba/index.md](docs/markdown/rtl-amba/index.md) (full shared/ inventory by role) · [rtl/amba/CLAUDE.md](rtl/amba/CLAUDE.md) · [docs/markdown/rtl-amba/index.md](docs/markdown/rtl-amba/index.md)

### 3. **Monitor System + MonBus** — Cross-cutting

Every AMBA protocol directory ships dedicated `_mon` checkers that observe
traffic onto a shared **MonBus** — a typed 128-bit event packet plus 64-bit
timestamp — carrying error, completion, timeout, threshold, and performance
events to logging, scoreboards, and real-time performance counters.

The full `_mon` wrappers are heavyweight: perf windows, debug cone,
address-range checkers, ID/address filters, and per-event masks — and they
can gate the port when their tracking tables fill. Where that cost does not
fit, the `_monlite` siblings ship the same core, the same taps, and the
same 128-bit MonBus packets (same UNIT/AGENT ids — the arbiter, groups, and
host tooling cannot tell them apart) at roughly a fifth of the monitor
gates, with the filters trimmed and a drop-and-count policy that never
stalls the port.

| Building block | Where |
|---|---|
| Monitor cores, reporters, addr-check CAMs, MonBus arbiters | [`rtl/amba/ocelus/`](rtl/amba/ocelus/) |
| Lite-monitor wrappers (`*_monlite`, `*_monlite_cg`) — ~1/5 the monitor gates, same MonBus packets, never stall | [`rtl/amba/axi4/`](rtl/amba/axi4/) · [`rtl/amba/axil4/`](rtl/amba/axil4/) · [`rtl/amba/axis4/`](rtl/amba/axis4/) ([wrapper doc](docs/markdown/rtl-amba/monitor/axi_monitor_lite_wrappers.md)) |
| Interface observers (master/slave), MonBus capture groups (AXIL/AXI4), shared observation utilities | [`rtl/amba/shared/`](rtl/amba/shared/) |
| Tally / CAM agents (`monbus_tally_axil`, `axi4_intf_*_observer`) | [`projects/components/utility-ip/misc/`](projects/components/utility-ip/misc/) |

On silicon: the Genesys 2 [stream characterization](projects/fpga-systems/Genesys2/dma-ip/stream/)
runs the in-core rd/wr datapath monitors and interface observers against the
STREAM DMA DUT, with compressed MonBus capture into on-board SRAM.

**Architecture:** [Monitor System Whitepaper](docs/markdown/rtl-amba/monitor_system_whitepaper.md)
([PDF](docs/pdfs/Ocelus_White_Paper.pdf)) — packet format, event
taxonomy, reporter cones, and the observation fabric.

### 4. **Clock Domain Crossing (CDC)** — Cross-cutting

[**Read the CDC class overview →**](docs/markdown/rtl-cdc/overview.md) (picking
guide, what NOT to do, on-board demo)

Everything that crosses a clock domain now lives in one place, [`rtl/cdc/`](rtl/cdc/).
It used to be scattered across `rtl/common/` and `rtl/amba/shared/`; if you find a
doc still saying that, it is stale.

| Module | Where | Use |
|---|---|---|
| [`cdc_synchronizer.sv`](rtl/cdc/cdc_synchronizer.sv) | [`rtl/cdc/`](rtl/cdc/) | Plain N-flop bit synchronizer |
| [`cdc_2_phase_handshake.sv`](rtl/cdc/cdc_2_phase_handshake.sv) | [`rtl/cdc/`](rtl/cdc/) | 2-phase req/ack data CDC |
| [`cdc_4_phase_handshake.sv`](rtl/cdc/cdc_4_phase_handshake.sv) | [`rtl/cdc/`](rtl/cdc/) | 4-phase req/ack data CDC |
| [`cdc_open_loop.sv`](rtl/cdc/cdc_open_loop.sv) | [`rtl/cdc/`](rtl/cdc/) | Fire-and-forget pulse CDC |
| [`bin2gray.sv`](rtl/cdc/bin2gray.sv) / [`gray2bin.sv`](rtl/cdc/gray2bin.sv) | [`rtl/cdc/`](rtl/cdc/) | Gray-code conversion for pointer CDC |
| [`johnson2bin.sv`](rtl/cdc/johnson2bin.sv) | [`rtl/cdc/`](rtl/cdc/) | Johnson-code decode, for non-power-of-2 FIFO depths |
| [`counter_bingray.sv`](rtl/cdc/counter_bingray.sv) / [`counter_johnson.sv`](rtl/cdc/counter_johnson.sv) | [`rtl/cdc/`](rtl/cdc/) | Dual-encoding counters for FIFO pointers |
| [`fifo_async.sv`](rtl/cdc/fifo_async.sv) | [`rtl/cdc/`](rtl/cdc/) | Async FIFO for word-width CDC |
| [`gaxi_fifo_async.sv`](rtl/cdc/gaxi_fifo_async.sv), [`gaxi_skid_buffer_async.sv`](rtl/cdc/gaxi_skid_buffer_async.sv) | [`rtl/cdc/`](rtl/cdc/) | AXI-shaped async FIFO + skid |
| [`reset_sync.sv`](rtl/cdc/reset_sync.sv) | [`rtl/cdc/`](rtl/cdc/) | Async-assert / sync-deassert reset CDC |
| `apb4_slave_cdc.sv` (and `apb5_slave_cdc.sv`) | [`rtl/amba/apb4/`](rtl/amba/apb4/) / [`rtl/amba/apb5/`](rtl/amba/apb5/) | APB slave with CDC built in |

**FPGA demo:** [projects/fpga-systems/NexysA7/misc-ip/cdc_counter_display/](projects/fpga-systems/NexysA7/misc-ip/cdc_counter_display/) — multi-clock counter CDC running on real hardware.

**Interactive drills:** [CDC Drill](https://sean-galloway.github.io/RTLDesignSherpa/cdc_drill/) ([`bin/apps/cdc_drill/`](bin/apps/cdc_drill/)) gamifies violation-spotting and synchronizer choice, and the [MTBF Calculator](https://sean-galloway.github.io/RTLDesignSherpa/mtbf_calc/) ([`bin/apps/mtbf_calc/`](bin/apps/mtbf_calc/)) shows why two synchronizer flops are not enough at 1 GHz.

### 5. Component Projects — [`projects/components/`](projects/components/)

Production-shaped reusable IP, ordered by IP type. Each has its own README + dv/ + dv/tbclasses/ (as applicable).

| Project | Status | Domain | Where |
|---|---|---|---|
| STREAM | Ready | Tutorial DMA + scatter-gather; kick-burst multi-channel start + optional 2-D/transpose addressing | [`projects/components/dma-ip/stream/`](projects/components/dma-ip/stream/) |
| RAPIDS | Ready | Advanced DMA with network interfaces (RAPID AXI Programmable In-band Descriptor System); qualified 2026-10-11 | [`projects/components/dma-ip/rapids/`](projects/components/dma-ip/rapids/) |
| Bridge | Ready | Generated AMBA 3/4/5 + Wishbone-4 protocol bridges (8 protocol flavors) + RDL-generated cfg | [`projects/components/fabric-gen-ip/bridge/`](projects/components/fabric-gen-ip/bridge/) |
| APB Crossbar | Ready | M×N APB interconnect generator | [`projects/components/fabric-gen-ip/lattice-apbx-xbar/`](projects/components/fabric-gen-ip/lattice-apbx-xbar/) |
| Delta | In progress | AXI-Stream crossbar generator — flat M×N crossbars in all AXIS4/5 flavors (TSTRB + AMBA5 sidebands) | [`projects/components/fabric-gen-ip/delta/`](projects/components/fabric-gen-ip/delta/) |
| pumice memory controller | Ready (at rest) | DDR2 / LPDDR2 controller (board-validated bring-up on Nexys A7) | [`projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/`](projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/) |
| scoria memory controller | In progress | DDR3 / LPDDR3 controller (simulation-verified; board bring-up ongoing) | [`projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/`](projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/) |
| andesite memory controller | Planned | DDR4 / LPDDR4 controller (directory baseline) | [`projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/`](projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/) |
| granite / gabbro / diorite | Planned | Production-shaped controller tops wrapping the research rocks (granite scaffold active, wrapper-dissolution TASK-001) | [`projects/components/mem-ctrl-ip/perf-efficient-ip/`](projects/components/mem-ctrl-ip/perf-efficient-ip/) |
| Reed-Solomon | Ready | RS(n,k) over GF(2^m); riBM or Euclidean solver, AXIS/AXI4 adapters; 1.0, loopback-validated in hardware | [`projects/components/ecc-ip/reed-solomon/`](projects/components/ecc-ip/reed-solomon/) |
| BCH | Ready | Binary BCH encoder/decoder importing the reed-solomon GF(2^m) layer; 1.0, Genesys-2 board-validated | [`projects/components/ecc-ip/bch/`](projects/components/ecc-ip/bch/) |
| kestrel RISC-V core | Ready | RV32I single-cycle core; rv32ui battery 42/42 spike lockstep, riscv-formal 42/42 | [`projects/components/riscv-ip/kestrel-rv32i/`](projects/components/riscv-ip/kestrel-rv32i/) |
| merlin / peregrine / gyrfalcon / garuda | Planned | Falcon-suite ladder: 5-stage pipeline → advanced in-order → OoO capstone (+A atomics flavor) → OoO + FPU | [`projects/components/riscv-ip/`](projects/components/riscv-ip/) |
| HIVE | In progress (Phase 1 RTL) | Distributed RISC-V control (VexRiscv + one gatling monitoring four compute engines) | [`projects/components/compute-eng-ip/hive/`](projects/components/compute-eng-ip/hive/) |
| amber cache | In progress | Blocking MESI snoopy L1 — first of the cache-ip gemstone family (HAS/MAS v1.0; RTL landing) | [`projects/components/cache-ip/amber-mesi-l1/`](projects/components/cache-ip/amber-mesi-l1/) |
| jet / basalt / onyx | Planned | Lockup-free MESI L1 (MSHR) · MOESI L2 · ACE coherence manager (CCU) | [`projects/components/cache-ip/`](projects/components/cache-ip/) |
| dfx-ip debug port | Planned | House debug port: jtag-tap transport, jtag-axil-agent config poke, riscv-debug override plane (scaffolds) | [`projects/components/dfx-ip/`](projects/components/dfx-ip/) |
| Retro legacy blocks | Ready | HPET, PIC, PIT, RTC, UART, GPIO | [`projects/components/legacy-ip/retro_legacy_blocks/`](projects/components/legacy-ip/retro_legacy_blocks/) |
| Converters | Ready | UART↔AXIL, protocol conversion | [`projects/components/utility-ip/converters/`](projects/components/utility-ip/converters/) |
| Misc | — | Mixed building blocks | [`projects/components/utility-ip/misc/`](projects/components/utility-ip/misc/) |

Family placeholders without component rows: [`noc-ip/`](projects/components/noc-ip/) (reserved — holds the archived NoC draft spec at `delta_spec/`; no RTL) and `compute-eng-ip/` (retired empty — HIVE re-homed to riscv-ip 2026-10-10). Status authority: [projects/component-status-matrix.md](projects/component-status-matrix.md) (evidence cut 2026-10-11).

**Timing training:** the [DDR and HBM Drills](https://sean-galloway.github.io/RTLDesignSherpa/ddr_drills/) app ([`bin/apps/ddr_drills/`](bin/apps/ddr_drills/)) drills the material these memory controllers are built on — JEDEC timing-parameter quizzes, bank-state scheduling scenarios, and a live command sandbox across 11 memory technologies (DDR2→DDR5, LPDDR2→LPDDR5, HBM2→HBM4).

### 6. FPGA Projects — [`projects/fpga-systems/`](projects/fpga-systems/)

Things that actually run on hardware, grouped by board. Each project ships
its own README and flow.

**Digilent Nexys A7-100T** — [`projects/fpga-systems/NexysA7/`](projects/fpga-systems/NexysA7/)

| Project | Goal | Where |
|---|---|---|
| cdc_counter_display | Live demo of multi-clock counter CDC on the board | [`projects/fpga-systems/NexysA7/misc-ip/cdc_counter_display/`](projects/fpga-systems/NexysA7/misc-ip/cdc_counter_display/) |
| pumice | DDR2 / LPDDR2 controller campaign on Nexys A7: `build-perf` (pumice on real DDR2, the subject build) plus `ddr2-characterization` (LiteDRAM in pumice's place, the yardstick A/B) | [`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/`](projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/) (controller RTL: [`projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/`](projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/)) |
| bch | BCH encoder/decoder loopback, small profile BCH(248,224) t=3 @ 50 MHz (entry point — one shared harness lives under Genesys 2) | [`projects/fpga-systems/NexysA7/ecc-ip/bch/`](projects/fpga-systems/NexysA7/ecc-ip/bch/) (harness: [`projects/fpga-systems/Genesys2/ecc-ip/bch/`](projects/fpga-systems/Genesys2/ecc-ip/bch/)) |
| reed-solomon | RS encoder/decoder loopback, small profile RS(64,56) t=4 @ 50 MHz (entry point — one shared harness lives under Genesys 2) | [`projects/fpga-systems/NexysA7/ecc-ip/reed-solomon/`](projects/fpga-systems/NexysA7/ecc-ip/reed-solomon/) (harness: [`projects/fpga-systems/Genesys2/ecc-ip/reed-solomon/`](projects/fpga-systems/Genesys2/ecc-ip/reed-solomon/)) |

**Digilent Genesys 2 (Kintex-7)** — [`projects/fpga-systems/Genesys2/`](projects/fpga-systems/Genesys2/)

| Project | Goal | Where |
|---|---|---|
| bch | BCH encoder/decoder loopback harness on Genesys 2 (error-injector campaign battery + soak validated on the board) | [`projects/fpga-systems/Genesys2/ecc-ip/bch/`](projects/fpga-systems/Genesys2/ecc-ip/bch/) |
| reed-solomon | RS encoder/decoder loopback harness on Genesys 2 (riBM and Euclid validated against each other) | [`projects/fpga-systems/Genesys2/ecc-ip/reed-solomon/`](projects/fpga-systems/Genesys2/ecc-ip/reed-solomon/) |
| stream | STREAM DMA running on Genesys 2 (monitor/observation and perf builds) | [`projects/fpga-systems/Genesys2/dma-ip/stream/`](projects/fpga-systems/Genesys2/dma-ip/stream/) |
| rapids | RAPIDS DMA on Genesys 2, performance reports | [`projects/fpga-systems/Genesys2/dma-ip/rapids/`](projects/fpga-systems/Genesys2/dma-ip/rapids/) |
| rapids_beats | RAPIDS beats characterization flows | [`projects/fpga-systems/Genesys2/dma-ip/rapids_beats/`](projects/fpga-systems/Genesys2/dma-ip/rapids_beats/) |
| scoria | scoria DDR3 / LPDDR3 controller bring-up on Genesys 2 | [`projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/`](projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/) |

**Board support** — board files, pinouts, constraints: [`projects/fpga-systems/boards/`](projects/fpga-systems/boards/)

**Not board-bound:** [timing_characterization](projects/asic-trials/timing_characterization/) — FUB delay characterization under [`projects/asic-trials/`](projects/asic-trials/). STA-only `bitstream-sweep` is the headline path; the on-board MMCM sweep is an optional gut-check (see [`README_FPGA.md`](projects/asic-trials/timing_characterization/README_FPGA.md) §5).

**CDC Counter Display** — a counter in a fast clock domain driving a display
in a slow one, demonstrating the crossing the `rtl/cdc/` modules implement:

```
Clock Domain A (Fast)    Clock Domain B (Slow)
    Counter      →  CDC  →    Display
   @ 100MHz         Sync      @ 10MHz
```

### 7. Verification

| What | Where |
|---|---|
| AMBA protocol tests | [`val/amba/`](val/amba/) |
| Common-library tests | [`val/common/`](val/common/) |
| Project tests (CocoTB + pytest, Pattern B) | under [`projects/components/`](projects/components/) — each `*/dv/tests/` |
| Project-specific TBs | under [`projects/components/`](projects/components/) — each `*/dv/tbclasses/` |
| Shared TB framework | [`bin/TBClasses/`](bin/TBClasses/) |
| Formal proofs (SymbiYosys + pre-commit flat gates) | [`formal/`](formal/) — proof areas per block (scoria, stream, rapids, pumice, amba, cdc, converters) |
| BFMs / scoreboards (external package) | [`cocotb-framework` on PyPI](https://pypi.org/project/cocotb-framework/) — source: [RTLDesignSherpa-DV](https://github.com/sean-galloway/RTLDesignSherpa-DV) — `pip install cocotb-framework` |
| Verification architecture rules | [`GLOBAL_REQUIREMENTS.md`](GLOBAL_REQUIREMENTS.md) (Category 2), [`docs/user-guides/VERIFICATION_ARCHITECTURE_GUIDE.md`](docs/user-guides/VERIFICATION_ARCHITECTURE_GUIDE.md) |

### 8. Tools

| Tool | Purpose | Where |
|---|---|---|
| RTL generators | Codegen for math circuits + floating-point modules | [`bin/rtl_generators/`](bin/rtl_generators/) |
| `md_to_docx.py` | Markdown → DOCX/PDF with corporate styles | [`bin/md_to_docx.py`](bin/md_to_docx.py) |
| `audit_signal_naming_conflicts.py` | Detect AXI-factory pattern collisions before TB write | [`bin/audit_signal_naming_conflicts.py`](bin/audit_signal_naming_conflicts.py) ([guide](vault/handbook/dv/signal-naming-audit.md)) |
| `vivado_timing_failures.py` | Per-violation Vivado timing parser | [`bin/vivado_timing_failures.py`](bin/vivado_timing_failures.py) |
| Misc scripts | Build/regen helpers, codemaps, doc generators | [bin/](bin/) · [tools/](tools/) · [scripts/](scripts/) |

### 9. Documentation hub

- [`docs/DOCUMENTATION_INDEX.md`](docs/DOCUMENTATION_INDEX.md) — full doc index
- [`docs/markdown/rtl-common/index.md`](docs/markdown/rtl-common/index.md) — per-module specs (common library)
- [`docs/markdown/rtl-amba/index.md`](docs/markdown/rtl-amba/index.md) — per-module specs (AMBA)
- [`docs/markdown/projects/index.md`](docs/markdown/projects/index.md) — project documentation index
- [`GLOBAL_REQUIREMENTS.md`](GLOBAL_REQUIREMENTS.md) — mandatory requirements across the whole repo
- [`CLAUDE.md`](CLAUDE.md) — guidance for AI assistants working in this repo

### 10. Interactive Drill Apps — [`bin/apps/`](bin/apps/)

Nine zero-install, zero-build training apps (vanilla HTML/JS, no CDN, no
network). Each ships a node-tested pure model in `js/model.js` and a
zero-dependency suite — `node bin/apps/<app>/test/run_tests.js` — and the
same suites gate the GitHub Pages deploy. Play them at
[sean-galloway.github.io/RTLDesignSherpa](https://sean-galloway.github.io/RTLDesignSherpa/)
or open `bin/apps/<app>/index.html` straight from disk.

| App | Drills | Play | Source |
|---|---|---|---|
| DDR and HBM Drills | Memory-controller training: JEDEC quizzes, timing-parameter drill, bank-state scheduling, live sandbox (11 technologies) | [play](https://sean-galloway.github.io/RTLDesignSherpa/ddr_drills/) | [`bin/apps/ddr_drills/`](bin/apps/ddr_drills/) |
| FIFO Depth Calculator | Worst-case async FIFO sizing, synchronizer margin, Gray/Johnson depth output | [play](https://sean-galloway.github.io/RTLDesignSherpa/fifo/) | [`bin/apps/fifo_depth/`](bin/apps/fifo_depth/) |
| FIFO Flag Generator | Almost-full / almost-empty thresholds from depth, clock ratio, bubble tolerance | [play](https://sean-galloway.github.io/RTLDesignSherpa/fifo_flags/) | [`bin/apps/fifo_flags/`](bin/apps/fifo_flags/) |
| MTBF Calculator | Synchronizer metastability MTBF vs stages, clock/data rates, resolution time | [play](https://sean-galloway.github.io/RTLDesignSherpa/mtbf_calc/) | [`bin/apps/mtbf_calc/`](bin/apps/mtbf_calc/) |
| Slack & Pipelining Explorer | Setup/hold slack vs clock skew; latency-vs-throughput when pipelining | [play](https://sean-galloway.github.io/RTLDesignSherpa/slack_explorer/) | [`bin/apps/slack_explorer/`](bin/apps/slack_explorer/) |
| Q-Format Explorer | Fixed-point Qm.n bit patterns (clickable), signed/unsigned, quantization error, wrap vs saturate | [play](https://sean-galloway.github.io/RTLDesignSherpa/qformat_explorer/) | [`bin/apps/qformat_explorer/`](bin/apps/qformat_explorer/) |
| CDC Drill | Clock-domain crossings: spot the illegal crossing, pick the right synchronizer | [play](https://sean-galloway.github.io/RTLDesignSherpa/cdc_drill/) | [`bin/apps/cdc_drill/`](bin/apps/cdc_drill/) |
| CRC Calculator | CRC-8/16/32 presets + custom polynomials, standard check strings, shift-register step view | [play](https://sean-galloway.github.io/RTLDesignSherpa/crc_calc/) | [`bin/apps/crc_calc/`](bin/apps/crc_calc/) |
| Cache Simulator | Trace-driven sets/ways/block size, LRU/FIFO/RANDOM, compulsory/capacity/conflict split | [play](https://sean-galloway.github.io/RTLDesignSherpa/cache_sim/) | [`bin/apps/cache_sim/`](bin/apps/cache_sim/) |

---

## Progressive Learning Approach

### Level 1: Common Building Blocks (Foundation)

**Location:** [`rtl/common/`](rtl/common/) | **Documentation:** [Full Index](docs/markdown/rtl-common/index.md) | [AI Guide](rtl/common/CLAUDE.md)

Learn fundamental RTL design patterns through **224 reusable modules**:

#### Integer Arithmetic (44+ modules)
- **Counters:** Binary, Gray code, Johnson, Ring, Load/Clear variants
- **Adders:** Han-Carlson prefix adders (16/22/32/44/48/72-bit), Brent-Kung
- **Multipliers:** Dadda 4:2 compressor trees (8/11/24-bit)
- **Math:** Leading zeros, bit reversal, parity, CRC

#### Floating-Point (120+ modules)
- **BF16:** Adder, multiplier, FMA, reciprocal, division, square root
- **FP16 (IEEE 754):** Complete arithmetic suite
- **FP32 (IEEE 754):** Adder, multiplier, FMA
- **FP8 (E4M3/E5M2):** ML-optimized formats
- **Converters:** Cross-format conversion (FP32↔FP16↔BF16↔FP8)

#### Data Structures
- **FIFOs:** Synchronous, asynchronous, dual-clock domain
- **Shift Registers:** LFSR (Fibonacci/Galois), universal shifters
- **Memory:** CAM (Content Addressable Memory), buffers

#### Control Logic
- **Arbiters:** Round-robin (simple, weighted, PWM), priority encoders
- **Encoders/Decoders:** Priority encoding, address decoding
- **Clock Management:** Dividers, gate control, pulse generation
- **Reset:** Synchronizers, CDC utilities

#### Data Integrity
- **CRC Engines:** Generic CRC supporting 300+ standards
- **ECC:** Hamming code (SECDED), parity checkers

**Example Module:** `counter_bin.sv`
```systemverilog
// Simple binary counter - foundation for timers, state machines
module counter_bin #(
    parameter WIDTH = 8
) (
    input  logic             i_clk,
    input  logic             i_rst_n,
    input  logic             i_enable,
    output logic [WIDTH-1:0] o_count
);
```

**Tests:** [`val/common/`](val/common/) - Every module has comprehensive CocoTB tests

---

### Level 2: AMBA Protocol Infrastructure

**Location:** [`rtl/amba/`](rtl/amba/) | **Documentation:** [Full Index](docs/markdown/rtl-amba/index.md) | [AI Guide](rtl/amba/CLAUDE.md)

Apply common building blocks to implement industry-standard protocols (**124 modules**):

#### APB (Advanced Peripheral Bus)
- **[APB Masters](rtl/amba/apb4/)** - Command/response interfaces with FIFO buffering
- **[APB Slaves](rtl/amba/apb4/)** - Register interfaces with address decoding
- **[APB Bridges](rtl/amba/apb4/)** - Protocol conversion, CDC

**Example:** APB register slave demonstrates parameter-driven design
```systemverilog
apb4_slave #(
    .ADDR_WIDTH(12),
    .DATA_WIDTH(32)
) u_apb4_slave (
    .pclk, .presetn, .paddr, .psel, .penable, .pwrite,
    .pwdata, .pready, .prdata, .pslverr
);
```

#### AXI4 Full Protocol
- **[AXI4 Masters](rtl/amba/axi4/)** - Read/write with dual skid buffers
- **[AXI4 Slaves](rtl/amba/axi4/)** - Response generation, address decoding
- **[AXI4 Infrastructure](rtl/amba/gaxi/)** - FIFOs, skid buffers, arbiters
- **[Monitoring](rtl/amba/axi4/)** - Protocol compliance checkers

#### AXI4-Lite (Simplified Register Interface)
- **[AXI4-Lite Masters](rtl/amba/axil4/)** - Register-optimized masters
- **[AXI4-Lite Slaves](rtl/amba/axil4/)** - Configuration registers
- **[Converters](projects/components/utility-ip/converters/)** - Protocol and width conversion (APB, AXI-Lite, AXI4)

#### AXI4-Stream (High-Throughput Data)
- **[Stream Masters/Slaves](rtl/amba/axis4/)** - Streaming interfaces
- **[Flow Control](rtl/amba/axis4/)** - Backpressure, buffering
- **[Sideband Support](rtl/amba/axis4/)** - TID, TDEST, TUSER, TSTRB

#### Shared Infrastructure
- **[GAXI Buffers](rtl/amba/gaxi/)** - Generic skid buffers, FIFOs, CDC
- **[Monitors](rtl/amba/ocelus/)** - Transaction monitoring, performance analysis
- **[Arbiters](rtl/amba/ocelus/)** - Advanced arbitration for monitor buses

**Tests:** [`val/amba/`](val/amba/) - Protocol compliance and integration tests

---

---

### Level 3: Production Components

**Location:** [`projects/components/`](projects/components/) | **Documentation:** [Component Index](docs/markdown/projects/index.md)

Build complete, production-ready peripherals for FPGA deployment (**25+ components**):

#### DMA Engines

| Component | Status | Description |
|-----------|--------|-------------|
| **[STREAM](projects/components/dma-ip/stream/)** | Ready | Tutorial DMA with 8 channels, scatter-gather, APB config |
| **[RAPIDS](projects/components/dma-ip/rapids/)** | Ready | Advanced DMA with alignment fixup, network TX/RX, credit flow (qualified 2026-10-11) |

#### Interconnect and Bridges

| Component | Status | Description |
|-----------|--------|-------------|
| **[APB Crossbar](projects/components/fabric-gen-ip/lattice-apbx-xbar/)** | Ready | Parametric M×N APB interconnect with round-robin arbitration |
| **[Bridge](projects/components/fabric-gen-ip/bridge/)** | Ready | Generated AMBA 3/4/5 + Wishbone-4 protocol bridges (8 flavors), width converters, CDC |
| **[Delta](projects/components/fabric-gen-ip/delta/)** | In progress | AXI-Stream crossbar generator — Python-generated flat M×N crossbars in all AXIS4/5 flavors |
| **[Converters](projects/components/utility-ip/converters/)** | Ready | UART-to-AXI4-Lite, protocol conversion bridges |

#### Memory Controllers

| Component | Status | Description |
|-----------|--------|-------------|
| **[pumice](projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/)** | Ready (at rest) | DDR2/LPDDR2 controller, board-validated on Nexys A7 |
| **[scoria](projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/)** | In progress | DDR3/LPDDR3 controller, simulation-verified; board bring-up ongoing |
| **[andesite](projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/)** | Planned | DDR4/LPDDR4 directory baseline (structure only) |
| **[product tops](projects/components/mem-ctrl-ip/perf-efficient-ip/)** (granite / gabbro / diorite) | Planned | Production-shaped tops wrapping the research rocks (granite scaffold active) |

#### RISC-V Falcon Suite

| Component | Status | Description |
|-----------|--------|-------------|
| **[kestrel](projects/components/riscv-ip/kestrel-rv32i/)** | Ready | RV32I single-cycle core — rv32ui 42/42 spike lockstep, riscv-formal 42/42 |
| **[merlin / peregrine / gyrfalcon / garuda](projects/components/riscv-ip/)** | Planned | The ladder: 5-stage pipeline → advanced in-order → OoO capstone (+A atomics flavor) → OoO + FPU |
| **[HIVE](projects/components/compute-eng-ip/hive/)** | In progress (Phase 1 RTL) | Distributed RISC-V control (VexRiscv + one gatling monitoring four compute engines) |

#### Cache Coherence (gemstone family)

| Component | Status | Description |
|-----------|--------|-------------|
| **[amber](projects/components/cache-ip/amber-mesi-l1/)** | In progress | Blocking MESI snoopy L1 — MonBus-instrumented research cache with ACE snoop transport (HAS/MAS v1.0) |
| **[jet / basalt / onyx](projects/components/cache-ip/)** | Planned | Lockup-free MESI L1 (MSHR) · MOESI L2 · ACE coherence manager (CCU) |

#### Debug / DFX

| Component | Status | Description |
|-----------|--------|-------------|
| **[dfx-ip](projects/components/dfx-ip/)** | Planned (scaffold) | House debug port: jtag-tap transport, jtag-axil-agent config poke, riscv-debug override plane |

#### Error Correction (ECC)

| Component | Status | Description |
|-----------|--------|-------------|
| **[Reed-Solomon](projects/components/ecc-ip/reed-solomon/)** | Ready | RS(n, k) over GF(2^m); riBM or Euclidean solver, optional AXIS/AXI4 adapters; loopback validated on Nexys A7 |
| **[BCH](projects/components/ecc-ip/bch/)** | In Progress | Binary BCH encoder/decoder importing the reed-solomon GF(2^m) layer; syndrome / key-equation / Chien fub blocks + encoder/decoder cores landed, dv gate tests running |

#### Retro Legacy Blocks

**Status:** Production Ready | **Location:** [`projects/components/legacy-ip/retro_legacy_blocks/`](projects/components/legacy-ip/retro_legacy_blocks/)

Collection of 9 legacy/retro peripherals with full APB interfaces:

| Peripheral | Description |
|------------|-------------|
| **HPET** | High Precision Event Timer (2/3/8 timers, 64-bit) |
| **GPIO** | General Purpose I/O with interrupts |
| **UART 16550** | Full 16550-compatible UART |
| **8259 PIC** | Programmable Interrupt Controller |
| **8254 PIT** | Programmable Interval Timer |
| **RTC** | Real-Time Clock |
| **SMBUS** | System Management Bus controller |
| **PM/ACPI** | Power Management / ACPI support |
| **IOAPIC** | I/O Advanced PIC |

**Documentation:** [PRD](projects/components/legacy-ip/retro_legacy_blocks/PRD.md)

---

### Level 4: Complete FPGA Projects (Future)

**Planned:** Full SoC designs combining all levels:

- **Simple SoC:** APB HPET + Memory + UART
- **DMA System:** RAPIDS DMA + Multi-bank memory
- **Communication Hub:** Ethernet MAC + DMA + Buffers
- **Processing Subsystem:** Custom accelerators + Interconnect

---

## Verification Methodology

### CocoTB-Based Testing

Every module demonstrates professional verification practices:

**Test Structure:**
```python
# Reusable testbench class (in bin/TBClasses/)
class ModuleTB(TBBase):
    def __init__(self, dut):
        super().__init__(dut)
        self.setup_drivers()
        self.setup_monitors()
        self.setup_scoreboards()

    async def setup_clocks_and_reset(self):
        """Standard clock and reset initialization"""

    async def write_register(self, addr, data):
        """Protocol-specific register write"""

# Test suite (organized by level)
class ModuleBasicTests:
    async def test_register_access(self): ...
    async def run_all_basic_tests(self): ...

class ModuleMediumTests:
    async def test_complex_scenario(self): ...
    async def run_all_medium_tests(self): ...

class ModuleFullTests:
    async def test_stress(self): ...
    async def run_all_full_tests(self): ...
```

**Test Hierarchy:**
1. **Basic Tests** - Register access, reset behavior, simple operations
2. **Medium Tests** - Complex features, multi-component interactions
3. **Full Tests** - Stress testing, CDC, edge cases

**Test Configuration (conftest.py):**
- Auto-creates logs directory
- Registers pytest markers (basic, medium, full)
- Preserves all logs
- Parametrized test fixtures

**Running Tests:**
```bash
# Run all tests for a module
pytest val/common/test_counter_bin.py -v

# Run specific test level
pytest val/amba/ -v -m basic      # Basic tests only
pytest val/amba/ -v -m medium     # Medium tests only
pytest val/amba/ -v -m full       # Full tests only

# Run component tests (example: Retro Legacy Blocks HPET)
pytest projects/components/legacy-ip/retro_legacy_blocks/dv/tests/test_apb4_hpet.py -v
```

---

## Technology Stack

### Core Tools (All Open-Source)

#### Simulation and Analysis
- **[Verilator](https://verilator.org/)** - High-performance RTL simulator
  - Supports SystemVerilog
  - VCD/FST waveform generation
  - Fast execution for large designs
- **[GTKWave](http://gtkwave.sourceforge.net/)** - Waveform viewer
  - Pre-configured signal groups
  - Professional visualization
- **[Verible](https://github.com/chipsalliance/verible)** - SystemVerilog tools
  - Linting and style checking
  - Code formatting
  - Parsing and analysis

#### Verification Framework
- **[CocoTB](https://docs.cocotb.org/)** - Python-based testbench framework
  - Intuitive Python test writing
  - Full SystemVerilog integration
  - Extensive protocol libraries
- **[pytest](https://pytest.org/)** - Test runner and framework
  - Test discovery and execution
  - Parametrized testing
  - Rich reporting
- **Custom VIP** - Verification IP for protocols
  - APB, AXI4, AXI4-Lite, AXI-Stream drivers/monitors
  - Scoreboards and coverage collectors

#### Register Generation
- **[PeakRDL](https://peakrdl.readthedocs.io/)** - SystemRDL tools
  - Register file generation from specifications
  - APB4, AXI4-Lite interface generation
  - C header generation
  - Documentation generation

#### Development and Automation
- **Python 3.8+** - Scripting and automation
  - Code generation (math circuits, register files)
  - Analysis tools (dependency, UML)
  - Documentation generation (Wavedrom)
- **Make** - Build automation
- **Git** - Version control with CI/CD integration

---

## Repository Structure

```
rtldesignsherpa/
├── rtl/                          # RTL source code (~390 modules)
│   ├── common/                   # ~57 building blocks (counters, FIFOs, arbiters, etc.)
│   ├── math/                     # ~170 arithmetic modules (integer + FP; split out of common)
│   ├── cdc/                      # Clock-domain-crossing library
│   ├── amba/                     # ~160 AMBA protocol modules
│   │   ├── apb4/ apb5/          # APB protocol generations
│   │   ├── axil4/ axil5/        # AXI4-Lite / AXI5-Lite
│   │   ├── axi4/ axi5/          # AXI full + AMBA5
│   │   ├── axis4/ axis5/        # AXI-Stream
│   │   ├── ace/                 # AXI Coherency Extensions
│   │   ├── wb4/                 # Wishbone-4
│   │   ├── gaxi/                # Generic AXI infrastructure
│   │   ├── monitor/             # Transaction monitors + MonBus groups
│   │   ├── shared/              # Shared observation utilities
│   │   └── includes/            # Shared packages/headers
│
├── projects/                     # Component projects (25+)
│   ├── components/
│   │   ├── dma-ip/              # STREAM / RAPIDS DMA engines (Done)
│   │   ├── fabric-gen-ip/       # Bridge, APB crossbar, Delta AXIS-xbar generator
│   │   ├── mem-ctrl-ip/         # research rocks (pumice/scoria/andesite) + product tops
│   │   ├── ecc-ip/              # Reed-Solomon + BCH (1.0, board-validated)
│   │   ├── riscv-ip/            # falcon suite (kestrel Done)
│   │   ├── cache-ip/            # gemstone coherence family (amber in progress)
│   │   ├── dfx-ip/              # debug-port scaffolds (jtag-tap / jtag-axil-agent / riscv-debug)
│   │   ├── noc-ip/              # future NoC draft spec (delta_spec; no RTL)
│   │   ├── compute-eng-ip/      # retired (empty — hive re-homed to riscv-ip 2026-10-10)
│   │   ├── retro_legacy_blocks/ # Legacy peripherals (HPET, RTC, PIT, ...)
│   │   └── utility-ip/          # Converters, misc
│   ├── fpga-systems/            # Board projects (Nexys A7, Genesys 2) + boards/
│   └── asic-trials/             # timing_characterization
│
├── val/                          # Validation/Test suites
│   ├── common/                  # Common module tests
│   └── amba/                    # AMBA protocol tests
│
├── formal/                       # Formal verification (SymbiYosys proof areas)
│   ├── scoria/                  # scoria memory-controller proofs
│   └── ...                      # stream, rapids, pumice, amba, cdc, converters, ...
│
├── bin/                          # Tools and automation
│   ├── CocoTBFramework/         # Testbench infrastructure (200+ files)
│   ├── rtl_generators/          # RTL code generators
│   │   ├── bf16/                # BF16 floating-point generators
│   │   ├── ieee754/             # IEEE 754 FP generators
│   │   └── verilog/             # Generic RTL generators
│   ├── md_to_docx.py            # Documentation generator
│   └── update_doc_headers.py    # Header management
│
├── docs/                         # Documentation
│   ├── markdown/                # Technical documentation
│   │   ├── rtl-common/           # Common library docs
│   │   ├── rtl-amba/             # AMBA library docs
│   │   ├── CocoTBFramework/     # Framework docs
│   │   └── projects/            # Component docs
│   └── DOCUMENTATION_INDEX.md   # Master doc index
│
├── CLAUDE.md                     # Repository AI guide
└── README.md                     # This file
```

---

## Getting Started

### Installation

**1. Install Prerequisites:**
```bash
# Ubuntu/Debian
sudo apt update
sudo apt install -y verilator gtkwave python3 python3-pip git make

# Fedora/RHEL
sudo dnf install -y verilator gtkwave python3 python3-pip git make

# macOS (via Homebrew)
brew install verilator gtkwave python3 git make
```

**2. Install Python Dependencies:**
```bash
pip3 install cocotb pytest cocotb-test
pip3 install peakrdl peakrdl-regblock  # For register generation
```

**3. Clone Repository:**
```bash
git clone https://github.com/yourusername/rtldesignsherpa.git
cd rtldesignsherpa
```

### Quick Start Examples

#### Level 1: Test a Simple Counter
```bash
# Run basic counter test
pytest val/common/test_counter_bin.py -v

# View waveforms (after test generates VCD)
gtkwave val/common/local_sim_build/test_counter_bin/dump.vcd
```

#### Level 2: Test APB Slave
```bash
# Run APB slave tests
pytest val/amba/test_apb4_slave.py -v

# Run only basic tests
pytest val/amba/test_apb4_slave.py -v -m basic
```

#### Level 3: Test APB Crossbar
```bash
# Run 2-to-4 crossbar test
pytest projects/components/fabric-gen-ip/lattice-apbx-xbar/dv/tests/test_apbx_xbar_2to4.py -v
```

#### Level 4: Test Retro Legacy Block Component
```bash
# Run HPET tests from Retro Legacy Blocks collection
pytest projects/components/legacy-ip/retro_legacy_blocks/dv/tests/test_apb4_hpet.py -v
```

---

## Learning Resources

### Documentation by Level

**Level 1 - Common Modules:**
- [Common Library PRD](docs/markdown/rtl-common/index.md) - Requirements and specifications
- [Common CLAUDE Guide](rtl/common/CLAUDE.md) - AI-assisted development
- [Common Tests](val/common/) - Example test patterns

**Level 2 - AMBA Protocols:**
- [AMBA Infrastructure PRD](docs/markdown/rtl-amba/index.md) - Protocol specifications
- [AMBA CLAUDE Guide](rtl/amba/CLAUDE.md) - Implementation patterns
- [AMBA Tests](val/amba/) - Protocol compliance tests

**Level 3 - Components:**
- [Component Index](docs/markdown/projects/index.md) - All components
- [Component Overview](docs/markdown/projects/overview.md) - Design patterns
- [Retro Legacy Blocks](projects/components/legacy-ip/retro_legacy_blocks/README.md) - Legacy peripheral collection
- [HPET Specification](projects/components/legacy-ip/retro_legacy_blocks/docs/hpet_mas/hpet_mas_index.md) - Complete HPET guide

### External References

**Standards:**
- [AMBA Specifications](https://developer.arm.com/architectures/system-architectures/amba) - ARM protocols
- [SystemRDL 2.0](https://www.accellera.org/downloads/standards/systemrdl) - Register specification

**Tools:**
- [CocoTB Documentation](https://docs.cocotb.org/) - Verification framework
- [Verilator Manual](https://verilator.org/guide/latest/) - Simulator guide
- [PeakRDL Docs](https://peakrdl.readthedocs.io/) - Register generation

**Books Referenced:**
- *Advanced FPGA Design* by Steve Kilts
- *Synthesis of Arithmetic Circuits* by Deschamps, Bioul, Sutter

---

## Development Workflow

### Creating a New Module

**1. Design the Module (choose your level):**
```systemverilog
// rtl/common/my_module.sv (Level 1)
// or
// rtl/amba/my_protocol.sv (Level 2)
module my_module #(
    parameter WIDTH = 8
) (
    input  logic             i_clk,
    input  logic             i_rst_n,
    // ... ports
);
```

**2. Create Testbench:**
```python
# bin/TBClasses/{subsystem}/my_module_tb.py
class MyModuleTB(TBBase):
    def __init__(self, dut):
        super().__init__(dut)

    async def setup_clocks_and_reset(self):
        # Clock and reset initialization
        pass

# bin/TBClasses/{subsystem}/my_module_tests_basic.py
class MyModuleBasicTests:
    async def test_basic_functionality(self):
        # Test implementation
        pass
```

**3. Create Test Runner:**
```python
# val/{subsystem}/test_my_module.py
import cocotb
import pytest
from cocotb_test.simulator import run

from TBClasses.{subsystem}.my_module_tb import MyModuleTB
from TBClasses.{subsystem}.my_module_tests_basic import MyModuleBasicTests

@cocotb.test()
async def my_module_test(dut):
    tb = MyModuleTB(dut)
    await tb.setup_clocks_and_reset()
    tests = MyModuleBasicTests(tb)
    result = await tests.run_all_basic_tests()
    assert result

@pytest.mark.parametrize("width", [8, 16, 32])
def test_my_module(request, width):
    run(verilog_sources=[...], parameters={'WIDTH': width}, ...)
```

**4. Run Tests:**
```bash
pytest val/{subsystem}/test_my_module.py -v
```

**5. Document:**
- Add to subsystem PRD.md
- Update CLAUDE.md with patterns
- Create examples in documentation

---

## Performance and Quality

### Test Coverage

**Current Status:**
- **Common Library:** >95% line coverage, >90% branch coverage
- **AMBA Protocols:** >95% line coverage, 100% protocol compliance
- **APB HPET:** 5/6 configurations at 100% (12 tests each)
- **Integration:** Full system-level verification

### Module Counts

- **224 Common Modules** - Counters, FIFOs, arbiters, math, floating-point
- **124 AMBA Modules** - APB, AXI4, AXI4-Lite, AXI-Stream, AMBA5
- **10+ Production Components** - DMA engines, bridges, legacy peripherals
- **350+ Total RTL Modules** - Complete verification infrastructure

### Synthesis Results

Modules have been characterized across FPGA technologies:

| Category | Fmax Range | Use Cases |
|----------|------------|-----------|
| Basic Logic | 100-800 MHz | Counters, registers, control |
| Advanced Math | 200-600 MHz | DSP, arithmetic operations |
| Protocol Masters/Slaves | 200-500 MHz | APB, AXI interfaces |
| Integration Examples | 100-400 MHz | Multi-module systems |
| Production Components | 100-200 MHz | Complete peripherals |

---

## Contributing

We welcome contributions at all levels:

**Level 1-2:** New building blocks or protocol modules
**Level 3:** Production components
**Level 4:** Complete FPGA projects

**Guidelines:**
- Follow existing module structure and naming
- Include comprehensive CocoTB tests (3-level hierarchy)
- Document in PRD.md and CLAUDE.md
- Achieve >95% test coverage
- Provide integration examples

---

## Use Cases

### Educational
- **University Courses:** Complete RTL design curriculum
- **Self-Learning:** Progressive path from basics to production
- **Industry Preparation:** Professional verification practices

### Professional
- **IP Development:** Starting point for commercial IP
- **Prototyping:** Rapid hardware proof-of-concept
- **Tool Evaluation:** Open-source vs. commercial comparison

### Startup/Small Teams
- **Cost-Effective Development:** No expensive EDA licenses
- **Team Training:** Standardized practices and workflows
- **IP Portfolio:** Foundation for valuable hardware assets

---

## Roadmap

### Current Focus
- **STREAM / RAPIDS DMA** - both qualified Done 2026-10-11 (RAPIDS beats characterized on Genesys 2)
- **Bridge / APB crossbar** - Done; AMBA 3/4/5 + WB4 bridge generator, M×N APB xbar
- **ECC codecs** - Reed-Solomon + BCH 1.0, loopback-validated on Nexys A7 and Genesys 2
- **Retro Legacy Blocks** - 9 peripherals with MAS documentation
- **kestrel RV32I core** - Done (rv32ui 42/42 spike lockstep, riscv-formal 42/42)
- **Floating-Point** - FP32 FMA, additional converters

### Near-Term
- **Delta** AXI-Stream crossbar generator - DV suite in progress (the NoC mesh draft is archived at noc-ip/delta_spec, unimplemented)
- **cache-ip gemstone family** - amber RTL qualification, then jet / onyx / basalt
- **scoria DDR3/LPDDR3** - board bring-up campaign
- **HIVE** distributed RISC-V control
- **dfx-ip** debug-port specs (jtag-tap, jtag-axil-agent, riscv-debug)
- NexysA7 FPGA integration examples
- Formal verification expansion - sby proof areas live across scoria/stream/rapids/pumice, pre-commit stale-flat gate + CI job

### Long-Term
- Complete SoC reference designs
- PCIe/Ethernet/USB controllers
- ASIC synthesis flow examples

---

## Project Philosophy

**RTL Design Sherpa believes that:**

1. **Learning by Doing** - Best way to learn hardware design is building real circuits
2. **Progressive Complexity** - Start simple, build up systematically
3. **Verification First** - Quality comes from comprehensive testing
4. **Open Source** - Knowledge should be accessible to everyone
5. **Industry Practices** - Teach real-world professional techniques

**The journey from a simple counter to a complete DMA engine teaches not just RTL, but the entire hardware development process.**

---

## License

[MIT License](LICENSE) &mdash; Copyright (c) 2024-2025 sean galloway

---

## Contact and Support

- **GitHub Issues:** [Report issues or request features]
- **Documentation:** [Link to docs]
- **Community:** [Link to discussions/forum]

---

*RTL Design Sherpa: Guiding you from first principles to production-ready hardware design.*
