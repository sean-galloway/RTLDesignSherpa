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

**[Back to Main Index](../index.md)** | **[rtl-amba Overview](overview.md)**

# RTL AMBA Modules Index

This directory contains documentation for the AMBA (Advanced Microcontroller Bus Architecture) RTL library, providing comprehensive implementations of ARM AMBA bus protocols. The library supports both **AMBA 4** and **AMBA 5** specifications across APB, AXI, AXI-Lite, and AXI-Stream protocols.

## Overview

- **[Overview](overview.md)** - Complete overview of the RTL AMBA library architecture and protocol implementations
- **[Ocelus White Paper](../rtl-amba-monitors/whitepaper/index.md)** - Ocelus as a design surface: identity allocation, insertion points, timestamp policy, drain paths, filtering, aggregation topology, and what each costs. One chapter per file under `rtl-amba-monitors/whitepaper/`; branded PDF `docs/pdfs/Ocelus_White_Paper.pdf` via `generate_rtl_pdfs.sh monitor-wp`.

---

## ASAP7 area

- **[ASAP7 area by module](asap7_area.md)** - every module at default parameters: SRAM macro area, flip-flops, combinational cells and area excluding SRAMs

## AMBA 4 Protocol Implementations

AMBA 4 modules provide the foundation for high-performance SoC interconnect, widely deployed in production systems. These modules are mature, fully verified, and optimized for synthesis.

### WB4 (Wishbone B4, pipelined)

Open-standard peripheral bus; the pair speaks B4 pipelined mode behind the same command/response queues as the APB4 pair. There is no Wishbone B5.

**[Wishbone B4 Module Documentation](wb4/README.md)**

- **[wb4_master](wb4/wb4_master.md)** - Pipelined Wishbone master with command/response queues; credit-gated issue, RTY reported as status
- **[wb4_slave](wb4/wb4_slave.md)** - Pipelined Wishbone slave with command/response queues; in-order registered termination, orphan-response guard
- **[wb4_monitor](wb4/wb4_monitor.md)** - Monitor on the wb4 queues emitting PROTOCOL_WB monitor bus packets; in-order tracking, timeouts, latency, address-range check
- **[wb4_retry](wb4/wb4_retry.md)** - RTY retry block on the FUB side of the master; in-order completion buffer, budget and delay
- **[wb4_master_retry](wb4/wb4_master_retry.md)** - wb4_retry + wb4_master with the master's ports
- **[wb4_master_cg](wb4/wb4_master_cg.md)** / **[wb4_slave_cg](wb4/wb4_slave_cg.md)** - Clock-gated variants (amba_clock_gate_ctrl, runtime enable/idle count)
- **[wb4_slave_cdc](wb4/wb4_slave_cdc.md)** - Slave with its queues crossed to another clock domain (two gaxi_fifo_async)

### APB4 (Advanced Peripheral Bus)

Simple, low-power peripheral bus for control registers and low-bandwidth devices.

**[APB4 Module Documentation](apb4/README.md)**

#### Core Components
- **[apb4_master](apb4/apb4_master.md)** - APB master with command/response interfaces and FIFO buffering
- **[apb4_master_cg](apb4/apb4_master_cg.md)** - Clock-gated APB master for power optimization
- **[apb4_slave](apb4/apb4_slave.md)** - APB slave with configurable address decoding and response generation
- **[apb4_slave_cg](apb4/apb4_slave_cg.md)** - Clock-gated APB slave for power optimization
- **[apb4_monitor](apb4/apb4_monitor.md)** - APB protocol monitor for verification and debugging

#### Clock Domain Crossing
- **[apb4_slave_cdc](apb4/apb4_slave_cdc.md)** - APB slave with clock domain crossing support
- **[apb4_slave_cdc_cg](apb4/apb4_slave_cdc_cg.md)** - Clock-gated CDC APB slave

#### Test and Development
- **[apb4_master_stub](apb4/apb4_master_stub.md)** - APB master stub for testing and simulation
- **[apb4_slave_stub](apb4/apb4_slave_stub.md)** - APB slave stub for testing and simulation

---

### AXI4-Full (Memory-Mapped Interface)

High-performance memory-mapped interface supporting burst transactions and multiple outstanding operations.

**[AXI4 Module Documentation](axi4/README.md)**

#### Master Components
- **[axi4_master_rd](axi4/axi4_master_rd.md)** - AXI4 read master with skid buffers and burst support
- **[axi4_master_rd_cg](axi4/axi4_master_rd_cg.md)** - Clock-gated AXI4 read master
- **[axi4_master_wr](axi4/axi4_master_wr.md)** - AXI4 write master with address/data coordination
- **[axi4_master_wr_cg](axi4/axi4_master_wr_cg.md)** - Clock-gated AXI4 write master

#### Slave Components
- **[axi4_slave_rd](axi4/axi4_slave_rd.md)** - AXI4 read slave with configurable response handling
- **[axi4_slave_rd_cg](axi4/axi4_slave_rd_cg.md)** - Clock-gated AXI4 read slave
- **[axi4_slave_wr](axi4/axi4_slave_wr.md)** - AXI4 write slave with write response generation
- **[axi4_slave_wr_cg](axi4/axi4_slave_wr_cg.md)** - Clock-gated AXI4 write slave

#### Test Stubs
- **[axi4_master_stub](axi4/axi4_master_stub.md)** - Complete AXI4 master stub
- **[axi4_master_rd_stub](axi4/axi4_master_rd_stub.md)** - AXI4 read master stub
- **[axi4_master_wr_stub](axi4/axi4_master_wr_stub.md)** - AXI4 write master stub
- **[axi4_slave_stub](axi4/axi4_slave_stub.md)** - Complete AXI4 slave stub
- **[axi4_slave_rd_stub](axi4/axi4_slave_rd_stub.md)** - AXI4 read slave stub
- **[axi4_slave_wr_stub](axi4/axi4_slave_wr_stub.md)** - AXI4 write slave stub

---

### AXI4-Lite (Register Interface)

Simplified AXI4 for register access with single outstanding transaction support.

**[AXI4-Lite Module Documentation](axil4/README.md)**

#### Master Components
- **[axil4_master_rd](axil4/axil4_master_rd.md)** - AXI4-Lite read master for register access
- **[axil4_master_rd_cg](axil4/axil4_master_rd_cg.md)** - Clock-gated AXI4-Lite read master
- **[axil4_master_wr](axil4/axil4_master_wr.md)** - AXI4-Lite write master for register access
- **[axil4_master_wr_cg](axil4/axil4_master_wr_cg.md)** - Clock-gated AXI4-Lite write master

#### Slave Components
- **[axil4_slave_rd](axil4/axil4_slave_rd.md)** - AXI4-Lite read slave with register interface
- **[axil4_slave_rd_cg](axil4/axil4_slave_rd_cg.md)** - Clock-gated AXI4-Lite read slave
- **[axil4_slave_wr](axil4/axil4_slave_wr.md)** - AXI4-Lite write slave with register interface
- **[axil4_slave_wr_cg](axil4/axil4_slave_wr_cg.md)** - Clock-gated AXI4-Lite write slave

---

### AXI4-Stream (Streaming Interface)

High-throughput unidirectional streaming for data processing pipelines.

**[AXI4-Stream Module Documentation](axis4/README.md)**

#### Stream Components
- **[axis4_master](axis4/axis4_master.md)** - AXI4-Stream master for data streaming
- **[axis4_master_cg](axis4/axis4_master_cg.md)** - Clock-gated AXI4-Stream master
- **[axis4_slave](axis4/axis4_slave.md)** - AXI4-Stream slave for data reception
- **[axis4_slave_cg](axis4/axis4_slave_cg.md)** - Clock-gated AXI4-Stream slave

---

## AMBA 5 Protocol Implementations

AMBA 5 modules provide enhanced features for next-generation SoC designs, including atomic operations, extended QoS, memory tagging, and improved power management signaling.

### APB5 (Advanced Peripheral Bus - AMBA 5)

Enhanced APB with wake-up signaling, non-secure extension, and user signals.

**[APB5 Module Documentation](apb5/README.md)**

| Feature | APB4 | APB5 |
|---------|------|------|
| Protection | PPROT[2:0] | PPROT[2:0] + PNSE |
| Wake-up | Not supported | PWAKEUP signal |
| User Signals | Not supported | PAUSER, PWUSER, PRUSER, PBUSER |

#### Core Components
- **[apb5_master](apb5/apb5_master.md)** - APB5 master with command/response interface
- **[apb5_slave](apb5/apb5_slave.md)** - APB5 slave with buffered cmd/rsp interface
- **[apb5_slave_cdc](apb5/apb5_slave_cdc.md)** - APB5 slave with clock domain crossing
- **[apb5_monitor](apb5/apb5_monitor.md)** - APB5 transaction monitor

#### Clock-Gated Variants
- **[apb5_master_cg](apb5/apb5_master_cg.md)** - Clock-gated APB5 master
- **[apb5_slave_cg](apb5/apb5_slave_cg.md)** - Clock-gated APB5 slave
- **[apb5_slave_cdc_cg](apb5/apb5_slave_cdc_cg.md)** - Clock-gated CDC APB5 slave

#### Test Stubs
- **[apb5_master_stub](apb5/apb5_master_stub.md)** - APB5 master stub for testing
- **[apb5_slave_stub](apb5/apb5_slave_stub.md)** - APB5 slave stub for testing

---

### AXI5 (High-Performance Memory-Mapped - AMBA 5)

Enhanced AXI with atomic operations, memory tagging, and extended QoS.

**[AXI5 Module Documentation](axi5/README.md)**

| Feature | AXI4 | AXI5 |
|---------|------|------|
| Outstanding | Up to 16 | Up to 256 |
| Atomic Ops | Not supported | AtomicStore, AtomicLoad, AtomicSwap, AtomicCompare |
| Memory Tagging | Not supported | AWMEMATTR, ARMEMATTR |
| Data Poisoning | Not supported | RPOISON, WPOISON |

#### Master Components
- **[axi5_master_rd](axi5/axi5_master_rd.md)** - AXI5 read master with skid buffers
- **[axi5_master_rd_cg](axi5/axi5_master_rd_cg.md)** - Clock-gated AXI5 read master
- **[axi5_master_wr](axi5/axi5_master_wr.md)** - AXI5 write master with address/data coordination
- **[axi5_master_wr_cg](axi5/axi5_master_wr_cg.md)** - Clock-gated AXI5 write master

#### Slave Components
- **[axi5_slave_rd](axi5/axi5_slave_rd.md)** - AXI5 read slave with configurable response
- **[axi5_slave_rd_cg](axi5/axi5_slave_rd_cg.md)** - Clock-gated AXI5 read slave
- **[axi5_slave_wr](axi5/axi5_slave_wr.md)** - AXI5 write slave with response generation
- **[axi5_slave_wr_cg](axi5/axi5_slave_wr_cg.md)** - Clock-gated AXI5 write slave

#### Integrated Monitor Modules
- **[axi5_master_rd_mon](axi5/axi5_master_rd_mon.md)** - Read master with integrated monitor
- **[axi5_master_rd_mon_cg](axi5/axi5_master_rd_mon_cg.md)** - Clock-gated read master with monitor
- **[axi5_master_wr_mon](axi5/axi5_master_wr_mon.md)** - Write master with integrated monitor
- **[axi5_master_wr_mon_cg](axi5/axi5_master_wr_mon_cg.md)** - Clock-gated write master with monitor
- **[axi5_slave_rd_mon](axi5/axi5_slave_rd_mon.md)** - Read slave with integrated monitor
- **[axi5_slave_rd_mon_cg](axi5/axi5_slave_rd_mon_cg.md)** - Clock-gated read slave with monitor
- **[axi5_slave_wr_mon](axi5/axi5_slave_wr_mon.md)** - Write slave with integrated monitor
- **[axi5_slave_wr_mon_cg](axi5/axi5_slave_wr_mon_cg.md)** - Clock-gated write slave with monitor

---

### AXI5-Stream (Streaming Interface - AMBA 5)

Enhanced streaming with wake-up signaling and data poisoning support.

**[AXI5-Stream Module Documentation](axis5/README.md)**

| Feature | AXI4-Stream | AXI5-Stream |
|---------|-------------|-------------|
| Wake-up | Not supported | TWAKEUP signal |
| Data Poisoning | Not supported | TPOISON |

#### Stream Components
- **[axis5_master](axis5/axis5_master.md)** - AXI5-Stream master for data streaming
- **[axis5_master_cg](axis5/axis5_master_cg.md)** - Clock-gated AXI5-Stream master
- **[axis5_slave](axis5/axis5_slave.md)** - AXI5-Stream slave for data reception
- **[axis5_slave_cg](axis5/axis5_slave_cg.md)** - Clock-gated AXI5-Stream slave

---

### ACE (AXI Coherency Extensions)

AXI4 extended with coherent transaction types and snoop channels, for the `cache-ip` family (amber/jet caches, onyx CCU).

**[ACE Module Documentation](ace/README.md)**

#### Front-Side Movers
- **[axi4ace_master_rd](ace/axi4ace_master_rd.md)** - ACE read master with `ARSNOOP[3:0]` and auto-pulsed `RACK`
- **[axi4ace_master_wr](ace/axi4ace_master_wr.md)** - ACE write master with `AWSNOOP[2:0]` and auto-pulsed `WACK`
- **[axi4ace_slave_rd](ace/axi4ace_slave_rd.md)** - ACE read slave with `ARSNOOP[3:0]` pass-through
- **[axi4ace_slave_wr](ace/axi4ace_slave_wr.md)** - ACE write slave with `AWSNOOP[2:0]` pass-through

#### Snoop-Side Movers
- **[axi4ace_snoop_slave](ace/axi4ace_snoop_slave.md)** - Cache-side snoop responder transport: AC in, CR/CD out
- **[axi4ace_snoop_master](ace/axi4ace_snoop_master.md)** - CCU-side snoop initiator transport: AC out, CR/CD in

#### Monitor Wrappers
- All eight `axi4ace_*_monlite` wrappers are documented collectively in **[axi_monitor_lite_wrappers](monitor/axi_monitor_lite_wrappers.md)**

---

### CXS (Credited eXtensible Stream)

Credited point-to-point packet streaming for wide links (on-chip interconnect to a PCIe/CCIX/CXL controller). One family covers spec Issues A-D and CXS-Lite, selected by `CXS_ISSUE`.

**[CXS Module Documentation](cxs/README.md)**

- **[cxs_master](cxs/cxs_master.md)** - CXS transmitter: credit counter, link activation, check-signal generation
- **[cxs_master_cg](cxs/cxs_master_cg.md)** - Clock-gated transmitter (gates in link STOP)
- **[cxs_slave](cxs/cxs_slave.md)** - CXS receiver: the receive FIFO is the credit pool
- **[cxs_slave_cg](cxs/cxs_slave_cg.md)** - Clock-gated receiver (CXSACTIVEREQ wakes it)
- **cxs_master_monlite / cxs_slave_monlite** - the endpoints with the CXS lite Ocelus ([cxs_monitor_lite](monitor/cxs_monitor_lite.md))

---

### CHI (Coherent Hub Interface)

The link layer of Arm's coherent interconnect protocol (IHI 0050 Issue H, chapters B13 and B14): per-channel L-Credits, FLITPEND, one LINKACTIVE pair per direction, LCrdReturn and SACTIVE. A port is a pair of links; the Protocol layer lives on the FUB side.

**[CHI Module Documentation](chi/README.md)**

- **[chi_rnf_port](chi/chi_rnf_port.md)** - RN-F port: TX REQ/RSP/DAT, RX RSP/DAT/SNP, link prefix `m_chi_`
- **[chi_hnf_port](chi/chi_hnf_port.md)** - HN-F port facing one RN-F: TX RSP/DAT/SNP, RX REQ/RSP/DAT, link prefix `s_chi_`
- **chi_pkg / chi_tx_channel / chi_rx_channel / chi_link_tx / chi_link_rx** - the building blocks, documented on the [family page](chi/README.md)
- **chi_rnf_port_monlite / chi_hnf_port_monlite** - the ports with the CHI lite Ocelus ([chi_monitor_lite](monitor/chi_monitor_lite.md))

---

## Shared Infrastructure and Utilities

Infrastructure components used across all AMBA protocols.

### Generic AXI (GAXI) Components

**[GAXI Module Documentation](gaxi/README.md)**

- **[gaxi_fifo_sync](gaxi/gaxi_fifo_sync.md)** - Synchronous FIFO for GAXI interfaces
- **[gaxi_fifo_async](../rtl-cdc/gaxi_fifo_async.md)** - Asynchronous FIFO for clock domain crossing
- **[gaxi_skid_buffer](gaxi/gaxi_skid_buffer.md)** - Skid buffer for pipeline optimization
- **[gaxi_skid_buffer_async](../rtl-cdc/gaxi_skid_buffer_async.md)** - Asynchronous skid buffer

### Arbitration and Control

- **[arbiter_monbus_common](monitor/arbiter_monbus_common.md)** - Common arbitration logic for monitoring bus
- **[arbiter_rr_pwm_monbus](monitor/arbiter_rr_pwm_monbus.md)** - Round-robin PWM arbiter for monbus
- **[arbiter_wrr_pwm_monbus](monitor/arbiter_wrr_pwm_monbus.md)** - Weighted round-robin PWM arbiter
- **[monbus_arbiter](monitor/monbus_arbiter.md)** - Monitoring bus arbiter

### AXI Monitoring and Analysis

- **[axi_monitor_base](monitor/axi_monitor_base.md)** - Base AXI/AXIL transaction monitor (per-DMA)
- **[axi_monitor_reporter](monitor/axi_monitor_reporter.md)** - Thin dispatcher + 6 packet-type sub-blocks (error / timeout / compl / threshold / perf / debug) gated by ENABLE_*_LOGIC
- **[axi_monitor_timeout](monitor/axi_monitor_timeout.md)** - AXI timeout detection
- **[axi_monitor_timer](monitor/axi_monitor_timer.md)** - AXI timing analysis
- **[axi_monitor_trans_mgr](monitor/axi_monitor_trans_mgr.md)** - AXI transaction-table management (CAM-backed)
- **[monitor_trans_cam](monitor/monitor_trans_cam.md)** - Multi-port ID CAM with opaque payload (backs trans_mgr)
- **[axi_monitor_addr_check](monitor/axi_monitor_addr_check.md)** - Per-channel address-match watchpoints
- **[axi_monitor_lite](monitor/axi_monitor_lite.md)** - The AXI/AXIL transaction monitor at a fifth of the gates; behind every front-side `_monlite` wrapper
- **[axis_monitor_lite](monitor/axis_monitor_lite.md)** - The AXI4-Stream monitor in the lite discipline: packets, stalls, bubbles, TID/TDEST changes as Stream/Credit/Channel/Error/Timeout/Completion packets
- **[axi4ace_snoop_monitor_lite](monitor/axi4ace_snoop_monitor_lite.md)** - The ACE snoop-channel lite monitor: tracks snoops in AC-issue order because snoop channels have no ID; behind the two ACE snoop-side `_monlite` wrappers
- **axi4_intf_master_observer** - Standalone, protocol-agnostic interface observer (wraps any AXI4 master interface from outside; companion to the per-DMA `axi_monitor_*` family). Includes `axi_bus_meter` and `axi_perf_latency_hist` per port. Lives at `projects/components/utility-ip/misc/rtl/axi4_intf_master_observer.sv`; the `axi4_dma_observer` copy in `rtl/amba/shared/` was retired 2026-08-14.

### Monitor Bus Delivery + Bulk-Trace Compression

Path from in-flight monitor packets to host-visible memory + CPU IRQs.

- **[monbus_group (family)](monitor/monbus_group.md)** - Protocol-agnostic core + four protocol-permutation wrappers:
  - `monbus_axil4_axil4_group` (AXIL slave-read + AXIL master-write, replaces legacy `monbus_axil_group`)
  - `monbus_axil4_axi4_group` (AXIL slave-read + AXI4 burst master-write)
  - `monbus_axi4_axil4_group` (AXI4 burst slave-read + AXIL master-write)
  - `monbus_axi4_axi4_group` (burst on both sides)
- **[monbus_group_core_1wr](monitor/monbus_group_core_1wr.md)** - The core with ONE master-write port and no slave-read side: error-selected packets go to their own address window as raw records (never compressed), everything else to the trace window; `irq_out` pulses once per whole error record landed and `err_rec_count` counts them. Wrappers: [monbus_axil4_group_1wr](monitor/monbus_axil4_group_1wr.md) (AXIL single-beat master-write) and [monbus_axi4_group_1wr](monitor/monbus_axi4_group_1wr.md) (AXI4 burst master-write). Built from [monbus_burst_writer](monitor/monbus_burst_writer.md) (the core's writer, lifted out) x2, [monbus_wr_mux2](monitor/monbus_wr_mux2.md) (AW-ordered 2:1 write merge, errors first) and [monbus_record_expander](monitor/monbus_record_expander.md)
- **[monbus_compressor](monitor/monbus_compressor.md)** - Bulk-trace encoder, 2-stage pipeline, per-template `delta_ts`, bit-exact to Python golden (~2.6× ratio)
- **[monbus_cam](monitor/monbus_cam.md)** - 32-entry LRU CAM with per-entry 24b `last_ts` (backs the compressor)
- **[monbus_pkt_tally](monitor/monbus_pkt_tally.md)** - on-chip packet-type coverage histogram: SRAM count matrix keyed by `{protocol, pkt_type, event_code}`, 32-entry LRU write-combining cache in front (reuses `monbus_cam`), saturating counts, freeze/flush snapshot + first-event latch

### Memory / BRAM Slave (sdpram_slave family)

- **[sdpram_slave (family)](shared/sdpram_slave.md)** - Protocol-agnostic BRAM backend + four protocol-permutation wrappers (`sdpram_slave_axi4_axi4`, `sdpram_slave_axi4_axil`, `sdpram_slave_axil_axi4`, `sdpram_slave_axil_axil`). Canonical memory-dump-ring backend for the monbus group's master-write port.

### Address and Data Processing

- **[axi_gen_addr](shared/axi_gen_addr.md)** - AXI address generation utility
- **[axi_split_combi](shared/axi_split_combi.md)** - AXI combinational splitting logic
- **[axi_master_rd_splitter](shared/axi_master_rd_splitter.md)** - AXI read master splitter
- **[axi_master_wr_splitter](shared/axi_master_wr_splitter.md)** - AXI write master splitter
- **[axi4_wr_aggregator](shared/axi4_wr_aggregator.md)** - Poor man's write aggregator (adjacent lo/hi into one 2-beat write)
- **[axi4_rd_aggregator](shared/axi4_rd_aggregator.md)** - Poor man's read aggregator (adjacent lo/hi into one 2-beat read)
- **[axi4_aggregator_cmd](shared/axi4_aggregator_cmd.md)** - The aggregators' shared pairing core

### Clock and Reset Management

- **[amba_clock_gate_ctrl](shared/amba_clock_gate_ctrl.md)** - AMBA-specific clock gating controller
- **[Clock Domain Crossing](../rtl-cdc/cdc.md)** - Single reference for all CDC: decision guide, reset behavior, and every building block (`cdc_synchronizer`, `cdc_open_loop`, `cdc_2_phase_handshake`, `cdc_4_phase_handshake`, async FIFO pointers)

---

## Protocol Bridge and Shims

### AXI4 to APB Conversion
- **[axi4_to_apb4_convert](../../../projects/components/utility-ip/converters/docs/converter_mas/ch03_protocol_blocks/04_axi4_to_apb4.md)** - AXI4 to APB protocol converter
- **[axi4_to_apb4_shim](../../../projects/components/utility-ip/converters/docs/converter_mas/ch03_protocol_blocks/04_axi4_to_apb4.md)** - Lightweight AXI4 to APB shim

---

## Ocelus

Start with **[The Ocelus](monitor/monitor_system_architecture.md)** --
the architecture and what it can do: error/debug/perf packet production for
protocols *and* for custom blocks like arbiters, source-side filtering, the two
transports, and the three capture strategies (bulk trace, compressed trace,
on-chip counting).

---

## Package Definitions

### Documented packages
- **[ocelus_amba4_pkg](includes/monitor_amba4_pkg.md)** - AMBA4 monitor types and packet layout
- **[ocelus_amba5_pkg](includes/monitor_amba5_pkg.md)** - AMBA5 monitor types and packet layout
- **[ocelus_arbiter_pkg](includes/monitor_arbiter_pkg.md)** - Monitor-bus arbitration types
- **[monitor_package_spec](includes/monitor_package_spec.md)** - The package family, specified

### The other two packages are documented, just not under their own names

`ocelus_common_pkg` and `ocelus_pkg` have no same-named page and do not need
one -- [monitor_package_spec](includes/monitor_package_spec.md) IS their page:

- **`ocelus_common_pkg`** (165 importers, the workhorse) is the subject of
  that whole document -- the 128-bit record, the protocol and packet-type
  enums, the type aliases, the helper functions, the side-band timestamp.
- **`ocelus_pkg`** (30 importers) defines nothing of its own. It is a
  backward-compatibility shim that re-exports the four split packages, and it
  is covered by that page's *Backward Compatibility* section.

A second page per package would be a second copy of the same content, which is
how documentation rots. Measured 2026-08-31; do not re-raise this as a gap on
the strength of a filename search.

`apb4_pkg.sv`, `apb5_pkg.sv`, `axi_pkg.sv` and `bus_types.svh` were DELETED the
same day -- all four had zero importers (`apb4_pkg` was imported only by
`apb5_pkg`, and `bus_types.svh`, which `include`d two of them, was included by
nothing). They were a vestigial type library, not undocumented code.
(`monitor_network_pkg` never had RTL at all -- it was always a phantom.)

---

## Quick Reference

### Module Count by Protocol

| Protocol | AMBA 4 | AMBA 5 | Total |
|----------|--------|--------|-------|
| APB | 9 modules | 9 modules | 18 |
| AXI (Full) | 14 modules | 16 modules | 30 |
| AXI-Lite | 8 modules | - | 8 |
| AXI-Stream | 4 modules | 4 modules | 8 |
| GAXI Infrastructure | 5 modules | - | 5 |
| Shared Utilities | 15 modules | - | 15 |
| Protocol Bridges | 2 modules | - | 2 |

**Total: 86 AMBA modules**

### Performance Characteristics

| Protocol | Typical Frequency | Throughput | Use Case |
|----------|------------------|------------|----------|
| APB4/APB5 | 100-200 MHz | 400 MB/s - 1.6 GB/s | Control registers, low-speed peripherals |
| AXI4-Lite | 200-400 MHz | 800 MB/s - 3.2 GB/s | Register access, configuration |
| AXI4/AXI5 | 300-500 MHz | 9.6 GB/s - 32 GB/s | High-performance memory access |
| AXI4/5-Stream | 400-600 MHz | 12.8 GB/s - 76.8 GB/s | Data streaming, packet processing |

### AMBA 4 vs AMBA 5 Selection Guide

| Requirement | Recommendation |
|-------------|----------------|
| Proven, mature design | AMBA 4 |
| Atomic operations needed | AMBA 5 (AXI5) |
| Memory tagging (MTE) | AMBA 5 (AXI5) |
| Power management wake-up | AMBA 5 (APB5, AXI5-Stream) |
| TrustZone integration | AMBA 5 (APB5 PNSE) |
| Maximum compatibility | AMBA 4 |
| Next-generation features | AMBA 5 |

---

## Usage Guidelines

### Protocol Selection
- **APB4/APB5**: Simple register access, low area/power requirements
- **AXI4-Lite**: Standard register interface, moderate performance
- **AXI4/AXI5**: High-performance memory access, burst transactions
- **AXI4/5-Stream**: High-throughput data streaming, packet processing

### Clock Gating Benefits
- **Power Reduction**: 20-40% dynamic power savings
- **Conditional Operation**: Clock gating when interfaces are idle
- **Fine-Grained Control**: Per-channel clock gating available

### Design Integration

```systemverilog
// Example: Complete AXI5 system with monitoring
axi5_master_rd_mon #(.AXI_DATA_WIDTH(64)) u_rd_master (...);
axi5_master_wr_mon #(.AXI_DATA_WIDTH(64)) u_wr_master (...);
axi5_slave_rd      #(.AXI_DATA_WIDTH(64)) u_rd_slave  (...);
axi5_slave_wr      #(.AXI_DATA_WIDTH(64)) u_wr_slave  (...);
```

---

## References

- Protocol specifications (Arm IHI 0022 Issues H and L, IHI 0024, IHI 0051, Wishbone B4), the papers behind the shared infrastructure (latency-insensitive and elastic channels, CRC-32, async FIFOs, clock gating), textbook chapters, and related work for the monitor subsystem (an original design) are indexed in `rtl/amba/references/README.md`, with open-access PDFs archived beside it. Per-module pages carry the citations that apply to them.

## Navigation

- **[Back to RTL Documentation](../index.md)** - Return to main RTL documentation index
