# Document Information

This is the operator / developer guide for the Nexys A7 **DDR2/LPDDR2
Characterization** project (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization`). It
explains what the project characterizes, how the harness works, how to build /
simulate / program / run it, how the harness CSR is configured, and what the
board measured (Chapter 8, added at v0.95).

The memory controllers under test — **granite** and **pumice**, with LiteDRAM
as the yardstick — are separate IP
(`projects/components/mem-ctrl-ip/product-ip/granite-ddr2-lpddr2`,
`projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2`). This guide
treats each as a **black box** driven by the characterization harness; it does
not document the controllers' internals.

---

## References

| Source | Title |
|--------|-------|
| RTL Design Sherpa | `build-perf/host/ADDRESS_MAP.md` (bridge + CSR map) |
| RTL Design Sherpa | `build-perf/bin/README_a7ddrphy.md` (PHY regen) |
| RTL Design Sherpa | `flows-litedram-uart/HARNESS_PLAN.md` (baseline flow) |
| RTL Design Sherpa | `bin/TBClasses/harness/` (shared UART-char collateral) |
| RTL Design Sherpa | `docs/DDR2_BANDWIDTH_MEASUREMENT.md` (what "bandwidth" means here) |
| RTL Design Sherpa | `build-perf/reports/` (the raw records behind Chapter 8) |
| Micron | `MT47H64M16HR-25E` DDR2 SDRAM datasheet |
| ARM | AMBA AXI4 / AXI4-Lite / APB Protocol Specifications |

: Reference documents

---

## Terminology

**DFI**

DDR PHY Interface. The command/data protocol between the memory controller and
the PHY. Here pumice emits a phase-packed flat DFI v2.1 bus.

**a7ddrphy**

LiteDRAM's Artix-7 DDR2 PHY (4:1 serdes, 800 Mbps). Uses Xilinx
OSERDESE2/ISERDESE2/IDELAYE2 and therefore does **not** simulate in Verilator.

**GEAR / DFI_RATE**

The DFI phase count. `GEAR_RATIO = log2(DFI_RATE)`. Must match between the RTL
build and the sim model or reads corrupt.

**Engine**

A master-side AXI4 traffic generator: the write engine emits an LFSR data
pattern; the read engine re-reads and CRC-checks it.

**Leveling**

Firmware-driven a7ddrphy read/write training over the PHY-CSR passthrough
window; there is no hardware leveling FSM.

---

## Revision History

| Version | Date | Notes |
|---------|------|-------|
| 0.90 | 2026-07-18 | Initial project guide |
| 0.96 | 2026-10-20 | Block diagrams redrawn to the repo element key (v3): class fills, double-bordered registered blocks, green return paths and a generated key under each figure. No technical content changed. |
| 0.97 | 2026-10-20 | Section (h2) headings now open a new page, the pipeline default. No technical content changed. |
| 0.98 | 2026-11-29 | Chapter 8 opens with the current board comparison of LiteDRAM, granite and pumice: every profile at 75 MHz (granite and LiteDRAM also at 100), with controller-only LUT / LUTRAM / FF / block RAM. Section 8.4 records pumice BUG-014's root cause and fix. Chapter 1 lists the granite flow. The title page carries the revision. |
| 0.99 | 2026-11-30 | Chapter 8's comparison carries pumice re-measured with the 16-entry pool and `TIMINGS_RP_AP` (memory-controllers MC-031): four threads 212 / 237 MB/s (was 147 / 185), the mixed window 530 / 280, controller 13,467 LUT. Updated 2026-12-05 at the same revision: pumice fr38 at `--txn-scale 4000` (four threads 289 / 289; the 11-30 212 / 237 was the smaller run, not the controller), the mixed window 282 / 440, controller 13,300 LUT; every reader of a multi-reader cell checked (memory-controllers ISSUE-013), and section 3's per-reader note updated to match. |

: Revision history
