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

# Document Information

## DDR2 / LPDDR2 Family Controller Micro-Architecture Specification

**Document Number:** DDR2-LPDDR2-MAS-001
**Version:** 0.11
**Status:** Draft - reconciled with rearchitected RTL
**Classification:** Open Source - MIT License

---

## Document Purpose

This Micro-Architecture Specification (MAS) is the implementation-level companion to the DDR2 / LPDDR2 Hardware Architecture Specification (HAS). Where the HAS answers "what is the architecture and why," this MAS answers "what is in the RTL and how does it work."

The MAS is the document RTL designers, verification engineers, and integrators consult when writing or reviewing SystemVerilog code, building testbenches, and stitching the controller into an SoC.

**Target Audience:**

- RTL designers implementing the FUBs described in this document
- Verification engineers writing per-FUB cocotb tests
- Integrators stitching the controller into an SoC
- Software engineers writing low-level memory configuration code (driver authors, bring-up engineers)

**Companion Documents:**

- DDR2/LPDDR2 Family Controller HAS (`../pumice_has/`) — high-level architecture and design rationale
- DDR2/LPDDR2 DFI BFM documentation (in `RTLDesignSherpa-DV`) — verification-side reference

---

## Document Scope

The MAS is the **micro-architecture** view: per-FUB inputs/outputs, internal state, FSM diagrams, datapath timing, register-level pipeline stages, and per-block timing budgets. It assumes the reader has read the HAS for context.

This document covers:

- Top-level integration wiring (`pumice_core`, `pumice_top`)
- Each FUB's interface signal list, internal storage, datapath flow, FSM, and timing budget
- AXI4 and DFI v2.1 wire-level protocol details specific to this controller
- APB programming interface and the full CSR register map
- Programming sequences (init, refresh, power-down, multi-rank, error handling)
- Build-time and runtime configuration reference

This document does **not** cover:

- Higher-level architectural rationale (see HAS)
- Verification plans or coverage models (see the YAML testplans in `dv/testplans/`)
- Floorplan or layout guidance (project-specific)
- Bit-level CSR definitions — the PeakRDL source `rtl/macro/pumice_csr.rdl` is the source of truth for CSR generation (generated collateral in `regs/generated/`)

---

## References

| Key | Document |
|-----|----------|
| AXI4 | Arm AMBA AXI and ACE Protocol Specification (ARM IHI 0022) |
| DDR2 | JEDEC JESD79-2, DDR2 SDRAM Specification |
| LPDDR2 | JEDEC JESD209-2F, Low Power Double Data Rate 2 (LPDDR2) |
| DFI | DDR PHY Interface (DFI) Specification, version 2.1.1 |
| pumice HAS | DDR2 / LPDDR2 Family Controller HAS (`../pumice_has/`) |
| common MAS | mem-ctrl common-ip MAS (`common-ip/docs/common_mas/`) -- per-block microarchitecture of the shared planes and FUBs |
| record store | `common-ip/docs/mc_record_store.md` -- the MC-043 record-store design note |
| aggregation CAM | `common-ip/docs/mc_agg_cam.md` -- the MC-044 aggregation CAM design note |
| CSR source | `rtl/macro/pumice_csr.rdl` -- the register map (PeakRDL source of truth) |

: References

---

## Abbreviations

| Abbreviation | Meaning |
|------------------------|------------------------------------------------------------|
| A10 | DRAM address bit 10: selects auto precharge on RD/WR and all banks on PRE |
| A7 | Artix-7, the Xilinx FPGA family on the Nexys A7 board |
| AGG | Aggregation: the MC-044 aggregation CAM and its CSR |
| ACT | Activate command: opens a row in a bank |
| AHB | ARM AMBA Advanced High-performance Bus |
| AMBA | ARM Advanced Microcontroller Bus Architecture (AXI, AHB, APB) |
| AP | Auto precharge: a column command that closes its row when done |
| APB | ARM AMBA Advanced Peripheral Bus |
| APD | Active power-down |
| AR / AW | AXI read-address / write-address channel |
| AXI / AXI4 / AXI5 | ARM AMBA Advanced eXtensible Interface (version 4 / 5) |
| AxLEN | AXI burst length field, AWLEN / ARLEN (beats = AxLEN + 1); not the DRAM burst length |
| AxQOS | AXI quality-of-service field, AWQOS / ARQOS |
| B / R / W | AXI write-response / read-data / write-data channel |
| BC4 | DDR3 burst chop 4 |
| BFM | Bus functional model: a testbench driver or monitor for one protocol |
| BL / BL4 / BL8 / BL16 | DRAM burst length (data beats per column command, set in MR0); not AxLEN |
| BMC | Bounded model check (formal verification to a fixed depth) |
| BRAM | FPGA block RAM |
| BUG / ISSUE / TASK | Tracker item prefixes: a defect, an open question, a work item |
| BW | Bandwidth |
| CA | Command/address bus (LPDDR2 and later, multiplexed) |
| CAM | Content-addressable memory: a store searched by key in one clock |
| CAS | Column address strobe; also shorthand for a column command |
| CBT | Command bus training (LPDDR4) |
| CDC | Clock domain crossing |
| CK | DRAM clock |
| CKE | Clock enable: gates power-down and self-refresh |
| CL | CAS latency: read command to first data |
| CPU | Central processing unit |
| CRC | Cyclic redundancy check |
| CS | Chip select |
| CSR | Control and status register |
| CWL | CAS write latency: write command to first data |
| DARP | Dynamic Access Refresh Parallelization (refresh scheduling scheme) |
| DBI | Data bus inversion |
| DDR / DDR2 / DDR3 / DDR4 / DDR5 | Double data rate SDRAM and its JEDEC generations |
| DFI | DDR PHY Interface: the controller-to-PHY protocol |
| DIMM | Dual in-line memory module |
| DLL | Delay-locked loop |
| DMA | Direct memory access |
| DPD | Deep power-down (LPDDR2) |
| DQ / DQS | DRAM data pins / data strobe |
| DRAM | Dynamic random-access memory |
| DV | Design verification |
| ECC | Error-correcting code |
| EMR / EMRS | Extended mode register / Extended Mode Register Set command |
| FF | Flip-flop |
| FGR | Fine-granularity refresh (DDR4) |
| FIFO | First-in, first-out queue |
| FPGA | Field-programmable gate array |
| FR-FCFS | First-ready, first-come first-served: ready row hits first, then oldest first |
| FSM | Finite state machine |
| FUB | Functional unit block: one leaf module of the controller |
| HAPPY | Hybrid Address-based Page Policy in DRAMs (retired predictor; see mc_page_policy) |
| HAS | Hardware Architecture Specification |
| ID | AXI transaction identifier |
| ILA | Xilinx Integrated Logic Analyzer |
| INCR / FIXED / WRAP | AXI burst types: incrementing / fixed-address / wrapping |
| IO | Input/output |
| IP | A reusable design block (intellectual property) |
| IRQ | Interrupt request |
| JEDEC | The standards body that publishes the DRAM specifications |
| JESD79 / JESD209 | JEDEC DDR (JESD79-x) and LPDDR (JESD209-x) standards |
| JTAG | IEEE 1149.1 test access port |
| KB / MB | Kilobytes / megabytes |
| LPDDR / LPDDR2 / LPDDR3 / LPDDR4 | Low-power DDR SDRAM and its JEDEC generations |
| LSB / MSB | Least / most significant bit |
| LUT | FPGA lookup table |
| MAS | Micro-Architecture Specification |
| MC | Memory controller; also the memory-controllers tracker prefix (MC-nnn) |
| MHz | Megahertz |
| MR / MRS | Mode register / Mode Register Set command |
| MRR / MRW | LPDDR mode register read / write |
| NOP | No operation command |
| OCD | Off-chip driver impedance calibration (DDR2) |
| ODT | On-die termination |
| OP | Mode-register operand field |
| PASR | Partial array self-refresh (LPDDR2) |
| PDE | Power-down entry |
| PDF | Portable Document Format |
| PHY | Physical layer: the I/O block that drives the DRAM pins |
| PMU | Performance monitoring unit |
| PRE / PREA | Precharge one bank / all banks |
| QoS | Quality of service |
| RAM / ROM / SRAM | Random-access / read-only / static random-access memory |
| RAS | Reliability, availability and serviceability; also DRAM row address strobe |
| RD / RDA | Read / read with auto precharge |
| RDL | SystemRDL, the register description language |
| REF / REFab / REFpb / REFPB | Refresh command; all-bank / per-bank refresh |
| RID | AXI read-data ID: the ID an R beat carries, matching its ARID |
| RL / WL | Read / write latency |
| RON | Output-driver on-resistance (set by ZQ calibration) |
| RLAST | AXI read last: marks the final beat of a read burst |
| RTL | Register-transfer level: the synthesizable SystemVerilog |
| SDRAM | Synchronous dynamic RAM |
| SKU | A named, shipped build configuration of a controller |
| SLVERR / DECERR | AXI slave-error / decode-error response |
| SoC | System on chip |
| SR / SRE / SRX | Self-refresh; self-refresh entry / exit |
| SV | SystemVerilog |
| TB | Testbench |
| tCCD | Column-to-column command delay |
| tDQSCK / tDQSQ | DQS output access time from CK / DQS-to-DQ skew |
| tFAW | Four-activate window |
| tINIT | Initialization wait time |
| tMRD | Mode-register-set command cycle time |
| tMRR | Mode-register-read command period |
| tRAS | Activate-to-precharge minimum |
| tRC | Activate-to-activate, same bank |
| tRCD | Activate-to-column delay |
| tREFI | Average refresh interval |
| tREFIpb | Per-bank refresh interval (LPDDR2 REFpb) |
| tRFC | Refresh cycle time |
| tRP | Precharge period (precharge to activate) |
| tRRD | Activate-to-activate, different banks |
| tRTP | Read-to-precharge delay |
| tRTW | Read-to-write turnaround |
| tWR | Write recovery time |
| tWTR | Write-to-read turnaround |
| tZQCS | Short ZQ calibration time |
| UART | Universal asynchronous receiver-transmitter |
| WNS | Worst negative slack: the timing margin of the worst path |
| WR / WRA | Write / write with auto precharge |
| XOR | Exclusive OR |
| ZQ / ZQCS / ZQCL | Output-driver impedance calibration; short / long calibration command |

: Abbreviations

---

## Revision History

| Version | Date       | Author       | Notes                                                            |
|---------|------------|--------------|------------------------------------------------------------------|
| 0.1     | 2026-06-14 | RTL Design Sherpa | Initial skeleton — chapter outline, FUB list, port list scaffold |
| 0.2     | 2026-07-07 | RTL Design Sherpa | Narrow-device (x16) support: `DRAM_DEVICE_WIDTH` param; burst-length scaling to device-word units (§15); `addr_mapper` column granularity = device word via `BYTE_OFFSET_WIDTH` (§3); `DFI_PHASE` CSR (rd_phase/wr_phase). Fixes the on-silicon DDR2 read failure (Nexys A7 x16). |
| 0.3     | 2026-07-07 | RTL Design Sherpa | §20 mode_register: document burst length as a fixed-per-instance init constant, decoded (not hardcoded) so the same RTL retargets DDR2 BL4 / DDR3-DDR4 BL8; BC4/burst-chop declared out of scope (always issue full BL). |
| 0.4     | 2026-07-12 | RTL Design Sherpa | Full reconciliation with the rearchitected RTL. ch02 block chapters rewritten to the live FUBs: retired txn_queue/bank_machine/xbank_timers/cmd_encoder/odt_ctrl/standalone page_predictor -> CAMs / FSM-free bank_timer / global_timers / dfi_cmd_formatter / arbiter inline open-page. `addr_mapper` = single `ADDR_MAP.bank_lsb` knob (scheme mux retired). LPDDR2 fully functional (bit-exact JESD209-2F CA + JEDEC MR init). `pumice_top_geared` host-width gearing. CSR map reconciled to the RDL. All block diagrams regenerated. |
| 0.5     | 2026-09-xx | RTL Design Sherpa | (No revision-history row was recorded when v0.5 was cut; its content is whatever the 2026-07-22 build captured. Noted rather than reconstructed.) |
| 0.6     | 2026-09-26 | RTL Design Sherpa | Paging modes 6/7 (`rbl_static`/`rbl_dyn`) RETIRED and the `pumice_rbl_table` FUB removed — measured on silicon on a workload built to suit them, the mechanism worked (thrash 100% -> 57.8%) and still lost: mode 6 -26% bandwidth, mode 7 bit-identical to plain open page. `PAGE_RBL_CFG` @ 0x07C left a documented HOLE, not reused. Newly documented: the bank timers' advisory lookahead (`safe_*_la_o`), the arbiter's in-flight shadow and FINAL-STAGE timing authority, and the TASK-006 stall counters + `REF_STATS_REF_BUSY`, none of which appeared in any prior revision. |
| 0.7     | 2026-09-26 | RTL Design Sherpa | **Page-policy characterization; the default change is RECOMMENDED but BLOCKED (BUG-003).** Mode 3 (`fixed_open`) with `tr_init = 2` measured strictly dominant over open page on the board at txn_scale=1000: +41.2% `col_major_interleaved_bl4`, +8.6..11.6% `col_major`, exactly flat on `incremental`/`row_major`, no scenario regressing, zero integrity failures. The RDL resets were changed to mode 3 / TR=2 and REVERTED the same day: the component gate caught a read-return-ring assertion ("DFI return beat with NO ticket in flight") at `rd_gap >= 8`, proven by controlled A/B to be caused by the new reset -- a short timeout fires inside a read's DFI return latency and precharges under an in-flight read (BUG-003, P1). The mechanism finding stands regardless: auto-precharge costs 4.9x the activations and 2x the read latency on identical traffic (160,006 vs 32,400 ACT) because it is uncancellable, whereas a background precharge gated on bank idle is implicitly cancellable. Mode 4 (`adapt_time`) documented as SUBSUMED by mode 3 -- its TR decays to `tr_min` and it equals `fixed_open(tr_min)` exactly at three different floors -- and `policy_scope=0`'s "per-bank TR" documented as a fiction (`r_mc` is one global counter). Mode 5 (`adapt_access`) documented as unproven and mis-plumbed. Two CSR traps now documented: `tr_init = 0` DISABLES the timeout, and `PAGE_ADAPT_CFG.check_interval = 0` gates the entire mode-4 adjustment off -- which is why mode 4 measured inert on every campaign before this one. |
| 0.8     | 2026-10-08 | RTL Design Sherpa | LPDDR2 calibration and training plane documented from committed RTL. New ch02 block pages: `pumice_training_plane` macro, `pumice_zq_ctrl` (periodic ZQCS/ZQCL as MRW-to-MR10 maintenance), `pumice_lp_cal` (one-shot MRR MR32/MR40 DQ-cal sequencer). ch04 contract rows: cmd-FIFO MRR flag (`{mrr, ap, col, row, bank, rank, op}`), formatter MRR CA word (JESD209-2F §5.12, CA3r=H), rd_aligner cal-capture sideband, `trn_cmd` arbiter priority (init > refresh > trn > demand, all-banks-idle grant, `cal_busy` folded into `w_out_safe` per the BUG-003 fire==valid discipline), and the seven `CAL_*` CSRs (0x0A0–0x0F0) transcribed from the RDL. |
| 0.10 | 2026-10-20 | RTL Design Sherpa | Block diagrams redrawn to the repo element key (v3): class fills, double-bordered registered blocks, green return paths and a generated key under each figure. No technical content changed. |
| 0.11 | 2026-10-20 | RTL Design Sherpa | Section (h2) headings now open a new page, the pipeline default. No technical content changed. Updated 2026-12-05 at the same revision: the scheduler page (chapter 2) gains pumice's FR-FCFS build table, and its stale watermark and selection statements are corrected. The front matter gains a list of abbreviations. Every RTL line citation is checked against the current tree; the read command CAM and read data path pages are rewritten to the return-ring design, the scheduler, transaction-queue and macro pages describe the per-entry schedulable vectors in place of the retired lookup ports, and the plane tree shows all seven planes. |
