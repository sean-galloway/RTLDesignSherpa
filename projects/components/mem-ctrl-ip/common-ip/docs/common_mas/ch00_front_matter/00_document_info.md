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

| Field | Value |
|---|---|
| Document | mem-ctrl-ip Common IP — Micro-Architecture Specification |
| Version | 0.76 |
| Date | 2026-12-20 |
| Status | Partner-review draft, land-and-review with the common_has v0.1 book |
| Owner | mem-ctrl-ip family (common-ip/docs/) |
| Scope | One chapter per common block: package, eight planes, the record store, and the shared FUBs inside their owning plane's chapter |

## Revision history

| Version | Date | Change |
|---|---|---|
| 0.1 | 2026-10-10 | First edition, written against the Phase-2 extraction as landed: `mc_common_pkg`, eight planes (`mc_axi4_plane`, `mc_storage_plane`, `mc_scheduler_plane`, `mc_training_plane`, `mc_ras_plane`, `mc_dfi_2p1_plane`, `mc_dfi_3p1_plane`, `mc_dfi_4p0_plane`), and seventeen shared FUBs. Skeleton blocks (`mc_ras_plane`, `mc_training_plane` shell, per-generation DFI deltas) are documented honestly thin. |
| 0.2 | 2026-10-20 | Block diagrams redrawn to the repo element key (v3): class fills, double-bordered registered blocks, green return paths and a generated key under each figure. No technical content changed. |
| 0.3 | 2026-10-20 | Section (h2) headings now open a new page, the pipeline default. No technical content changed. |
| 0.75 | 2026-11-29 | Revision set by the Micro Architect. Brings the book to the RTL as of 2026-11-29. Read latency (granite TASK-003): fast read release, the return-ring head bypass, and the store and DFI fall-throughs. Bank-pick direction ownership. Ocelus observability (granite TASK-008). Narrow AXI bursts through `mc_axi4_narrow_pack` (granite TASK-007). The pick cores renamed to `mc_cmd_arb_frfcfs` and `mc_cmd_arb_bank`. The DUAL_ISSUE row lane as one block, `mc_row_lane`, for both cores (pumice TASK-047, memory-controllers MC-028), drawn in the scheduler-plane and DFI 2.1 figures with a lane off / on slot waveform (MC-029). The title page and page footers now carry the revision (they had said 0.1 since the first edition). Updated 2026-12-05 at the same revision: Chapter 4 brought to the FR-FCFS pick core as of fr38. The parameter table lists the FR-FCFS options, and a new section 8.2 describes each (MC-031, MC-032, MC-033 cut 1, BUG-006, BUG-007, MC-035, ISSUE-012 `PRE_HOLD_HIT`). Section 8's fire-stage hold now lists the five held cases. The front matter gains a list of abbreviations, and the Micro Architect is named as such. Every RTL line citation in chapters 1-7 and 11 is checked against the current tree, the parameter and port tables of chapters 2-4 and 7 are brought to the RTL, and statements the RTL no longer supports are corrected. Updated 2026-12-17 at the same revision: the book is brought to the RTL of that date. New chapter 12, the record store (`mc_axi4_rec_plane`; memory-controllers MC-043, MC-044, MC-048, MC-049), and `mc_rec_pkg` in chapter 1. Chapter 3 says which product builds which store and gains the per-bank FIFO store, `mc_bank_queue` and the entry store. Chapter 4 gains the streak cap and record lock, ISSUE-018, ISSUE-020, BUG-009, BUG-011, BUG-013 and BUG-014. Chapter 5 gains `mc_xddr3_training_plane`, chapter 7 the `mc_dfi_cdc` depth rules by product, chapter 10 the DDR3 init, mode-register and refresh blocks and `RESTART_QUIESCE`, and chapter 11 `mc_perf_counters` (MC-042). Same day, to c0d1128fd: chapter 4 states the BANK_PICK maintenance grant without `maint_busy_i` (BUG-015) and the demand gate on `init_done` (BUG-016), and chapter 5 gains the training plane's port ownership and its redrawn figure. |
| 0.76 | 2026-12-20 | Brought to the RTL of 2026-12-20 after the Micro Architect reverted granite from the record store (MC-045, 2026-12-15) to `mc_axi4_plane` + the per-bank FIFO store on 2026-12-18 (959490acf), added the close-page sibling hold on granite on 2026-12-19 (e6eec497f, `GRANITE_AP_SIBLING_HOLD`), and ruled on 2026-12-20 that gabbro stays on the FIFO store (MC-046 not taken). Chapter 2: granite builds the plane again, with gabbro's knob values. Chapter 3: the store-by-product table, the per-bank FIFO store and the entry store name granite as a builder, with granite's parameter values and line citations; the open question on stale RTL headers restated. Chapter 4: the pick-core table and the parameter rows (`DIR_OWNS_ROWS`, `DIR_HOLD_IDLE`, `BANK_AP_*`, `BANK_ROW_FIRE_STALE`, `HAS_STREAK_CAP`, `HEAD_EXACT`, `CAM_LOOKUP`, `DIR_ADAPT`, `REC_LOCK`, `DEMAND_PIPE`, the streak-cap ports) say which controller builds each now; granite has no `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE` or `SCHED_FAIR_CFG` since the revert. Chapter 11: granite's `AW_RAGGED`, `STORE_FULL` and `RING_FULL` taps are the `mc_axi4_plane` / FIFO-store ones, and its `mc_perf_counters` settings are `HEAD_LAG 1`, `R_PER_ID 0`. Chapter 12: pumice is the only controller that builds the record store. Granite line citations in chapters 1, 2, 5, 6, 7, 10 and 11 re-checked against the current `granite_core.sv`. MC-045 is kept as dated history. |

## Chapter conventions

- RTL citations use `path:line` against `common-ip/rtl/` unless noted.
- Provenance citations use the rock books (`pumice_mas`, `scoria_mas`,
  `andesite_mas`) and the rock bug/issue records (pumice BUG-021, scoria
  BUG-001/002, ISSUE-002, and the campaign ledger).
- Parameter/knob detail lives in the knobs inventories
  (`mc_*_knobs.md` beside this book) and is summarized, not duplicated.
- The evidentiary rule (index "Read this first") applies to every chapter.

## Abbreviations

| Abbreviation | Meaning |
|------------------------|------------------------------------------------------------|
| A10 | DRAM address bit 10: selects auto precharge on RD/WR and all banks on PRE |
| A7 | Artix-7, the Xilinx FPGA family on the Nexys A7 board |
| ACT | Activate command: opens a row in a bank |
| AHB | ARM AMBA Advanced High-performance Bus |
| AMBA | ARM Advanced Microcontroller Bus Architecture (AXI, AHB, APB) |
| AP | Auto precharge: a column command that closes its row when done |
| APB | ARM AMBA Advanced Peripheral Bus |
| AR / AW | AXI read-address / write-address channel |
| AXI / AXI4 / AXI5 | ARM AMBA Advanced eXtensible Interface (version 4 / 5) |
| AxLEN | AXI burst length field, AWLEN / ARLEN (beats = AxLEN + 1); not the DRAM burst length |
| B / R / W | AXI write-response / read-data / write-data channel |
| BC4 | DDR3 burst chop 4 |
| BL / BL4 / BL8 / BL16 | DRAM burst length (data beats per column command, set in MR0); not AxLEN |
| BRAM | FPGA block RAM |
| BUG / ISSUE / TASK | Tracker item prefixes: a defect, an open question, a work item |
| CA | Command/address bus (LPDDR2 and later, multiplexed) |
| CAM | Content-addressable memory: a store searched by key in one clock |
| CAS | Column address strobe; also shorthand for a column command |
| CDC | Clock domain crossing |
| CKE | Clock enable: gates power-down and self-refresh |
| CL | CAS latency: read command to first data |
| CPU | Central processing unit |
| CRC | Cyclic redundancy check |
| CS | Chip select |
| CSR | Control and status register |
| CWL | CAS write latency: write command to first data |
| DBI | Data bus inversion |
| DDR / DDR2 / DDR3 / DDR4 / DDR5 | Double data rate SDRAM and its JEDEC generations |
| DFI | DDR PHY Interface: the controller-to-PHY protocol |
| DLL | Delay-locked loop |
| DQ / DQS | DRAM data pins / data strobe |
| DRAM | Dynamic random-access memory |
| ECC | Error-correcting code |
| EMR / EMRS | Extended mode register / Extended Mode Register Set command |
| FIFO | First-in, first-out queue |
| FPGA | Field-programmable gate array |
| FR-FCFS | First-ready, first-come first-served: ready row hits first, then oldest first |
| FSM | Finite state machine |
| FUB | Functional unit block: one leaf module of the controller |
| HAS | Hardware Architecture Specification |
| ID | AXI transaction identifier |
| INCR / FIXED / WRAP | AXI burst types: incrementing, fixed-address, wrapping |
| IP | A reusable design block (intellectual property) |
| JEDEC | The standards body that publishes the DRAM specifications |
| JESD79 / JESD209 | JEDEC DDR (JESD79-x) and LPDDR (JESD209-x) standards |
| KB / MB | Kilobytes / megabytes |
| LPDDR / LPDDR2 / LPDDR3 / LPDDR4 | Low-power DDR SDRAM and its JEDEC generations |
| LRM | Language reference manual (IEEE 1800 SystemVerilog) |
| LSB / MSB | Least / most significant bit |
| LUT | Look-up table: the FPGA logic cell |
| LUTRAM | FPGA distributed RAM built from LUTs |
| MAS | Micro-Architecture Specification |
| MC | Memory controller; also the memory-controllers tracker prefix (MC-nnn) |
| MHz | Megahertz |
| MPC | Multi-purpose command (LPDDR4) |
| MR / MRS | Mode register / Mode Register Set command |
| MRR / MRW | LPDDR mode register read / write |
| OCD | Off-chip driver impedance calibration (DDR2) |
| ODT | On-die termination |
| OP | Mode-register operand field |
| PDF | Portable Document Format |
| PHY | Physical layer: the I/O block that drives the DRAM pins |
| PRE / PREA | Precharge one bank / all banks |
| QoS | Quality of service (AXI AxQOS) |
| RAM / ROM / SRAM | Random-access / read-only / static random-access memory |
| RAS | Reliability, availability and serviceability; also DRAM row address strobe |
| RD / RDA | Read / read with auto precharge |
| REF / REFab / REFpb / REFPB | Refresh command; all-bank / per-bank refresh |
| RID | AXI read-data ID: the ID an R beat carries, matching its ARID |
| RL / WL | Read / write latency |
| RLAST / WLAST | AXI last-beat flag on the read / write data channel |
| RTL | Register-transfer level: the synthesizable SystemVerilog |
| SDRAM | Synchronous dynamic RAM |
| SKU | Stock-keeping unit: here, a fixed build configuration |
| SLVERR / DECERR | AXI slave-error / decode-error response |
| tCCD | Column-to-column command delay |
| TCR | Temperature-compensated refresh |
| tDLLK | DLL lock time |
| tFAW | Four-activate window |
| tINIT | Initialization wait time |
| tMRD | Mode-register-set command cycle time |
| tRAS | Activate-to-precharge minimum |
| tRC | Activate-to-activate, same bank |
| tRCD | Activate-to-column delay |
| tREFI | Average refresh interval |
| tRFC | Refresh cycle time |
| tRP | Precharge period (precharge to activate) |
| tRRD | Activate-to-activate, different banks |
| tRTP | Read-to-precharge delay |
| tRTW | Read-to-write turnaround |
| tWLDQSEN / tWLMRD / tWLO / tWLOE | DDR3 write-leveling timings: DQS enable, MRS to first DQS, output delay, output error delay |
| tWR | Write recovery time |
| tWTR | Write-to-read turnaround |
| tXPR | Exit reset (CKE high) to first valid command |
| tZQCS | Short ZQ calibration time |
| tZQinit | ZQ initial calibration time |
| WNS / WHS | Worst negative slack / worst hold slack (timing closure) |
| WR / WRA | Write / write with auto precharge |
| XDC | Xilinx design constraints file |
| XOR | Exclusive OR |
| ZQ / ZQCS / ZQCL | Output-driver impedance calibration; short / long calibration command |

: Abbreviations
