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

## About this book

This is the Micro-Architecture Specification (MAS) for **granite**, the
DDR2 / LPDDR2 memory controller of the perf-efficient line. It lists every
block granite builds, the parameter values and register settings granite
gives each one, the sub-blocks inside each block, and the registers that
drive them. A reader should be able to answer "what is in this block, and
how is it set in granite?" from this book alone.

The internals of a shared block (how a bank queue keeps its slots, how the
pick core arbitrates) belong to the common MAS
([common_mas](../../../common-ip/docs/common_mas/common_mas_index.md)),
because every controller of the family builds the same RTL. Where this book
needs those internals, it points at the common MAS section by name.

| Item | Value |
|---|---|
| Controller | granite |
| Flavor | perf-efficient (high performance at modest area) |
| DRAM | DDR2, LPDDR2 (`memtype_i`) |
| Board | Nexys A7 (DDR2), 75 MHz and 100 MHz builds |
| RTL | `perf-efficient-ip/granite-ddr2-lpddr2/` and `common-ip/rtl/` |
| Documented tree | commit acdf31cdd (2026-12-24) with the memory-controllers MC-058 change set applied (2026-12-25) |
| File name | `MAS_ddr2-perf-efficient-granite_v<rev>.pdf` |

: Table 2.1: Document summary

## Revision history

| Revision | Date | Description |
|---|---|---|
| 0.1 | 2026-12-24 | First edition, written at the Micro Architect's request that every controller have a MAS covering all of its sub-blocks (memory-controllers MC-057). Documents granite at commit acdf31cdd: the per-bank FIFO store, the BANK_PICK scheduler, the close-page sibling hold, the generic-reset direction register. Updated 2026-12-25, same revision, to the documented tree with MC-058 applied: the store's pool age is on (`HAS_AGE` 1), held in and read from the bank FIFOs (`gaxi_age_fifo_sync`) with one youngest register and, from 2026-12-26, a registered retirement strobe, `SCHED_POLICY.age_thresh` resets to 4, the row lane and the precharge courtesy ignore the age (`LANE_AGED` 0, `PRE_COURTESY_AGED` 0); every citation, the area tables and the block diagrams follow it. |

: Table 2.2: Revision history

## Chapter conventions

- The documented tree is commit acdf31cdd with the memory-controllers
  MC-058 change set applied (the pool age; listed in the MC-058 tracker
  item). Until that change set is committed, line numbers in files it
  touches differ from those at acdf31cdd.
- Every claim is read from the RTL of the documented tree and cited as
  `file:line`, with paths relative to `projects/components/mem-ctrl-ip/`;
  from a measured result, cited to its tracker item or results file; or
  marked as an open question.
- Where an RTL comment and the RTL disagree, the book follows the RTL and
  says so.
- "Built in granite" means built in the default configuration that the
  board SKU synthesizes. Options granite can select but does not build by
  default are described as alternative builds.
- Tracker items are named by area and ID: memory-controllers MC-nnn,
  granite TASK-nnn. They live under
  `vault/tracking/projects/components/mem-ctrl-ip/`.

## References

| Key | Document |
|---|---|
| common_mas | mem-ctrl-ip Common IP Micro-Architecture Specification, `common-ip/docs/common_mas/` (0.76) |
| common_has | mem-ctrl-ip Common IP Hardware Architecture Specification, `common-ip/docs/common_has/` |
| pumice_mas | DDR2 / LPDDR2 research controller (pumice) MAS, `research-ip/pumice-ddr2-lpddr2/docs/pumice_mas/` |
| JESD79-2 | JEDEC DDR2 SDRAM Specification |
| JESD209-2 | JEDEC Low Power Double Data Rate 2 (LPDDR2) Specification |
| DFI 2.1 | DDR PHY Interface Specification, version 2.1 |
| AXI4 | ARM AMBA AXI and ACE Protocol Specification (IHI 0022) |
| char_guide | DDR2 Characterization Guide, `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/docs/` |
| comparison | LiteDRAM, granite and pumice comparison, `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/docs/LiteDRAM_granite_pumice_Comparison_2026-12-22.pdf` |

: Table 2.3: References

## Abbreviations

| Abbreviation | Meaning |
|---|---|
| A/B | Comparison of two builds or settings on the same workload |
| A10 | DRAM address bit 10: selects auto precharge on RD/WR and all banks on PRE |
| A7 | Artix-7, the Xilinx FPGA family on the Nexys A7 board |
| ACT | Activate command: opens a row in a bank |
| AHB | ARM AMBA Advanced High-performance Bus |
| AL | Additive latency (DDR2) |
| AMBA | ARM Advanced Microcontroller Bus Architecture (AXI, AHB, APB) |
| AP | Auto precharge: a column command that closes its row when done |
| APB | ARM AMBA Advanced Peripheral Bus |
| AR / AW | AXI read-address / write-address channel |
| AXI / AXI4 / AXI5 | ARM AMBA Advanced eXtensible Interface (version 4 / 5) |
| AXI4-Lite | The single-beat, register-access subset of AXI4 |
| AxLEN | AXI burst length field, AWLEN / ARLEN (beats = AxLEN + 1); not the DRAM burst length |
| AxSIZE | AXI transfer size field, AWSIZE / ARSIZE (bytes per beat = 2^AxSIZE) |
| B / R / W | AXI write-response / read-data / write-data channel |
| BANK_PICK | The per-bank pick core (`mc_cmd_arb_bank`): one candidate per bank and direction |
| BC4 | DDR3 burst chop 4 |
| BG | Bank group (DDR4 and later; none in granite) |
| BL / BL4 / BL8 / BL16 | DRAM burst length (data beats per column command, set in MR0); not AxLEN |
| BRAM | FPGA block RAM |
| BUFG | Xilinx global clock buffer |
| BUG / ISSUE / TASK | Tracker item prefixes: a defect, an open question, a work item |
| BUSER / RUSER | AXI user sideband on the B / R channel |
| CA | Command/address bus (LPDDR2 and later, multiplexed) |
| CAM | Content-addressable memory: a store searched by key in one clock |
| CAS | Column address strobe; also shorthand for a column command |
| CDC | Clock domain crossing |
| CKE | Clock enable: gates power-down and self-refresh |
| CL | CAS latency: read command to first data |
| CPU | Central processing unit |
| cpuif | PeakRDL CPU interface: the request / acknowledge port of a generated register block |
| CRC | Cyclic redundancy check |
| CS | Chip select |
| CSR | Control and status register |
| CWL | CAS write latency: write command to first data |
| DBI | Data bus inversion |
| DDR / DDR2 / DDR3 / DDR4 / DDR5 | Double data rate SDRAM and its JEDEC generations |
| DFI | DDR PHY Interface: the controller-to-PHY protocol |
| DLL | Delay-locked loop |
| DM | Data mask: per-byte write mask on the DRAM pins |
| DPD | Deep power-down (LPDDR2) |
| DQ / DQS | DRAM data pins / data strobe |
| DRAM | Dynamic random-access memory |
| DV | Design verification |
| ECC | Error-correcting code |
| EMR / EMRS | Extended mode register / Extended Mode Register Set command |
| FF | Flip-flop |
| FIFO | First-in, first-out queue |
| FPGA | Field-programmable gate array |
| FR-FCFS | First-ready, first-come first-served: ready row hits first, then oldest first |
| FSM | Finite state machine |
| FUB | Functional unit block: one leaf module of the controller |
| HAS | Hardware Architecture Specification |
| ID | AXI transaction identifier |
| IDELAYCTRL | Xilinx input-delay calibration block |
| INCR / FIXED / WRAP | AXI burst types: incrementing, fixed-address, wrapping |
| IP | A reusable design block (intellectual property) |
| IRQ | Interrupt request |
| JEDEC | The standards body that publishes the DRAM specifications |
| JESD79 / JESD209 | JEDEC DDR (JESD79-x) and LPDDR (JESD209-x) standards |
| KB / MB | Kilobytes / megabytes |
| LA | Lookahead: how many cycles ahead a timer reports readiness |
| LPDDR / LPDDR2 / LPDDR3 / LPDDR4 | Low-power DDR SDRAM and its JEDEC generations |
| LRM | Language reference manual (IEEE 1800 SystemVerilog) |
| LSB / MSB | Least / most significant bit |
| LUT | Look-up table: the FPGA logic cell |
| LUTRAM | FPGA distributed RAM built from LUTs |
| MA | Mode-register address (LPDDR2 MRW / MRR) |
| MAS | Micro-Architecture Specification |
| MC | Memory controller; also the memory-controllers tracker prefix (MC-nnn) |
| MHz | Megahertz |
| MMCM | Xilinx mixed-mode clock manager |
| MPC | Multi-purpose command (LPDDR4) |
| MR / MRS | Mode register / Mode Register Set command |
| MRR / MRW | LPDDR mode register read / write |
| MT/s | Mega-transfers per second |
| OCD | Off-chip driver impedance calibration (DDR2) |
| ODT | On-die termination |
| OKAY | AXI normal-success response |
| OP | Mode-register operand field |
| PASR | Partial-array self refresh (LPDDR2) |
| PDF | Portable Document Format |
| PeakRDL | The SystemRDL register generator used for the CSR blocks |
| PHY | Physical layer: the I/O block that drives the DRAM pins |
| PRE / PREA | Precharge one bank / all banks |
| QoS | Quality of service (AXI AxQOS) |
| RAM / ROM / SRAM | Random-access / read-only / static random-access memory |
| RAS | Reliability, availability and serviceability; also DRAM row address strobe |
| RD / RDA | Read / read with auto precharge |
| RDL | SystemRDL register description file (`.rdl`) |
| REF / REFab / REFpb / REFPB | Refresh command; all-bank / per-bank refresh |
| RID | AXI read-data ID: the ID an R beat carries, matching its ARID |
| RL / WL | Read / write latency |
| RLAST / WLAST | AXI last-beat flag on the read / write data channel |
| RR | Round robin |
| RREADY | AXI read-data ready |
| RTL | Register-transfer level: the synthesizable SystemVerilog |
| SDRAM | Synchronous dynamic RAM |
| SKU | Stock-keeping unit: here, a fixed build configuration |
| SLVERR / DECERR | AXI slave-error / decode-error response |
| TB | Testbench |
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
| UART | Universal asynchronous receiver-transmitter (the board host link) |
| WNS / WHS | Worst negative slack / worst hold slack (timing closure) |
| WR / WRA | Write / write with auto precharge |
| XDC | Xilinx design constraints file |
| XOR | Exclusive OR |
| ZQ / ZQCS / ZQCL | Output-driver impedance calibration; short / long calibration command |

: Table 2.4: Abbreviations
