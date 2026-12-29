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

This is the Micro-Architecture Specification (MAS) for **gabbro**, the DDR3
memory controller of the perf-efficient line. gabbro is granite's
composition (the DDR2 controller of the same line) moved onto the DDR3
blocks: the same axi4-plane (`mc_axi4_plane`), per-bank FIFO storage-plane
(`mc_store_bank_fifo`), BANK_PICK scheduler and Ocelus plane, with a DDR3 init sequencer and mode-register shadow, an
elastic DDR3 refresh controller, a DDR3 training plane (ZQCS and write
leveling) and a DFI 3.1 plane
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:8-13`).
The book lists every block gabbro builds, the parameter values and register
settings gabbro gives each one, the sub-blocks inside each block, and the
registers that drive them. A reader should be able to answer "what is in
this block, and how is it set in gabbro?" from this book alone.

The internals of a shared block (how a bank queue keeps its slots, how the
pick core arbitrates) belong to the common MAS
([common_mas](../../common_mas/common_mas_index.md)),
because every controller of the family builds the same RTL. Where this book
needs those internals, it points at the common MAS section by name.

| Item | Value |
|---|---|
| Controller | gabbro |
| Flavor | perf-efficient (high performance at modest area) |
| DRAM | DDR3 only (`MEMTYPE_DDR3`, no memtype port; `gabbro_core.sv:396-397`) |
| Board | Genesys2 (Kintex-7), 2 x MT41J256M16, 100 MHz controller clock / 400 MHz DRAM clock (DDR3-800), with an 80 MHz build selectable (`gabbro_pkg.sv:26-53`) |
| RTL | `perf-efficient-ip/gabbro-ddr3-lpddr3/` and `common-ip/rtl/` |
| Documented tree | commit ae51a748f (2026-12-26) with the fixes and the axi4-plane refactor of 2026-12-27 applied and the scheduler settings file and the scheduler convergence (memory-controllers MC-063) of 2026-12-28 added |
| File name | `MAS_ddr3-perf-efficient-gabbro_v<rev>.pdf` |

: Table 2.1: Document summary

### Chapters shared with the granite book

Four chapters of this book are not gabbro's alone: the axi4-plane
(`mc_axi4_plane`, chapter 7), the store
(`mc_store_bank_fifo`, chapter 8), the performance counters
(`mc_perf_counters` and `mc_age_perf_counters`, chapter 14) and the Ocelus
plane (`mc_ocelus_plane`, chapter 15). gabbro and granite build each of those
blocks with the same parameter values (the axi4-plane and the Ocelus plane
are pumice's as well), so each is one Markdown file, with
its figures, under `docs/shared_mas/`, included by both books (the
Micro Architect, 2026-12-27: a plane built the same way by several
controllers has one set of files and figures; a plane built with different
parameter values keeps a chapter and figures per controller). A shared
chapter describes the block once, gives the per-controller facts in a
"Per controller" section, and keeps each controller's measurements under
that controller's name. The performance-counter and Ocelus chapters sit at
a different chapter number in the granite book, so their figures and tables
are labelled PC.n and OC.n in the shared source; the build writes this
book's chapter numbers in their place (13 and 14 here), and shared chapters
name the other chapters of the book by title. The shared axi4-plane
chapter describes the one `mc_axi4_plane` every controller builds; what
gabbro sets on it is gabbro's own chapter 6. The scheduler plane stays per
controller because its parameter values differ; that chapter says in what.

## Revision history

| Revision | Date | Description |
|---|---|---|
| 0.1 | 2026-12-26 | First edition: a MAS for gabbro covering all of its sub-blocks. Documents gabbro at commit ae51a748f with the fixes of 2026-12-27 applied and the scheduler settings file and the scheduler convergence (memory-controllers MC-063) of 2026-12-28 added: the per-bank FIFO store with the pool age on (`HAS_AGE` 1, `SCHED_POLICY.age_thresh` reset 4, `LANE_AGED` 0, `PRE_COURTESY_AGED` 0), the BANK_PICK scheduler with the row lane, the DDR3 init, refresh and training blocks, the DFI 3.1 plane, and the pool-age and queue-depth counters (`PERF_AGE_*`, `PERF_QDEPTH_*`). The Genesys2 board pass of 2026-12-26 ran with the pool age on (memory-controllers MC-058); Chapter 18 lists what has been measured and when. |

: Table 2.2: Revision history

## Chapter conventions

- The documented tree is commit ae51a748f with the fixes and the
  axi4-plane refactor of 2026-12-27 applied and the scheduler settings file and the scheduler convergence (memory-controllers MC-063) of 2026-12-28 added. The refactor changes
  `gabbro_core.sv` and `gabbro.f`: the core builds the single
  `mc_axi4_plane` (records out, partial bursts padded in the plane,
  `RD_RETURN_RING` 1) and the storage-plane `mc_store_bank_fifo`
  (`gabbro_core.sv:585-788`). The tree includes the 2026-12-26 port of the store's pool age, the
  pool-age counters and the bank-queue-depth counters from granite (commit
  b8c1131c8). The other fixes of 2026-12-27 change no logic that gabbro
  builds: in `common-ip/rtl/macro/mc_scheduler_plane.sv` the change is only
  inside the
  command-history scoreboard (`:2040-2066`), which gabbro does not build
  (`HAS_CMD_HISTORY` 0, `gabbro_core.sv:992`). The change of 2026-12-28
  moves gabbro's scheduler settings into one file,
  `rtl/includes/gabbro_sched_cfg.svh`, read by `gabbro_core.sv` and
  `gabbro_top_geared.sv`, and sets the close-page sibling hold
  (`BANK_AP_SIBLING_HOLD`) to 1, granite's value; Chapters 9 and 17
  describe it and Chapter 18 has the board pass. The scheduler convergence
  of the same date (memory-controllers MC-063) is in the documented tree
  as well: `gabbro_core` binds every policy parameter of
  `mc_scheduler_plane` from the settings file, which grows to 57 settings
  (Chapter 9); the scheduler registers come from the shared block
  `common-ip/regs/mc_sched_csr.rdl`, six gabbro registers move so that an
  offset means the same register in every controller's map, and
  `SCHED_POLICY` gains `fast_rd_release` and `fast_rearm_span`
  (Chapter 16); and gabbro has a macro test suite (Chapter 17). It has no
  board pass yet. Every line number is a line of that tree.
- Every claim is read from the RTL of the documented tree and cited as
  `file:line`, with paths relative to `projects/components/mem-ctrl-ip/`
  (gabbro's own files are under `perf-efficient-ip/gabbro-ddr3-lpddr3/` and
  are often cited by file name alone); from a measured gabbro result, cited
  to its results file or tracker item; or marked as an open question.
- No number in this book is taken from granite. Where granite's MAS reports
  a measurement and gabbro has none, this book says "not yet measured on
  gabbro".
- Where an RTL comment and the RTL disagree, the book follows the RTL and
  records the comment under the chapter's open questions.
- "Built in gabbro" means built with the default parameters of
  `gabbro_top_geared` as the Genesys2 board build overrides them
  (Chapter 17). Options gabbro can select but does not build by default are
  described as alternative builds.
- Each chapter ends with the open questions and stale comments found while
  reading its block. They are recorded here only; no tracker item was filed
  for them.
- Tracker items are named by area and ID: memory-controllers MC-nnn, gabbro
  TASK-nnn. They live under
  `vault/tracking/projects/components/mem-ctrl-ip/`.

## References

| Key | Document |
|---|---|
| common_mas | mem-ctrl-ip Common IP Micro-Architecture Specification, `docs/common_mas/` |
| common_has | mem-ctrl-ip Common IP Hardware Architecture Specification, `docs/family_has/` |
| granite_mas | granite (DDR2 perf-efficient) MAS, `docs/granite_mas/`, `docs/MAS_ddr2-perf-efficient-granite_v0.1.pdf` |
| product_config | gabbro product configuration, `perf-efficient-ip/gabbro-ddr3-lpddr3/config/product_config.md` |
| gabbro_csr | Generated register reference, `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/generated/docs/gabbro_csr.md` |
| JESD79-3 | JEDEC DDR3 SDRAM Specification |
| DFI 3.1 | DDR PHY Interface Specification, version 3.1 |
| AXI4 | ARM AMBA AXI and ACE Protocol Specification (IHI 0022) |
| board | Genesys2 gabbro board build and results, `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/` |

: Table 2.3: References

## Abbreviations

| Abbreviation | Meaning |
|---|---|
| A/B | Comparison of two builds or settings on the same workload |
| A10 | DRAM address bit 10: selects auto precharge on RD/WR and all banks on PRE |
| ACT | Activate command: opens a row in a bank |
| AHB | ARM AMBA Advanced High-performance Bus |
| AL | Additive latency |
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
| BG | Bank group (DDR4 and later; none in gabbro) |
| BL / BL4 / BL8 / BL16 | DRAM burst length (data beats per column command, set in MR0); not AxLEN |
| BRAM | FPGA block RAM |
| BUFG | Xilinx global clock buffer |
| BUG / ISSUE / TASK | Tracker item prefixes: a defect, an open question, a work item |
| BUSER / RUSER | AXI user sideband on the B / R channel |
| CA | Command/address bus (LPDDR2 and later, multiplexed) |
| CAM | Content-addressable memory: a store searched by key in one clock |
| CAS | Column address strobe; also shorthand for a column command |
| CDC | Clock domain crossing |
| CK | The DRAM clock; nCK = a count of DRAM clock cycles |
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
| K7 | Kintex-7, the Xilinx FPGA family on the Genesys2 board |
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
| mc_clk | The controller clock (`aclk`); every timer CSR counts its cycles |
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
| REF / REFpb / REFPB | Refresh command; per-bank refresh (LPDDR, not issued by gabbro) |
| REFab | All-bank refresh (the only refresh gabbro issues) |
| RESET# | The DDR3 asynchronous reset pin, active low |
| RID | AXI read-data ID: the ID an R beat carries, matching its ARID |
| RL / WL | Read / write latency |
| RLAST / WLAST | AXI last-beat flag on the read / write data channel |
| RR | Round robin |
| RREADY | AXI read-data ready |
| RTL | Register-transfer level: the synthesizable SystemVerilog |
| RTT_nom / RTT_WR | DDR3 nominal / dynamic (during writes) on-die termination values, set in MR1 / MR2 |
| SDRAM | Synchronous dynamic RAM |
| SKU | Stock-keeping unit: here, a fixed build configuration |
| SLVERR / DECERR | AXI slave-error / decode-error response |
| TB | Testbench |
| tCCD | Column-to-column command delay |
| TCR | Temperature-compensated refresh |
| tDLLK | DLL lock time |
| tFAW | Four-activate window |
| tINIT | Initialization wait time |
| tMOD | Mode-register-set to non-MRS command delay (DDR3) |
| tMRD | Mode-register-set command cycle time |
| tphy_wrlat / tphy_wrdata / trddata_en | DFI timing parameters: write command to write enable, write enable to write data, read command to read enable |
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
