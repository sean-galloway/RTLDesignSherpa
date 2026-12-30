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

This is the Micro-Architecture Specification (MAS) for **diorite**, the DDR4
memory controller of the perf-efficient line. diorite is gabbro's composition
(the DDR3 controller of the same line) moved onto the DDR4 blocks: the same
axi4-plane (`mc_axi4_plane`), per-bank FIFO storage-plane
(`mc_store_bank_fifo`), BANK_PICK scheduler and Ocelus plane, with a DDR4 init
sequencer and mode-register shadow, an elastic DDR4 refresh controller, a DDR4
ZQ controller, a DDR4 training plane (write leveling live) and a DFI 4.0 plane
(`perf-efficient-ip/diorite-ddr4-lpddr4/rtl/includes/diorite_pkg.sv:7-17`,
`rtl/top/diorite_core.sv`). The book lists every block diorite builds, the
parameter values and register settings diorite gives each one, the sub-blocks
inside each block, and the registers that drive them. A reader should be able
to answer "what is in this block, and how is it set in diorite?" from this book
alone.

diorite is a **simulation design point**. It has been built, linted and
simulated; it has not been synthesized, timed, formally verified or run on a
board (Chapter 23). Every number in this book is a number read from the RTL,
the RDL or a simulation log; there is no area, timing or bandwidth figure for
diorite and none is borrowed from another controller.

The internals of a shared block (how a bank queue keeps its slots, how the
pick core arbitrates) belong to the common MAS
([common_mas](../../common_mas/common_mas_index.md)) and to the shared
chapters under `docs/shared_mas/`, because every controller of the family
builds the same RTL. Where this book needs those internals it points at the
shared chapter by name.

| Item | Value |
|---|---|
| Controller | diorite |
| Flavor | perf-efficient (high performance at modest area) |
| DRAM | DDR4 built; LPDDR4 carried as a memory type value and not initialised (Chapter 24) |
| Design point | 32-bit bus of four x8 4 Gb devices, DDR4-1600, BL8, 1:4 DFI; 200 MHz controller clock, 800 MHz DRAM clock (`diorite_pkg.sv:28-58`) |
| Board | none. No board, no PHY, no synthesis run |
| RTL | `perf-efficient-ip/diorite-ddr4-lpddr4/` and `common-ip/rtl/` |
| Documented tree | commit bf9c051ca (2026-12-29) with the working-tree changes of 2026-12-30: the DDR4 technology blocks `mc_xddr4_*` moved into `common-ip/rtl/fub` and `common-ip/rtl/macro` (untracked at the time of writing), and the diorite settings file `diorite_sched_cfg.svh` modified |
| File name | `MAS_ddr4-perf-efficient-diorite_v<rev>.pdf` |

: Table 2.1: Document summary

### Chapters shared with other books

Several chapters of this book are not diorite's alone: the axi4-plane
(`mc_axi4_plane`, chapter 7), the store (`mc_store_bank_fifo`, chapter 8), the
DDR4 init, mode-register, refresh and ZQ blocks (chapters 14 and 15), the DFI
4.0 plane (chapter 16), the DDR4 training plane (chapter 17), the performance
counters (chapter 19), the Ocelus plane (chapter 20) and the scheduler
register block (chapter 25). Each is one Markdown file, with its figures,
under `docs/shared_mas/`, included by every book whose controller builds that
block with the same parameter values (the Micro Architect, 2026-12-27: a plane
built the same way by several controllers has one set of files and figures; a
plane built with different parameter values keeps a chapter and figures per
controller). The shared chapters label their figures and tables with a short
prefix (AX, SB, XI, DC, PC, OC, SR); the build writes this book's chapter
numbers in their place. The scheduler plane stays per controller because its
parameter values differ; Chapter 9 says in what.

The tables and figures of the shared chapters that are about the DDR4 blocks
(`ch_xddr4_init_refresh`, `ch_xddr4_training_plane`) and the DFI 4.0 plane
(`ch_dfi_4p0_plane`) describe the block once for andesite and diorite. This
book's chapters 10 to 13 show how diorite wires each of them, with a figure of
the block as `diorite_core` instantiates it, and do not repeat the shared
tables.

## Revision history

| Revision | Date | Description |
|---|---|---|
| 0.1 | 2026-12-30 | First edition: a MAS for diorite covering every block of `diorite_core` and `diorite_top_geared`: the geared top and its CSR block, the core, the host side and store, the BANK_PICK scheduler without a row lane, the DDR4 init, mode-register, refresh, ZQ and training blocks, the DFI 4.0 plane and its core-side stages, the observability planes, the 99-register map, the configuration (parameters, 57 scheduler settings, reset-equals-core table) and the open questions. |

: Table 2.2: Revision history

## Chapter conventions

- The documented tree is commit bf9c051ca with the working-tree changes of
  2026-12-30 named in Table 2.1. Every line number is a line of that tree.
- Every claim is read from the RTL of the documented tree and cited as
  `file:line`, with paths relative to `projects/components/mem-ctrl-ip/`
  (diorite's own files are under `perf-efficient-ip/diorite-ddr4-lpddr4/` and
  are often cited by file name alone: `diorite_core.sv`,
  `diorite_top_geared.sv`, `diorite_pkg.sv`, `diorite_sched_cfg.svh`,
  `diorite_csr.rdl`); from a simulation result, cited to its test; or marked as
  an open question.
- No number in this book is taken from gabbro, granite, scoria or andesite.
  Where another book reports a measurement and diorite has none, this book says
  "not measured on diorite". The only comparisons made are of register reset
  values and parameter values that are read from both trees.
- Where an RTL comment and the RTL disagree, the book follows the RTL and
  records the comment under the open questions.
- "Built in diorite" means built with the default parameters of
  `diorite_top_geared`. Options diorite can select but does not build by
  default are described as alternative builds.
- The DDR4 command encoding is the corrected one of 2026-12-30: MRS and REF
  carry `ACT_n` high (MRS: `ACT_n` 1, `RAS_n` 0, `CAS_n` 0, `WE_n` 0; REF:
  1, 0, 0, 1), an ACT carries row bits A16, A15 and A14 on `RAS_n`, `CAS_n`
  and `WE_n` (parity counts each once), and the idle command is DESELECT, not
  NOP (memory-controllers BUG-024, BUG-025). Chapter 16 has the encoder.
- Proposed or unbuilt items are marked "proposed" or "not built".
- Each chapter ends with the open questions found while reading its block; the
  tracked ones are collected with their ids in Chapter 24.
- Tracker items are named by area and ID: memory-controllers MC-nnn, BUG-nnn,
  ISSUE-nnn. They live under
  `vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/`.
- The owner is called "the Micro Architect".

## References

| Key | Document |
|---|---|
| common_mas | mem-ctrl-ip Common IP Micro-Architecture Specification, `docs/common_mas/` |
| family_has | mem-ctrl-ip family Hardware Architecture Specification, `docs/family_has/` |
| gabbro_mas | gabbro (DDR3 perf-efficient) MAS, `docs/gabbro_mas/`, the template of this book |
| product_config | diorite product configuration, `perf-efficient-ip/diorite-ddr4-lpddr4/config/product_config.md` (a short pointer file since 2026-12-30; the RTL is the authority) |
| diorite_csr | Generated register reference, `perf-efficient-ip/diorite-ddr4-lpddr4/regs/generated/docs/diorite_csr.md` |
| JESD79-4 | JEDEC DDR4 SDRAM Specification |
| DFI 4.0 | DDR PHY Interface Specification, version 4.0 |
| AXI4 | ARM AMBA AXI and ACE Protocol Specification (IHI 0022) |

: Table 2.3: References

## Abbreviations

| Abbreviation | Meaning |
|---|---|
| A/B | Comparison of two builds or settings on the same workload |
| ACT / ACT_n | Activate command, which opens a row; the DDR4 activate pin, active low |
| AP | Auto precharge: a column command that closes its row when done |
| AR / AW | AXI read-address / write-address channel |
| AXI / AXI4 | ARM AMBA Advanced eXtensible Interface |
| AXI4-Lite | The single-beat, register-access subset of AXI4 |
| AxLEN | AXI burst length field, AWLEN / ARLEN (beats = AxLEN + 1); not the DRAM burst length |
| B / R / W | AXI write-response / read-data / write-data channel |
| BANK_PICK | The per-bank pick core (`mc_cmd_arb_bank`): one candidate per bank and direction |
| BA | Bank address within a bank group (DDR4, two bits) |
| BG | Bank group (DDR4, two bits for four groups) |
| BL / BL8 | DRAM burst length (data beats per column command, set in MR0); not AxLEN |
| CA | Command/address bus; also CA training (LPDDR4) |
| CAM | Content-addressable memory (not built in diorite) |
| CDC | Clock domain crossing |
| CK | The DRAM clock; nCK = a count of DRAM clock cycles |
| CKE | Clock enable |
| CL / CWL | CAS latency / CAS write latency |
| cpuif | PeakRDL CPU interface: the request / acknowledge port of a generated register block |
| CS | Chip select |
| CSR | Control and status register |
| DBI | Data bus inversion (not supported on diorite, BUG-028) |
| DDR4 | Double data rate 4 SDRAM |
| DESELECT | The DDR4 idle command, `CS_n` high |
| DFI | DDR PHY Interface: the controller-to-PHY protocol |
| DLL | Delay-locked loop |
| DM | Data mask |
| DQ / DQS | DRAM data pins / data strobe |
| DV | Design verification |
| FGR | Fine granularity refresh (DDR4 1x, 2x, 4x modes) |
| FIFO | First-in, first-out queue |
| FPGA | Field-programmable gate array |
| FR-FCFS | First-ready, first-come first-served |
| FSM | Finite state machine |
| FUB | Functional unit block: one leaf module of the controller |
| HAS / MAS | Hardware / Micro-Architecture Specification |
| ID | AXI transaction identifier |
| JEDEC | The standards body that publishes the DRAM specifications |
| LPDDR4 | Low-power DDR4 SDRAM (carried as a memory type value on diorite, not initialised) |
| LUT | Look-up table |
| MC | Memory controller; also the tracker prefix MC-nnn |
| mc_clk | The controller clock (`aclk`); every timer CSR counts its cycles |
| MPC | Multi-purpose command (LPDDR4) |
| MPR | Multi-purpose register (DDR4 read-leveling pattern) |
| MR / MRS | Mode register / Mode Register Set command |
| ODT | On-die termination |
| PeakRDL | The SystemRDL register generator used for the CSR blocks |
| PHY | Physical layer: the I/O block that drives the DRAM pins |
| PRE / PREA | Precharge one bank / all banks |
| QoS | Quality of service (AXI AxQOS) |
| RAS_n / CAS_n / WE_n | The DDR4 command pins; on an ACT they carry row bits A16, A15, A14 |
| RDL | SystemRDL register description file (`.rdl`) |
| REF | Refresh command |
| RESET_n | The DDR4 asynchronous reset pin, active low |
| RTL | Register-transfer level: the synthesizable SystemVerilog |
| RTT_NOM / RTT_WR / RTT_PARK | DDR4 nominal, dynamic and park on-die termination values (MR1, MR2, MR5) |
| SDRAM | Synchronous dynamic RAM |
| SKU | A fixed build configuration |
| SLVERR | AXI slave-error response |
| TB | Testbench |
| tCCD_S / tCCD_L | Column-to-column delay, different / same bank group |
| tDLLK | DLL lock time |
| tFAW | Four-activate window |
| tINIT | Initialization wait time (DDR4 tINIT1 to tINIT5) |
| tMOD | Mode-register-set to non-MRS command delay |
| tMRD | Mode-register-set command cycle time |
| tphy_wrlat / tphy_wrdata / trddata_en | DFI timing parameters: write command to write enable, write enable to write data, read command to read enable |
| tRAS / tRC / tRCD / tRP | Activate-to-precharge / activate-to-activate / activate-to-column / precharge period |
| tREFI / tRFC | Average refresh interval / refresh cycle time |
| tRRD_S / tRRD_L | Activate-to-activate, different banks in a different / the same bank group |
| tRTP / tRTW / tWR / tWTR | Read-to-precharge / read-to-write / write recovery / write-to-read |
| tWLDQSEN / tWLMRD / tWLO / tWLOE | Write-leveling timings: DQS enable, MRS to first DQS, output delay, output error delay |
| tXPR | Exit reset (CKE high) to first valid command |
| tZQCS / tZQinit | Short ZQ calibration time / ZQ initial calibration time |
| WNS | Worst negative slack (timing closure) |
| ZQ / ZQCS / ZQCL | Output-driver impedance calibration; short / long calibration command |

: Table 2.4: Abbreviations
