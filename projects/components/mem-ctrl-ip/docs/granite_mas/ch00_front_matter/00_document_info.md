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
([common_mas](../../common_mas/common_mas_index.md)),
because every controller of the family builds the same RTL. Where this book
needs those internals, it points at the common MAS section by name.

| Item | Value |
|---|---|
| Controller | granite |
| Flavor | perf-efficient (high performance at modest area) |
| DRAM | DDR2 and LPDDR2, selected by `memtype_i`. LPDDR2 is simulated only; board work waits for an LPDDR board |
| Board | Nexys A7 (DDR2), 75 MHz and 100 MHz builds |
| RTL | `perf-efficient-ip/granite-ddr2-lpddr2/` and `common-ip/rtl/` |
| Documented tree | commit ae51a748f (2026-12-26) with the fixes of 2026-12-27, the single axi4-plane of 2026-12-27, the scheduler settings file of 2026-12-28 and the scheduler convergence of 2026-12-28 (memory-controllers MC-063) applied |
| File name | `MAS_ddr2-perf-efficient-granite_v<rev>.pdf` |

: Table 2.1: Document summary

### Chapters shared with other books

The axi4-plane (`mc_axi4_plane`, chapter 7) is shared with the gabbro
and pumice books: it is one module in every controller (the Micro
Architect, 2026-12-27), and chapter 6 gives the values granite builds it
with. The training plane (`mc_training_plane`, chapter 11) is shared with the
pumice book: granite and pumice build it with the same parameter values.
Three more chapters are shared with the gabbro book: the storage-plane
(`mc_store_bank_fifo`, with the store core `mc_bank_fifo_store` inside it,
chapter 8), the performance counters
(`mc_perf_counters` and `mc_age_perf_counters`, chapter 13) and the Ocelus
plane (`mc_ocelus_plane`, chapter 14). granite and gabbro build each of those
blocks with the same parameter values, so each is one Markdown file with its
figures, under `docs/shared_mas/`, included by both books (the
Micro Architect, 2026-12-27: a plane built the same way by several
controllers has one set of files and figures; a plane built with different
parameter values keeps a chapter and figures per controller). A shared
chapter describes the block once, gives the per-controller facts in a
"Per controller" section, and keeps each controller's measurements under
that controller's name. The performance-counter and Ocelus chapters sit at
a different chapter number in the gabbro book, so shared chapters name the
other chapters of the book by title. In the Markdown source their table and
figure numbers carry the placeholder prefix PC or OC; the build script of
each book writes that book's chapter number in its place (12 and 13 here),
so the lists of tables and figures number them like every other one.

The scheduler plane stays per controller because its parameter values
differ; its chapter says in what. Inside it, a sub-block that both
controllers build with the same values (the direction register, the global
timers, the row lane) uses one figure kept under
`docs/shared_mas/assets/graphviz/`. The axi4-plane is described once, in
its shared chapter; chapter 6 holds only granite's parameter values and
wiring.

## Scheduler settings file of 2026-12-28

granite's scheduler settings moved into one file,
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_sched_cfg.svh`,
included at the head of the parameter lists of `granite_core` and
`granite_top_geared`. It declared 29 `CFG_*` constants on that day (57 since the
scheduler convergence below). Six of them were
`granite_pkg` constants until then (`GRANITE_FAST_RD_RELEASE`,
`GRANITE_FAST_REARM_SPAN`, `GRANITE_SCHED_DIR_OWNS_ROWS`,
`GRANITE_SCHED_DIR_HOLD_IDLE`, `GRANITE_SCHED_RD_PRIO`,
`GRANITE_AP_SIBLING_HOLD`); the rest were literals or plane defaults. No
granite value changed. The file is the perf-efficient class reference that
gabbro's and diorite's files are compared against; gabbro took granite's
value for the close-page sibling hold on the same day. The settings are
listed in [Chapter 16](../ch09_configuration/01_builds.md) (Table 16.10), and
the controllers are compared in the shared scheduler chapter, section
["Which controller sets what"](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md).
Every line number in this book was re-read against the files after the
move.

## Scheduler convergence of 2026-12-28 (memory-controllers MC-063)

The scheduler plane has one binding in every controller and the scheduler
registers are one shared block. What changed for granite, with the old and
the new value of each item:

| Item | Before | After |
|---|---|---|
| `CFG_*` constants in `granite_sched_cfg.svh` | 29 | 57: one for each of the 51 policy parameters of `mc_scheduler_plane`, and 6 run-time ties |
| Plane instance in `granite_core` | policy parameters bound from a mix of literals, core parameters, `CFG_*` constants and plane defaults | every policy parameter `X` bound `.X(CFG_X)`, or `.X(X)` from a core parameter whose default is `CFG_X` |
| `granite_core` parameters | `SCHED_CORE`, `LANE_AGED`, `PRE_COURTESY_AGED` present | removed: settings only (`CFG_SCHED_CORE`, `CFG_LANE_AGED`, `CFG_PRE_COURTESY_AGED`) |
| Defaults of `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE` (core and top) | the literal 1 | `CFG_HAS_PAGE_POLICY`, `CFG_PP_TIMEOUT_CLOSE` (both 1) |
| `granite_core` ports | no `fast_rd_en_i`, no `fast_rearm_span_i`; the plane's inputs tied to `CFG_FAST_RD_RELEASE` and `CFG_FAST_REARM_SPAN` | two input ports, wired from two new register fields |
| `SCHED_POLICY` (0x068) | 9 fields, reset 0x00041000 | 11 fields: `fast_rd_release` (bit 13) and `fast_rearm_span` (bit 14) added, both reset 1; reset 0x00047000 |
| `TIMINGS_RP_AP` offset | 0x050 | 0x078 |
| Scheduler register definitions | in `granite_csr.rdl` | the shared block `common-ip/regs/mc_sched_csr.rdl`, instanced by `granite_csr.rdl` with granite's resets |
| granite macro suite | none | `perf-efficient-ip/granite-ddr2-lpddr2/dv/tests/macro/`, three test files |

: Table 2.5: What memory-controllers MC-063 changed in granite

No setting value changed, so granite's behaviour out of reset is the same.
granite builds no knob latch; the research-class registers `SCHED_KNOBS`,
`SCHED_FR_DIR`, `SCHED_FAIR_CFG`, `SCHED_DIR_ADAPT` and `SCHED_DIR_STARVE`
are holes in its map. The holes rule (an offset means the same register in
every controller's map; the Micro Architect, 2026-12-28) and granite's holes
are in [Chapter 15](../ch08_registers/01_csr_map.md); the binding and the
settings are in [Chapter 9](../ch05_scheduler/01_scheduler_plane.md) and
[Chapter 16](../ch09_configuration/01_builds.md), which also lists the
suites. Every line number in this book was mapped to the tree after the
change, and each citation that landed in a changed line was re-read. No
board result for this change is in this book.

## Fixes of 2026-12-27

The documented tree is commit ae51a748f with six fixes applied. Three of
them change what granite builds or how its board build is constrained:

1. `CAL_STATUS.cal_busy` is driven. `mc_training_plane` has a second busy
   output, `dq_cal_busy_o`, the DQ calibration's own busy; `granite_core`
   drives its `cal_busy_o` from it, and the top reads that output as
   `CAL_STATUS.cal_busy` (granite BUG-002; chapters 4, 5, 11 and 15). The
   plane's `cal_busy_o` still goes only to the scheduler's `maint_busy_i`.
2. The tRTW floor in `granite_top_geared` is a 9-bit sum clamped to 0
   through 255, the form gabbro's top has. A `t_phy_wrlat` above the read
   window gives a floor of 0 (chapter 4).
3. The granite board constraints list `PERF_QDEPTH_CFG` among the
   configuration-register false paths (chapters 13 and 15).

The other three do not change granite:

4. The scheduler-side command-history scoreboard in `mc_scheduler_plane`
   takes the row lane's ACT and PRE as well as the main command, and pumice
   now builds it when its history checker is armed. granite builds
   `mc_scheduler_plane` with `HAS_CMD_HISTORY` 0, so the scoreboard is not
   in any granite build; the change moves the last lines of the file, which
   this book cites.
5. The aging flag of the record CAMs (`mc_rec_wr_cam`, `mc_rec_rd_cam`) is
   sticky while the record lives. granite builds neither module.
6. The pumice board top and its build script no longer offer build knobs
   that `pumice_core` rejects, and the pumice board constraints list the
   registers that have storage. Neither file is part of a granite build.

The documented tree was built and run on the board on 2026-12-27 at 75 and
100 MHz; the area and timing chapter's last section has those numbers. Every
other board and area number in this book is from the tree before the fixes.
No formal run has been made on the documented tree.

## The single axi4-plane of 2026-12-27

The documented tree also carries the refactor the Micro Architect ruled on
2026-12-27: one axi4-plane for every controller and two storage-planes.

1. `granite_core` builds `mc_axi4_plane` (`u_axi_plane`) with
   `RD_RETURN_RING` 1 and `AGG_DEPTH` 0. The plane hands records (one per
   page chunk of an AW or AR) to the storage-plane and pads partial write
   bursts itself (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:491-605`;
   chapters 6 and 7).
2. The storage-plane is `mc_store_bank_fifo`
   (`g_fifo_store.u_fifo_store`): two record expanders in front of the
   unchanged store core `mc_bank_fifo_store` (`u_store` inside it). The
   queues still hold one entry per DRAM burst and the age still comes out
   of the FIFO (`granite_core.sv:618-696`; chapter 8).
3. The read return ring is kept; it is the `RD_RETURN_RING` 1 branch of the
   axi4-plane.
4. Snarf, read / write combining and the shared address mapper are not
   carried by the single plane. `granite_core` stops elaboration if
   `STORE_MERGE_EN`, `HAS_SNARF` or `SHARED_ADDR_MAP` is set
   (`granite_core.sv:487-489`); `STORE_STATS_MERGE` and
   `STORE_STATS_RD_MERGE` read 0 (`granite_core.sv:697-698`). The research
   configuration, which set `STORE_MERGE_EN` 1, no longer builds with
   combining (chapter 16).
5. The former per-burst plane and `mc_axi4_rec_plane` are archived under
   `common-ip/rtl/macro/archive/`; granite builds neither.

Simulation from a clean build with this tree: the granite top suite passed
47 tests with 5 skipped and 1 expected failure; the common-ip block suite
passed 280 and the common-ip macro suite 81 with 1 skipped and 6 expected
failures. Chapter 17 holds the area, timing and board status.

## Revision history

| Revision | Date | Description |
|---|---|---|
| 0.1 | 2026-12-24 | First edition: a MAS covering every sub-block of the controller (memory-controllers MC-057). Documents granite at commit ae51a748f: the per-bank FIFO store, the BANK_PICK scheduler, the close-page sibling hold, the generic-reset direction register, and the store's pool age (memory-controllers MC-058): `HAS_AGE` 1, the age held in and read from the bank FIFOs (`gaxi_age_fifo_sync`) with one youngest register and a registered retirement strobe, `SCHED_POLICY.age_thresh` reset 4, the row lane and the precharge courtesy ignoring the age (`LANE_AGED` 0, `PRE_COURTESY_AGED` 0), and the pool-age and queue-depth performance counters. |

: Table 2.2: Revision history

## Chapter conventions

- The documented tree is commit ae51a748f with the fixes of 2026-12-27
  , the scheduler settings file of 2026-12-28 and the scheduler convergence
  of 2026-12-28 (memory-controllers MC-063) applied. A `file:line`
  citation is a line of that tree. The fixes are
  listed in "Fixes of 2026-12-27" below.
- Every claim is read from the RTL of the documented tree and cited as
  `file:line`, with paths relative to `projects/components/mem-ctrl-ip/`
  unless the citation says "repo-relative"; from a measured result, cited
  to its tracker item or results file; or marked as an open question.
- Every block has a block diagram (the Micro Architect, 2026-12-27). The
  book opens with the diagram of the major parts (Figure 3.1); every block
  chapter starts with its block diagram, and every sub-block that has its
  own section starts with one. Each figure is followed by a short guide to
  reading it. The figures draw the board SKU (Nexys A7, `granite_char_top`)
  and note where the `granite_core` defaults differ. The graphviz source of
  each figure is beside its PNG.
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
| common_mas | mem-ctrl-ip Common IP Micro-Architecture Specification, `docs/common_mas/` |
| common_has | mem-ctrl-ip Common IP Hardware Architecture Specification, `docs/family_has/` |
| pumice_mas | DDR2 / LPDDR2 research controller (pumice) MAS, `docs/pumice_mas/` (`docs/MAS_ddr2-research-pumice_v0.1.pdf`) |
| JESD79-2 | JEDEC DDR2 SDRAM Specification |
| JESD209-2 | JEDEC Low Power Double Data Rate 2 (LPDDR2) Specification |
| DFI 2.1 | DDR PHY Interface Specification, version 2.1 |
| AXI4 | ARM AMBA AXI and ACE Protocol Specification (IHI 0022) |
| gabbro_mas | DDR3 perf-efficient controller (gabbro) MAS, `docs/gabbro_mas/` (`docs/MAS_ddr3-perf-efficient-gabbro_v0.1.pdf`); shares the `docs/shared_mas/` chapters |
| char_guide | DDR2 Characterization Guide, `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/docs/DDR2_Characterization_Guide_v1.01.pdf` (repo-relative) |
| comparison | LiteDRAM, granite and pumice comparison, `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/docs/LiteDRAM_granite_pumice_Comparison_2026-12-22.pdf` (repo-relative) |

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
