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

## Purpose

This book is the Hardware Architecture Specification of the **research
class** of the mem-ctrl-ip memory controller family. It describes what the
class is for, the ideas that define it, how its major parts fit together,
its interfaces, and what changes from one DRAM technology to the next.

It is an architecture book. It does not list every parameter and port of
every block; the per-controller Micro-Architecture Specifications do that.
A reader who wants to know why the class holds records in a CAM, how one
command is chosen, and what is built for DDR2, DDR3 and DDR4 today should
be able to read this book end to end.

## Scope

The class has three members, one per technology pair:

| Member | Technology | Directory |
|---|---|---|
| pumice | DDR2 and LPDDR2 | `research-ip/pumice-ddr2-lpddr2/` |
| scoria | DDR3 and LPDDR3 | `research-ip/scoria-ddr3-lpddr3/` |
| andesite | DDR4 and LPDDR4 | `research-ip/andesite-ddr4-lpddr4/` |

: Table 2.1: The members of the research class

Chapters 3 to 7 state the class ideas once, generically. Chapters 8 to 10
take one technology each and say how the ideas land there, what the
technology adds, and what is built, simulated and not yet built. Chapters 11 to
13 give the sizing ranges, the method, and the open questions.

The class ideas are drawn from pumice, the member they were proven on.
Since 2026-12-27 scoria and andesite build the same storage and
scheduling structure; where a member differs, lost something in the move
or has a question open, its technology chapter says so plainly. Nothing
in this book presents a plan as built.

## Revision history

| Revision | Date | Description |
|---|---|---|
| 0.1 | 2026-12-27 | The generic ideas of the research class and a chapter for each technology. Documents the tree at commit ae51a748f with the fixes of 2026-12-27, the single axi4-plane of the same date and the move of scoria and andesite onto it and onto the record store (memory-controllers MC-060, same date) applied, and carries the Micro Architect's four rulings of 2026-12-27 (record store, one axi4-plane, DDR4, LPDDR). |

| 0.1 | 2026-12-30 | andesite gains a top, a register block and a geared top (2026-12-29), and its DDR4 technology blocks move to `common-ip` as `mc_xddr4_*`; Chapter 8, the DFI-plane table, sizing, method and open-questions rows rewritten from that tree. The book stays at 0.1 |

: Table 2.2: Revision history

## Chapter conventions

- The documented tree is commit ae51a748f (2026-12-26) with the fixes of
  2026-12-27, the single axi4-plane of 2026-12-27 and the scoria and
  andesite move of the same date applied ("The documented tree", below). A `file:line`
  citation is a line of that tree.
- Paths are relative to `projects/components/mem-ctrl-ip/` unless they
  start with `projects/`, `vault/` or `formal/`, which are relative to the
  repository root.
- Every claim is read from the RTL and cited as `file:line`; or from a
  measured result, cited to its results file or tracker item with its
  date; or from a recorded ruling; or it is listed in Chapter 13 as an
  open question.
- Where an RTL comment or a document disagrees with the RTL, the book
  follows the RTL and says so. Chapter 13 collects the disagreements
  found.
- Status words have fixed meanings. **Board-proven**: a bitstream ran on a
  board and the results are in the tree. **Simulated**: tests exist in the
  tree and a passing run is recorded. **RTL only**: the RTL is in the tree
  and no passing run of it was found. **Not built** or **not started**:
  no RTL, or no board work; the chapter gives the ruling or tracker item
  that says when it is taken up.
- Sizing knobs are given as the range the class supports with the value
  each member's board build uses. Measured results are given as numbers
  with their source file and date.
- Every architectural block the book describes has a block diagram, and
  the book opens with the diagram of the major parts (Figure 3.1). Each
  figure is followed by a short guide to reading it. The graphviz source
  of each figure is beside its PNG.
- Tracker items are named by area and ID (memory-controllers MC-nnn,
  pumice TASK-nnn). They live under
  `vault/tracking/projects/components/mem-ctrl-ip/`.

## The documented tree

The documented tree is commit ae51a748f with the fixes of 2026-12-27, the
single axi4-plane of 2026-12-27 and the move of scoria and andesite onto
it (memory-controllers MC-060, same date) applied. None of it is
committed as this is written.

**The single axi4-plane.** By ruling of the Micro Architect of 2026-12-27
every controller builds one axi4-plane, `mc_axi4_plane`, which hands
records to the storage-plane and pads partial write bursts itself
(`common-ip/rtl/macro/mc_axi4_plane.sv:8-25`). pumice's former
`mc_axi4_rec_plane` was cut in two: its intakes and read return are in the
axi4-plane, built with the issue-order FIFO, and its store is the
storage-plane `mc_store_cam`
(`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:773-790`,
`:860-881`; `common-ip/rtl/macro/mc_store_cam.sv:8-13`). The pumice top
suite passed on this tree on 2026-12-27 (Chapter 12); no pumice build,
board run or formal run has been made with it.

**andesite since 2026-12-29 (working tree, not committed).** andesite has
`andesite_top` and `andesite_top_geared` (`rtl/top/`) and a register block
(`regs/andesite_csr.rdl`, generated documents in
`regs/generated/docs/andesite_csr.md`); its core takes 16 flat banks
(BUG-026) and run-time scheduler inputs; the DDR4 technology blocks are the
shared `mc_xddr4_*` of `common-ip/rtl/fub/` and `rtl/macro/`. Simulation
only: func level from clean, macro 8 passed, top 13 passed, fub 15 failed
and 142 passed (ISSUE-037); lint 0 errors. Not run: FULL level, formal,
synthesis, timing, any board. diorite, the perf-efficient DDR4 member,
exists on the same date and shares those blocks (perf-efficient HAS,
Chapter 11).

**scoria and andesite on the same structure.** On 2026-12-27 both cores
were moved to `mc_axi4_plane` with the issue-order FIFO and to
`mc_store_cam`, with the BANK_PICK core, exact head records and the
record lock, wired as pumice wires them (memory-controllers MC-060;
`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:712`, `:799`,
`:1113`; `research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:565`,
`:689`, `:832`). Neither builds the pooled per-burst CAM store, the
per-burst plane, the per-entry FR-FCFS core, combining or snarf any
more, and scoria lost narrow transfers. scoria has a board pass of this
tree (Genesys 2, 100 MHz, 189 cells, 0 mismatched; Chapter 9); andesite
is simulated only and has one ruling open, on DDR4 bank groups
(memory-controllers ISSUE-030; Chapter 10). Chapter 8 (DDR4) additionally
documents the uncommitted working tree of 2026-12-29 (next paragraph). The archived per-burst
sources are still compiled by one common-ip test and four formal
directories (Chapter 12).

All six fixes concern pumice, the member this class's ideas are
drawn from. NA7 stands for `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2`.

- **`CAL_STATUS.cal_busy`.** The training plane has an output
  `dq_cal_busy_o`, the LPDDR2 DQ calibration's own busy, and pumice's core
  drives `cal_busy_o` from it. The plane's `cal_busy_o` (ZQ busy, or the DQ
  calibration's quiet window) goes only to the scheduler plane's
  maintenance-busy input (`common-ip/rtl/macro/mc_training_plane.sv:78-79`,
  `:326-327`; `pumice_core.sv:683-685`, `:1335`, `:1395-1396`). The DQ
  calibration test reads the register field while a calibration runs
  (`research-ip/pumice-ddr2-lpddr2/dv/tbclasses/lpddr2_cal_checks.py:279-280`).
- **The command-history scoreboard.** pumice's core builds the scheduler
  plane's scoreboard whenever the DV parameter `CMD_HISTORY_EN` is not 0
  (`pumice_core.sv:218`, `:1085-1086`; default 0, so no board build has it).
  The scoreboard also takes the row lane's ACT and PRE, so a PRE issued on
  the lane counts as the close of its bank
  (`common-ip/rtl/macro/mc_scheduler_plane.sv:2040-2066`).
- **Build options of the pumice board top.** The top binds the pick core to
  BANK_PICK and offers only the lookup mask and the exact-record option
  (`NA7/build-perf/rtl/ddr2_char_top.sv:362-374`). The project script stops
  with an error that names the option when `PUMICE_SCHED_CORE` 0,
  `PUMICE_RD_PER_ID` 0, `PUMICE_RESEARCH_CFG` 1 or a non-zero
  `PUMICE_BANK_CAM_DEPTH` is asked for
  (`NA7/build-perf/fpga/tcl/create_project.tcl:206-220`). Those are the
  configurations the core refuses on the record store (Chapter 4).
- **The aging flag of a record.** In both record CAMs the flag
  `age_exceed` holds from the cycle the record's age passes the threshold
  until the record leaves. The age is a difference of `AGE_WIDTH`-bit
  counters (16 bits on pumice, `pumice_core.sv:215`) and wraps every 65,536
  cycles; the flag does not follow the wrap
  (`common-ip/rtl/fub/mc_rec_wr_cam.sv:731-734`,
  `common-ip/rtl/fub/mc_rec_rd_cam.sv:592-595`; test
  `test_mc_rec_rd_cam_age_wrap`).
- **The tRTW floor.** pumice's top raises the programmed tRTW to the read
  window less the write latency, computed as a 9-bit sum and clamped to 0
  to 255 (`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top.sv:419-434`;
  test `test_pumice_top_rtw_floor`).
- **The false-path list of the pumice board constraints.** It names
  `SCHED_FAIR_CFG`, `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE` and `AGG`, and no
  longer names `SCHED_TUNING`, which has no storage
  (`NA7/build-perf/fpga/constraints/ddr2_char_top.xdc:312-313`; since memory-controllers MC-063 the pattern also names `SCHED_KNOBS`, `SCHED_FR_DIR` and `SCHED_DIR_RP`).

No pumice build, board run or formal run has been made with the fixes:
every pumice board, timing and area number in this book was measured on a
tree before them. The scoria numbers marked "new" in Chapter 9 are of the
documented tree.
The simulation results on the documented tree are in Table 12.2.

The scheduler statements of this book (the settings files, the binding at
the plane instance, the scheduler registers and the line citations into
the cores) describe the tree with the scheduler settings files of
2026-12-28 (commit 28a9e041e) and the scheduler convergence of the same
day (memory-controllers MC-063) applied. MC-063 changed no setting value
that existed before it; what it changed is stated where it applies, with
the old and the new value. No build, board run or formal run with MC-063
is on record in this book.

## References

| Key | Document |
|---|---|
| common_has | mem-ctrl-ip Common IP Hardware Architecture Specification, `docs/family_has/` |
| common_mas | mem-ctrl-ip Common IP Micro-Architecture Specification, `docs/common_mas/` |
| doctrine | Family doctrine, `common-ip/docs/02_family_doctrine.md` and `docs/family_has/ch04_doctrine/01_new_doctrines.md` |
| record_store | The record store design note, `common-ip/docs/mc_record_store.md` |
| model | The DRAM cycle model method, `vault/handbook/dv/dram-cycle-model.md` |
| ddr2_compare | LiteDRAM, granite and pumice comparison, `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/compare_three_way_2026-12-22.md` |
| ddr3_compare | scoria, gabbro and LiteDRAM comparisons, `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/results/` |
| scoria_mas, andesite_mas | The scoria and andesite Micro-Architecture Specifications, `docs/scoria_mas/` and `docs/andesite_mas/` |
| JESD79-2, JESD79-3, JESD79-4 | JEDEC DDR2, DDR3 and DDR4 SDRAM specifications |
| JESD209-2, JESD209-3, JESD209-4 | JEDEC LPDDR2, LPDDR3 and LPDDR4 specifications |
| DFI | DDR PHY Interface Specification, versions 2.1, 3.1 and 4.0 |
| AXI4 | ARM AMBA AXI and ACE Protocol Specification (IHI 0022) |

: Table 2.3: References

## Abbreviations

| Term | Meaning |
|---|---|
| ACT | Activate, the DRAM command that opens a row |
| AP | Auto-precharge, a column command that closes its row when it completes |
| AR, AW, W, R, B | The five AXI4 channels: read address, write address, write data, read data, write response |
| AXI4 | Advanced eXtensible Interface, version 4 |
| BL | Burst length of the DRAM device, set in a mode register (JEDEC). The AXI burst length is called AxLEN in this book |
| CA | Command / address bus of an LPDDR device |
| CAM | Content-addressable memory: a store searched by content |
| CDC | Clock domain crossing |
| CSR | Control and status register |
| DFI | DDR PHY Interface |
| DRAM | Dynamic random-access memory |
| FF | Flip-flop |
| FGR | Fine-granularity refresh (DDR4) |
| FIFO | First-in, first-out queue |
| FR-FCFS | First-ready, first-come-first-served scheduling |
| FSM | Finite state machine |
| FUB | Functional unit block |
| HAS | Hardware Architecture Specification |
| JEDEC | The standards body for DRAM |
| LUT | Lookup table, the FPGA logic element |
| MAS | Micro-Architecture Specification |
| MPC | Multi-purpose command (LPDDR4) |
| MPR | Multi-purpose register (DDR3, DDR4) |
| MR, MRS, MRW, MRR | Mode register; mode register set, write and read commands |
| ODT | On-die termination |
| PHY | Physical layer, the block that drives the DRAM pins |
| PRE, PREA | Precharge, the DRAM command that closes a row; precharge all |
| REF, REFpb | Refresh; per-bank refresh (LPDDR) |
| RTL | Register transfer level |
| SKU | A named build configuration |
| WNS | Worst negative slack; positive means timing is met |
| ZQ, ZQCL, ZQCS | Output driver calibration; the long and short calibration commands |

: Table 2.4: Abbreviations
