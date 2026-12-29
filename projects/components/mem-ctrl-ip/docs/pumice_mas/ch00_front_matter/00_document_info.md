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

This is the Micro-Architecture Specification (MAS) of **pumice**, the DDR2 /
LPDDR2 memory controller of the research line. It names every block pumice
builds, the parameter values pumice gives each block on the board, the
sub-blocks inside each block, and the registers that drive them.

The book documents git commit `ae51a748f` with the fixes of 2026-12-27 and
the scheduler convergence of 2026-12-28 applied (listed under "The documented tree" below). Every statement is one of
three things:

- read from the RTL, and cited as `file:line`;
- a measured result, and cited to its results file or tracker item;
- an open question, listed at the end of the chapter that raises it.

Parameter values are resolved through the board chain (`ddr2_char_top` ->
`ddr2_char_harness` -> `ddr2_char_macro` -> `pumice_top_geared` ->
`pumice_top` -> `pumice_core` -> block). Where the board value differs from
the `pumice_core` default, both are given.

| Item | Value |
|---|---|
| Controller | pumice |
| Flavor | research (the record-store controller: one CAM record per page chunk of an AXI4 burst) |
| DRAM | DDR2. The LPDDR2 paths (training clients behind `HAS_LPDDR2`, not built on the board) have run in simulation only; board work on LPDDR waits for an LPDDR board. There is no DDR4 controller in either class |
| Board | Digilent Nexys A7-100T (xc7a100t), DDR2 x16, DFI 1:2, 75 MHz system clock with `PUMICE_SYS_75` |
| Board top | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/ddr2_char_top.sv` |
| Controller RTL | `projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/` (tops, package, CSR source) |
| Shared plane RTL | `projects/components/mem-ctrl-ip/common-ip/rtl/` (`macro/` planes, `fub/` blocks, `includes/mc_common_pkg.sv`) |
| Generated CSR RTL | `projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/regs/generated/rtl/` |
| Documented tree | git commit `ae51a748f` with the fixes of 2026-12-27 and the scheduler convergence of 2026-12-28 (MC-063) applied |
| File name | `MAS_ddr2-research-pumice_v<rev>.pdf` (and `.docx`), in `projects/components/mem-ctrl-ip/docs/` |

: Table 2.1: Document summary

## The documented tree

The documented tree is commit `ae51a748f` with the fixes of 2026-12-27 and
the scheduler convergence of 2026-12-28 applied. Every `file:line` in this
book is a line of that tree. The six
fixes, and the chapters that describe each as built:

1. **`CAL_STATUS.cal_busy` is driven.** `mc_training_plane` has an output
   `dq_cal_busy_o`, 1 while the DQ calibration runs, and `pumice_core`
   drives `cal_busy_o` from it. The plane's `cal_busy_o` (ZQ busy, or the DQ
   calibration's quiet window) goes only to the scheduler's `maint_busy_i`
   (chapters 5, 12 and 16).
2. **The scheduler-side command-history scoreboard builds from pumice.**
   `pumice_core` passes `HAS_CMD_HISTORY` = `CMD_HISTORY_EN != 0`, and
   `mc_scheduler_plane` connects the row lane's ACT and PRE to the
   scoreboard, so a row-lane PRE counts as the close before a REFab
   (chapters 5 and 10).
3. **The board top offers only the build knobs `pumice_core` accepts.**
   `ddr2_char_top.sv` has no `PUMICE_SCHED_CORE`, `PUMICE_HEAD_REC`,
   `PUMICE_RD_PER_ID`, `PUMICE_BANK_CAM_DEPTH` or `PUMICE_RESEARCH_CFG`
   block; `create_project.tcl` stops with a Tcl error that names the knob
   when one asks for a value the core rejects. `PUMICE_CAM_LOOKUP`
   remains (chapter 17).
4. **The record CAMs' aging flag is sticky.** `r_age_exceed` in
   `mc_rec_wr_cam` and `mc_rec_rd_cam` stays set while its record lives, so
   the wrap of the `AGE_WIDTH`-bit age difference cannot make an old record
   read young (chapter 8).
5. **The tRTW floor is clamped.** The floor in `pumice_top.sv` is a 9-bit
   sum clamped to the range 0 to 255 (chapter 4).
6. **The board false-path list matches the CSR block.**
   `ddr2_char_top.xdc` line 313 no longer names `SCHED_TUNING` (a register
   with no storage) and names `SCHED_FAIR_CFG`, `SCHED_DIR_ADAPT`,
   `SCHED_DIR_STARVE` and `AGG` (chapters 16 and 17).

The tree also carries the single axi4-plane of 2026-12-27 (the Micro
Architect: one axi4-plane for every controller). `pumice_core` builds
`mc_axi4_plane` as `u_axi_plane` with `RD_RETURN_RING` 0, the issue-order
read return FIFO (`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:773-858`,
`:787`), and the storage-plane `mc_store_cam` as `u_store`
(`:860-964`). The plane holds the record intakes, the write padder, the
read return and the optional aggregation CAM; the store holds the two
record CAMs and the head-record stages. Between them runs the record
interface of `mc_rec_pkg`. The former `mc_axi4_rec_plane`, which held both
halves in one module, is archived under `common-ip/rtl/macro/archive/` and
no pumice build compiles it. Chapters 6 and 8 describe the two halves as
pumice builds them; chapters 7 and 9 are the shared chapters on
the two modules.

The tree also carries the scheduler convergence of 2026-12-28
(memory-controllers MC-063). For pumice it does four things:

- The scheduler plane's 51 policy parameters are bound from the settings
  file `pumice_sched_cfg.svh`, which now holds 57 settings (29 before; no
  value changed). The alias localparams in `pumice_core` are gone
  (chapters 5 and 10).
- pumice builds the plane's knob latch (`CFG_RUNTIME_POLICY_KNOBS` 1).
  `pumice_core` has 23 new inputs for the pick knobs and the read priority
  (chapter 5).
- The scheduler registers are one shared block
  (`common-ip/regs/mc_sched_csr.rdl`). pumice's map gains `SCHED_DIR_RP`
  (0x194), `SCHED_KNOBS` (0x1A0), `SCHED_FR_DIR` (0x1A4) and the field
  `SCHED_POLICY.dir_mode`; no register moved (chapter 16). A write to any
  of them takes effect at the next quiet point, 512 idle cycles.
- pumice has a macro suite beside its top suite (chapter 17).

Simulation of the tree of 2026-12-27, from clean: the common-ip block suite, 280 tests
passed; the common-ip macro suite, 81 passed, 1 skipped, 6 expected
failures; the pumice top suite, 310 passed, 4 skipped.

Simulation of the tree with the scheduler convergence, func level, from
clean, 2026-12-28: the common-ip macro suite, 252 passed, 1 skipped, 6
expected failures; the pumice macro suite, 82 passed; the pumice top suite,
311 passed, 4 skipped.
No Vivado build,
board run or formal run has been made on this tree: every area, timing and
board number in this book is from an earlier tree, named where the number is
given.

## Chapters shared with other books

A chapter is shared when another controller builds the same block with the
same parameter values (the Micro Architect, 2026-12-27). A shared chapter
lives once under `docs/shared_mas/` and every book that qualifies includes
it. A chapter that is not shared lives under `docs/pumice_mas/` and describes
the block as pumice alone builds it.

Four chapters are shared. The axi4-plane (`mc_axi4_plane`, chapter 7)
is shared with the granite and gabbro books: all three controllers build
the one module. The storage-plane `mc_store_cam` (chapter 9) is a
shared chapter that only this book includes so far. The training plane (chapter 12) is
shared with the granite book: both controllers build `mc_training_plane`
with the same values on their boards. The Ocelus plane (chapter 15) is
shared with the granite and gabbro books; it is compiled out of the pumice
board build (`HAS_MON` 0, chapter 5). The performance counters (chapter 14)
are pumice's own chapter, because pumice sets `HEAD_LAG`, `R_PER_ID` and
`ROW_CLASS_EN` differently and does not build the age counters; they too are
compiled out of the board build (`PUMICE_PERF_CNT` 0). Chapters 6, 8 and 10
(the axi4-plane as pumice builds it, `mc_store_cam` as pumice builds it,
the scheduler as pumice sets it) are pumice's own. The bank-FIFO store chapter under `docs/shared_mas/`
belongs to the perf-efficient books and is not part of this one. One figure
in chapter 10, the global timers, is shared with granite and gabbro.

## Revision history

| Revision | Date | Change |
|---|---|---|
| 0.1 | 2026-12-27 | First issue, written against commit `ae51a748f` with the fixes of 2026-12-27 applied |

: Table 2.2: Revision history

The book is pre-release. It stays at revision 0.1 while the design is still
changing: edits replace text in place and do not add rows.

## Chapter conventions

- Every chapter opens with a block diagram of its block. Every sub-block with
  its own section and real internal structure has its own figure under its
  heading.
- Figures are drawn for the board build. Anything the board build compiles
  out is drawn dashed and labeled "not built". The key under each figure
  names the classes (registered, storage, pick, state machine, optional,
  interface).
- Figures and tables are numbered `chapter.n` in order of appearance.
- Numbers are absolute (LUT, MB/s, cycles, bits). Two values that are
  compared are given side by side.
- A bare "BL" is the DRAM burst length (JEDEC, MR0). The AXI side is AxLEN.
- "The board" is the Nexys A7 build of Table 2.1. "The core default" is the
  value in the `pumice_core` parameter list.
- Each chapter ends with "Open questions and stale comments": suspected
  defects and loose ends in the RTL, each with its `file:line`, and comments
  in the RTL that no longer match the code.

## How to read a citation

`pumice_core.sv:773-858` means lines 794 to 879 of that file in the
documented tree (commit `ae51a748f` with the fixes of 2026-12-27 and the
scheduler convergence of 2026-12-28 applied). A
file is named by its base name when the name is unique:

- `pumice_core.sv`, `pumice_top.sv`, `pumice_top_geared.sv`:
  `research-ip/pumice-ddr2-lpddr2/rtl/top/`;
- `pumice_pkg.sv`: `research-ip/pumice-ddr2-lpddr2/rtl/includes/`;
- `pumice_csr.rdl`: `research-ip/pumice-ddr2-lpddr2/rtl/macro/`;
- `mc_*_plane.sv`: `common-ip/rtl/macro/`; other `mc_*.sv`:
  `common-ip/rtl/fub/`; `mc_common_pkg.sv`: `common-ip/rtl/includes/`;
- `ddr2_char_top.sv`, `ddr2_char_harness.sv`:
  `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/`;
- `ddr2_char_macro.sv`:
  `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/rtl/`.

The first four groups are relative to `projects/components/mem-ctrl-ip/`.
A tracker item such as "MC-043" is filed under
`vault/tracking/projects/components/mem-ctrl-ip/`.

## References

| Reference | Where |
|---|---|
| Common MAS (the shared planes), 0.76 | `projects/components/mem-ctrl-ip/common-ip/docs/mem_ctrl_ip_common_MAS_v0.76.pdf` |
| Family HAS, 0.4 | `projects/components/mem-ctrl-ip/common-ip/docs/mem_ctrl_ip_family_HAS_v0.4.pdf` |
| granite MAS (perf-efficient DDR2), 0.1 | `projects/components/mem-ctrl-ip/docs/MAS_ddr2-perf-efficient-granite_v0.1.pdf` |
| Three-way comparison, 2026-12-22 | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/compare_three_way_2026-12-22.md` |
| DDR2 Characterization Guide, 1.01 | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/docs/DDR2_Characterization_Guide_v1.01.pdf` |
| Pumice FPGA System book, 1.2 | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/docs/Pumice_FPGA_System_v1.2.pdf` |
| pumice area facts | `projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/CLAUDE.md` |
| JEDEC JESD79-2 (DDR2 SDRAM), JESD209-2 (LPDDR2) | JEDEC |
| DFI 2.1 | DDR PHY Interface specification |
| AMBA AXI4 | Arm IHI 0022 |

: Table 2.3: References

The earlier pumice MAS draft (`research-ip/pumice-ddr2-lpddr2/docs/`,
`DDR2_LPDDR2_MAS_v0.11-draft`) describes the controller before the record
store and is superseded by this book.

## Abbreviations

| Term | Meaning |
|---|---|
| ACT | Activate: the DRAM command that opens a row in a bank |
| AP | Auto-precharge: a column command that closes its row when it completes |
| AR, R | AXI4 read address and read data channels |
| AW, W, B | AXI4 write address, write data and write response channels |
| AxLEN | AXI4 burst length field (ARLEN or AWLEN) |
| BANK_PICK | The scheduler core pumice builds (`mc_cmd_arb_bank`): one pick per cycle over the per-bank head records |
| BL | DRAM burst length in device words, set in MR0 (4 or 8 for DDR2; the board uses 4) |
| CAM | Content-addressable memory: here, a store whose entries are matched by bank, row and id |
| CDC | Clock-domain crossing |
| CL, CWL | CAS latency, CAS write latency |
| CSR | Control and status register |
| cpuif | The PeakRDL register-access interface (request, address, write data, acknowledge) |
| DFI | DDR PHY Interface, version 2.1 here |
| DW | The controller's AXI data width: `DRAM_BEAT_WIDTH x DFI_RATE` |
| FF | Flip-flop |
| FR-FCFS | First-ready, first-come-first-served scheduling |
| FSM | Finite state machine |
| HAS | Hardware Architecture Specification |
| head record | The registered summary of the next record of one bank in one direction that the scheduler reads |
| hwif | The PeakRDL hardware interface structs (`hwif_out` fields to logic, `hwif_in` status to the block) |
| JEDEC | The body that publishes the DDR2 and LPDDR2 standards |
| LUT | Look-up table (FPGA logic cell) |
| MAS | Micro-Architecture Specification |
| MMCM | Mixed-mode clock manager (the board's clock generator) |
| MR, MRS, MRR | Mode register, mode register set, mode register read |
| ODT | On-die termination |
| Ocelus | The repository's AXI monitor family; here the plane that builds the monitors and the packet writer |
| PHY | Physical interface to the DRAM pins |
| PRE, PREA | Precharge one bank, precharge all banks |
| RDA, WRA | Read / write with auto-precharge |
| record | One CAM entry: one page chunk of an AR or AW (bank, row, start column, burst count, id) |
| record lock | The scheduler rule that keeps a bank on the record it started until that record's bursts are issued (`REC_LOCK`) |
| REF | Refresh |
| RTL | Register-transfer level |
| SKU | A named build configuration; "the board SKU" is the build of Table 2.1 |
| tCCD, tRCD, tRP, tRAS, tRC, tRRD, tFAW, tWR, tWTR, tRTP, tRTW, tRFC, tREFI | JEDEC timing parameters, held in CSRs in controller clock cycles |
| WNS | Worst negative slack |
| ZQ | LPDDR2 output-impedance calibration |

: Table 2.4: Abbreviations
