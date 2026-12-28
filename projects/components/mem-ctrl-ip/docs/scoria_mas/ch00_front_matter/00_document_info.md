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


# Document Information

## About this book

This is the Micro-Architecture Specification (MAS) of **scoria**, the DDR3
memory controller of the research line. It names every block scoria builds,
the parameter values scoria gives each block, the sub-blocks inside each
block, and the settings that are present in the RTL or the register map but
have no effect in this build.

Every statement is one of three things:

- read from the RTL, and cited as `file:line`;
- a simulation result, and cited to the suite that produced it;
- an open question, listed in the last chapter, "Open questions and known gaps".

| Item | Value |
|---|---|
| Controller | scoria |
| Flavor | research (the record-store controller: one CAM record per page chunk of an AXI4 burst) |
| DRAM | DDR3. The directory name also says LPDDR3; the LPDDR3 paths that exist (the LPDDR3 init branch, per-bank refresh) are selected by `PHY_TIMING.memtype` and have not been run on a board |
| Board | Digilent Genesys2 (Kintex-7), controller clock 100 MHz |
| Top modules | `scoria_top_geared` (host-width wrapper), `scoria_top` (CSR block and resets), `scoria_core` (the controller), all in `research-ip/scoria-ddr3-lpddr3/rtl/top/` |
| Controller RTL | `projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/rtl/` (`top/`, `macro/`, `includes/`, `filelists/`) |
| Shared plane RTL | `projects/components/mem-ctrl-ip/common-ip/rtl/` (`macro/` planes, `fub/` blocks, `includes/mc_common_pkg.sv`) |
| Board rig | `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/` |
| Documented tree | the working tree of 2026-12-28 (HEAD `af9e16a18` plus the uncommitted scheduler settings file `scoria_sched_cfg.svh` and the values it aligns to pumice's) |
| File name | `MAS_ddr3-research-scoria_v0.1.pdf` (and `.docx`), in `projects/components/mem-ctrl-ip/docs/` |

: Table 2.1: Document summary

## Scope

The book describes what the RTL builds today. scoria builds one axi4-plane
(`mc_axi4_plane`), one storage-plane (`mc_store_cam`), the family's
scheduler plane (`mc_scheduler_plane`) with the BANK_PICK pick core, the
DDR3 init sequencer, mode register, refresh control and training plane, the
DFI 3.1 plane, and, when `HAS_MON` is 1, the Ocelus plane. It builds no
performance-counter block: there is no `mc_perf_counters` instance in
`scoria_core`, so this book has no performance-counter chapter.

The board, routed-timing and area numbers of the single-plane build
(Genesys2, 100 MHz, 2026-12-27 and 2026-12-28) are in the area and timing chapter and
nowhere else in the book; older numbers appear there only as the "old"
column.

The stores and host-side blocks that scoria used before this build are
archived and are not described here.

An older specification of scoria lives beside the component
(`research-ip/scoria-ddr3-lpddr3/docs/`). It describes the controller before
it moved onto the family's axi4-plane and record store, and it is not the
reference for this build.

## Chapters shared with other books

Three chapters of this book are shared with the other controller books.
They describe a module once for every controller that builds it. This book
adds one chapter in front of each, saying what scoria passes to the module.

| Shared chapter | Module | scoria's own chapter in front of it |
|---|---|---|
| `../shared_mas/ch_axi4_plane/01_axi4_plane.md` | `mc_axi4_plane` | "`mc_axi4_plane` as scoria builds it" |
| `../shared_mas/ch_store_cam/01_store_cam.md` | `mc_store_cam` | "`mc_store_cam` as scoria builds it" |
| `../shared_mas/ch_ocelus_plane/01_ocelus_plane.md` | `mc_ocelus_plane` | "The Ocelus plane as scoria connects it" |

: Table 2.2: Shared chapters

The shared chapters number their figures and tables with a placeholder
prefix that each book replaces, so this book refers to a shared figure or
table by the title of its section, not by number. The shared chapters'
tables of per-controller settings and taps do not list scoria; scoria's
values are in this book's own three chapters. Two sentences in the shared
chapters still describe scoria's move onto these modules as future work;
the move is done, and this book describes the result.

For the internals of the common scheduler core (the pick, the direction
register, the streak cap, the command release, timing enforcement, refresh
preemption) this book points to the pumice book's chapter "The Scheduler
Plane in pumice, `mc_scheduler_plane`", which describes the same module at
the same pick core.

## Revision history

| Revision | Date | Change |
|---|---|---|
| 0.1 | 2026-12-27 | First edition |

: Table 2.3: Revision history

## Chapter conventions

- The book begins with an overview and a block diagram of the major parts.
  Every block has its own block diagram. Shape and fill name the class of
  each element; each figure carries its key.
- A figure caption is a heading, `Figure N.M`; a table caption follows the
  table, `Table N.M`.
- A signal with the prefix `r_` is a flop; `w_` is combinational.
- "The core" means `scoria_core`. "The common core" means
  `mc_scheduler_plane`, the scheduler module shared by the family.
- "Live" means a setting changes what the build does. "Inert" means the
  setting is stored or wired but nothing in this build reads it.
- The plane on the host side is always written "axi4-plane".

## How to read a citation

Paths are relative to `projects/components/mem-ctrl-ip/`. The scoria
component directory `research-ip/scoria-ddr3-lpddr3/` is written in full the
first time a chapter cites a file and by file name after that.
`scoria_core.sv:706-791` means lines 706 to 791 of that file; a bare `:720`
after a file citation means line 720 of the same file.

## References

| Reference | Where |
|---|---|
| JEDEC JESD79-3, DDR3 SDRAM | not in the repository |
| DFI 3.1 specification | not in the repository |
| The pumice MAS (the DDR2 research controller; same axi4-plane, store and common scheduler core) | `docs/pumice_mas/` |
| The gabbro MAS (the DDR3 product controller; same DDR3 init, refresh, training and DFI 3.1 blocks) | `docs/gabbro_mas/` |
| Block-diagram house style | `vault/handbook/authoring/block-diagrams.md` |

: Table 2.4: References

## Abbreviations

| Abbreviation | Meaning |
|---|---|
| ACT | Activate (open a row) |
| AP | Auto-precharge |
| AXI4 | AMBA AXI4 protocol |
| AxLEN | The AXI burst length field (ARLEN, AWLEN) |
| BC4 | Burst chop 4 (DDR3) |
| BL | Burst length of the DRAM (JEDEC); the AXI side is AxLEN |
| CAM | Content-addressable memory |
| CDC | Clock-domain crossing |
| CKE | Clock enable |
| CL, CWL | CAS latency, CAS write latency |
| CSR | Control and status register |
| DFI | DDR PHY interface |
| DW | The DFI word width, `DRAM_BEAT_WIDTH * DFI_RATE` bits; scoria's AXI data width |
| FIFO | First-in first-out queue |
| FR-FCFS | First-ready, first-come first-served |
| FSM | Finite state machine |
| MAS | Micro-Architecture Specification |
| MR, MRS | Mode register, mode register set |
| ODT | On-die termination |
| PHY | Physical-layer interface block |
| PRE, PREA | Precharge one bank, precharge all banks |
| REF, REFpb | Refresh, per-bank refresh |
| RTL | Register-transfer level |
| SLVERR | AXI slave error response |
| tCCD, tRRD, tFAW, tWTR, tRTW, tRTP | JEDEC command spacings |
| tREFI, tRFC | Refresh interval, refresh cycle time |
| UART | Universal asynchronous receiver / transmitter (the board rig's host link) |
| ZQ, ZQCL, ZQCS | Impedance calibration, long, short |

: Table 2.5: Abbreviations
