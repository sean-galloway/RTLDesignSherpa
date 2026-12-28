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

This is the Micro-Architecture Specification (MAS) of **andesite**, the DDR4
memory controller of the research line. It names every block andesite
builds, the parameter values andesite gives each block, the sub-blocks
inside each block, and the parts that are present in the RTL but not yet
connected.

Every statement is one of three things:

- read from the RTL, and cited as `file:line`;
- a simulation result, and cited to the suite that produced it;
- an open question, listed in the last chapter, "Open questions and known gaps".

| Item | Value |
|---|---|
| Controller | andesite |
| Flavor | research (the record-store controller: one CAM record per page chunk of an AXI4 burst) |
| DRAM | DDR4. The directory name also says LPDDR4; the LPDDR4 paths that exist (ZQ by MPC, CA and write-DQ training) cannot run in the integrated core, see the last chapter |
| Scope | Simulation only. There is no board build, no FPGA project and no synthesized build of andesite |
| Top module | `andesite_core` (`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv`). There is no wrapper above it and no CSR block |
| Controller RTL | `projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/rtl/` (`top/`, `macro/`, `fub/`, `includes/`) |
| Shared plane RTL | `projects/components/mem-ctrl-ip/common-ip/rtl/` (`macro/` planes, `fub/` blocks, `includes/mc_common_pkg.sv`) |
| Documented tree | the working tree of 2026-12-27 (HEAD `a3a84b739` plus the uncommitted record-store port of andesite) |
| File name | `MAS_ddr4-research-andesite_v<rev>.pdf` (and `.docx`), in `projects/components/mem-ctrl-ip/docs/` |

: Table 2.1: Document summary

## Scope

andesite has been run only in simulation. This book therefore carries **no
area, timing or performance numbers**: none exist. The area and timing
chapter is one paragraph that says so.

The book describes what the RTL builds today. Where a block is in the
source tree but no module instantiates it, the book says so and does not
describe it further.

An older specification of andesite lives beside the component
(`research-ip/andesite-ddr4-lpddr4/docs/`). It describes the controller
before it moved onto the family's axi4-plane and record store. Several RTL
headers still cite that document; where they do, this book says which.

## Chapters shared with other books

Two chapters of this book are shared with the other controller books. They
describe a module once for every controller that builds it. This book adds
one chapter in front of each, saying what andesite passes to the module.

| Shared chapter | Module | andesite's own chapter in front of it |
|---|---|---|
| `../shared_mas/ch_axi4_plane/01_axi4_plane.md` | `mc_axi4_plane` | "`mc_axi4_plane` as andesite builds it" |
| `../shared_mas/ch_store_cam/01_store_cam.md` | `mc_store_cam` | "`mc_store_cam` as andesite builds it" |

: Table 2.2: Shared chapters

The shared chapters were written for the DDR2 and DDR3 controllers. Their
tables of per-controller settings do not list andesite; andesite's values
are in this book's own two chapters.

## Revision history

| Revision | Date | Change |
|---|---|---|
| 0.1 | 2026-12-27 | First edition |

: Table 2.3: Revision history

## Chapter conventions

- Every block has its own block diagram. Shape and fill name the class of
  each element; each figure carries its key.
- A figure caption is a heading, `Figure N.M`; a table caption follows the
  table, `Table N.M`.
- A signal with the prefix `r_` is a flop; `w_` is combinational.
- "The core" means `andesite_core`. "The common core" means
  `mc_scheduler_plane`, the scheduler module shared by the family.

## How to read a citation

Paths are relative to `projects/components/mem-ctrl-ip/`. The andesite
component directory `research-ip/andesite-ddr4-lpddr4/` is written in full
the first time a chapter cites a file and by file name after that.
`andesite_core.sv:468-586` means lines 468 to 586 of that file; a bare
`:480` after a file citation means line 480 of the same file.

## References

| Reference | Where |
|---|---|
| JEDEC JESD79-4, DDR4 SDRAM | not in the repository |
| DFI 4.0 specification | not in the repository |
| The pumice MAS (the DDR2 research controller; same axi4-plane, store and common scheduler core) | `docs/pumice_mas/` |
| Block-diagram house style | `vault/handbook/authoring/block-diagrams.md` |

: Table 2.4: References

## Abbreviations

| Abbreviation | Meaning |
|---|---|
| ACT | Activate (open a row) |
| AP | Auto-precharge |
| AXI4 | AMBA AXI4 protocol |
| BG | Bank group (DDR4) |
| BL | Burst length of the DRAM (JEDEC); the AXI side is AxLEN |
| CA | Command / address |
| CAM | Content-addressable memory |
| CDC | Clock-domain crossing |
| CKE | Clock enable |
| CSR | Control and status register |
| DBI | Data bus inversion |
| DFI | DDR PHY interface |
| DLL | Delay-locked loop |
| FGR | Fine-granularity refresh |
| FIFO | First-in first-out queue |
| FR-FCFS | First-ready, first-come first-served |
| FSM | Finite state machine |
| MAS | Micro-Architecture Specification |
| MPC | Multi-purpose command (LPDDR4) |
| MPR | Multi-purpose register (DDR4) |
| MR, MRS | Mode register, mode register set |
| ODT | On-die termination |
| PHY | Physical-layer interface block |
| PRE, PREA | Precharge one bank, precharge all banks |
| REF, REFab, REFpb | Refresh, all-bank refresh, per-bank refresh |
| RTL | Register-transfer level |
| RTT | Termination resistance (RTT_NOM, RTT_WR, RTT_PARK) |
| tCCD, tCCD_L, tCCD_S | Column-to-column spacing: plain, same bank group, other bank group |
| tRRD, tRRD_L, tRRD_S | ACT-to-ACT spacing: plain, same bank group, other bank group |
| tREFI, tRFC | Refresh interval, refresh cycle time |
| WDQ | Write DQ (training) |
| ZQ, ZQCL, ZQCS | Impedance calibration, long, short |

: Table 2.5: Abbreviations
