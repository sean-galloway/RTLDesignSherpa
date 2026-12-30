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

This is the Micro-Architecture Specification (MAS) of **common-ip**: the RTL
under `projects/components/mem-ctrl-ip/common-ip/rtl/` that every memory
controller of the family builds. It has one chapter per shared plane, and
each plane chapter documents the block, its parameters, its ports, every
sub-block and its behaviour, with a block diagram of the plane and of every
sub-block.

The plane chapters are not copies. Each one is the same Markdown file, under
`docs/shared_mas/`, that the controller books include (the Micro Architect,
2026-12-27: a plane is described once). This book adds three chapters of its
own under `docs/common_mas/`: this front matter, the overview, and the family
package. What one controller sets on a plane, and why, is in that
controller's book; a common chapter carries at most a short table of it.

Every statement is one of three things:

- read from the RTL, and cited as `file:line`;
- a measured result, cited to its tracker item or results file;
- an open question, listed at the end of the chapter that raises it.

| Item | Value |
|---|---|
| Document | mem-ctrl-ip common-ip, Micro-Architecture Specification |
| Version | 0.1 |
| Date | 2026-12-30 |
| Status | First edition of the rebuilt book; pre-release |
| Scope | The family package `mc_common_pkg` (and `mc_rec_pkg`), the axi4-plane, the two storage-planes, the scheduler plane, the init plane, the training planes, the RAS plane, the three DFI planes, the performance counters and the Ocelus plane |
| Common RTL | `projects/components/mem-ctrl-ip/common-ip/rtl/` (`macro/` planes, `fub/` blocks, `includes/` packages) |
| Controllers that build it | granite, gabbro (perf-efficient class); pumice, scoria, andesite (research class). diorite builds the common blocks too (simulation only, 2026-12-29, uncommitted) |
| Documented tree | git commit `e55f22837` (2026-12-27) |
| Source | `projects/components/mem-ctrl-ip/docs/common_mas/` (index, front matter, overview, package) and `projects/components/mem-ctrl-ip/docs/shared_mas/` (the plane chapters) |
| File name | `MAS_common-ip_v<rev>.pdf` (and `.docx`), in `projects/components/mem-ctrl-ip/docs/` |

: Table 2.1: Document summary

## The documented tree

Every `file:line` in the three chapters of this book's own is a line of
commit `e55f22837`. A shared plane chapter states the tree it was read in at
its own head.

The tree carries the single axi4-plane of 2026-12-27 (the Micro Architect:
one axi4-plane for every controller; memory-controllers MC-062 and MC-060).
Every core builds one `mc_axi4_plane`, then one of two storage-planes
(`mc_store_cam` or `mc_store_bank_fifo`), then `mc_scheduler_plane` with the
BANK_PICK pick core, then a DFI plane. The chapter "Overview" has the stack,
the per-controller table and the list of what is archived.

DDR4 addendum, working tree of 2026-12-29 (uncommitted). The DDR4
technology blocks moved from andesite's tree into `common-ip` as
`mc_xddr4_dfi_cmd_formatter`, `_init_sequencer`, `_mode_register`,
`_refresh_ctrl`, `_zq_ctrl`, `_zq_mpc_lpddr4`, `_wrlvl_ifc`, `_rdlvl_ifc`,
`_ca_train_ifc` (`rtl/fub/`) and `mc_xddr4_training_plane` (`rtl/macro/`);
`mc_dfi_4p0_cmd_path` instantiates the formatter, and no shared file
depends on andesite's tree (memory-controllers MC-066, step 1). The
formatter's command encoding was corrected the same day (BUG-024, BUG-025).
Simulation of the common RTL from clean at func level on that tree: fub
suite 350 passed; macro suite 336 passed, 1 skipped, 6 expected failures
(the new tests are `dv/tests/fub/test_mc_xddr4_*.py`, nine files, and
`dv/tests/macro/test_mc_xddr4_training_plane.py`). Not run: FULL level,
formal, synthesis, timing, any board. The chapters written from the
earlier commit keep their line numbers; the DDR4 rows of Chapter 3 are
from this tree.

Simulation of the common RTL from clean, as recorded in memory-controllers
MC-062 on 2026-12-27: the common-ip block suite, 280 tests passed; the
common-ip macro suite, 81 passed, 1 skipped, 6 expected failures. Commit
`e55f22837` followed those runs and changed comments and parameter comments
in the RTL; the suites were not run again for this book. No Vivado build,
board run or formal run was made for this book.

The scheduler plane chapter, the registers chapter and the scheduler rows
of the chapters "Overview" and "Package" describe the tree with the
scheduler convergence of 2026-12-28 applied (memory-controllers MC-063, on
top of commit `28a9e041e`). With it, from clean at func level on
2026-12-28, the common-ip macro suite ran 252 passed, 1 skipped, 6
expected failures. Line citations into the five controller cores in those
chapters are to that tree.

## Revision history

| Revision | Date | Change |
|---|---|---|
| 0.1 | 2026-12-28 | First edition of the rebuilt book. It replaces the common-ip MAS v0.76 of 2026-12-20, which described the planes before the single axi4-plane and the two storage-planes; that book's PDF and DOCX are archived at `projects/components/mem-ctrl-ip/common-ip/docs/Archived/` |

: Table 2.2: Revision history

The book is pre-release. It stays at revision 0.1 while the design is still
changing: edits replace text in place and do not add rows.

## Chapter conventions

- Every chapter opens with an overview and a block diagram of its block.
  Every sub-block with its own section has its own block diagram.
- Figures are controller-neutral. A block that a parameter can leave out is
  drawn dashed, with the parameter in its label. The key under each figure
  names the classes it uses (registered, storage, pick, state machine,
  optional, interface).
- Figures and tables are numbered `chapter.n` in order of appearance.
  Sections are referred to by title, never by number.
- Numbers are absolute (bits, entries, cycles, LUT). Two values that are
  compared are given side by side.
- A bare "BL" is the DRAM burst length (JEDEC, MR0). The AXI side is AxLEN.
- "The axi4-plane" is `mc_axi4_plane`. "A storage-plane" is `mc_store_cam`
  or `mc_store_bank_fifo`. A store is never called "the store" without its
  kind where both could be meant.
- A module under `common-ip/rtl/*/archive/` is built by no controller. It is
  named only in the overview's list of archived modules and in a dated
  history sentence.
- Each chapter ends with its open questions: suspected defects and loose
  ends in the RTL, each with its `file:line`, and comments in the RTL that
  no longer match the code.

## How to read a citation

`mc_axi4_plane.sv:134-165` means lines 134 to 165 of that file in the
documented tree. A file is named by its base name when the name is unique:

- `mc_common_pkg.sv`, `mc_rec_pkg.sv`: `common-ip/rtl/includes/`;
- the planes `mc_axi4_plane.sv`, `mc_store_cam.sv`, `mc_store_bank_fifo.sv`,
  `mc_scheduler_plane.sv`, `mc_init_plane.sv`, `mc_training_plane.sv`,
  `mc_training_shell.sv`, `mc_xddr3_training_plane.sv`, `mc_ras_plane.sv`,
  `mc_dfi_2p1_plane.sv`, `mc_dfi_3p1_plane.sv`, `mc_dfi_4p0_plane.sv`,
  `mc_xddr4_training_plane.sv`, `mc_ocelus_plane.sv`: `common-ip/rtl/macro/`;
- every other `mc_*.sv`: `common-ip/rtl/fub/`;
- `granite_core.sv`: `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/`;
  `gabbro_core.sv`: `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/`;
- `pumice_core.sv`: `research-ip/pumice-ddr2-lpddr2/rtl/top/`;
  `scoria_core.sv`: `research-ip/scoria-ddr3-lpddr3/rtl/top/`;
  `andesite_core.sv`: `research-ip/andesite-ddr4-lpddr4/rtl/top/`;
  `andesite_scheduler_plane.sv`: `research-ip/andesite-ddr4-lpddr4/rtl/macro/`;
  `andesite_top.sv`, `andesite_top_geared.sv`: `research-ip/andesite-ddr4-lpddr4/rtl/top/`;
  `diorite_core.sv`, `diorite_top_geared.sv`:
  `perf-efficient-ip/diorite-ddr4-lpddr4/rtl/top/`.

All of these are relative to `projects/components/mem-ctrl-ip/`. A tracker
item such as "MC-062" is filed under
`vault/tracking/projects/components/mem-ctrl-ip/`.

## Related documents

| Document | Where |
|---|---|
| Family HAS (the architecture these planes implement) | [family_has_index.md](../../family_has/family_has_index.md) |
| Perf-efficient class HAS (granite, gabbro, diorite) | [perf_efficient_has_index.md](../../perf_efficient_has/perf_efficient_has_index.md) |
| Research class HAS (pumice, scoria, andesite) | [research_has_index.md](../../research_has/research_has_index.md) |
| granite MAS (perf-efficient DDR2) | [granite_mas_index.md](../../granite_mas/granite_mas_index.md) |
| gabbro MAS (perf-efficient DDR3) | [gabbro_mas_index.md](../../gabbro_mas/gabbro_mas_index.md) |
| pumice MAS (research DDR2) | [pumice_mas_index.md](../../pumice_mas/pumice_mas_index.md) |
| scoria MAS (research DDR3) | [scoria_mas_index.md](../../scoria_mas/scoria_mas_index.md) |
| andesite MAS (research DDR4) | [andesite_mas_index.md](../../andesite_mas/andesite_mas_index.md) |
| Record store design note | [mc_record_store.md](../../../common-ip/docs/mc_record_store.md) |
| Aggregation CAM design note | [mc_agg_cam.md](../../../common-ip/docs/mc_agg_cam.md) |
| Package knob inventory (what moved into `mc_common_pkg`) | [mc_common_pkg_knobs.md](../../../common-ip/docs/mc_common_pkg_knobs.md) |
| Superseded: common-ip MAS v0.76, 2026-12-20 | `projects/components/mem-ctrl-ip/common-ip/docs/Archived/mem_ctrl_ip_common_MAS_v0.76.pdf` |
| Single axi4-plane, the two storage-planes | memory-controllers MC-062, MC-060 |
| JEDEC JESD79-2, JESD79-3, JESD79-4 (DDR2, DDR3, DDR4); JESD209-2 (LPDDR2) | JEDEC |
| DFI 2.1, 3.1, 4.0 | DDR PHY Interface specification |
| AMBA AXI4 | Arm IHI 0022 |

: Table 2.3: Related documents

diorite (perf-efficient DDR4) has RTL since 2026-12-29
(`perf-efficient-ip/diorite-ddr4-lpddr4/`); its book (`diorite_mas`) is
written by another party and is not linked here until it exists. Its class
book is the perf-efficient HAS.

## Abbreviations

| Term | Meaning |
|---|---|
| ACT | Activate: the DRAM command that opens a row in a bank |
| AP | Auto-precharge: a column command that closes its row when it completes |
| AR, R | AXI4 read address and read data channels |
| AW, W, B | AXI4 write address, write data and write response channels |
| AxLEN | AXI4 burst length field (ARLEN or AWLEN); not the DRAM burst length |
| AxQOS | AXI4 quality-of-service field (ARQOS or AWQOS) |
| axi4-plane | `mc_axi4_plane`, the one AXI4 front end every controller builds |
| BANK_PICK | The scheduler pick core every controller builds (`mc_cmd_arb_bank`): one pick per cycle over the per-bank head records |
| BL | DRAM burst length in device words, set in MR0 |
| CA | Command / address bus (LPDDR) |
| CAM | Content-addressable memory: here, a store whose entries are matched by bank, row and id |
| CDC | Clock-domain crossing |
| CL, CWL | CAS latency, CAS write latency |
| CSR | Control and status register |
| DDR2, DDR3, DDR4 | JEDEC double-data-rate SDRAM generations |
| DFI | DDR PHY Interface, the controller-to-PHY protocol (versions 2.1, 3.1 and 4.0 here) |
| DQ, DQS | DRAM data pins, data strobe |
| DRAM | Dynamic random-access memory |
| ECC | Error-correcting code |
| FIFO | First-in, first-out queue |
| FR-FCFS | First-ready, first-come-first-served scheduling |
| FSM | Finite state machine |
| FUB | Functional unit block: a module under `common-ip/rtl/fub/` |
| HAS | Hardware Architecture Specification |
| head record | The registered summary (`mc_head_rec_t`) of the next entry of one bank in one direction that the scheduler reads; head2 is the entry behind it |
| JEDEC | The body that publishes the DDR and LPDDR standards |
| LPDDR2, LPDDR3, LPDDR4 | JEDEC low-power SDRAM generations |
| LUT | Look-up table (FPGA logic cell) |
| MAS | Micro-Architecture Specification |
| MC-nnn | An item of the memory-controllers tracker |
| MPC | Multi-purpose command (LPDDR4) |
| MR, MRS, MRR, MRW | Mode register; mode register set, read, write |
| Ocelus | The repository's AXI monitor family; here the plane that builds the monitors and the packet writer |
| ODT | On-die termination |
| PHY | Physical interface to the DRAM pins |
| plane | A module under `common-ip/rtl/macro/`: one stage of the controller, built from FUBs |
| PRE, PREA | Precharge one bank, precharge all banks |
| RAS | Reliability, availability and serviceability |
| RD, RDA, WR, WRA | Read, read with auto-precharge, write, write with auto-precharge |
| record | The part of one AW or AR that falls in one page chunk (`mc_rec_wr_t`, `mc_rec_rd_t`): one bank, one row, 1 to 256 DRAM bursts |
| REF, REFab, REFpb | Refresh; all-bank, per-bank |
| RTL | Register-transfer level |
| SKU | A named build configuration |
| SLVERR | AXI slave-error response |
| storage-plane | `mc_store_cam` (record CAMs) or `mc_store_bank_fifo` (per-bank queues): the plane between the axi4-plane and the scheduler plane |
| tCCD, tRCD, tRP, tRAS, tRC, tRRD, tFAW, tWR, tWTR, tRTP, tRTW, tRFC, tREFI | JEDEC timing parameters |
| ZQ, ZQCS, ZQCL | Output-impedance calibration; short and long calibration commands |

: Table 2.4: Abbreviations
