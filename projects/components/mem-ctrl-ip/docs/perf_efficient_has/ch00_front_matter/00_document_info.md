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

This is the Hardware Architecture Specification (HAS) for the
**perf-efficient class** of memory controllers in `mem-ctrl-ip`. It states
what the class is for, the ideas that define it, how the major parts fit
together, the interfaces a member presents, and what changes from one DRAM
technology to the next. It is written for a reader who wants to know why a
perf-efficient controller is built the way it is before reading any one
controller's parameters.

It is not a block reference. Every parameter value, register field and
sub-block of a member is in that member's Micro-Architecture Specification
(MAS): [granite](../../granite_mas/granite_mas_index.md) for DDR2 / LPDDR2
and [gabbro](../../gabbro_mas/gabbro_mas_index.md) for DDR3. The chapters
those two books share are under `docs/shared_mas/`. The family-wide
architecture (all four classes) is the common HAS
([common_has](../../../docs/family_has/family_has_index.md)).

| Item | Value |
|---|---|
| Class | perf-efficient: high performance at modest area |
| Members | granite (DDR2 / LPDDR2), gabbro (DDR3), diorite (DDR4; RTL since 2026-12-29, simulation only, no board; LPDDR4 not implemented) |
| RTL | `perf-efficient-ip/<member>/` (composition core, top, package, registers) and `common-ip/rtl/` (every shared block) |
| Documented tree | commit ae51a748f with the fixes of 2026-12-27 applied; the diorite statements, the working tree of 2026-12-29 (uncommitted) |
| File name | `HAS_perf-efficient-class_v<rev>.pdf` |

: Table 2.1: Document summary

## How claims are sourced

Every statement in this book comes from one of four places, and says which:

- **RTL**, cited `file:line`. Paths are relative to
  `projects/components/mem-ctrl-ip/` unless they start `rtl/`, `projects/` or
  `vault/`, which are repository-root paths. Line numbers are those of the
  documented tree.
- **A measured result**, given in absolute units with its results file or
  tracker item and its date. Where two builds are compared, both numbers are
  shown side by side; no ratio stands in for them.
- **A ruling** of the Micro Architect, with its date and the tracker item,
  commit, handbook note or RTL comment that records it. Where none of those
  gives the date, the ruling is marked "date not recorded". The rulings the
  book relies on are collected in Table 14.4.
- **An open question**, listed in [Open questions](../ch12_open/01_open_questions.md).

Short path names used throughout:

| Short | File |
|---|---|
| ST | `common-ip/rtl/fub/mc_bank_fifo_store.sv` |
| SB | `common-ip/rtl/macro/mc_store_bank_fifo.sv` |
| AB | `common-ip/rtl/fub/mc_cmd_arb_bank.sv` |
| SP | `common-ip/rtl/macro/mc_scheduler_plane.sv` |
| RR | `common-ip/rtl/fub/mc_rd_return_ring.sv` |
| PK | `common-ip/rtl/includes/mc_common_pkg.sv` |
| AF | `rtl/amba/gaxi/gaxi_age_fifo_sync.sv` |
| GC | `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv` |
| BC | `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv` |
| DC | `perf-efficient-ip/diorite-ddr4-lpddr4/rtl/top/diorite_core.sv` |
| GCT | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv` |
| TRK | `vault/tracking/projects/components/mem-ctrl-ip/` |

: Table 2.2: Short path names

## The documented tree

The documented tree is commit ae51a748f with the fixes of 2026-12-27
applied, and with the single axi4-plane of the same date. The single
axi4-plane is a change of structure, not a fix: `mc_axi4_plane` is one
module for every controller and hands records to the storage-plane; granite
and gabbro build it with the read return ring and put `mc_store_bank_fifo`
behind it, which expands each record into one queue entry per DRAM burst in
front of the unchanged `mc_bank_fifo_store` (GC:491-511, GC:618-638;
BC:585-605, BC:710-730). Chapters 4, 7 and 8 describe it. The fixes that
concern this class:

- **`CAL_STATUS.cal_busy` on granite** (granite BUG-002). The training
  plane has an output `dq_cal_busy_o`, the LPDDR2 DQ calibration's own busy,
  and granite's core drives `cal_busy_o` from it. The plane's `cal_busy_o`
  (ZQ busy, or the DQ calibration's quiet window) goes only to the scheduler
  plane's maintenance-busy input
  (`common-ip/rtl/macro/mc_training_plane.sv:78-79`, `:326-327`; GC:438,
  GC:1005, GC:1063-1064).
- **The tRTW floor on granite.** The floor is a 9-bit sum clamped to 0 to
  255, the form gabbro already had
  (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:498-509`).
- **The command-history scoreboard.** The scheduler plane's optional
  scoreboard also takes the row lane's ACT and PRE (SP:2006-2032). Neither
  member builds the scoreboard (GC:777, BC:992).
- **granite's board constraints.** `PERF_QDEPTH_CFG` is in the list of
  configuration registers declared false paths
  (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/fpga/constraints/ddr2_char_top.xdc:354-355`).

The other fixes of that date are to the research class: the record CAMs'
aging flag, and the build options and board constraints of the
research-class DDR2 rig. This class builds none of that logic. gabbro's own
RTL is unchanged by the fixes.

No build, board run or formal run with the fixes or with the single
axi4-plane is on record in this book: every board, timing and area number
in it was measured on a tree before them.

The scheduler statements of this book (the settings files, the binding at
the plane instance, the scheduler registers and the line citations into
the cores) describe the tree with the scheduler settings files of
2026-12-28 (commit 28a9e041e) and the scheduler convergence of the same
day (memory-controllers MC-063) applied. MC-063 changed no setting value
that existed before it; what it changed is stated where it applies, with
the old and the new value. No build, board run or formal run with MC-063
is on record in this book.

The diorite statements of this book (Chapter 11, and diorite's rows in the
other chapters) describe the working tree of 2026-12-29, which is not
committed: `diorite_core`, `diorite_top_geared`, `diorite_pkg`,
`diorite_csr.rdl`, and the DDR4 technology blocks moved into `common-ip` as
`mc_xddr4_*` (memory-controllers MC-066 step 1). diorite has run in
simulation only: its macro suite 5 passed and its top suite 11 passed at
the func level from a clean build, and lint reports 0 errors on
`diorite_core` and `diorite_top_geared`. No FULL-level run, formal run,
synthesis, timing run or board run exists for it, and there is no DDR4
board target.

## Status words

Each technology chapter uses four terms, and only these, for the state of a
member or a feature:

| Word | Meaning |
|---|---|
| Board-proven | RTL exists, the suites pass, and a board run with 0 mismatched beats is on record (results file cited) |
| Simulated only | RTL exists and a test exercises it, but no board run is on record |
| Planned | No RTL. A document or a directory states the intent |
| Not built | The member does not build it |

: Table 2.3: Status words

## Abbreviations

| Abbreviation | Meaning |
|---|---|
| ACT | Activate (open a row) |
| AP | Auto-precharge |
| AR, R | AXI4 read address channel, read data channel |
| AW, W, B | AXI4 write address, write data, write response channels |
| AxLEN | AXI4 burst length field (the AXI side; BL is the DRAM side) |
| BL | DRAM burst length (mode register) |
| CAM | Content-addressable memory |
| CKE | Clock enable |
| COL | A column command (RD or WR) |
| CSR | Control and status register |
| DFI | DDR PHY Interface |
| DQ, DQS | Data, data strobe |
| FIFO | First-in first-out queue |
| FR-FCFS | First-ready, first-come-first-served |
| HAS | Hardware Architecture Specification |
| JEDEC | The DRAM standards body; here, its timing rules |
| LUT, FF | Look-up table, flip-flop |
| MAS | Micro-Architecture Specification |
| MR, MRS, MRW, MRR | Mode register; mode register set, write, read |
| ODT | On-die termination |
| PHY | Physical layer block between DFI and the DRAM pins |
| PRE, PREA | Precharge (close a row); precharge all banks |
| REF | Refresh |
| RTL | Register-transfer level |
| SKU | A named board build of a controller |
| WHS, WNS | Worst hold slack, worst negative (setup) slack |
| ZQ, ZQCL, ZQCS | Output-driver calibration; long, short |

: Table 2.4: Abbreviations

## Revision history

| Revision | Date | Change |
|---|---|---|
| 0.1 | 2026-12-27 | First edition |
| 0.1 | 2026-12-29 | diorite has RTL: Chapter 11 rewritten from the RTL, diorite's rows added in the other chapters. The book stays at 0.1 |

: Table 2.5: Revision history
