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


# Area, Timing and Status

This chapter records what has been measured on pumice: area by block, timing
closure, board characterization, and the state of the simulation and formal
suites. Every figure names its source and date.

## Block diagram

### Figure 18.1: pumice controller area by block, routed LUT on the Nexys A7 at 75 MHz, commit b1a0f1b84

![pumice controller area by block, routed LUT on the Nexys A7 at 75 MHz, commit b1a0f1b84](../assets/graphviz/92_pumice_area_by_block.png)

**Source:** [92_pumice_area_by_block.dot](../assets/graphviz/92_pumice_area_by_block.dot)

The figure is the controller hierarchy with the routed LUT count of each
block. Requests enter at the top; the two record CAMs in the second row hold
most of the area. The column on the right is the register block and the init
plane.

The numbers are from the build of 2026-12-18 at commit b1a0f1b84, which is
older than the documented tree (commit ae51a748f with the fixes of
2026-12-27 applied). Flop counts were recorded only for
the controller as a whole, so the boxes carry LUT only.

## How the figures were taken

`<rig>` stands for `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2` and
`<trk>` for `vault/tracking/projects/components/mem-ctrl-ip`.

| Kind | Method | Record |
|---|---|---|
| FPGA area | `report_utilization -hierarchical` on the routed checkpoint, Vivado 2025.1, part xc7a100tcsg324-1, 75 MHz board SKU | `<rig>/ddr2-characterization/char_results/compare_three_way_2026-12-22.md` section 5.1. The checkpoint is not committed; the document is the record |
| FPGA timing | Routed timing summary with 0.2 ns setup uncertainty on the system clock | Tracker items named in Table 18.4 |
| Standard-cell area | yosys 0.62 with yosys-slang, ASAP7 RVT, typical corner, 1 ns target, cell area only | Same document section 5.3; `<rig>/ddr2-characterization/char_results/csv/asap7_area_2026-12-22.csv` lines 44-57; memory-controllers ISSUE-026 |
| Board throughput | Host characterization run on the Nexys A7, `--txn-scale 4000` | `<rig>/ddr2-characterization/char_results/csv/char_pumice_sku75b21_*_2026-12-21.csv` |
| Simulation and formal | Suite totals as recorded when run | Tracker items named in Table 18.9 |

: Table 18.1: How each kind of figure was taken

The documented tree is commit ae51a748f with the fixes of 2026-12-27 and the
scheduler convergence of 2026-12-28 (MC-063) applied
([Document information](../ch00_front_matter/00_document_info.md)). No formal
run has been made on it, or on ae51a748f itself. It has one Vivado build and
one board pass, from the uncommitted working tree: "The scheduler
convergence build, 2026-12-28 (MC-063)" below (Table 18.7); the section
before it holds the build and board pass of the single axi4-plane tree of
2026-12-27. Every other area, timing, board and formal number in this
chapter was measured on an older tree, and each table names that tree by
commit. The simulation suites run on the documented tree are in Table 18.8.
The newest commit with a pumice
build and board run is 1dd9527ec (2026-12-21). Between it and commit
ae51a748f no RTL file under the pumice directory changed in content (the
directory was moved by commit acdf31cdd on 2026-12-24, and two DV scripts and
one performance test changed). Three shared RTL files that pumice elaborates
did change in logic: `mc_cmd_arb_bank.sv`, `mc_scheduler_plane.sv` and
`mc_common_pkg.sv` (memory-controllers MC-058); `mc_ocelus_plane.sv` changed
in one comment line. The fixes of 2026-12-27 then change logic in
`pumice_top.sv`, `pumice_core.sv`, `mc_rec_wr_cam.sv`, `mc_rec_rd_cam.sv`,
`mc_scheduler_plane.sv` and `mc_training_plane.sv`, and change the board
top, the project script and the board constraint file.

## Area by block, FPGA

| Block | Instance | LUT |
|---|---|---|
| Controller | `pumice_top_geared` `u_ctrl` | 26,836 |
| Core | `pumice_core` | 26,186 |
| CSR block | `pumice_csr` `u_csr` | 668 |
| Record store, total | CAMs and head records | 19,085 |
| Read record CAM | `mc_rec_rd_cam` `u_rd_cam` | 8,402 |
| Write record CAM | `mc_rec_wr_cam` `u_wr_cam` | 8,400 |
| Write CAM fill queue (inside the write CAM) | | 1,655 |
| Write CAM control (inside the write CAM) | | about 1,550 |
| Write head records | `mc_bank_head_records` `u_wr_heads` | 1,337 |
| Read head records | `mc_bank_head_records` `u_rd_heads` | 946 |
| Scheduler plane, total | `mc_scheduler_plane` `u_sched_plane` | 5,566 |
| Bank pick (inside the scheduler plane) | `mc_cmd_arb_bank` | 1,578 |
| AXI intakes and read return | `mc_rec_wr_intake`, `mc_rec_rd_intake`, `mc_rec_rd_return` | 960 |
| DFI plane | `mc_dfi_2p1_plane` `u_dfi_plane` | 458 |
| Init plane | `mc_init_plane` `u_init_plane` | 122 |

: Table 18.2: Routed LUT by block, 75 MHz board SKU, commit b1a0f1b84, 2026-12-18

The controller as a whole: 26,836 LUT of which 360 are LUT RAM, 10,155 flops,
2 RAMB36, 0 RAMB18, 0 DSP. The whole board design, with the engines, the UART
bridge and the PHY, is 53,342 LUT, 84.1 percent of the device, in 98.2 percent
of the slices. For contrast, the granite controller in the same document
(75 MHz build, commit d553caf7a) is 7,982 LUT and 5,715 flops.

Per-block flop counts: not measured. Training plane: not listed in the
record. Width converters: bypassed in this build (host width equals core
width), so they contribute nothing.

The utilization report committed under `<rig>/build-perf/fpga/reports/` is not
this build. It is dated 2026-12-09, is not hierarchical, and is a build from
before the record store RTL was committed (e16cf6c1d, 2026-12-12,
memory-controllers MC-043): 51,871 slice LUT, 39,726 slice registers for the
whole board design, worst setup slack +0.068 ns
(`utilization_impl.txt:35-40`, `timing_summary.txt:156`). That slack equals
the b1a0f1b84 figure in Table 18.4 by coincidence; the two are different
builds.

## Area by block, ASAP7

| Block | Area (um^2) | Flops |
|---|---|---|
| pumice core, total | 38,179.3 | 38,790 |
| DFI plane and crossing | 17,034.1 | 23,432 |
| Record store | 5,953.7 (689.1 memory) | 5,002 |
| Head records | 4,899.8 | 1,968 |
| Read return | 1,947.0 (969.1 memory) | 1,290 |
| AXI intakes | 1,656.4 | 1,568 |
| Glue | 1,430.6 | 1,322 |
| Pick core | 1,382.9 | 678 |
| CSR block | 1,096.3 | 941 |
| Command release FIFO | 1,016.7 | 1,083 |
| Bank timers | 937.0 | 704 |
| Page policy | 824.8 | 802 |
| Width converters (outside the core) | 10,707.9 | 9,843 |
| Whole top | 48,887.1 | 48,633 |

: Table 18.3: ASAP7 cell area by block, pumice at commit b1a0f1b84, run of 2026-12-22

Of the core total, flops are 14,139.0 um^2, combinational cells 22,382.1 um^2
and memory 1,658.2 um^2. The granite core in the same run is 16,479.4 um^2 and
16,453 flops.

The record states that the run uses the board parameters (64-bit host, DFI
1:2, DRAM burst length 4, 13-bit rows, 64 reads in flight, `HAS_LPDDR2=0`,
`DFI_CDC_EN=0`). Its results nevertheless carry width converters and DFI
clock-crossing FIFOs, which the board build does not elaborate (see "Open
questions and stale comments"), so the table is not taken as the board
geometry. ASAP7 timing: not measured.

## Timing

All rows are the 75 MHz board SKU, routed, with the 0.2 ns setup uncertainty.

| Commit, date | Build tag or directive | Worst setup slack (ns) | Worst hold slack (ns) | Source |
|---|---|---|---|---|
| MC-049 change, 2026-12-15 | `AltSpreadLogic_high` | +0.047 | not recorded | MC-049.md:54-58 |
| MC-049 change, 2026-12-15 | `ExtraTimingOpt` | +0.365 (before the change -0.072) | not recorded | same |
| MC-049 change, 2026-12-15 | `ExtraNetDelay_high` | +0.330 (before the change -0.261) | not recorded | same |
| c0d1128fd, 2026-12-17 | `sku75fin` | +0.039 | not recorded | BUG-016.md:73 |
| b1a0f1b84, 2026-12-18 | `sku75b20`, `ExtraTimingOpt` | +0.068 | +0.026 | BUG-020.md:94-96 |
| 1dd9527ec, 2026-12-21 | `b21` | +0.014 | not recorded | BUG-021.md:51-52 |
| 1dd9527ec controller RTL with the harness pair gate (committed as f55330a16), 2026-12-21 to 22 | `b14` | +0.058 (total negative slack 0) | +0.029 | MC-054.md:326-332 |

: Table 18.4: Routed timing of the pumice 75 MHz board SKU

MC, BUG and ISSUE numbers in this chapter are memory-controllers items; the files are under `<trk>/memory-controllers/` (`task/`, `bug/`, `issue/`). Every row
is older than the documented tree. Timing at the documented tree is in
Table 18.7: +0.070 ns, met.

100 MHz: there is no pumice board point. The only 100 MHz report in the tree
is dated 2026-10-27 and fails, worst setup slack -9.005 ns with 22,755
failing endpoints (`<rig>/build-perf/fpga/reports_sys100_2026-10-27`); it
predates the present storage and scheduler and says nothing about the
documented design.

## Board characterization

The newest pumice board run is tag `sku75b21`, 2026-12-21, on the bitstream
from commit 1dd9527ec at 75 MHz. Its CSVs hold 289 rows covering 285 distinct
cells (profile, preset, scenario); every row reports ok and none reports a
data mismatch. The bus peak at this clock and width is 600 MB/s each way.
Table 18.5 gives the `defaults` preset.

| Profile | Scenario | Write MB/s | Read MB/s | Read latency mean (cycles) | Read latency max (cycles) |
|---|---|---|---|---|---|
| every | incremental_bl8 | 579.12 | 578.50 | 182.95 | 199 |
| every | row_major_bl8 | 578.43 | 580.48 | 182.41 | 196 |
| every | col_major_bl4 | 233.84 | 290.24 | 186.48 | 203 |
| every | col_major_bl8 | 332.88 | 385.62 | 269.94 | 282 |
| every | col_major_bl16 | 423.38 | 464.94 | 434.07 | 442 |
| every | col_major_interleaved_bl4 | 578.41 | 570.20 | 101.18 | 127 |
| every | col_major_interleaved_bl8 | 574.35 | 574.32 | 184.12 | 203 |
| every | col_major_interleaved_bl16 | 574.36 | 574.34 | 351.23 | 362 |
| windows | mixed_bl8 | 275.74 | 424.28 | not recorded | not recorded |
| windows | row_thrash_bl8 | 574.35 | 577.50 | 183.24 | 206 |
| windows | random_bl8 | 540.20 | 572.54 | 184.71 | 224 |
| concurrent | incremental_bl8 | 269.35 | 269.35 | 355.98 | 787 |
| concurrent | row_major_bl8 | 266.89 | 266.89 | 360.46 | 470 |
| concurrent | col_major_bl8 | 169.99 | 169.99 | 526.59 | 574 |
| concurrent | col_major_interleaved_bl8 | 284.44 | 284.44 | 246.25 | 359 |
| multigen | incremental_bl8 | 174.24 | 348.49 | 300.15 | 843 |
| multigen | row_major_bl8 | 180.96 | 361.91 | 288.88 | 491 |
| multigen | col_major_bl8 | 116.54 | 233.09 | 447.27 | 574 |
| multigen | col_major_interleaved_bl8 | 189.05 | 378.10 | 245.07 | 358 |
| half_threads | half_pair_thr1 | 289.37 | 289.37 | 29.90 | 49 |
| half_threads | half_pair_thr4 | 287.93 | 288.05 | 37.86 | 61 |

: Table 18.5: Board throughput and read latency, `defaults` preset, run `sku75b21`, 2026-12-21

The run of 2026-12-18 on commit b1a0f1b84 (tag `sku75b20`), which is the
pumice data in the comparison document, is within 0.12 MB/s of these values on
the cells of Table 18.5, with 289 rows and no mismatch
(`char_pumice_sku75b20_*_2026-12-18.csv`).

The per-cell hash passes of memory-controllers MC-054 on the same commit
(2026-12-21, `char_pumice_sku75m54_mc054_*`) ran 264 cells clean
(MC-054.md:239), and the two harness builds that followed, `b13` and `b14`,
ran 288 and 216 cells, all ok (MC-054.md:336-337).

Board run at the documented tree: run `sku75mc063`, 2026-12-28, in "The
scheduler convergence build, 2026-12-28 (MC-063)" below. Board run with performance
counters: not possible, since no board build carries them
([Configuration and Builds](../ch09_configuration/01_builds.md)).

## The single axi4-plane build, 2026-12-27

The numbers above this section were taken before pumice's `mc_axi4_rec_plane` was split into the single `mc_axi4_plane` and the `mc_store_cam` storage-plane, and before the partial-burst padding moved from the write record CAM into the axi4-plane (`mc_rec_wr_pad`). This section repeats the measurements on the new RTL (working tree of 2026-12-27, not yet committed).

Simulation, the 285-cell performance suite at seed 0, old tree against new tree run back to back on the same day (`pumice_char_perf_axi1_old.csv`, `pumice_char_perf_axi1_new.csv`): every one of the 285 cells is identical in write bandwidth, read bandwidth, mean and worst read latency, and mean and worst write latency. Means over the 285 cells, old and new alike: write 305.69 MB/s, read 317.11 MB/s, read latency 105.90 cycles mean and 134.04 worst, write latency 12.46 cycles mean and 23.47 worst. No cell mismatched in either run.

| Measure | Old | New, `sku75axi1` |
|---|---|---|
| Routed worst setup slack, 75 MHz, `ExtraTimingOpt` | +0.058 ns (`b14`, 2026-12-21) | +0.090 ns |
| Routed worst hold slack | +0.029 ns | +0.018 ns |
| Whole design, LUT / FF | not recorded for `b14` | 53,325 / 37,894 |
| Board cells run, clean, mismatched | 285, 285, 0 (`sku75b21`, 2026-12-21) | 285, 285, 0 |
| Board write bandwidth, mean of 285 cells | 295.8 MB/s | 305.8 MB/s |
| Board read bandwidth, mean of 285 cells | 309.6 MB/s | 317.3 MB/s |
| Board total bandwidth, mean of 285 cells | 605.4 MB/s | 623.1 MB/s |
| Board read latency, mean of the per-cell means | 114.1 cycles | 113.3 cycles |
| Board read latency, mean of the per-cell worst | 142.7 cycles | 143.4 cycles |

: Table 18.6: pumice on the single axi4-plane, Nexys A7, 75 MHz

The board comparison is not a pure before and after: the old pass is the 2026-12-21 one, and controller RTL changed between it and the tree the plane was split from. The simulation pair above is the pure comparison, and it shows no difference. On the board, 273 of the 285 cells moved by less than 2 percent in total bandwidth and no cell fell by 2 percent or more; the largest fall is `half_gap/close_page/half_pair_gap0`, 566.1 to 561.9 MB/s. Twelve cells rose by 2 percent or more, all in the `every` profile (`col_major_bl4` and `col_major_bl8_multiid` under each paging preset among them: 524.1 to 1,115.6 MB/s and 718.5 to 1,143.2 MB/s). The simulation already shows those cells at the higher value on both trees, so the 2026-12-21 board numbers for them belong to the older RTL, not to this change. The worst setup slack of +0.090 ns is inside the 0.2 ns placement spread; it is met, not margin.

Component suites on this tree, each from `make clean-all` with `make run-all-func-parallel`, 2026-12-27: `common-ip/dv/tests/fub` 280 passed; `common-ip/dv/tests/macro` 81 passed, 1 skipped, 6 expected failures; granite top 47 passed, 5 skipped, 1 expected failure; gabbro top 39 passed; pumice top 310 passed, 4 skipped.

Per-cell table: `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/csv/char_pumice_board_axi1_old_vs_new_2026-12-27.csv`.

## The scheduler convergence build, 2026-12-28 (MC-063)

This section repeats the build and the board pass with the scheduler convergence (memory-controllers MC-063) applied. The bitstream was built from the MC-063 working tree, which is not committed. Old is the last build before it, `sku75axi1` of 2026-12-27 (the section above); new is `sku75mc063`. Both board runs used `--txn-scale 4000` and the same eight profiles. Bandwidth is the mean over the cells of write plus read MB/s.

| Measure | Old, `sku75axi1` (2026-12-27) | New, `sku75mc063` (2026-12-28) |
|---|---|---|
| Routed worst setup slack, 75 MHz | +0.090 ns | +0.070 ns |
| Whole design, LUT | 53,325 | 53,568 |
| Whole design, FF | 37,894 | 38,017 |
| Board cells run, mismatched | 285, 0 | 285, 0 |
| Board total bandwidth, mean of 285 cells | 623.1 MB/s | 623.1 MB/s |
| Cells whose total moved 2 percent or more | | 0 |

: Table 18.7: pumice with the scheduler convergence (MC-063), Nexys A7, 75 MHz, against the single axi4-plane build

The board bandwidth did not move: the mean is the same and no cell moved by 2 percent or more. The design grew by 243 LUT and 123 FF. The worst setup slack is met in both builds and is under the 0.2 ns budget in both; it is met, not margin.

A second build followed the same day (`sku75mc063b`, uncommitted). It carries the fix of memory-controllers BUG-023 to the knob latch and the removal of six unread `pumice_core` parameters, and makes no register change. Routed: LUT 53,568 to 53,501, FF 38,017 to 38,029, worst setup slack +0.070 to +0.091 ns, still under the 0.2 ns budget. Board, by ruling a subset: the `every`, `windows` and `concurrent` profiles, 85 cells, 0 mismatches, mean total bandwidth 1,039.5 to 1,039.5 MB/s against the same cells of `sku75mc063`, 0 cells moved 2 percent or more. Per-cell table: `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/csv/char_pumice_board_mc063b_subset_old_vs_new_2026-12-28.csv`. The latch fix itself has no board evidence (the latched value cannot be read back); its evidence is `test_mc_sched_knob_latch.py`. A third build (`sku75mc063c`) changes only the board constraints: the two fast-release bits of `SCHED_POLICY` and the knob latch inputs are timed paths (memory-controllers ISSUE-033). Routed: LUT 53,501 to 53,545, FF 38,029 to 38,029, worst setup slack +0.091 to +0.031 ns, under the 0.2 ns budget and accepted by the Micro Architect on 2026-12-28. Board, the same 85 cells: 0 mismatches, 1,039.5 to 1,039.5 MB/s, mean read latency 205.2 to 205.2 cycles, 0 cells moved 2 percent or more.

Per-cell table: `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/csv/char_pumice_board_mc063_old_vs_new_2026-12-28.csv`.

## Status

| Item | State | Date | Source |
|---|---|---|---|
| pumice simulation suite | 308 passed, 0 reruns, at commit 1dd9527ec | 2026-12-21 | BUG-021.md:49-50 |
| pumice suite, both geometries | 612 passed (305 at the board geometry), at commit b1a0f1b84 | 2026-12-18 | BUG-020.md:89-91 |
| Shared block suite (`common-ip` fub) | 276 passed at 1dd9527ec | 2026-12-21 | BUG-021.md:49-50 |
| Shared macro suite (`common-ip` macro) | 70 passed, 6 expected failures, on the MC-058 change set | 2026-12-26 | MC-058.md:405 |
| Simulation performance cells | 285 cells byte-identical before and after the 1dd9527ec change set | 2026-12-21 | BUG-021.md:53-54 |
| pumice suite at the documented tree, default geometry | 310 passed | 2026-12-27 | [Document information](../ch00_front_matter/00_document_info.md) |
| pumice top suite at the documented tree, board geometry | 309 passed, 4 skipped, 1 expected failure | 2026-12-27 | same |
| Shared block suite (`common-ip` fub) at the documented tree | 280 passed | 2026-12-27 | same |
| Shared macro suite (`common-ip` macro) at the documented tree | 70 passed, 6 expected failures | 2026-12-27 | same |
| Board, 75 MHz | 289 rows, 285 distinct cells, all ok, 0 mismatches, at 1dd9527ec | 2026-12-21 | `char_pumice_sku75b21_*` |
| Timing, 75 MHz | Met, +0.014 ns at 1dd9527ec | 2026-12-21 | BUG-021.md:51-52 |
| pumice macro suite with the scheduler convergence (MC-063), func level, from clean | 82 passed | 2026-12-28 | chapter 17, Table 17.13 |
| Shared macro suite (`common-ip` macro) with the scheduler convergence, func level, from clean | 252 passed, 1 skipped, 6 expected failures | 2026-12-28 | chapter 17 |
| pumice top suite with the scheduler convergence | 311 passed, 4 skipped, 0 failed | 2026-12-28 | from clean, func level |
| Board, 75 MHz, with the scheduler convergence (uncommitted tree) | 285 cells, 0 mismatches, run `sku75mc063` | 2026-12-28 | Table 18.7 |
| Timing, 75 MHz, with the scheduler convergence (uncommitted tree) | Met, +0.070 ns | 2026-12-28 | Table 18.7 |
| pumice tracker | No open or active item; TASK-033, TASK-042, TASK-043 deferred | 2026-12-27 | `<trk>/research-ip/pumice-ddr2-lpddr2` |

: Table 18.8: Test, board and tracker status

Formal proofs are on the shared blocks under `formal/mc_common/`; the
directory `formal/pumice/` is empty, so there is no proof at the pumice top.
Table 18.9 is the last recorded pass, at commit f55330a16 on 2026-12-22
(bounded model checking, bitwuzla, 3 hour limit per task).

| Block | Task | Depth | Result | Time (s) |
|---|---|---|---|---|
| `mc_cmd_arb_bank` | equiv | 20 | pass | 684 |
| `mc_cmd_release` | span_ready1 | 28 | pass | 295 |
| `mc_cmd_release` | idle_ready1 | 44 | pass | 358 |
| `mc_dir_adapt` | serve | 40 | pass | 5,985 |
| `mc_dir_adapt` | serve_drain | 40 | pass | 5,859 |
| `mc_rec_pick` | exact | 20 | pass | 4,848 |
| `mc_rec_pick` | exact_hr | 20 | pass | 3,201 |
| `mc_rec_pick` | lock_hr | 20 | pass | 500 |
| `mc_row_lane` | bank, nolane | 20 | pass | 306 |
| `mc_row_lane` | frfcfs, nolane | 20 | pass | 248 |
| `mc_rec_pick` | noap | 20 asked; clean through step 14, did not finish | open | 3 hour limit |
| `mc_rec_pick` | noap_hr | 20 asked; clean through step 15, did not finish | open | 3 hour limit |

: Table 18.9: Formal pass of 2026-12-22 on the shared blocks (BUG-021.md:75-97)

The two unfinished tasks are the standing depth gap of memory-controllers
ISSUE-016. The 2026-12-21 pass before it covered the other 16
`mc_cmd_arb_bank` tasks, `mc_streak_rec`, the `mc_cmd_release` covers and the
remaining `mc_dir_adapt` and `mc_rec_pick` tasks, all passing, with the
mutants failing as they should (BUG-021.md:59-68).

`mc_cmd_arb_bank.sv` changed after this pass (memory-controllers MC-058).
Formal on it at the documented tree: not measured. No formal run has been
made with the fixes of 2026-12-27 or with the scheduler convergence of
2026-12-28. The board result for MC-063 is in "The scheduler convergence
build, 2026-12-28 (MC-063)" above (Table 18.7).

## Not measured

- Any formal result, per-block area or hold slack at the documented tree
  (commit ae51a748f with the fixes of 2026-12-27 and the scheduler
  convergence applied). Its one build and board pass are in Table 18.7; of
  simulation, only the suites in Table 18.8 have been run on it.
- Per-block flop counts on the FPGA.
- The LUT count of the training plane and of the performance counters.
- A pumice board point at 100 MHz.
- ASAP7 timing, and ASAP7 area at the board geometry.
- Power.

## Open questions and stale comments

- The core and CSR block figures in the record sum to 26,854 LUT; the
  controller total is 26,836. The record does not explain the 18 LUT.
- The ASAP7 record states the board parameters (64-bit host, `DFI_CDC_EN=0`;
  comparison document section 5.3), but its results do not fit them: the
  width converters have 10,707.9 um^2, the DFI plane holds 23,432 flops that
  ISSUE-026 calls clock-crossing FIFOs, and the memories it quotes are a
  128 x 131 read return memory and a 32 x 144 write CAM memory. With the host
  width equal to the DFI word, `pumice_top_geared` builds no converter
  (`pumice_top_geared.sv:259`), and its defaults are a 128-bit host and
  `DFI_CDC_EN = 1` (`pumice_top_geared.sv:83`, `:102`). The command line of
  the run is not recorded (`asap7_area.py` takes the parameters as `-G`
  arguments), so which parameters were in fact applied is not known.
- `<rig>/build-perf/fpga/reports/` holds the 2026-12-09 report set and no
  report of the documented design. The reports of the builds in Table 18.4
  are not committed.
- `<rig>/stable/MANIFEST.md` describes an older stable slot
  (20,810 LUT, worst slack +0.050 ns) whose source tree is not pinned; it is
  history.
- `projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/reports/area/pumice_baseline_area.csv` (2026-10-09) predates the
  record store and does not describe the documented design.
- The constraint file comment gives the pumice 75 MHz slack band as +0.083 to
  +0.230 ns (`<rig>/build-perf/fpga/constraints/ddr2_char_top.xdc:326-336`); the builds in Table 18.4 are
  outside it.
