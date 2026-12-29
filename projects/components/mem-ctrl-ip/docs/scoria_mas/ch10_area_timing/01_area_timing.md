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


# Area, Timing and Board Results

The chapter is a dated record of three builds of the single axi4-plane tree on the Genesys2 at 100 MHz, each run through the eight granite profiles at transaction scale 4000: the first build (2026-12-27, `sku100axi1`), the build with three knob resets at pumice's values (2026-12-28, `sku100conv`), and the build with every scheduler setting at pumice's value (2026-12-28, `sku100align`), which is the current one. Each section says which build its numbers are from; the current reset values are those of the last section. No number from an earlier scoria build is carried forward as current; the last pass of the old stack (`sku100hr`, 2026-12-06: the per-burst plane and the BANK_PICK pick core on the head-record CAM store, one CAM entry per DRAM burst, 16 entries per direction) appears only as the "old" column.

Every number in this chapter is from before memory-controllers MC-063
(2026-12-28). The MC-063 tree has one build and one board pass, which is not in the sections below: scoria on the Genesys2 at 100 MHz, old `sku100align`, new `sku100mc063`, both from uncommitted trees: 189 cells, 0 mismatches; mean total bandwidth 3,569.9 to 3,569.4 MB/s; 0 cells moved 2 percent or more; routed LUT 67,161 to 67,669, FF 51,008 to 51,112, worst setup slack +0.595 to +0.731 ns (the convergence chapter of the common-ip MAS, "What was built and measured"). A second build the same day (`sku100mc063b`: the knob latch fix of memory-controllers BUG-023, and `DFI_PHASE.gear_ratio` made read-only) ran all eight profiles against `sku100mc063`: 189 cells, 0 mismatches, 3,569.4 to 3,570.3 MB/s, 0 cells moved 2 percent or more; routed LUT 67,669 to 67,699, FF 51,112 to 51,109, worst setup slack +0.731 to +0.599 ns. A third build (`sku100mc063c`) changes only the board constraints (the two fast-release bits and the knob latch inputs are timed paths, memory-controllers ISSUE-033): 189 cells, 0 mismatches, 3,570.3 to 3,569.0 MB/s; slack +0.599 to +0.480 ns; two `half_pair_gap0` cells read about 2,900 MB/s where they read about 2,995, which two reruns on the same bitstream showed to be run-to-run spread (the convergence chapter, Table 19.14 of the common-ip MAS). The chapter
names registers as they were when the builds were measured:
`SCHED_KNOBS.bank_rd_prio` is now `SCHED_POLICY.dir_mode`, and
`SCHED_BANK_DIR` is now `SCHED_DIR_RP`. Where a section says one setting
still differs from pumice's, that counts the 29 settings the file held then;
the file now has 57 and three differ (the scheduler chapter, Table 10.2).
The resets MC-063 changed (`SCHED_POLICY.dual_issue` 0 to 1,
`PAGE_TIMEOUT_CFG.tr_init` 2 to 0, read priority on from reset) are not in
any build measured here.

## Block diagram

The per-block figures below follow the instance tree of Figure 5.1 (the core chapter); no separate area figure is drawn for this edition.

## Timing and area

| Measure | Value |
|---|---|
| Clock | 100 MHz (`SYS_CLK_HZ` 100000000) |
| Routed worst setup slack | +0.685 ns |
| Routed total negative slack | 0 |
| Routed worst hold slack | +0.050 ns |
| Whole design, LUT | 66,672 of 203,800 |

: Table 19.1: Routed timing of the scoria 100 MHz board build, 2026-12-27

| Block | Instance | LUT | FF | RAMB36 |
|---|---|---|---|---|
| Controller | `u_ctrl` (`scoria_top_geared`) | 28,491 | 12,518 | 8 |
| Core | `u_core` (`scoria_core`) | 28,018 | 11,507 | 8 |
| axi4-plane | `u_axi_plane` (`mc_axi4_plane`) | 1,910 | 1,842 | 4 |
| Storage-plane | `u_store` (`mc_store_cam`) | 18,924 | 5,270 | 4 |
| Scheduler plane | `u_sched_plane` (`mc_scheduler_plane`) | 5,570 | 2,831 | 0 |

: Table 19.2: Routed area by block, scoria 100 MHz board build, 2026-12-27

The storage-plane is two thirds of the core's LUTs: the board port is 256 bits wide, and the write record CAM holds the write data of its records (16 records per direction on the board build).

## Board results

Leveling and the data smoke passed (8 start addresses across the 1 GiB plus the last byte). The characterization ran 189 cells; all 189 are clean, 0 mismatched. The bitstream programmed is the one this build produced (sha256 `35a295f18d423601...`); a first pass on 2026-12-27 programmed the 2026-12-06 bitstream by mistake and its numbers were discarded.

| Profile | Cells | Write MB/s, old | Write MB/s, new | Read MB/s, old | Read MB/s, new | Read latency mean, old | new | Read latency worst, old | new |
|---|---|---|---|---|---|---|---|---|---|
| `every` | 68 | 1,776.8 | 2,181.6 | 1,897.9 | 2,300.7 | 131.7 | 231.5 | 170.5 | 260.6 |
| `windows` | 9 | 1,528.3 | 2,047.2 | 1,608.1 | 2,299.8 | 65.1 | 213.7 | 115.7 | 309.9 |
| `concurrent` | 8 | 1,101.8 | 1,236.8 | 1,101.8 | 1,236.8 | 134.1 | 435.2 | 231.9 | 503.4 |
| `multigen` | 8 | 711.9 | 822.8 | 1,423.9 | 1,645.5 | 110.5 | 357.8 | 295.9 | 558.9 |
| `half_burst` | 12 | 629.7 | 644.3 | 664.8 | 679.1 | 119.7 | 122.3 | 160.3 | 150.8 |
| `half_burst8` | 12 | 1,045.7 | 1,042.9 | 1,161.1 | 1,161.0 | 54.9 | 49.2 | 111.8 | 94.7 |
| `half_gap` | 24 | 340.8 | 340.3 | 403.5 | 404.2 | 145.3 | 151.0 | 166.5 | 169.3 |
| `half_threads` | 48 | 1,132.2 | 1,138.6 | 1,171.5 | 1,174.3 | 60.8 | 55.8 | 113.8 | 97.9 |
| All | 189 | 1,226.0 | 1,409.1 | 1,331.0 | 1,525.7 | 105.8 | 171.3 | 156.5 | 215.4 |

: Table 19.3: scoria board pass, old stack (`sku100hr`, 2026-12-06) against the single axi4-plane build (`sku100axi1`, 2026-12-27), 100 MHz, means over the cells of each profile; latency in cycles

This is not a like-for-like step: both passes run the BANK_PICK pick core, but the old pass held one CAM entry per DRAM burst behind the per-burst plane, and the new pass holds one record per AW or AR page chunk behind the single axi4-plane, with the record lock. 62 cells rose by 2 percent or more in total bandwidth, 33 fell, 94 moved less.

The rises are led by the `close_page` multi-burst cells, which the old stack ran slowly: `windows/close_page/row_thrash_bl8` 2,145.2 to 6,055.1 MB/s, `every/close_page/col_major_interleaved_bl16` 1,493.3 to 6,038.8, `every/close_page/incremental_bl8_multiid` 669.7 to 4,329.7.

The falls are in two groups, and neither was root-caused:

| Group | Cells | Example, total MB/s old to new | Read latency mean, old to new |
|---|---|---|---|
| Column-major traffic under the `defaults` and `open_page` presets | 15 (`every` 9, `concurrent` 2, `multigen` 2, plus `every/bank_interleave` 2) | `concurrent/open_page/col_major_bl8` 1,662.9 to 1,050.3; `multigen/open_page/col_major_bl8` 1,731.4 to 1,210.0; `every/bank_interleave/col_major_bl8` 4,629.4 to 4,069.7 | 169.8 to 1,036.4; 126.7 to 679.0; 66.4 to 91.9 |
| Single-burst `half_*` cells under `close_page` | 16 (`half_gap` 8, `half_burst` 4, `half_threads` 4) | `half_burst/close_page/half_pair` 315.4 to 288.7 | 205.7 to 219.8 |
| `windows`, `defaults` preset | 2 | `mixed_bl8` 2,051.4 to 1,417.3; `random_bl8` 2,789.1 to 2,637.0 | not recorded to 263.4; 111.7 to 138.3 |

: Table 19.4: The 33 cells that fell by 2 percent or more

Read latency is counted from the AR handshake, and the record intake accepts an AR earlier than the per-burst plane did (the granite book's area and timing chapter measures this with unchanged cycle counts). That accounts for a latency rise with unchanged bandwidth. It does not account for the column-major cells, where the bandwidth fell as well. The scheduler settings scoria ran at reset on this build differed from pumice's build values in three `SCHED_KNOBS` fields; the next section measures them.

The row-hit streak cap (`SCHED_FAIR_CFG`, reset on, cap 16 on this build; 32 since 2026-12-28) was checked in simulation on this tree with the board's `multigen` traffic shape: about 955 columns per 1,000 cycles, no fairness batch ended on the 1,023-cycle escape, and no record passed the 2,048-cycle age gate. Two top-suite cells (`multigen_row_major`, `multigen_incremental`) hold that.

Per-cell table: `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/results/csv/char_scoria_board_axi1_old_vs_new_2026-12-27.csv`.

## Board results with pumice's knob reset values (2026-12-28)

The build above reset `SCHED_KNOBS.bank_ap_drain_armed`, `bank_ap_sibling_hold` and `bank_row_fire_stale` to 0, where pumice builds all three at 1. They were first measured on that same bitstream by writing the register before each profile, then made the reset values and rebuilt (sha256 `48fdd36fa5992276...`, routed worst setup slack +0.678 ns, worst hold slack +0.036 ns, total negative slack 0). The Ramulator2 pumice model (DDR2 timings, 112 cells) priced the same three settings beforehand and named the same cell groups: mean total 954.5 MB/s with all three on, 861.4 with all three off.

| Pass on the 2026-12-27 bitstream | Mean total MB/s | Read latency mean | Cells up 2 percent or more against the baseline | Cells down |
|---|---|---|---|---|
| Baseline (all three 0) | 2,934.7 | 171.3 | | |
| Baseline repeated | 2,936.4 | 171.2 | 2 | 0 |
| `bank_ap_drain_armed` 1 | 2,964.9 | 168.7 | 12 | 0 |
| `bank_ap_sibling_hold` 1 | 3,504.1 | 147.1 | 54 | 0 |
| `bank_row_fire_stale` 1 | 2,991.1 | 157.6 | 66 | 1 |
| All three 1 | 3,571.8 | 134.9 | 79 | 0 |
| All three 1 and `bank_rd_prio` 1 | 3,570.0 | 140.4 | 79 | 1 |

: Table 19.5: Register A/B of the three knob resets, 189 cells each, all clean; total is write plus read; latency in cycles

| Profile | Cells | Total MB/s, old stack | resets 0 | resets 1 (rebuilt) | Read latency mean, old stack | resets 0 | resets 1 (rebuilt) |
|---|---|---|---|---|---|---|---|
| `every` | 68 | 3,674.7 | 4,483.1 | 5,335.2 | 131.7 | 231.5 | 200.4 |
| `windows` | 9 | 3,136.4 | 4,344.5 | 5,206.1 | 65.1 | 213.7 | 152.5 |
| `concurrent` | 8 | 2,203.7 | 2,473.6 | 2,583.1 | 134.1 | 435.2 | 290.4 |
| `multigen` | 8 | 2,135.8 | 2,468.3 | 2,534.3 | 110.5 | 357.9 | 308.0 |
| `half_burst` | 12 | 1,294.5 | 1,323.6 | 1,844.2 | 119.7 | 122.7 | 71.3 |
| `half_burst8` | 12 | 2,206.8 | 2,204.2 | 2,773.7 | 54.9 | 49.2 | 37.5 |
| `half_gap` | 24 | 744.2 | 742.6 | 978.6 | 145.3 | 150.9 | 113.0 |
| `half_threads` | 48 | 2,303.7 | 2,312.7 | 3,033.4 | 60.8 | 55.9 | 35.4 |
| All | 189 | 2,557.0 | 2,934.7 | 3,571.9 | 105.8 | 171.3 | 134.9 |

: Table 19.6: scoria board pass at reset values, old stack (`sku100hr`, 2026-12-06), the single axi4-plane build with the three resets at 0 (`sku100axi1b`) and the rebuilt bitstream with them at 1 (`sku100conv`, 2026-12-28); 189 cells clean, 0 mismatched in each

Against the old stack, 104 cells are now up by 2 percent or more and 4 are down. Of the 33 cells of Table 19.4, 29 are back within 2 percent of the old stack or above it, including all 16 single-burst `close_page` cells (sibling hold) and the `bank_interleave` column-major cells (row-fire stale mask: `every/bank_interleave/col_major_bl8` 4,629.4 to 4,069.6 to 4,869.5 MB/s).

Four cells remain below the old stack, all multi-generator column-major:

| Cell | Total MB/s, old stack | resets 0 | resets 1 | with `bank_rd_prio` 1 | Read latency mean, old stack | resets 1 | with `bank_rd_prio` 1 |
|---|---|---|---|---|---|---|---|
| `concurrent/defaults/col_major_bl8` | 1,554.6 | 951.8 | 1,423.7 | 1,680.4 | 180.3 | 513.0 | 589.0 |
| `concurrent/open_page/col_major_bl8` | 1,662.9 | 1,050.2 | 1,423.7 | 1,680.4 | 169.8 | 513.0 | 588.9 |
| `multigen/defaults/col_major_bl8` | 1,614.8 | 1,106.7 | 1,391.9 | 1,741.2 | 134.6 | 513.1 | 475.3 |
| `multigen/open_page/col_major_bl8` | 1,731.4 | 1,210.1 | 1,391.9 | 1,741.2 | 126.7 | 513.1 | 475.3 |

: Table 19.7: The four cells still below the old stack, and the effect of read priority on them

`SCHED_KNOBS.bank_rd_prio` (pumice builds read priority at 1) lifts those four above the old stack in bandwidth but not in latency, and it lowers three `windows` mixed cells: `open_page/mixed_bl8` 4,305.3 to 3,622.6 MB/s, `close_page/mixed_bl8` 4,305.3 to 3,623.1, `defaults/mixed_bl8` 3,755.8 to 3,554.7. Its reset value stayed 0 on this build; later on 2026-12-28 it became 1 with the rest of pumice's settings (the next section). The read latency of the four cells (about 513 cycles against 127 to 180) is not root-caused.

Per-cell tables: `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/results/csv/char_scoria_board_knobs_ab_2026-12-28.csv` (the register A/B) and `char_scoria_board_converged_old_vs_new_2026-12-28.csv` (the rebuilt bitstream).

## Board results at pumice's full settings (2026-12-28)

Later on 2026-12-28 the remaining scheduler settings were set to pumice's through the settings file `scoria_sched_cfg.svh` (the scheduler chapter): `SCHED_KNOBS.bank_rd_prio` reset 0 to 1, `SCHED_FAIR_CFG.streak_cap` reset 16 to 32, `FAST_REARM_SPAN` 0 to 1, and the `NUM_ENTRIES` default 8 to 16 (the board build already passed 16). The one value that still differs from pumice's is `RESTART_QUIESCE` 1. The bitstream was rebuilt (sha256 `153a3ac3908f8fa0...`) and the eight profiles run again at reset values (`sku100align`): 189 cells clean, 0 mismatched.

| Measure | Three-knob build (`sku100conv`) | Aligned build (`sku100align`) |
|---|---|---|
| Routed worst setup slack | +0.678 ns | +0.595 ns |
| Routed worst hold slack | +0.036 ns | +0.055 ns |
| Routed total negative slack | 0 | 0 |

: Table 19.8: Routed timing of the two 2026-12-28 scoria builds, 100 MHz

| Block | Instance | LUT, 2026-12-27 | LUT, aligned | FF, 2026-12-27 | FF, aligned | RAMB36, aligned |
|---|---|---|---|---|---|---|
| Whole design | `scoria_char_top` | 66,672 | 67,161 | not recorded | 51,008 | 8 |
| Controller | `u_ctrl` (`scoria_top_geared`) | 28,491 | 28,974 | 12,518 | 12,624 | 8 |
| Core | `u_core` (`scoria_core`) | 28,018 | 28,193 | 11,507 | 11,613 | 8 |
| axi4-plane | `u_axi_plane` (`mc_axi4_plane`) | 1,910 | 1,886 | 1,842 | 1,842 | 4 |
| Storage-plane | `u_store` (`mc_store_cam`) | 18,924 | 18,942 | 5,270 | 5,270 | 4 |
| Scheduler plane | `u_sched_plane` (`mc_scheduler_plane`) | 5,570 | 5,744 | 2,831 | 2,937 | 0 |

: Table 19.9: Routed area by block, the 2026-12-27 build (Table 19.2) against the aligned build of 2026-12-28

| Profile | Cells | Total MB/s, old stack | three-knob build | aligned | Read latency mean, old stack | three-knob build | aligned |
|---|---|---|---|---|---|---|---|
| `every` | 68 | 3,674.7 | 5,335.2 | 5,335.4 | 131.7 | 200.4 | 200.4 |
| `windows` | 9 | 3,136.4 | 5,206.1 | 5,046.0 | 65.1 | 152.5 | 163.3 |
| `concurrent` | 8 | 2,203.7 | 2,583.1 | 2,635.1 | 134.1 | 290.4 | 391.8 |
| `multigen` | 8 | 2,135.8 | 2,534.3 | 2,623.5 | 110.5 | 308.0 | 323.7 |
| `half_burst` | 12 | 1,294.5 | 1,844.2 | 1,844.1 | 119.7 | 71.3 | 72.0 |
| `half_burst8` | 12 | 2,206.8 | 2,773.7 | 2,773.5 | 54.9 | 37.5 | 37.4 |
| `half_gap` | 24 | 744.2 | 978.6 | 975.2 | 145.3 | 113.0 | 112.7 |
| `half_threads` | 48 | 2,303.7 | 3,033.4 | 3,033.4 | 60.8 | 35.4 | 35.4 |
| All | 189 | 2,557.0 | 3,571.9 | 3,569.9 | 105.8 | 134.9 | 140.4 |

: Table 19.10: scoria board pass at reset values, old stack (`sku100hr`, 2026-12-06), the three-knob build (`sku100conv`) and the aligned build (`sku100align`), both 2026-12-28; total is write plus read, latency in cycles; 189 cells clean, 0 mismatched in each

The mean of the worst read latency over all 189 cells is 156.5 cycles on the old stack, 171.7 on the three-knob build and 192.0 on the aligned build.

Against the old stack, 105 cells are up by 2 percent or more in total bandwidth and none is down. Against the three-knob build, 4 cells are up and 3 are down; both groups are the effect of read priority, as the register A/B of Table 19.5 showed.

| Cell | Total MB/s, old stack | three-knob build | aligned | Read latency mean, aligned |
|---|---|---|---|---|
| `multigen/defaults/col_major_bl8` | 1,614.8 | 1,391.9 | 1,741.1 | 475.3 |
| `multigen/open_page/col_major_bl8` | 1,731.4 | 1,391.9 | 1,741.2 | 475.3 |
| `concurrent/defaults/col_major_bl8` | 1,554.6 | 1,423.7 | 1,680.4 | 589.0 |
| `concurrent/open_page/col_major_bl8` | 1,662.9 | 1,423.7 | 1,680.4 | 589.0 |
| `windows/open_page/mixed_bl8` | 2,192.1 | 4,305.4 | 3,624.5 | 242.8 |
| `windows/close_page/mixed_bl8` | 600.5 | 4,182.6 | 3,623.4 | 243.2 |
| `windows/defaults/mixed_bl8` | 2,051.4 | 3,756.6 | 3,553.0 | 97.3 |

: Table 19.11: The 4 cells that rose and the 3 that fell between the three-knob build and the aligned build

The four multi-generator column-major cells of Table 19.7 are now above the old stack in bandwidth. Their read latency stays high, 475.3 and 589.0 cycles against 126.7 to 180.3 on the old stack, and is not root-caused. The three `windows` mixed cells are the cost of read priority at reset; all three remain above the old stack (their read latency on the three-knob build was 194.0, 194.0 and 92.1 cycles in the order of Table 19.11).

Per-cell table: `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/results/csv/char_scoria_board_aligned_old_vs_new_2026-12-28.csv`.

## Not measured

- No ASAP7 area for this tree.
- The read latency of the four multi-generator column-major cells is not root-caused.
- No Ramulator2 model run for scoria on records.
- 80 MHz was not built.
- Formal: nothing run on this tree.
