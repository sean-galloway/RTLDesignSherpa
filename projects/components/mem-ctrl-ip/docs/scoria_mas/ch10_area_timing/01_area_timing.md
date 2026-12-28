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

Every number in this chapter is from one build and one board pass of the single axi4-plane tree (working tree of 2026-12-27, not yet committed): the Genesys2 `build-scoria` bitstream at 100 MHz, then the eight granite profiles at transaction scale 4000 (`sku100axi1`). No number from an earlier scoria build is carried forward as current; the last pass of the old stack (`sku100hr`, 2026-12-06: the per-burst plane and the BANK_PICK pick core on the head-record CAM store, one CAM entry per DRAM burst, 16 entries per direction) appears only as the "old" column.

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

The row-hit streak cap (`SCHED_FAIR_CFG`, reset on, cap 16) was checked in simulation on this tree with the board's `multigen` traffic shape: about 955 columns per 1,000 cycles, no fairness batch ended on the 1,023-cycle escape, and no record passed the 2,048-cycle age gate. Two top-suite cells (`multigen_row_major`, `multigen_incremental`) hold that.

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

`SCHED_KNOBS.bank_rd_prio` (pumice builds read priority at 1) lifts those four above the old stack in bandwidth but not in latency, and it lowers three `windows` mixed cells: `open_page/mixed_bl8` 4,305.3 to 3,622.6 MB/s, `close_page/mixed_bl8` 4,305.3 to 3,623.1, `defaults/mixed_bl8` 3,755.8 to 3,554.7. Its reset value stays 0, to rule. The read latency of the four cells (about 513 cycles against 127 to 180) is not root-caused.

Per-cell tables: `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/results/csv/char_scoria_board_knobs_ab_2026-12-28.csv` (the register A/B) and `char_scoria_board_converged_old_vs_new_2026-12-28.csv` (the rebuilt bitstream).

## Not measured

- No ASAP7 area for this tree.
- No Ramulator2 model run for scoria on records.
- 80 MHz was not built.
- Formal: nothing run on this tree.
