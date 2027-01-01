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


# Area, Timing and Status

## Block diagram

### Figure 18.1: gabbro controller area by block, routed LUT and FF on the Genesys2 at 100 MHz, build of 2026-12-04

![gabbro controller area by block, routed LUT and FF on the Genesys2 at 100 MHz, build of 2026-12-04](../assets/graphviz/92_gabbro_area_by_block.png)

**Source:** [92_gabbro_area_by_block.dot](../assets/graphviz/92_gabbro_area_by_block.dot)

The figure is the controller hierarchy with the routed LUT and flop count of
each block, from Table 18.2. Requests enter at the top; the store and the
scheduler plane in the centre column hold most of the area. The column on
the right is the register block and the init, refresh and training blocks.

The numbers are from the build of 2026-12-04, the newest with a retained
hierarchy report. That build is older than the documented tree: its store
has no pool age and its performance counters are not built. The pool-age
build of 2026-12-26 has controller and store totals only (Table 18.3).

## What has and has not been measured

The documented tree is commit ae51a748f with the fixes of 2026-12-27
applied. It builds the store's pool age
(`HAS_AGE` 1, `SCHED_POLICY.age_thresh` reset 4) and the pool-age and
bank-queue-depth counters (`mc_age_perf_counters`, the `PERF_AGE_*` and
`PERF_QDEPTH_*` registers), ported to gabbro in commit b8c1131c8.

One build and one board pass carry the pool age: the 100 MHz build of
2026-12-26 at b8c1131c8 and its characterization run, tag `sku100mc058`
(memory-controllers MC-058,
`memory-controllers/task/active/MC-058.md:643-662`). The gabbro RTL, the
shared RTL and the board build files do not differ between b8c1131c8 and
ae51a748f; only host scripts and results do. The fixes of 2026-12-27 change
no gabbro file; the one changed file that gabbro compiles,
`common-ip/rtl/macro/mc_scheduler_plane.sv`, changed only inside the
command-history scoreboard (`:2040-2066`), which gabbro does not build
(`HAS_CMD_HISTORY` 0, `gabbro_core.sv:992`). Two builds and board passes
are later than that tree and have sections of their own at the end of this
chapter: the single axi4-plane build of 2026-12-27 (`sku100axi1`) and the
scheduler-settings build of 2026-12-28 (`sku100align`), which turns the
close-page sibling hold on. Every area, timing and board number above those
two sections is from a tree before them. No formal run has been made on
either. The scheduler convergence of 2026-12-28 (memory-controllers
MC-063) is later still and has one build and one board pass, `sku100mc063`, from the uncommitted tree. The
store sizing builds of 2026-12-29 (memory-controllers MC-065) are the latest; their section
is the last before "Status", and everything above it was measured with a pool of 16 store entries per direction and bank queues 16 deep. For the pool
age:

- area: measured for the controller and the store as totals (Table 18.3).
  No per-block hierarchy of that build is retained, so Table 18.2 and
  Figure 18.1 are the 2026-12-04 build, before the pool age;
- timing at 100 MHz: measured (Table 18.4). At 80 MHz: not measured;
- board results at 100 MHz: measured (Table 18.5 and the section after it);
- simulation performance (bandwidth, read latency): no gabbro result is in
  the repository;
- an age-on against age-off comparison on one tree: not possible on the
  board, because no board knob builds the age out (Chapter 16).

No granite figure is quoted in place of a missing gabbro one. The pool age
held in the bank FIFOs changes the store's module (`gaxi_age_fifo_sync`
queues instead of `mc_bank_queue`) and adds logic in the pick core, so the
per-block area of Table 18.2 describes a store that the documented tree no
longer builds.

Paths beginning `BOARD/` are under
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/`; tracker paths are under
`vault/tracking/projects/components/mem-ctrl-ip/`.

## How the figures were taken

Area and timing are from Vivado 2025.1 place-and-route reports of the board
top `gabbro_char_top` on the xc7k325tffg900-2, speed grade -2, found in the
working tree under `BOARD/build-gabbro/fpga/`. `fpga/reports/`, `fpga/build/` and `fpga/bitstream/` are build output and
are ignored by `BOARD/build-gabbro/.gitignore:3-5`: the reports are local
artifacts, not part of the commit. The three `reports_*_budget_*`
directories are not ignored and not tracked either. The reports do not
record the commit they were built from; the build is identified by the
report date and by the tracker entry of that date.

| Report directory | Report date | Build |
|---|---|---|
| `fpga/reports/` | 2026-12-04 05:58 | 100 MHz, host 256 bits, row lane built (`DUAL_ISSUE` 1); the `gabbro_ddr3_100mhz_lane_2026-12-04.bit` build (gabbro TASK-001, phase 5b) |
| `fpga/reports_100mhz_budget_ExtraTimingOpt/` | 2026-12-03 19:16 | 100 MHz, host 128 bits, single issue |
| `fpga/reports_100mhz_budget_AltSpreadLogic_high/` | 2026-12-03 19:00 | 100 MHz, host 128 bits, single issue |
| `fpga/reports_80mhz_budget_AltSpreadLogic_high/` | 2026-12-03 19:24 | 80 MHz, host 128 bits, single issue |

: Table 18.1: Place-and-route reports present in the working tree

The 2026-12-04 build is the newest with a retained hierarchy report. In it
the controller has `NARROW_EN` 1 (the board harness default), the
performance counters are not built (the hierarchy has no `u_perf`
instance; the counters reached the board build on 2026-12-09, MC-042), `DFI_CDC_EN` is 0, and the store is the
age-free form: its queues are `mc_bank_queue` instances under `g_q_fifo`
(`BOARD/build-gabbro/fpga/reports/utilization_hier.txt:76-91`).

## Area by block, 2026-12-04 build

Routed, from
`BOARD/build-gabbro/fpga/reports/utilization_hier.txt:71-115`
(`report_utilization -hierarchical -hierarchical_depth 6`). The depth limit
means sub-blocks below the listed level are folded into their parent.

| Instance (under `u_ctrl`) | Module | LUT | LUTRAM | FF | BRAM36 |
|---|---|---|---|---|---|
| `u_ctrl` | `gabbro_top_geared` | 9,768 | 1,038 | 8,007 | 8 |
| `u_csr` | `gabbro_csr` | 453 | 0 | 849 | 0 |
| `u_core` | `gabbro_core` | 9,332 | 1,038 | 7,150 | 8 |
| ... core logic outside the children | | 38 | 0 | 879 | 0 |
| `u_core.g_fifo_store.u_fifo_store` | `mc_bank_fifo_store` | 3,418 | 296 | 2,302 | 4 |
| ... 8 write bank queues `g_q_fifo.g_q[0..7].u_wq` | `mc_bank_queue` | 1,234 (127 to 247 each) | 32 | 248 | 0 |
| ... 8 read bank queues `g_q_fifo.g_q[0..7].u_rq` | `mc_bank_queue` | 1,064 (121 to 189 each) | 32 | 248 | 0 |
| ... `u_wr_drain_q` | `gaxi_fifo_sync` | 76 | 4 | 12 | 0 |
| ... store logic outside the queues | | 1,058 | 228 | 1,794 | 4 |
| `u_core.u_sched_plane` | `mc_scheduler_plane` | 2,367 | 40 | 1,241 | 0 |
| ... `g_bank_pick.u_bank_pick` | `mc_cmd_arb_bank` | 930 | 0 | 199 | 0 |
| ... `u_bank_timers` | `mc_bank_timers` | 735 | 0 | 556 | 0 |
| ... `g_page_policy.u_page_policy` | `mc_page_policy` | 396 | 0 | 321 | 0 |
| ... `u_global_timers` | `mc_global_timers` | 166 | 0 | 62 | 0 |
| ... `u_cmd_fifo` | `gaxi_fifo_sync` | 89 | 40 | 12 | 0 |
| ... plane logic outside the children | | 51 | 0 | 91 | 0 |
| `u_core.u_axi_plane` | `mc_axi4_plane` | 2,065 | 296 | 2,046 | 4 |
| ... `u_rd_ring` | `mc_rd_return_ring` | 628 | 178 | 238 | 4 |
| ... `g_narrow.u_narrow` | `mc_axi4_narrow_pack` | 492 | 72 | 351 | 0 |
| ... `u_wr_intake` | `mc_wr_intake` | 404 | 32 | 700 | 0 |
| ... `u_rd_intake` | `mc_rd_intake` | 384 | 14 | 652 | 0 |
| ... `u_wr_split` | `mc_wr_splitter` | 105 | 0 | 68 | 0 |
| ... `u_rd_split` | `mc_axi_burst_chopper` | 53 | 0 | 37 | 0 |
| `u_core.u_dfi_plane` | `mc_dfi_3p1_plane` | 1,045 | 406 | 225 | 0 |
| ... `u_cdc` (same-clock form) | `mc_dfi_cdc` | 878 | 406 | 41 | 0 |
| ... `u_cmd` | `mc_dfi_3p1_cmd_path` | 121 | 0 | 99 | 0 |
| `u_core.u_train_plane` | `mc_xddr3_training_plane` | 195 | 0 | 229 | 0 |
| ... `u_zq` | `mc_xddr3_zq_ctrl` | 106 | 0 | 119 | 0 |
| ... `u_wrlvl` | `mc_xddr3_wrlvl_ifc` | 89 | 0 | 110 | 0 |
| `u_core.u_refresh` | `mc_xddr3_refresh_ctrl` | 105 | 0 | 169 | 0 |
| `u_core.u_init` | `mc_xddr3_init_sequencer` | 102 | 0 | 30 | 0 |

: Table 18.2: Routed area of every gabbro block, 100 MHz board build of 2026-12-04 (before the pool age; performance counters not built)

Reading the table:

- The store and the scheduler plane are 5,785 of the core's 9,332 LUT
  (62 %). The 16 bank queues are 2,298 LUT.
- Three queues are larger than the rest: bank 3's write queue (247 LUT),
  bank 7's write queue (199) and bank 5's read queue (189), against 121 to
  141 for the other thirteen. The queues are identical RTL, so the extra is
  logic that the tools placed in those instances; which logic has not been
  traced.
- `mc_xddr3_mode_register` (`u_mode_reg`) has no row in the report: its
  logic is folded into the core's own 38 LUT / 879 FF line or optimized
  away. The report does not say which.
- The DFI-side static-ODT register and the write-data offset delay line
  (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:1392-1445`)
  are core-level logic and are part of the 879 FF line.
- The whole board top in the same build is 45,260 LUT, 41,803 FF, 8 BRAM36
  and 32 DSP (`BOARD/build-gabbro/fpga/reports/utilization_impl.txt:35`, `:40`, `:106`;
  `utilization_hier.txt:25`); the characterization engines are 29,218 LUT of
  it (`utilization_hier.txt:116`). The controller is 22 % of the board top's
  LUTs.

### Controller totals of the other recorded builds

These are quoted from the tracker entries of each build; the hierarchy
reports of the 2026-12-09 and 2026-12-26 builds are not in the working
tree. The last row is the
only build with the pool age.

| Build | `gabbro_top_geared` | Source |
|---|---|---|
| 2026-12-03, 80 MHz, host 128 bits, first silicon | 16,087 LUT / 17,026 FF / 8 BRAM36 | gabbro TASK-001 (`perf-efficient-ip/gabbro-ddr3-lpddr3/task/closed/TASK-001.md:130-131`) |
| 2026-12-03, 100 MHz, host 128 bits | 15,995 LUT / 17,847 FF / 8 BRAM36 | TASK-001 `:201` |
| 2026-12-03, 100 MHz, host 256 bits (width converters bypassed) | 9,011 LUT / 7,954 FF / 8 BRAM36 | TASK-001 `:272-273` |
| 2026-12-04, 100 MHz, row lane built | 9,768 LUT / 8,007 FF / 8 BRAM36 (+757 LUT over single issue) | TASK-001 `:364-367`; Table 18.2 |
| 2026-12-09, 100 MHz, row lane, `GABBRO_PERF_CNT` 1 | 11,703 LUT / 9,380 FF, of which `u_perf` 1,000 LUT / 1,193 FF | memory-controllers MC-042 (`memory-controllers/task/closed/MC-042.md:145-148`) |
| 2026-12-26, 100 MHz, row lane, `GABBRO_PERF_CNT` 1, pool age and age counters (b8c1131c8) | 15,721 LUT / 11,827 FF, of which the store 6,433 LUT / 4,042 FF | memory-controllers MC-058 (`memory-controllers/task/active/MC-058.md:645-648`) |

: Table 18.3: Controller totals by build

The drop from 15,995 to 9,011 LUT on 2026-12-03 is the host width going
from 128 to 256 bits, the DFI word, which removes the two AXI width
converters from the build (TASK-001 `:268-273`).

Between the 2026-12-09 and 2026-12-26 builds the controller went from 11,703
to 15,721 LUT and from 9,380 to 11,827 FF. The store was 3,418 LUT / 2,302
FF in the 2026-12-04 build and is 6,433 / 4,042 in the 2026-12-26 build. The
pool age and its counters are in that difference, and so is every other
shared-RTL change between those builds; no build isolates the age, and
the tracker entry gives no breakdown below the store.

## Timing

The constraint budget is 0.200 ns of setup uncertainty on the controller
clock (`BOARD/build-gabbro/fpga/constraints/timing.xdc:48-53`), so a
positive WNS below already has that margin paid.

| Build | Controller clock | WNS | WHS | Source |
|---|---|---|---|---|
| 2026-12-04, 100 MHz, host 256, row lane | 10.000 ns | +0.494 ns | +0.012 ns | `BOARD/build-gabbro/fpga/reports/timing_summary.txt:150`; `timing_per_clock.txt` (`w_sys_i`) |
| Same build, post-synthesis estimate | 10.000 ns | +1.849 ns | (hold not meaningful before routing) | `BOARD/build-gabbro/fpga/reports/timing_summary_synth.txt:141` |
| 2026-12-03, 100 MHz, host 128, `ExtraTimingOpt` | 10.000 ns | +0.527 ns | +0.032 ns | `BOARD/build-gabbro/fpga/reports_100mhz_budget_ExtraTimingOpt/timing_summary.txt:150` |
| 2026-12-03, 100 MHz, host 128, `AltSpreadLogic_high` | 10.000 ns | +0.911 ns | +0.048 ns | `BOARD/build-gabbro/fpga/reports_100mhz_budget_AltSpreadLogic_high/timing_summary.txt:150` |
| 2026-12-03, 80 MHz, host 128, `AltSpreadLogic_high` | 12.500 ns | +1.627 ns | +0.043 ns | `BOARD/build-gabbro/fpga/reports_80mhz_budget_AltSpreadLogic_high/timing_summary.txt:150` |
| 2026-12-03, 100 MHz, host 256 | 10.000 ns | +0.704 ns | +0.050 ns | gabbro TASK-001 `:268` (report not retained) |
| 2026-12-09, 100 MHz, performance counters built | 10.000 ns | +0.796 ns | +0.051 ns | memory-controllers MC-042 `:145-147` (report not retained) |
| 2026-12-18, 100 MHz (`sku100b20`) | 10.000 ns | +0.658 ns | | gabbro TASK-001 `:391-392` (report not retained) |
| 2026-12-21, 100 MHz (`sku100b21`) | 10.000 ns | +0.577 ns | | memory-controllers BUG-021 (`memory-controllers/bug/closed/BUG-021.md:51-52`; report not retained) |
| 2026-12-26, 100 MHz, pool age and age counters (b8c1131c8) | 10.000 ns | +0.676 ns | +0.031 ns | memory-controllers MC-058 `:645-646` (report not retained) |

: Table 18.4: Timing closure by build

Every recorded 100 MHz build met timing with the 0.2 ns budget. The clocks
in the 2026-12-04 report are the 200 MHz board clock, sys4x at 2.500 ns,
sys at 10.000 ns and the 200 MHz delay reference
(`BOARD/build-gabbro/fpga/reports/clocks.txt`). Only the sys clock has
constrained setup paths in the per-clock summary; sys4x is used inside the
PHY serializers.

100 MHz closes with the pool age: the 2026-12-26 build met at +0.676 ns
setup and +0.031 ns hold. The age adds a per-entry decrement and a head-flag
path inside every bank queue and a filter in the pick core. That is one
build; its report is not retained, so the worst path is not known here. No
80 MHz build with the pool age exists.

## Board results

All board runs are on the Genesys2, 100 MHz controller clock and 400 MHz CK
unless stated, with the host at `--txn-scale 4000` running granite's eight
characterization profiles. Result CSVs are tracked under
`BOARD/results/csv/`.

| Tag | Date | What changed | Cells | Mismatched / not ok | Evidence |
|---|---|---|---|---|---|
| first silicon | 2026-12-03 | 80 MHz, host 128 bits | 4 bandwidth points | 0 | `BOARD/results/gabbro_bw_first_silicon.log`, `BOARD/results/csv/gabbro_bw_first_silicon.csv` |
| `sku100w256` | 2026-12-03 | 100 MHz, host 256 bits, single issue | 193 run, 189 compared | 0 / 0 | `BOARD/results/char_gabbro_sku100w256_2026-12-03.log`, `BOARD/results/compare_gabbro_sku100w256_vs_granite_sku100head_2026-12-03.md` |
| `sku100lane` | 2026-12-04 | Row lane on | 189 compared | 0 / 0 | `BOARD/results/char_gabbro_sku100lane_2026-12-04.log`, `BOARD/results/compare_gabbro_sku100lane_vs_granite_sku100head_2026-12-04.md` |
| `sku100perf` | 2026-12-09 | Performance counters built; 360 counter windows | all cells clean | 0 | memory-controllers MC-042 `:149-151`; `BOARD/results/csv/char_gabbro_sku100perf_*_2026-12-09*.csv` |
| `sku100bug017`, `sku100prefix017`, `sku100iss018`, `sku100fin`, `sku100fin2` (and `r2` reruns) | 2026-12-15 to 2026-12-17 | Board checks of shared fixes | | | `BOARD/results/csv/` (CSV sets of those tags) |
| `sku100b20` | 2026-12-18 | memory-controllers BUG-020 check | 193 | 0 / 0 | `BOARD/results/csv/char_gabbro_sku100b20_*_2026-12-18.csv`; gabbro TASK-001 `:391-392` reports 189 cells |
| `sku100b21` | 2026-12-21 | memory-controllers BUG-021 batch | 193 | 0 / 0 | `BOARD/results/csv/char_gabbro_sku100b21_*_2026-12-21.csv`; memory-controllers BUG-021 `:55-56` |
| `sku100mc058` | 2026-12-26 | Pool age on (threshold 4), age and queue-depth counters read | 193 rows, 189 distinct cells | 0 / 0 | `BOARD/results/csv/char_gabbro_sku100mc058_*_2026-12-26.csv`; memory-controllers MC-058 `:647-648` |

: Table 18.5: Board runs

The cell counts and the zero mismatch totals of `sku100b20`, `sku100b21`
and `sku100mc058` in the table are a recount of the tracked CSVs (the `ok`
and `mismatched` columns, eight profile files per tag, the `_perf.csv` files
excluded): 193 rows, mismatch sum 0, no row not ok, for each tag. The 193
rows are 189 distinct cells: the `every` profile lists the scenario
`col_major_bl8_multiid` twice in each of its four configurations. The
trackers count 189 or 193 for the same run accordingly.

### The pool-age pass against the pass before it

`sku100mc058` (2026-12-26, pool age on) is set against `sku100b21`
(2026-12-21, before the pool age) cell by cell in
`BOARD/results/csv/char_gabbro_board_mc058_old_vs_new_2026-12-26.csv`, and
summarized in memory-controllers MC-058
(`memory-controllers/task/active/MC-058.md:650-662`).

| Measure | `sku100b21`, before the pool age | `sku100mc058`, pool age on |
|---|---|---|
| Write plus read bandwidth, mean of 189 cells | 2,616.0 MB/s | 2,614.4 MB/s |
| Mean read latency, mean of the 186 cells that report one | 101.1 cycles | 100.2 cycles |
| Worst read latency, mean of the same 186 cells | 173.3 cycles | 170.1 cycles |
| Largest fall: `every` / `bank_interleave` / `col_major_interleaved_bl8_multiid` | 4,057.2 MB/s | 3,824.1 MB/s |
| Largest rise: `every` / `bank_interleave` / `row_major_bl16` | 3,215.4 MB/s | 3,751.7 MB/s |
| Mean read latency of `half_gap` / `defaults` / `half_pair_gap5` | 118.6 cycles | 159.7 cycles |

: Table 18.6: gabbro board pass with the pool age against the pass before it, 100 MHz

Six cells fell by more than 2 % and four rose by more than 2 %. The latency
rise of `half_pair_gap5` is not traced (MC-058 `:655-656`). This is not a
pure pool-age comparison: other shared-RTL commits landed between the two
passes (MC-058 `:656-658`), and each tag is one programming of one
bitstream, which memory-controllers ISSUE-019 shows can move a cell by
several percent on its own (Table 18.10).

The queue-depth counters ran with the reset thresholds, 8 and 8, on queues
16 deep. A write bank queue exceeded 8 in 92 of the 189 cells and a read
bank queue in 99. Of 122,235,712 retirements, 24,341,265 write pushes and
24,179,220 read pushes met a queue already holding 8 or more (MC-058
`:660-662`; the per-window counts are in the `_perf.csv` files of the tag).

### First silicon, 80 MHz

Sequential bandwidth with four generators on the 128-bit host port
(`BOARD/results/gabbro_bw_first_silicon.log`):

| Direction | Burst | MB/s | Port utilization | Beats mismatched |
|---|---|---|---|---|
| write | 64 | 1,209.4 | 0.945 | 0 |
| read | 64 | 1,209.6 | 0.945 | 0 |
| write | 16 | 1,048.8 | 0.819 | 0 |
| read | 16 | 1,065.4 | 0.832 | 0 |

: Table 18.7: First-silicon bandwidth, 80 MHz, 128-bit host

### PHY leveling

The leveled PHY point at 100 MHz is `BOARD/results/k7_leveling_100mhz.json`
(`ok` true, clock 100 MHz, command delay 15, write bitslip 6 and read
bitslip 2 on the lanes shown); the 80 MHz point is
`BOARD/results/k7_leveling.json`. The scans behind them are
`BOARD/results/csv/k7_leveling_scan_cdly15.csv` and `..._cdly25.csv`. The
PHY's settings survive the harness soft reset but not a reprogram, and the
80 MHz file must not be reused at 100 MHz
(`BOARD/README.md:100-105`). The 1 GiB smoke of the row-lane bitstream
passed with every beat ok (`BOARD/results/host_smoke_100mhz_lane.log`).

### gabbro against granite, 2026-12-03 and 2026-12-04

The two comparison reports set gabbro at 100 MHz against granite's 100 MHz
board run of 2026-11-29 (`sku100head`). The ratio is gabbro MB/s over
granite MB/s. The two ports are not the same width: one AXI beat per clock
is 8 bytes on granite and 32 bytes on gabbro, so a ratio near 4 means equal
port utilization, and the "of peak" columns are the like-for-like figure.

| Profile | Cells | Write ratio (geomean) | Read ratio (geomean) | gabbro write / peak | gabbro read / peak | granite write / peak | granite read / peak |
|---|---|---|---|---|---|---|---|
| every | 68 | 3.38 | 3.68 | 0.425 | 0.485 | 0.504 | 0.527 |
| windows | 9 | 3.19 | 2.84 | 0.386 | 0.427 | 0.485 | 0.601 |
| half_threads | 48 | 3.49 | 3.81 | 0.293 | 0.320 | 0.336 | 0.336 |
| half_burst | 12 | 3.61 | 3.98 | 0.122 | 0.144 | 0.135 | 0.145 |
| half_burst8 | 12 | 3.48 | 3.74 | 0.293 | 0.335 | 0.336 | 0.359 |
| half_gap | 24 | 3.63 | 4.00 | 0.079 | 0.098 | 0.087 | 0.098 |
| concurrent | 8 | 3.85 | 3.85 | 0.368 | 0.368 | 0.383 | 0.383 |
| multigen | 8 | 3.75 | 3.75 | 0.228 | 0.456 | 0.243 | 0.487 |

: Table 18.8: gabbro `sku100lane` (2026-12-04, row lane on) against granite `sku100head` (2026-11-29), from `BOARD/results/compare_gabbro_sku100lane_vs_granite_sku100head_2026-12-04.md`

Across profiles (the geomean of the per-profile geomeans) the row-lane run
is 3.54x granite on write and 3.69x on read; the single-issue run of the
day before is 3.30x and 3.34x
(`BOARD/results/compare_gabbro_sku100lane_vs_granite_sku100head_2026-12-04.md`;
`BOARD/results/compare_gabbro_sku100w256_vs_granite_sku100head_2026-12-03.md`).
Both reports show 0 mismatched and 0 not-ok cells on both controllers.

Two limits on these ratios, both recorded in gabbro TASK-001
(`perf-efficient-ip/gabbro-ddr3-lpddr3/task/closed/TASK-001.md:394-397`):
they are against the granite of 2026-11-29, which has changed since, and no
gabbro-against-granite comparison has been re-run on a later granite. In
port-utilization terms gabbro is at or below granite in every profile of
Table 18.8.

The row lane's own effect, gabbro lane on against gabbro single issue
(geomean per group): bank-interleave 1.95x, windows defaults 1.57x,
half_burst8 close-page 1.41x, half_threads close-page 1.26x, everything
else 0.99x to 1.08x (TASK-001 `:375-378`).

### Known gap

The `windows` / `mixed_bl8` read cells reached 0.23 to 0.30 of the port
against granite's 0.70 to 0.73 on the 2026-12-04 boards. TASK-001 closed on
2026-12-21 with this recorded as not done and not filed elsewhere
(`TASK-001.md:379-380`, `:404-410`). The three `windows` / `mixed_bl8` cells
with the pool age, read bandwidth before and after
(`char_gabbro_board_mc058_old_vs_new_2026-12-26.csv`): close-page 310.4 and
449.8 MB/s, defaults 734.5 and 728.5 MB/s, open-page 969.6 and 969.6 MB/s.
No granite run is paired with these, so whether the gap to granite moved is
not known.

## The single axi4-plane build, 2026-12-27

The numbers above this section were taken before gabbro moved onto the single `mc_axi4_plane` and the `mc_store_bank_fifo` storage-plane. This section is the same build and the same board pass repeated on the new RTL (working tree of 2026-12-27, not yet committed), against the pool-age pass of 2026-12-26 (`sku100mc058`, commit b8c1131c8). Old is `sku100mc058`, new is `sku100axi1`; both are the eight granite profiles at transaction scale 4000 on the Genesys2 at 100 MHz.

| Measure | Old, `sku100mc058` | New, `sku100axi1` |
|---|---|---|
| Routed worst setup slack | +0.676 ns | +0.690 ns |
| Routed worst hold slack | +0.031 ns | +0.032 ns |
| Controller (`u_ctrl`), LUT / FF | 15,721 / 11,827 | 15,502 / 11,867 |
| Core (`u_core`), LUT / FF | 14,806 / 10,953 | 14,609 / 10,993 |
| axi4-plane (`u_axi_plane`), LUT / FF | 2,097 / 2,084 | 2,016 / 2,052 |
| Storage-plane (`u_fifo_store`), LUT / FF | 6,433 / 4,042 | 6,287 / 4,114 (the core `u_store` inside it 5,996 / 4,026) |
| Cells run, cells clean, cells mismatched | 189, 189, 0 | 189, 189, 0 |
| Write bandwidth, mean of 189 cells | 1,248.6 MB/s | 1,248.7 MB/s |
| Read bandwidth, mean of 189 cells | 1,365.7 MB/s | 1,362.3 MB/s |
| Total bandwidth, mean of 189 cells | 2,614.4 MB/s | 2,611.0 MB/s |
| Read latency, mean of the per-cell means | 101.6 cycles | 122.3 cycles |
| Read latency, mean of the per-cell worst | 191.9 cycles | 210.8 cycles |

: Table 18.11: gabbro on the single axi4-plane against the pass before it, Genesys2, 100 MHz

Per profile, total bandwidth old to new in MB/s: `every` 3,757.0 to 3,747.4; `windows` 3,337.1 to 3,337.3; `half_threads` 2,312.4 to 2,312.5; `half_burst` 1,334.7 to 1,334.7; `half_burst8` 2,201.3 to 2,200.6; `half_gap` 750.7 to 753.0; `concurrent` 2,423.8 to 2,421.7; `multigen` 2,220.8 to 2,219.2.

One cell fell by more than 2 percent: `every/bank_interleave/row_major_bl16`, 3,751.7 to 3,042.2 MB/s. The same cell read 3,215.4 MB/s on the 2026-12-21 pass and 3,751.7 on the 2026-12-26 pass, with no change to the read or write path between those two; it moves from one programming of the board to the next. It was not traced here. No other cell fell by more than 2 percent; the next largest fall is `every/bank_interleave/col_major_interleaved_bl8`, 3,870.9 to 3,817.1 MB/s.

The read latency rise is in the profiles that issue bursts longer than one DRAM burst (`every` 127.3 to 174.4 cycles, `windows` 121.6 to 158.8, `concurrent` 97.2 to 127.8, `multigen` 88.8 to 114.6); the single-burst profiles do not move (`half_threads` 58.4 to 58.4, `half_burst` 109.8 to 109.8, `half_burst8` 51.7 to 51.6). Latency is counted from the AR handshake. The old plane held ARREADY low while its chopper pushed a burst's pieces; the record intake accepts the next AR while the record before it is still being expanded, so the same read is accepted earlier and waits inside the controller instead of at the port. The simulation of the same change on granite shows the same pattern with the total cycle count of every cell unchanged (granite book, area and timing chapter). The data leaves at the same time; the counter starts earlier.

Component suites on this tree, each from `make clean-all` with `make run-all-func-parallel`, 2026-12-27: `common-ip/dv/tests/fub` 280 passed; `common-ip/dv/tests/macro` 81 passed, 1 skipped, 6 expected failures; granite top 47 passed, 5 skipped, 1 expected failure; gabbro top 39 passed; pumice top 310 passed, 4 skipped.

Per-cell table: `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/results/csv/char_gabbro_board_axi1_old_vs_new_2026-12-27.csv`.

## The scheduler settings build, 2026-12-28

On 2026-12-28 gabbro's scheduler settings moved into one file,
`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_sched_cfg.svh`
(Chapter 17, Table 17.20), and one value changed: the close-page sibling
hold, `BANK_AP_SIBLING_HOLD`, from 0 to 1, granite's value (Chapter 9,
"Auto-precharge rules"). Every other setting is the value the build of
2026-12-27 had. This section is the same board pass on that RTL (working
tree of 2026-12-28, not yet committed) against the single axi4-plane pass.
Old is `sku100axi1` (2026-12-27, sibling hold off), new is `sku100align`
(sibling hold on); both are the eight granite profiles at transaction scale
4000 on the Genesys2 at 100 MHz. The new bitstream's SHA-256 begins
`eb51b806bcc95a66`. The old column of the area rows is Table 18.11; the new
column is read from the place-and-route reports of the `sku100align` build
(`utilization_hier.txt`, `timing_summary.txt:150`), which are build output
and are not tracked.

| Measure | Old, `sku100axi1` | New, `sku100align` |
|---|---|---|
| Routed worst setup slack | +0.690 ns | +0.615 ns |
| Routed worst hold slack | +0.032 ns | +0.015 ns |
| Controller (`u_ctrl`), LUT / FF | 15,502 / 11,867 | 15,479 / 11,867 |
| Core (`u_core`), LUT / FF | 14,609 / 10,993 | 14,585 / 10,993 |
| axi4-plane (`u_axi_plane`), LUT / FF | 2,016 / 2,052 | 2,015 / 2,052 |
| Storage-plane (`u_fifo_store`), LUT / FF | 6,287 / 4,114 (the core `u_store` inside it 5,996 / 4,026) | 6,270 / 4,114 (the core `u_store` inside it 5,979 / 4,026) |
| Scheduler plane (`u_sched_plane`), LUT / FF | not recorded | 3,323 / 1,403, of which the pick core `u_bank_pick` 1,257 / 233 |
| Cells run, cells clean, cells mismatched | 189, 189, 0 | 189, 189, 0 |
| Total bandwidth, mean of 189 cells | 2,611.0 MB/s | 3,501.4 MB/s |
| Read latency, mean of the per-cell means | 122.3 cycles | 71.9 cycles |
| Read latency, mean of the per-cell worst | 210.8 cycles | 146.3 cycles |

: Table 18.12: gabbro with the close-page sibling hold on against the pass before it, Genesys2, 100 MHz

| Profile | Cells | Total, old (MB/s) | Total, new (MB/s) | Read latency, old (cycles) | Read latency, new (cycles) |
|---|---|---|---|---|---|
| `every` | 68 | 3,747.4 | 5,312.4 | 174.5 | 81.1 |
| `windows` | 9 | 3,337.3 | 4,349.9 | 158.8 | 108.8 |
| `concurrent` | 8 | 2,421.7 | 2,422.9 | 127.8 | 127.7 |
| `multigen` | 8 | 2,219.2 | 2,220.8 | 114.6 | 114.5 |
| `half_burst` | 12 | 1,334.7 | 1,844.1 | 109.8 | 60.1 |
| `half_burst8` | 12 | 2,200.6 | 2,771.7 | 51.6 | 37.4 |
| `half_gap` | 24 | 753.0 | 975.5 | 131.0 | 93.0 |
| `half_threads` | 48 | 2,312.5 | 3,029.5 | 58.4 | 36.5 |
| all | 189 | 2,611.0 | 3,501.4 | 122.3 | 71.9 |

: Table 18.13: Per profile, mean total (write plus read) bandwidth and mean read latency, `sku100axi1` against `sku100align`

65 cells rose by 2 percent or more and none fell by 2 percent or more. The
65 are the 52 `close_page` cells, all of them, and 13 of the 17
`bank_interleave` cells; no `defaults` or `open_page` cell moved by 2
percent. By profile the 65 are `every` 30, `half_threads` 16, `half_gap` 8,
`half_burst` 4, `half_burst8` 4 and `windows` 3; `concurrent` and
`multigen` have no cell in those two configurations and did not move.

The largest movers are the `every` / `close_page` cells that walk one row
at a time:

| Cell (`every` / `close_page`) | Total, old (MB/s) | Total, new (MB/s) | Read latency, old (cycles) | Read latency, new (cycles) |
|---|---|---|---|---|
| `row_major_bl8` | 597.3 | 6,100.1 | 478.0 | 62.3 |
| `row_major_bl16` | 597.3 | 6,100.3 | 777.5 | 95.8 |
| `row_major_bl4` | 597.3 | 6,100.0 | 328.2 | 45.6 |
| `incremental_bl8` | 669.2 | 6,098.7 | 438.6 | 66.1 |
| `incremental_bl16` | 669.2 | 6,098.8 | 706.6 | 99.7 |
| `incremental_bl4` | 669.2 | 6,098.4 | 304.9 | 49.4 |

: Table 18.14: Largest movers, `sku100axi1` against `sku100align`

Without the hold, a close-page column closed its row although the next
entry of its queue was for the same row, and that entry paid a new ACT.
With the hold the row stays open until the last column of the same-row run
(Chapter 9). The `bank_interleave` cell
`every` / `bank_interleave` / `row_major_bl16`, which the 2026-12-27 pass
recorded as falling from 3,751.7 to 3,042.2 MB/s and moving from one
programming to the next, reads 5,979.7 MB/s on this pass; the four
`bank_interleave` cells that did not move are `col_major_bl4`,
`col_major_bl8`, `col_major_bl8_gap` and `col_major_bl8_multiid`. Which settings the `bank_interleave` configuration programs
besides the address map was not checked for this book, so why those 13
cells respond to the hold is not stated here. The largest fall on this
pass is `windows` / `defaults` / `mixed_bl8`, 1,493.7 to 1,488.0 MB/s. Each
side is one programming of the board (ISSUE-019).

Routed setup slack went from +0.690 to +0.615 ns and hold slack from +0.032
to +0.015 ns; both builds meet with the 0.200 ns uncertainty budget paid.
The controller is 23 LUT smaller and has the same flop count.

Component suites on the final RTL, from clean, 2026-12-28: gabbro top 39
passed; granite top 47 passed, 5 skipped, 1 expected failure; pumice top
310 passed, 4 skipped; `common-ip/dv/tests/macro` 111 passed, 1 skipped, 6
expected failures, the settings test `test_mc_sched_cfg_alignment.py`
included. Lint reports 0 errors on `gabbro_core` and `gabbro_top_geared`.

Per-cell table: `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/results/csv/char_gabbro_board_aligned_old_vs_new_2026-12-28.csv`.

## The scheduler convergence, 2026-12-28 (MC-063)

After the scheduler settings build the scheduler plane was converged across
the controllers (memory-controllers MC-063; working tree of 2026-12-28, not
yet committed). In gabbro it changes the binding of `u_sched_plane` (every
policy parameter bound from the settings file, Chapter 9), the register map
(six registers moved, `SCHED_POLICY` gains `fast_rd_release` and
`fast_rearm_span` and resets to 0x00047000 where it reset to 0x00040000,
Chapter 16, Table 16.36) and the DV layout (a macro suite beside the top
suite, Chapter 17, "Verification suites"). Every setting keeps the value
the scheduler settings build had, and out of reset the two new register
fields carry the values the core tied before.

One bitstream has been built from this tree and run on the board: gabbro on the Genesys2 at 100 MHz, old `sku100align`, new `sku100mc063`, uncommitted tree: 189 cells, 0 mismatches; mean total bandwidth 3,501.4 to 3,500.2 MB/s; routed LUT 54,052 to 54,075, FF 50,609 to 50,643, worst setup slack +0.615 to +0.847 ns. Two cells moved 2 percent or more, both `half_burst8` sweep cells: 2,522.1 to 2,417.1 and 2,518.5 to 2,434.2 MB/s, worst read latency 80 to 183 and 86 to 183 cycles. An A/B of five runs per bitstream showed the dips in both builds: old, 12 of 30 sweep cells with a worst latency of 128 cycles or more, mean 2,493.2 MB/s; new, 5 of 30, mean 2,510.2 MB/s. A second build the same day (`sku100mc063b`: the phase fields at 3 bits, the three `REF_STATS_*` fields at 32 bits, `DFI_PHASE.gear_ratio` driven from the build) ran all eight profiles against `sku100mc063`: 189 cells, 0 mismatches, 3,500.2 to 3,501.0 MB/s; the two sweep cells returned to 2,522.1 and 2,501.7 MB/s (worst read latency 77 and 157 cycles) and no other cell moved 2 percent or more; routed LUT 54,075 to 54,098, FF 50,643 to 50,645, worst setup slack +0.847 to +0.587 ns. A third build (`sku100mc063c`) changes only the board constraints (the two fast-release bits of `SCHED_POLICY` are timed paths, memory-controllers ISSUE-033): 189 cells, 0 mismatches, 3,501.0 to 3,501.1 MB/s, 0 cells moved 2 percent or more; LUT and FF unchanged, slack +0.587 to +0.533 ns. Every other area, timing and board number in this chapter is from a tree before
it. A host that reads the map by offset and not by name must be rebuilt
against the new offsets before the next board pass.

Component suites on this tree, at func level from clean, 2026-12-28:
gabbro macro 4 passed; gabbro top 39 passed; `common-ip/dv/tests/macro`
252 passed, 1 skipped, 6 expected failures.

## The store sizing builds, 2026-12-29 (MC-065)

Every table and number above this section was measured with a pool of 16 entries per direction and bank queues 16 deep (`BANK_FIFO_DEPTH` 0, the queue follows the pool). On 2026-12-29 the Micro Architect ruled twice (memory-controllers MC-065). The first ruling set 8 entries per direction for every controller that builds the bank FIFO store. gabbro was built and run on the board at that size, then at 12, then at a pool of 16 with 8-deep queues, and the second ruling, for gabbro alone, is: "Pool 16, queues 8 deep". The section ends on that build, which is the one gabbro ships.

The ruled build: `CFG_NUM_ENTRIES` is 16, with a `DRIFT` comment against granite's 8 (`gabbro_sched_cfg.svh:16`); `GABBRO_SEAM_N` is 16 (`gabbro_pkg.sv:61`); `BANK_FIFO_DEPTH` is 8 in `gabbro_core` and `gabbro_top_geared` (`gabbro_core.sv:97`, `gabbro_top_geared.sv:74`), where it was 0. Everything sized by the pool is at its 16-entry value (4-bit slot index, 5-bit age, 16-entry drain queue and fill-order FIFO, 64-entry B release queue, 16 write-beat words of 256 bits); each of the 16 bank queues is 8 positions deep and its occupancy count is 4 bits (the derived-sizes table of the store chapter).

All four builds ran the same suite on the Genesys2 at 100 MHz: 189 cells, `--txn-scale 4000`, 0 mismatches in every run. The bandwidth rows are the mean of the per-cell percent change against pool 16 / depth 16. The area and slack rows are the whole routed board design (controller, harness, PHY and the rest of the rig), not the controller alone.

| Pool / queue depth | 16 / 16 | 8 / 8 | 12 / 12 | 16 / 8 (ruled) |
|---|---|---|---|---|
| Write bandwidth, change | reference | -9.5 % | -0.3 % | -0.4 % |
| Read bandwidth, change | reference | -2.8 % | 0.0 % | 0.0 % |
| Total bandwidth, change | reference | -6.1 % | -0.2 % | -0.2 % |
| Worst cell, change | - | -33.7 % | -6.9 % | -5.4 % |
| Cells down 2 percent or more | - | 70 | 5 | 7 |
| Whole board design, LUT | 54,098 | 51,352 | 53,215 | 52,644 |
| Whole board design, FF | 50,645 | 48,954 | 49,905 | 49,692 |
| Worst setup slack, ns | +0.533 | +0.646 | +0.712 | +0.771 |

: Table 18.15: gabbro at four store sizes, Genesys2, 100 MHz, 189 cells each (MC-065)

Pool 8 / depth 8, the first ruling's build: the mean total went from 3,501.1 to 3,217.4 MB/s (write 1,708.8 to 1,491.8, read 1,792.2 to 1,725.6) and the mean read latency from 71.7 to 66.3 cycles; 1 cell rose. The `every/bank_interleave` row-major and incremental cells went from 5,979.8 to 3,964.4 MB/s. The loss is on the write side and is largest where the traffic is spread across many banks at once.

Pool 12 / depth 12 was run on the board only. It was not simulated, and the board data check is the only test of a store size that is not a power of two.

Pool 16 / depth 8, the ruled build: against 16 / 16 the groups that move 1 percent or more are `every` at the defaults, open page and close page (write -1.1 %, read 0.0 %) and `windows` at open and close page (write -1.9 %, read -1.1 %). Against 16 / 16 the board design is 1,454 LUT and 953 FF smaller and the worst setup slack is 0.238 ns better. No ASAP7 figure and no controller-only figure exists yet for 16 / 8; the ASAP7 comparison of 16 against 8 entries was taken on the granite controller only.

The on-board counters of one cell, `every/bank_interleave/row_major_bl8`, show that the loss at 8 / 8 is the pool size and not the queue depth: at a pool of 16 or 12 the deepest bank queue on that cell is 3, and at a pool of 8 over 8 banks it is 1, so a head record has no follower and the page policy closes the row on every command. The counters, the comparison with granite and the timing argument for why gabbro's writes lose about twice granite's are in the store chapter, section "Pool size and queue depth (MC-065, 2026-12-29)".

Suites, func level, from clean, at pool 8 / depth 8: gabbro macro 4 passed; gabbro top 39 passed; `common-ip/dv/tests/macro` 258 passed, 1 skipped, 6 expected failures. At the ruled pool 16 / depth 8, the same suites from clean: gabbro macro 4 passed; gabbro top 39 passed; `common-ip/dv/tests/macro` 258 passed, 1 skipped, 6 expected failures. `test_gabbro_sched_binding` failed first, correctly: the shared bench built the store with the queue depth following the pool; the bench now takes the queue depth per controller (`FIFO_BANK_FIFO_DEPTH`, 8 on gabbro) and the test passes.

**Realistic and unrealistic cells.** The Micro Architect ruled on 2026-12-29 that every cell is always run and that the unrealistic cells are reported in a table of their own; the tags and the reasons are in the store chapter and in `cell_realism_tags_2026-12-29.csv`. gabbro at the ruled pool 16 / depth 8, on the 285-cell suite it shares with granite since 2026-12-29 (the fixed-id half-burst cells added), against pool 16 / depth 16 run the same day, 0 mismatches in both: realistic cells (28) write -0.2 %, read -0.1 %, total -0.2 %, worst cell -0.8 %, none down 2 percent or more; unrealistic cells (257) write -0.3 %, read 0.0 %, total -0.2 %, worst -5.4 % (`every/*/col_major_interleaved_bl16`), 7 down 2 percent or more and 1 up.

## The fixed-timing build, 2026-12-31 (MC-051)

The board build now carries the JEDEC timings as constants (`FIXED_TIMINGS` 1). Two bitstreams from one commit, 4feb35150, 100 MHz: the shipped build, and a control with `GABBRO_FIXED_TIMINGS=0`. The control has the same LUT, FF and slack as the pool 16 / depth 8 build above.

| Routed, Genesys2, 100 MHz | Runtime registers | Fixed timings |
|---|---|---|
| Controller, LUT / FF | 14,033 / 10,953 | 12,635 / 10,429 |
| Whole board design, LUT / FF | 52,644 / 49,692 | 51,060 / 49,166 |
| Worst setup / hold slack, ns | +0.771 / +0.051 | +0.504 / +0.047 |

: Table 18.16: gabbro with runtime and fixed timings

The worst path is a reset in both builds: the recovery of the controller's reset into the narrow packer on the fixed build, the harness reset into the traffic generator's registers on the control.

Board, `--txn-scale 4000`, the 289-cell run, each bitstream programmed twice, images read back and verified: 0 mismatches in all four runs. Fixed (two runs) against runtime (two runs and `sku100p16d8f`), mean per-cell change: realistic cells (28) write -0.08 %, read +0.04 %, worst -1.7 %; unrealistic cells (261) write +0.01 %, read -0.04 %, worst -2.6 %. Single cells of `half_burst8` and `half_gap` swing more than that between runs of one bitstream: up to 10.4 % on the runtime build, 8.6 % on the fixed one (ISSUE-019). No cell is outside the runtime build's range in both fixed runs.

## Status

| Item | State |
|---|---|
| Board, 100 MHz | Before the pool age: 193 characterization cells, 0 mismatched (`sku100b21`, 2026-12-21). With the pool age: 189 cells, 0 mismatched (`sku100mc058`, 2026-12-26, MC-058). On the single axi4-plane: 189 cells, 0 mismatched (`sku100axi1`, 2026-12-27). With the close-page sibling hold on: 189 cells, 0 mismatched, mean total 3,501.4 MB/s against 2,611.0 (`sku100align`, 2026-12-28, Table 18.12). At the ruled store size, pool 16 with 8-deep bank queues: 189 cells, 0 mismatched (2026-12-29, memory-controllers MC-065, Table 18.15) |
| Board, 80 MHz | First silicon 2026-12-03, data clean (Table 18.7). No characterization run at 80 MHz is in the repository, and no 80 MHz build carries the pool age |
| Timing | Every recorded 100 MHz build met. Before the pool age the latest is +0.577 ns (2026-12-21); with the pool age +0.676 ns setup, +0.031 ns hold (2026-12-26, Table 18.4); the single axi4-plane build +0.690 / +0.032 ns (2026-12-27, Table 18.11); the scheduler settings build +0.615 / +0.015 ns (2026-12-28, Table 18.12); the pool 16 / depth 8 build +0.771 ns setup (2026-12-29, Table 18.15) |
| Area | Before the pool age: Table 18.2 and Table 18.3. With the pool age: controller 15,721 LUT / 11,827 FF, store 6,433 / 4,042 (Table 18.3); no per-block report. Latest build, 2026-12-28: controller 15,479 LUT / 11,867 FF, store 6,270 / 4,114, scheduler plane 3,323 / 1,403 (Table 18.12). At pool 16 / depth 8 only the whole board design is recorded: 52,644 LUT / 49,692 FF (2026-12-29, Table 18.15) |
| Simulation performance | No gabbro simulation performance result for the pool age is in the repository |
| Component tests | Last recorded full run: 48 passed, 0 reruns, at FULL from clean, 2026-12-21 (memory-controllers BUG-010, `memory-controllers/bug/open/BUG-010.md:159-160`). With the pool age, from clean builds on 2026-12-26: gabbro top 39 passed, the `perf` cell's pool-age checks (Chapter 16) included (`memory-controllers/task/active/MC-058.md:633-634`). On the scheduler settings RTL of 2026-12-28, from clean: gabbro top 39 passed. On the MC-063 tree of 2026-12-28, at func level from clean: gabbro macro 4 passed, gabbro top 39 passed |
| Board gate (`make sim`) | Last recorded: 21 passed, 2026-12-04 (gabbro TASK-001 `:353-354`); 8 passed for the characterization simulation on 2026-12-21 (BUG-010 `:101`). With the pool age, 2026-12-26: the harness suite 8 passed and the gate 24 passed (MC-058 `:634`, `:647`) |
| Formal | No property covers the pool age on gabbro. The restart property of `mc_cmd_arb_bank` fails at the base case (memory-controllers ISSUE-015, open; gabbro is the only build with the restart quiesce) |
| Tracker | gabbro TASK-001 closed 2026-12-21; no open gabbro item (`perf-efficient-ip/gabbro-ddr3-lpddr3/INDEX.md`). The pool-age work is memory-controllers MC-058, active |

: Table 18.9: Verification and board status

Open items in the memory-controllers tracker that name gabbro:

| Item | State | What |
|---|---|---|
| BUG-008 | open since 2026-12-05 | `mc_xddr3_training_plane` ties the ZQ controller's demand input to 0, so ZQCS placement 1 (defer under demand) behaves as placement 0 (`common-ip/rtl/macro/mc_xddr3_training_plane.sv:106`; Chapter 11) |
| BUG-010 | open | Unaligned-start transfers. The fix reaches gabbro through the shared blocks and the gabbro test landed 2026-12-21; the item stays open for other work |
| ISSUE-015 | open | The restart formal property above; a ruling on the intended behaviour is pending |
| ISSUE-019 | open | Board cells swing between programmings of one bitstream; on gabbro -6.4 % to +5.6 % at the `sku100b20` check, inside the +-13.7 % seen between two programmings of the 2026-12-17 bitstream (`memory-controllers/issue/open/ISSUE-019.md:70-72`) |

: Table 18.10: Open tracker items that name gabbro

ISSUE-019 bounds what a single board run can show: a pool-age A/B on gabbro
needs repeated programmings of each bitstream, because a single-run
difference of a few percent is inside the recorded swing. Table 18.6 is one
programming per side.

## Open questions and stale comments

1. **What the pool age has not had on gabbro.** One build and one board
   programming carry it (Table 18.3 to Table 18.6). Not measured: 80 MHz
   timing, simulation performance, any threshold other than the reset 4,
   and an age-off build of the same tree (no board knob, Chapter 16). The
   package says its knob values were carried from granite and not
   re-measured on DDR3
   (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:15-17`);
   the `age_thresh` reset of 4 is in the same position.
2. **Retained reports do not match the latest bitstreams.** The newest
   reports in `BOARD/build-gabbro/fpga/reports/` are of 2026-12-04, while
   builds and board runs exist up to 2026-12-26. The later WNS and area
   figures, the pool-age build's included, survive only as tracker text,
   and the pool-age build has no per-block area. The reports carry no
   commit identifier.
3. **The `half_gap` / `defaults` / `half_pair_gap5` read latency** rose from
   118.6 to 159.7 cycles between `sku100b21` and `sku100mc058`. Not traced
   (MC-058 `:655-656`); one programming per side.
4. **Three bank queues are larger than their siblings** in the 2026-12-04
   build (Table 18.2). Not traced.
5. **`u_mode_reg` has no line in the hierarchy report.** Whether the
   mode-register shadow was flattened into the core or reduced by synthesis
   was not determined.
6. **The `windows` / `mixed_bl8` read gap** has no tracker item
   (`TASK-001.md:404-410`).
7. **Board README status is stale** on whether the 100 MHz bitstream has
   run on the board (`BOARD/README.md:25-27`); Table 18.5 lists the runs.
