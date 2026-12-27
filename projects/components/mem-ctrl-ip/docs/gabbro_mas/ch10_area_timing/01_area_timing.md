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

## What has and has not been measured

The documented tree is commit 2d1b29b3e with the uncommitted working-tree
changes applied. Those changes port the store's pool age to gabbro
(2026-12-26): `HAS_AGE` 1, `SCHED_POLICY.age_thresh` reset 4, and the
pool-age and bank-queue-depth counters (`mc_age_perf_counters`, the
`PERF_AGE_*` and `PERF_QDEPTH_*` registers).

**Every gabbro measurement in the repository predates that port.** The last
board run is 2026-12-21, the last retained place-and-route report is
2026-12-04. For the ported change:

- area: not yet measured on gabbro;
- timing at 100 MHz and at 80 MHz: not yet measured on gabbro;
- simulation performance (bandwidth, read latency): not yet measured on
  gabbro;
- board results: not yet measured on gabbro.

No granite figure is quoted in its place. The pool age held in the bank
FIFOs changes the store's module (`gaxi_age_fifo_sync` queues instead of
`mc_bank_queue`) and adds logic in the pick core, so the area and timing
below describe a store that the documented tree no longer builds. They are
given as the last known state of gabbro on the board, with the build each
came from.

Paths beginning `BOARD/` are under
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/`; tracker paths are under
`vault/tracking/projects/components/mem-ctrl-ip/`.

## How the figures were taken

Area and timing are from Vivado 2025.1 place-and-route reports of the board
top `gabbro_char_top` on the xc7k325tffg900-2, speed grade -2, found in the
working tree under `BOARD/build-gabbro/fpga/`. `fpga/reports/`, `fpga/build/` and `fpga/bitstream/` are build output and
are ignored by `BOARD/build-gabbro/.gitignore:3-5`: the reports are local
artifacts, not part of the commit. Whether the three `reports_*_budget_*`
directories are tracked was not checked. The reports do not
record the commit they were built from; the build is identified by the
report date and by the tracker entry of that date.

| Report directory | Report date | Build |
|---|---|---|
| `fpga/reports/` | 2026-12-04 05:58 | 100 MHz, host 256 bits, row lane built (`DUAL_ISSUE` 1); the `gabbro_ddr3_100mhz_lane_2026-12-04.bit` build (gabbro TASK-001, phase 5b) |
| `fpga/reports_100mhz_budget_ExtraTimingOpt/` | 2026-12-03 19:16 | 100 MHz, host 128 bits, single issue |
| `fpga/reports_100mhz_budget_AltSpreadLogic_high/` | 2026-12-03 19:00 | 100 MHz, host 128 bits, single issue |
| `fpga/reports_80mhz_budget_AltSpreadLogic_high/` | 2026-12-03 19:24 | 80 MHz, host 128 bits, single issue |

: Table 17.1: Place-and-route reports present in the working tree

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

: Table 17.2: Routed area of every gabbro block, 100 MHz board build of 2026-12-04 (before the pool age; performance counters not built)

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
  (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:1516-1562`)
  are core-level logic and are part of the 879 FF line.
- The whole board top in the same build is 45,260 LUT, 41,803 FF, 8 BRAM36
  and 32 DSP (`BOARD/build-gabbro/fpga/reports/utilization_impl.txt:35`, `:40`, `:106`;
  `utilization_hier.txt:25`); the characterization engines are 29,218 LUT of
  it (`utilization_hier.txt:116`). The controller is 22 % of the board top's
  LUTs.

### Controller totals of the other recorded builds

These are quoted from the tracker entries of each build; the hierarchy
reports for the last two are not in the working tree.

| Build | `gabbro_top_geared` | Source |
|---|---|---|
| 2026-12-03, 80 MHz, host 128 bits, first silicon | 16,087 LUT / 17,026 FF / 8 BRAM36 | gabbro TASK-001 (`perf-efficient-ip/gabbro-ddr3-lpddr3/task/closed/TASK-001.md:130-131`) |
| 2026-12-03, 100 MHz, host 128 bits | 15,995 LUT / 17,847 FF / 8 BRAM36 | TASK-001 `:201` |
| 2026-12-03, 100 MHz, host 256 bits (width converters bypassed) | 9,011 LUT / 7,954 FF / 8 BRAM36 | TASK-001 `:272-273` |
| 2026-12-04, 100 MHz, row lane built | 9,768 LUT / 8,007 FF / 8 BRAM36 (+757 LUT over single issue) | TASK-001 `:364-367`; Table 17.2 |
| 2026-12-09, 100 MHz, row lane, `GABBRO_PERF_CNT` 1 | 11,703 LUT / 9,380 FF, of which `u_perf` 1,000 LUT / 1,193 FF | memory-controllers MC-042 (`memory-controllers/task/closed/MC-042.md:145-148`) |
| Documented tree (pool age, age counters) | not yet measured on gabbro | |

: Table 17.3: Controller totals by build

The drop from 15,995 to 9,011 LUT on 2026-12-03 is the host width going
from 128 to 256 bits, the DFI word, which removes the two AXI width
converters from the build (TASK-001 `:268-273`).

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
| Documented tree (pool age, age counters) | | not yet measured on gabbro | | |

: Table 17.4: Timing closure by build

Every recorded 100 MHz build met timing with the 0.2 ns budget. The clocks
in the 2026-12-04 report are the 200 MHz board clock, sys4x at 2.500 ns,
sys at 10.000 ns and the 200 MHz delay reference
(`BOARD/build-gabbro/fpga/reports/clocks.txt`). Only the sys clock has
constrained setup paths in the per-clock summary; sys4x is used inside the
PHY serializers.

Whether 100 MHz still closes with the pool age is open. The age adds a
per-entry decrement and a head-flag path inside every bank queue and a
filter in the pick core. No gabbro build has exercised that path.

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
| Documented tree | | Pool age, age counters | | not yet measured on gabbro | |

: Table 17.5: Board runs

The cell counts and the zero mismatch totals of `sku100b20` and
`sku100b21` in the table are a recount of the tracked CSVs for this book
(the `ok` and `mismatched` columns, eight profile files per tag, the
`_perf.csv` files excluded): 193 rows, mismatch sum 0, no row not ok, for
each tag.

### First silicon, 80 MHz

Sequential bandwidth with four generators on the 128-bit host port
(`BOARD/results/gabbro_bw_first_silicon.log`):

| Direction | Burst | MB/s | Port utilization | Beats mismatched |
|---|---|---|---|---|
| write | 64 | 1,209.4 | 0.945 | 0 |
| read | 64 | 1,209.6 | 0.945 | 0 |
| write | 16 | 1,048.8 | 0.819 | 0 |
| read | 16 | 1,065.4 | 0.832 | 0 |

: Table 17.6: First-silicon bandwidth, 80 MHz, 128-bit host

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

: Table 17.7: gabbro `sku100lane` (2026-12-04, row lane on) against granite `sku100head` (2026-11-29), from `BOARD/results/compare_gabbro_sku100lane_vs_granite_sku100head_2026-12-04.md`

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
Table 17.7.

The row lane's own effect, gabbro lane on against gabbro single issue
(geomean per group): bank-interleave 1.95x, windows defaults 1.57x,
half_burst8 close-page 1.41x, half_threads close-page 1.26x, everything
else 0.99x to 1.08x (TASK-001 `:375-378`).

### Known gap

The `windows` / `mixed_bl8` read cells reached 0.23 to 0.30 of the port
against granite's 0.70 to 0.73 on the 2026-12-04 boards. TASK-001 closed on
2026-12-21 with this recorded as not done and not filed elsewhere
(`TASK-001.md:379-380`, `:404-410`). Whether the pool age moves these cells
is not yet measured on gabbro.

## Status

| Item | State |
|---|---|
| Board, 100 MHz | Before the pool age: 193 characterization cells, 0 mismatched (`sku100b21`, 2026-12-21). With the pool age: not yet run |
| Board, 80 MHz | First silicon 2026-12-03, data clean (Table 17.6). No characterization run at 80 MHz is in the repository. With the pool age: not yet run |
| Timing | Before the pool age: every recorded 100 MHz build met, latest +0.577 ns (2026-12-21). With the pool age: not yet built |
| Area | Before the pool age: Table 17.2 and Table 17.3. With the pool age: not yet measured |
| Simulation performance | No gabbro simulation performance result for the pool age is in the repository |
| Component tests | Last recorded full run: 48 passed, 0 reruns, at FULL from clean, 2026-12-21 (memory-controllers BUG-010, `memory-controllers/bug/open/BUG-010.md:159-160`). The func suite passed 17 during granite's MC-058 work on the shared RTL (`memory-controllers/task/active/MC-058.md:546`). No run of the suite on the documented tree is recorded in the trackers, and none was made for this book. The `perf` cell's pool-age checks (Chapter 16) are part of the uncommitted port |
| Board gate (`make sim`) | Last recorded: 21 passed, 2026-12-04 (gabbro TASK-001 `:353-354`); 8 passed for the characterization simulation on 2026-12-21 (BUG-010 `:101`). Not recorded on the documented tree |
| Formal | No property covers the pool age on gabbro. The restart property of `mc_cmd_arb_bank` fails at the base case (memory-controllers ISSUE-015, open; gabbro is the only build with the restart quiesce) |
| Tracker | gabbro TASK-001 closed 2026-12-21; no open gabbro item (`perf-efficient-ip/gabbro-ddr3-lpddr3/INDEX.md`) |

: Table 17.8: Verification and board status

Open items in the memory-controllers tracker that name gabbro:

| Item | State | What |
|---|---|---|
| BUG-008 | open since 2026-12-05 | `mc_xddr3_training_plane` ties the ZQ controller's demand input to 0, so ZQCS placement 1 (defer under demand) behaves as placement 0 (`common-ip/rtl/macro/mc_xddr3_training_plane.sv:106`; Chapter 11) |
| BUG-010 | open | Unaligned-start transfers. The fix reaches gabbro through the shared blocks and the gabbro test landed 2026-12-21; the item stays open for other work |
| ISSUE-015 | open | The restart formal property above; a ruling on the intended behaviour is pending |
| ISSUE-019 | open | Board cells swing between programmings of one bitstream; on gabbro -6.4 % to +5.6 % at the `sku100b20` check, inside the +-13.7 % seen between two programmings of the 2026-12-17 bitstream (`memory-controllers/issue/open/ISSUE-019.md:70-72`) |

: Table 17.9: Open tracker items that name gabbro

ISSUE-019 bounds what a single board run can show: a pool-age A/B on gabbro
needs repeated programmings of each bitstream, because a single-run
difference of a few percent is inside the recorded swing.

## Open questions and stale comments

1. **The pool age is unmeasured on gabbro in every respect**: area, 100 MHz
   and 80 MHz timing, simulation performance, board correctness and board
   performance. The package says its knob values were carried from granite
   and not re-measured on DDR3
   (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:15-17`);
   that now covers `HAS_AGE` 1 and the `age_thresh` reset of 4 as well.
2. **Retained reports do not match the latest bitstreams.** The newest
   reports in `BOARD/build-gabbro/fpga/reports/` are of 2026-12-04, while
   bitstreams and board runs exist up to 2026-12-21 (a
   `gabbro_ddr3_100mhz_perf_2026-12-09.bit` is in
   `BOARD/build-gabbro/fpga/bitstream/`). The later WNS and area figures
   survive only as tracker text. The reports carry no commit identifier.
3. **Cell count of `sku100b20`.** gabbro TASK-001 `:391-392` says 189 cells;
   the tracked CSVs of that tag hold 193 rows. The BUG-021 entry for
   `sku100b21` says 193. The difference of four is unexplained here (the
   2026-12-03 comparison counts 189 as the cells granite also ran, of 193
   run, TASK-001 `:285`).
4. **Three bank queues are larger than their siblings** in the 2026-12-04
   build (Table 17.2). Not traced.
5. **`u_mode_reg` has no line in the hierarchy report.** Whether the
   mode-register shadow was flattened into the core or reduced by synthesis
   was not determined.
6. **The `windows` / `mixed_bl8` read gap** has no tracker item
   (`TASK-001.md:404-410`).
7. **Board README status is stale** on whether the 100 MHz bitstream has
   run on the board (`BOARD/README.md:25-27`); Table 17.5 lists the runs.
