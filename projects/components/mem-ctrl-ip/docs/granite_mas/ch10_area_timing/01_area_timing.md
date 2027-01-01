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

## How the figures were taken

Area is from a full board synthesis of the granite characterization top
(`granite_char_top`, `make clean-all` then `make synth` in
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/`) of the
tree as it stood on 2026-12-26: commit acdf31cdd with the memory-controllers
MC-058 pool age applied, in the form with the registered retirement strobe.
That is the RTL pushed as 018d6c6ce less the performance counters, which the
board build compiles out (`GRANITE_PERF_CNT` 0); the documented tree
(ae51a748f with the fixes of 2026-12-27 applied) has not been synthesized, so
that the counters' event flops are removed at `GRANITE_PERF_CNT` 0 is not
confirmed by a build, and no area or timing number in this chapter includes
the fixes. Of the fixes, the board build is touched by the tRTW floor in the
top (a 9-bit sum with a clamp where there was an 8-bit expression) and by
`cal_busy_o`, which is constant 0 at `HAS_LPDDR2` 0.
Vivado 2025.1, xc7a100tcsg324-1, the controller on
the 75 MHz system clock (`w_sys_i`, 13.333 ns), every build knob at its
default (`HAS_AGE` 1: the age held in the 16 `gaxi_age_fifo_sync` bank queues, one youngest register). The hierarchy is
`report_utilization -hierarchical` on the synthesized checkpoint.
Synthesized LUT counts run slightly above routed ones (Table 17.2 gives the
routed totals of the whole board top).

## Area by block

| Instance (under `u_ctrl`) | Module | LUT | LUTRAM | FF | BRAM36 |
|---|---|---|---|---|---|
| `u_ctrl` | `granite_top_geared` | 11,218 | 566 | 7,588 | 2 |
| `u_csr` | `granite_csr` | 764 | 0 | 825 | 0 |
| `u_core` | `granite_core` | 10,500 | 566 | 6,763 | 2 |
| `u_core.g_fifo_store.u_fifo_store` | `mc_bank_fifo_store` | 5,854 | 266 | 3,849 | 1 |
| ... 8 write bank queues `g_q_age.g_q[0..7].u_wq` | `gaxi_age_fifo_sync` | 2,316 (272 to 370 each) | 96 | 992 | 0 |
| ... 8 read bank queues `g_q_age.g_q[0..7].u_rq` | `gaxi_age_fifo_sync` | 2,250 (266 to 317 each) | 96 | 992 | 0 |
| ... store logic outside the queues (holds, head records, write-data RAM, the write drain queue `u_wr_drain_q`, flattened in this run, the youngest register, the retirement strobe register, wait counters) | | 1,288 | 74 | 1,865 | 1 |
| `u_core.u_sched_plane` | `mc_scheduler_plane` | 2,954 | 36 | 1,355 | 0 |
| ... `g_bank_pick.u_bank_pick` | `mc_cmd_arb_bank` | 1,215 | 0 | 216 | 0 |
| ...... `g_lane2.u_row_lane` | `mc_row_lane` | 299 | 0 | 6 | 0 |
| ... `u_bank_timers` | `mc_bank_timers` | 888 | 0 | 562 | 0 |
| ...... 8 bank timers `g_rank[0].g_bank[b].u_bt` | `mc_bank_timer` | 870 (103 to 125 each) | 0 | 472 | 0 |
| ... `g_page_policy.u_page_policy` | `mc_page_policy` | 376 | 0 | 301 | 0 |
| ... `u_cmd_release` | `mc_cmd_release` | 266 | 36 | 185 | 0 |
| ...... `u_cmd_fifo` | `gaxi_fifo_sync` | 173 | 36 | 12 | 0 |
| ... `u_global_timers` | `mc_global_timers` | 155 | 0 | 62 | 0 |
| ... plane logic outside the children | | 54 | 0 | 29 | 0 |
| `u_core.u_axi_plane` | `mc_axi4_plane` | 1,105 | 134 | 1,128 | 1 |
| ... `u_rd_ring` | `mc_rd_return_ring` | 530 | 54 | 499 | 1 |
| ...... `u_issue_q` | `gaxi_fifo_sync` | 188 | 8 | 16 | 0 |
| ... `u_rd_intake` | `mc_rd_intake` | 258 | 44 | 296 | 0 |
| ...... `u_slave_rd` (AR and R skids) | `axi4_slave_rd` | 131 | 0 | 224 | 0 |
| ...... `u_order_fifo` | `gaxi_fifo_sync` | 106 | 40 | 18 | 0 |
| ... `u_wr_intake` | `mc_wr_intake` | 193 | 36 | 228 | 0 |
| ...... `u_slave_wr` (AW and W skids) | `axi4_slave_wr` | 127 | 0 | 202 | 0 |
| ... `u_wr_split` | `mc_wr_splitter` | 74 | 0 | 63 | 0 |
| ...... `u_aw_chop` | `mc_axi_burst_chopper` | 54 | 0 | 45 | 0 |
| `u_core.u_dfi_plane` | `mc_dfi_2p1_plane` | 418 | 130 | 203 | 0 |
| ... `u_cdc` (same-clock: three `gaxi_fifo_sync`) | `mc_dfi_cdc` | 349 | 130 | 41 | 0 |
| ...... `g_sync.u_cmd_fifo` | `gaxi_fifo_sync` | 213 | 36 | 8 | 0 |
| ...... `g_sync.u_wd_fifo` | `gaxi_fifo_sync` | 67 | 50 | 12 | 0 |
| ...... `g_sync.u_rd_fifo` | `gaxi_fifo_sync` | 54 | 44 | 8 | 0 |
| ... `u_cmd` | `mc_dfi_cmd_path` | 20 | 0 | 79 | 0 |
| `u_core.u_init_plane.u_init` | `mc_xddr2_init_sequencer` | 167 | 0 | 28 | 0 |
| `u_core.u_train_plane.u_shell` (192 FF in `u_data_sync`) | `mc_training_shell` | 2 | 0 | 200 | 0 |

: Table 17.1: Synthesized area of every granite block, 75 MHz board SKU

Against acdf31cdd (synthesized the same way, 2026-12-24) the controller
grew from 8,040 to 11,218 LUT and from 5,918 to 7,588 FF. The pool age is
almost all of that:

- The store grew 2,975 to 5,854 LUT and 2,195 to 3,849 FF. Each of the 16
  `gaxi_age_fifo_sync` queues holds a 5-bit age, an age-0 flag and a valid
  per entry (112 FF per queue, 1,792 in all) with a decrement per entry, and
  reads the head and peek age-0 flags through muxes. The FIFOs' own
  `youngest` outputs (one mux each, no tree) are unconnected and synthesis
  removes them. The pushed
  age is one 5-bit register and the retirement strobe one flop. The 16 wait counters are live with the age on.
- The pick core grew 946 to 1,215 LUT: `age_refine` now has a non-zero
  aged set to filter.
- Other blocks moved by synthesis noise only.

The age's price against the stamp form (built earlier on 2026-12-25 and
removed by the Micro Architect's ruling that the age come out of the FIFO)
is 1,724 LUT and 928 FF in the store. That form held the ages as push
stamps beside `mc_bank_queue` FIFOs; its store was 4,130 LUT and 2,921 FF.

The 16 bank queues are 4,566 of the core's 10,500 LUT. Bank 3's write queue is
the largest (370 LUT) and bank 7's read queue next (317); the rest are 266 to
300.
The queues are identical RTL, so the extra is logic that synthesis placed
in those instances; which logic has not been traced. Bank 3's write queue
was also the largest before MC-058.

The pick core and the bank timers together are 2,103 of the core's 10,500
LUT.

The training plane's 200 FF are its configuration synchronizer; with
`HAS_LPDDR2 = 0` nothing else of it is built.

## Timing

| Build | Clock | WNS | Source |
|---|---|---|---|
| Board SKU, 75 MHz, synthesized | 13.333 ns | +1.662 ns | this synthesis run |
| Board SKU, 75 MHz, routed, commit 018d6c6ce | 13.333 ns | +0.420 ns (43,385 LUT) | kept run `granite_mc058_2026-12-26/timing/sku75`; memory-controllers MC-058 |
| Board SKU, 100 MHz, routed, commit 018d6c6ce | 10.000 ns | +0.006 ns, 0 endpoints (44,078 LUT) | kept run `granite_mc058_2026-12-26/timing/sku100`; memory-controllers MC-058 |
| Registered retirement strobe, before the performance counters: 75 / 100 MHz, routed | | +0.327 ns (43,412 LUT) / +0.005 ns, 0 endpoints (44,352 LUT) | memory-controllers MC-058, `board_ret`, 2026-12-26 |
| Same-cycle retirement (replaced 2026-12-26): 75 / 100 MHz, routed | | +0.181 ns / -0.231 ns, 62 endpoints | `board_fifo` |
| Stamp form (removed 2026-12-25): 75 / 100 MHz, routed | | +0.247 ns / -0.300 ns, 140 endpoints | memory-controllers MC-058, third stamp form |
| Before MC-058: 75 MHz, routed (`sku75celltune`) | 13.333 ns | +0.536 ns | `compare_three_way_2026-12-22.md`, build table, commit d553caf7a |
| Before MC-058: 100 MHz, routed (`sku100celltune`) | 10.000 ns | +0.023 ns | `compare_three_way_2026-12-22.md`, build table, commit 11db54463 |
| MC-058 tree with `HAS_AGE = 0`: 100 MHz, routed | 10.000 ns | +0.016 ns (40,676 LUT) | memory-controllers MC-058 baseline, 2026-12-25 |

: Table 17.2: Timing closure

LUT counts in this table are the whole board top (`granite_char_top`,
`utilization_impl.txt`); the kept run is under
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/kept_runs/`.
With the pool age held in the bank FIFOs and the
retirement strobe off a register, 75 MHz closes at +0.420 ns. 100 MHz
closes at +0.006 ns with no failing endpoint, which is inside the 0.2 ns
placement spread the Micro Architect's timing rule (2026-11-08) budgets: it
is met, not a predictable closure, and 75 MHz stays the supported board
point. With the retirement taken in the cycle of the fire, 100 MHz failed by
0.231 ns on 62 endpoints, 47 of them inside the bank FIFOs: the path ran
from the pick's winner register (`r_win_pair`) through the pick logic, the
fire strobe and `age_dec` into the FIFO entries, nine logic levels in all. That build also
failed on the pick's class select (`r_win_pair` to `r_win_cls`, -0.230 ns)
and the test generator's read engine (-0.050 ns), which are not age logic;
they pass in this build but with no margin. Chapter 7 (section "100 MHz on
the age path: what was measured on granite") has the four forms measured.

## Status

| Item | State |
|---|---|
| Board, 75 MHz | Before MC-058: 285 characterization cells, 0 mismatched (`sku75celltune`, 2026-12-20). With the pool age: 285 cells, 0 mismatched (`sku75mc058`, 2026-12-26, MC-058) |
| Board, 100 MHz | Before MC-058: 285 cells, 0 mismatched (`sku100celltune`, 2026-12-20). With the pool age: 285 cells, 0 mismatched (`sku100mc058`, 2026-12-26, MC-058) |
| Performance | On the board, mean over the cells (bandwidth over all 285; read latency over the 282 that read in both passes), the 2026-12-21 pass (`sku75b21` / `sku100b21`, RTL before the pool age) against commit 018d6c6ce (`sku75mc058` / `sku100mc058`), memory-controllers MC-058: at 75 MHz total bandwidth 602.1 and 619.2 MB/s, mean read latency 63.6 and 61.4 cycles, mean of the per-cell maximum 95.9 and 91.4 cycles; at 100 MHz 807.0 and 830.1 MB/s, 63.9 and 61.3 cycles, 99.2 and 95.1 cycles. The pool age in simulation, mean over the 285-cell suite, every cell 0 mismatched: ages off 619.7 MB/s, mean read latency 56.52 cycles, worst 88.44 cycles (`granite_char_perf_mc058_a0.csv`); as built 619.0 MB/s, 54.51 and 83.55 cycles (`granite_char_perf_mc058_ret.csv`); the same-cycle retirement it replaced 619.1 MB/s, 54.36 and 82.53 cycles (`granite_char_perf_mc058_fifo.csv`), 147 cells identical to the built form. Against pumice the numbers are in the comparison document of 2026-12-22 (section 3.5) |
| Component tests | `perf-efficient-ip/granite-ddr2-lpddr2/dv/tests/top/`: 49 passed, 5 skipped, 1 expected failure; `common-ip/dv/tests/macro/`: 70 passed, 6 expected failures; both after `make clean-all`, 2026-12-26 (memory-controllers MC-058), before the fixes of 2026-12-27. With the fixes, after `make clean-all`, 2026-12-27: `perf-efficient-ip/granite-ddr2-lpddr2/dv/tests/top/` 49 passed, 5 skipped, 1 expected failure; `common-ip/dv/tests/fub/` 280 passed; `common-ip/dv/tests/macro/` 70 passed, 6 expected failures |
| Formal | Not run on the documented tree, with or without the fixes of 2026-12-27. No property covers the pool age, and `formal/mc_common/mc_cmd_arb_bank` proves the arbiter with `LANE_AGED` and `PRE_COURTESY_AGED` at their defaults (1), not at granite's 0 (memory-controllers MC-058) |

: Table 17.3: Verification and board status

## The single axi4-plane build, 2026-12-27

The numbers above this section were taken before granite moved onto the single `mc_axi4_plane` and the `mc_store_bank_fifo` storage-plane. This section repeats the builds, the simulation suite and the board passes on the new RTL (working tree of 2026-12-27, not yet committed), against the pool-age passes of 2026-12-26 (`sku75mc058`, `sku100mc058`). No formal run has been made on this tree.

### Timing and area

| Measure | 75 MHz, old | 75 MHz, new | 100 MHz, old | 100 MHz, new |
|---|---|---|---|---|
| Routed worst setup slack | +0.420 ns | +0.818 ns | +0.006 ns | +0.003 ns |
| Routed worst hold slack | not recorded here | +0.021 ns | not recorded here | +0.011 ns |
| Whole design, LUT | 43,385 | 43,443 | 44,078 | 44,071 |
| Whole design, FF | 38,198 | 38,132 | 38,207 | 38,146 |

: Table 17.4: granite routed timing and whole-design area, before and after the single axi4-plane, `ExtraTimingOpt`

The 100 MHz point is met with no margin, as it was before: +0.003 ns is inside the 0.2 ns placement spread.

### Simulation, 285 cells, seed 0

Old is `granite_char_perf_mc058_qdepth.csv`, new is `granite_char_perf_axi1_new.csv`. No cell mismatched in either.

| Measure, mean over 285 cells | Old | New |
|---|---|---|
| Write bandwidth | 303.30 MB/s | 303.31 MB/s |
| Read bandwidth | 315.74 MB/s | 315.74 MB/s |
| Read latency, mean | 54.51 cycles | 60.30 cycles |
| Read latency, worst | 83.55 cycles | 89.52 cycles |
| Write latency, mean | 6.02 cycles | 7.58 cycles |
| Write latency, worst | 50.51 cycles | 84.38 cycles |

: Table 17.5: granite simulation suite before and after the single axi4-plane

No cell moves by 2 percent in bandwidth. The read cycle count of a cell (first AR to last R) is identical in 274 of the 285 cells and differs by at most 1 cycle in the rest. Latency rises in 93 cells and is unchanged in 192. The 93 are every cell that issues bursts longer than one DRAM burst (all 68 of `every`, the 9 `windows`, 8 `concurrent`, 8 `multigen`); the 192 are the single-burst `half_*` cells. Latency is counted from the AR or AW handshake. The old plane held ARREADY or AWREADY low while its chopper or splitter pushed the pieces of a burst; the record intake accepts the next address while the record before it is still being expanded. The same request is accepted earlier and waits inside the controller instead of at the port; the data moves on the same cycles. Eight cells show the worst write latency up by 549 to 1,059 cycles for the same reason: an AW accepted early and held as a record behind a long burst.

### Board, Nexys A7

| Measure | 75 MHz, old | 75 MHz, new | 100 MHz, old | 100 MHz, new |
|---|---|---|---|---|
| Cells run, clean, mismatched | 285, 285, 0 | 285, 285, 0 | 285, 285, 0 | 285, 285, 0 |
| Write bandwidth, mean of 285 cells | 303.3 MB/s | 303.3 MB/s | 406.7 MB/s | 406.7 MB/s |
| Read bandwidth, mean of 285 cells | 315.9 MB/s | 315.9 MB/s | 423.4 MB/s | 423.4 MB/s |
| Total bandwidth, mean of 285 cells | 619.2 MB/s | 619.2 MB/s | 830.1 MB/s | 830.1 MB/s |
| Cells whose total moved 2 percent or more | | 0 | | 0 |
| Largest fall, one cell | | `half_gap/open_page/half_pair_gap0_fid`, 569.5 to 565.2 MB/s | | `half_gap/close_page/half_pair_gap0_fid`, 763.8 to 753.3 MB/s |
| Read latency, mean of the per-cell means | 61.4 cycles | 67.3 cycles | 61.2 cycles | 67.3 cycles |
| Read latency, mean of the per-cell worst | 92.1 cycles | 97.7 cycles | 95.8 cycles | 101.1 cycles |

: Table 17.6: granite board passes before (`sku75mc058`, `sku100mc058`, 2026-12-26) and after (`sku75axi1`, `sku100axi1`, 2026-12-27) the single axi4-plane

| Profile | Cells | 75 MHz total, old | new | 75 MHz read latency mean, old | new | 100 MHz total, old | new | 100 MHz read latency mean, old | new |
|---|---|---|---|---|---|---|---|---|---|
| `every` | 68 | 1,100.9 | 1,100.9 | 68.4 | 86.5 | 1,474.8 | 1,474.8 | 68.5 | 86.0 |
| `windows` | 9 | 969.0 | 968.7 | 63.5 | 79.3 | 1,318.7 | 1,318.9 | 62.0 | 77.3 |
| `concurrent` | 8 | 505.9 | 505.9 | 53.4 | 70.7 | 677.6 | 677.6 | 53.1 | 70.3 |
| `multigen` | 8 | 447.4 | 447.3 | 77.4 | 100.0 | 599.1 | 599.2 | 77.1 | 99.8 |
| `half_burst` | 24 | 350.8 | 350.9 | 62.1 | 62.2 | 469.4 | 469.4 | 62.1 | 63.2 |
| `half_burst8` | 24 | 528.5 | 528.3 | 53.6 | 53.6 | 706.6 | 706.4 | 53.4 | 53.4 |
| `half_gap` | 48 | 184.4 | 184.3 | 95.2 | 95.0 | 245.8 | 246.1 | 94.4 | 95.5 |
| `half_threads` | 96 | 576.3 | 576.3 | 40.4 | 40.4 | 772.8 | 772.8 | 40.5 | 40.5 |

: Table 17.7: granite board passes by profile; total bandwidth in MB/s, latency in cycles

The board shows what the simulation shows: bandwidth unchanged in every cell, and the read latency counted from the AR handshake up in the four multi-burst profiles and unchanged in the four single-burst ones.

Lost with the single plane: read and write combining (`STORE_MERGE_EN`), snarf and the shared address mapper stop elaboration now, so the research configuration of the granite board target builds the narrow pack only.

Component suites on this tree, each from `make clean-all` with `make run-all-func-parallel`, 2026-12-27: `common-ip/dv/tests/fub` 280 passed; `common-ip/dv/tests/macro` 81 passed, 1 skipped, 6 expected failures; granite top 47 passed, 5 skipped, 1 expected failure; gabbro top 39 passed; pumice top 310 passed, 4 skipped.

With the scheduler settings file of 2026-12-28 (no granite value changed), from clean on the final RTL, 2026-12-28: granite top 47 passed, 5 skipped, 1 expected failure, the same counts as on 2026-12-27; `common-ip/dv/tests/macro` 111 passed, 1 skipped, 6 expected failures (81 passed on 2026-12-27; the suite now includes `test_mc_sched_cfg_alignment.py`); gabbro top 39 passed; pumice top 310 passed, 4 skipped. Lint reports 0 errors on `granite_core` and `granite_top_geared`. The granite board build was not rebuilt for the settings file.

With the scheduler convergence of 2026-12-28 (memory-controllers MC-063; no granite setting changed value), func level, from clean, 2026-12-28: granite macro (a new suite) 4 passed; granite top 47 passed, 5 skipped, 1 expected failure, the same counts as before the change; `common-ip/dv/tests/macro` 252 passed, 1 skipped, 6 expected failures (111 passed before; the suite now includes `test_mc_store_sched_planes_faults.py`). The suites are listed in [Chapter 16](../ch09_configuration/01_builds.md), section "Verification suites". Every area, timing and board number above this paragraph is from before this change; the area, timing and board results with it are in the next section.

Per-cell table: `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/csv/char_granite_board_axi1_old_vs_new_2026-12-27.csv`.

## The scheduler convergence build, 2026-12-28 (MC-063)

This section repeats the builds and the board passes with the scheduler convergence (memory-controllers MC-063) applied. The bitstreams were built from the MC-063 working tree, which is not committed. Old is the last build before it, the single axi4-plane builds of 2026-12-27 (`sku75axi1`, `sku100axi1`); new is `sku75mc063` and `sku100mc063`. All four board runs used `--txn-scale 4000` and the same eight profiles. Total bandwidth is the mean over the cells of write plus read MB/s.

| Measure | 75 MHz, old | 75 MHz, new | 100 MHz, old | 100 MHz, new |
|---|---|---|---|---|
| Routed worst setup slack | +0.818 ns | +0.538 ns | +0.003 ns | +0.014 ns |
| Whole design, LUT | 43,443 | 43,478 | 44,071 | 44,144 |
| Whole design, FF | 38,132 | 38,169 | 38,146 | 38,178 |
| Cells run, mismatched | 285, 0 | 285, 0 | 285, 0 | 285, 0 |
| Write bandwidth, mean of 285 cells | 303.3 MB/s | 303.3 MB/s | 406.7 MB/s | 406.7 MB/s |
| Read bandwidth, mean of 285 cells | 315.9 MB/s | 315.9 MB/s | 423.4 MB/s | 423.3 MB/s |
| Total bandwidth, mean of 285 cells | 619.2 MB/s | 619.2 MB/s | 830.1 MB/s | 830.1 MB/s |
| Cells whose total moved 2 percent or more | | 0 | | 0 |
| Read latency, mean of the per-cell means | 67.3 cycles | 67.2 cycles | 67.3 cycles | 67.2 cycles |
| Read latency, mean of the per-cell worst | 97.7 cycles | 98.3 cycles | 101.1 cycles | 101.9 cycles |

: Table 17.8: granite routed timing, whole-design area and board passes before (`sku75axi1`, `sku100axi1`, 2026-12-27) and after (`sku75mc063`, `sku100mc063`, 2026-12-28) the scheduler convergence

The 100 MHz build met timing on the third placement directive tried, `Explore`, at +0.014 ns. `ExtraTimingOpt` gave -0.208 ns and `AltSpreadLogic_high` gave -0.169 ns; every failing path was inside the pick core, which the change did not edit. The 100 MHz slack is under the 0.2 ns budget before and after the change: met, not margin.

One cell changed its read latency without changing its bandwidth. `half_gap/defaults/half_pair_gap3` at 75 MHz kept its bandwidth (134.3 to 133.9 MB/s) while its mean read latency went from 83.1 to 106.9 cycles and its worst from 84 to 113. The same scenario under `open_page` went the other way in the same pair of runs: 102.6 to 83.1 cycles mean, 104 to 84 worst. The other ten `half_pair_gap3` cells read 83.1 cycles in both runs. The scenario has two latency states, and each build landed in the slow one once. This is not explained.

A second build of the tree followed the same day for pumice, scoria and gabbro (the fix of memory-controllers BUG-023 to the knob latch, and register changes on gabbro and scoria). granite was not rebuilt: it does not build the knob latch and none of its registers changed. Its suites were rerun on that tree from clean: granite macro 4 passed; granite top 47 passed, 5 skipped, 1 expected failure. A third build (`sku75mc063c`, `sku100mc063c`) changes only the board constraints: the two fast-release bits of `SCHED_POLICY` are timed paths (memory-controllers ISSUE-033). Routed at 75 MHz: LUT 43,478 to 43,480, FF 38,169 to 38,169, worst setup slack +0.538 to +0.292 ns. At 100 MHz (`Explore`): LUT 44,144 to 44,155, FF 38,178 to 38,184, slack +0.014 to +0.008 ns, under the 0.2 ns budget as before. Board, the `every`, `windows` and `concurrent` profiles (85 cells) against the same cells of the first build: 75 MHz 0 mismatches, 1,030.9 to 1,031.2 MB/s, mean read latency 84.0 to 83.9 cycles; 100 MHz 0 mismatches, 1,383.2 to 1,383.2 MB/s, 83.6 to 83.7 cycles; 0 cells moved 2 percent or more at either clock.

Per-cell table: `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/csv/char_granite_board_mc063_old_vs_new_2026-12-28.csv`.

## The 8-entry store build, 2026-12-29 (MC-065)

Every table and number above this section was measured with the store at 16 entries per direction. On 2026-12-29 the Micro Architect ruled 8 entries per direction for the controllers that build the bank FIFO store (memory-controllers MC-065): `CFG_NUM_ENTRIES` and `GRANITE_SEAM_N` are 8, the board harness defaults `NUM_ENTRIES` to 8, and with `BANK_FIFO_DEPTH` 0 each bank queue is 8 deep. The numbers below are 16 entries against 8.

ASAP7, the granite controller only, commit 1a2913a8b: whole controller 32,859.2 to 29,700.6 um2 and 36,946 to 34,472 flip-flops; the store 7,522.8 to 4,620.6 um2 and 6,429 to 4,165 flip-flops; the AXI4 plane 3,354.6 to 3,190.5 um2; the scheduler plane 3,052.1 to 2,959.8 um2; the DFI plane 17,266.2 um2 in both; the controller without the DFI plane 15,593.0 to 12,434.4 um2.

Board, Nexys A7, 285 cells per clock, 0 mismatches, `--txn-scale 4000`. At 75 MHz: total 619.2 to 593.6 MB/s (write 303.3 to 283.4, read 315.9 to 310.2), mean read latency 67.2 to 58.6 cycles, 96 cells down 2 percent or more and 0 up. At 100 MHz: total 830.1 to 795.3 MB/s (write 406.7 to 379.7, read 423.3 to 415.6), mean read latency 67.2 to 58.1 cycles, 103 cells down and 1 up. The `every/bank_interleave` cells at 100 MHz go from 1,408.0 to 1,141.4 MB/s (17 cells, 13 down). Routed, the whole board design: LUT 43,480 to 40,934 at 75 MHz and 44,155 to 41,254 at 100 MHz; FF 38,169 to 36,533 and 38,184 to 36,532; worst setup slack +0.292 to +0.909 ns at 75 MHz and +0.008 to +0.019 ns at 100 MHz. The 100 MHz slack is still under the 0.2 ns budget: met, not margin.

Suites at 8 entries, func level, from clean: granite macro 4 passed; granite top 47 passed, 5 skipped, 1 expected failure; `common-ip/dv/tests/macro` 258 passed, 1 skipped, 6 expected failures.

The loss is on the write side and is largest where the traffic is spread across many banks at once. The run halved the pool and the per-queue depth together, so it does not separate the two. The store chapter has the same numbers in tables, with gabbro's, in the section "Pool size and queue depth (MC-065, 2026-12-29)".

**Realistic and unrealistic cells.** The Micro Architect ruled on 2026-12-29 that every cell is always run and that the unrealistic cells are reported in a table of their own; the tags and the reasons are in the store chapter and in `cell_realism_tags_2026-12-29.csv`. granite at pool 8: realistic cells (28) write -0.4 %, read -0.1 %, total -0.3 % at 75 MHz and -0.3 %, 0.0 %, -0.2 % at 100 MHz, worst cell -7.5 % (`windows/defaults/random_bl8`), 1 cell down 2 percent or more at each clock; unrealistic cells (257) total -3.3 % at both clocks, worst -24.5 %, 95 and 102 cells down 2 percent or more.

## The fixed-timing build, 2026-12-31 (MC-051)

The board build now carries the JEDEC timings as constants (`FIXED_TIMINGS` 1). Two bitstreams from one commit, 4feb35150, 75 MHz, `ExtraTimingOpt`: the shipped build, and a control with `GRANITE_FIXED_TIMINGS=0`. The control has the same LUT, FF and slack as the 2026-12-29 build above, so the `sku75e8` board results stand for the runtime registers.

| Routed, Nexys A7, 75 MHz | Runtime registers | Fixed timings |
|---|---|---|
| Controller, LUT / FF | 8,607 / 5,871 | 7,318 / 5,322 |
| Whole board design, LUT / FF | 40,934 / 36,533 | 39,524 / 35,979 |
| Worst setup / hold slack, ns | +0.909 / +0.024 | +0.668 / +0.014 |

: Table 17.9: granite with runtime and fixed timings

The worst path of the fixed build is inside the pick core (`r_is_col` to `r_win_cls`); the control's is in the traffic generator's registers.

Board, `--txn-scale 4000`, the eight profiles, image read back and verified, 128 MB memory test clean: 289 cells, 0 mismatches. Against `sku75e8`, per cell: realistic cells (28) write -0.03 %, read 0.00 % on average, worst -0.7 %; unrealistic cells (261) write 0.00 %, read 0.00 %, worst -1.8 %. The only cells that move more than 1 % are `half_gap` at gap 0, which read one of two levels; repeating the profile on both builds showed the same 1.6 to 1.8 % step between two runs of the runtime build (ISSUE-019).

At 100 MHz (2027-01-01, commit 077ca1947, `Explore` placement, the same pair of builds):

| Routed, Nexys A7, 100 MHz | Runtime registers | Fixed timings |
|---|---|---|
| Controller, LUT / FF | 8,836 / 5,871 | 7,784 / 5,368 |
| Whole board design, LUT / FF | 41,254 / 36,532 | 40,237 / 36,029 |
| Worst setup / hold slack, ns | +0.019 / +0.018 | +0.004 / +0.018 |

: Table 17.10: granite with runtime and fixed timings at 100 MHz

Both meet timing without margin, under the 0.2 ns budget, as the earlier 100 MHz builds did; the worst path of each starts inside the pick core. Board, same eight profiles, 128 MB memory test clean: 289 cells, 0 mismatches. Against `sku100e8`, per cell: realistic cells (28) write 0.00 %, read 0.00 % on average, worst -0.2 %; unrealistic cells (261) write 0.00 %, read -0.01 %, worst -1.8 %. The five cells that move more than 1 % are again `half_gap` reads at gap 0, two up and three down between the same two levels; that profile was not repeated at 100 MHz.
