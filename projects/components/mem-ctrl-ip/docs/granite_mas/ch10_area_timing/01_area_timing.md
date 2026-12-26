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
documented tree, commit acdf31cdd with the memory-controllers MC-058 change
set applied, 2026-12-25: Vivado 2025.1, xc7a100tcsg324-1, the controller on
the 75 MHz system clock (`w_sys_i`, 13.333 ns), every build knob at its
default (`HAS_AGE` 1: the age held in the 16 `gaxi_age_fifo_sync` bank queues, one youngest register). The hierarchy is
`report_utilization -hierarchical` on the synthesized checkpoint.
Synthesized LUT counts run slightly above routed ones (Table 16.2 gives the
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

: Table 16.1: Synthesized area of every granite block, 75 MHz board SKU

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

The 16 bank queues are 4,566 LUT, 43 % of the core. Bank 3's write queue is
the largest (370 LUT) and bank 7's read queue next (317); the rest are 266 to
300.
The queues are identical RTL, so the extra is logic that synthesis placed
in those instances; which logic has not been traced. Bank 3's write queue
was also the largest before MC-058.

The pick core and the bank timers together are 2,103 LUT, 20 % of the
core. These are the two places the budget flavor (aplite, MC-051) is
cutting.

The training plane's 200 FF are its configuration synchronizer; with
`HAS_LPDDR2 = 0` nothing else of it is built.

## Timing

| Build | Clock | WNS | Source |
|---|---|---|---|
| Board SKU, 75 MHz, synthesized | 13.333 ns | +1.662 ns | this synthesis, `fpga/reports/timing_summary_synth.txt` |
| Board SKU, 75 MHz, routed | 13.333 ns | +0.327 ns (43,412 LUT) | memory-controllers MC-058, `board_ret`, 2026-12-26 |
| Board SKU, 100 MHz, routed | 10.000 ns | +0.005 ns, 0 endpoints (44,352 LUT) | memory-controllers MC-058, `board_ret`, 2026-12-26 |
| Same-cycle retirement (replaced 2026-12-26): 75 / 100 MHz, routed | | +0.181 ns / -0.231 ns, 62 endpoints | `board_fifo` |
| Stamp form (removed 2026-12-25): 75 / 100 MHz, routed | | +0.247 ns / -0.300 ns, 140 endpoints | `board_stamp3` |
| Before MC-058: 75 MHz, routed (`sku75celltune`) | 13.333 ns | +0.536 ns | granite README, 2026-12-20 |
| Before MC-058: 100 MHz, routed (`sku100celltune`) | 10.000 ns | +0.023 ns | `eef401829` |
| Documented tree with `HAS_AGE = 0`: 100 MHz, routed | 10.000 ns | +0.016 ns (40,676 LUT) | MC-058 baseline, 2026-12-25 |

: Table 16.2: Timing closure

LUT counts in this table are the whole board top (`granite_char_top`,
`utilization_impl.txt`). With the pool age held in the bank FIFOs and the
retirement strobe off a register, 75 MHz closes at +0.327 ns. 100 MHz
closes at +0.005 ns with no failing endpoint, which is inside the 0.2 ns
placement spread the Micro Architect's timing rule (2026-11-08) budgets: it
is met, not a predictable closure, and 75 MHz stays the supported board
point. With the retirement taken in the cycle of the fire, 100 MHz failed by
0.231 ns on 62 endpoints, 47 of them inside the bank FIFOs: the path ran
from the pick's winner register (`r_win_pair`) through six levels of pick
logic, the fire strobe and `age_dec` into the FIFO entries. That build also
failed on the pick's class select (`r_win_pair` to `r_win_cls`, -0.230 ns)
and the test generator's read engine (-0.050 ns), which are not age logic;
they pass in this build but with no margin. Chapter 7 (section "100 MHz on
the age path: what was measured") has the four forms measured.

## Status

| Item | State |
|---|---|
| Board, 75 MHz | Before MC-058: 285 characterization cells, 0 mismatched (`sku75celltune`, 2026-12-20). With the pool age: not yet run |
| Board, 100 MHz | Before MC-058: 285 cells, 0 mismatched (`sku100celltune`, 2026-12-20). With the pool age: not yet run |
| Performance | Before MC-058, on the board: 0.995x pumice's geomean at 75 MHz; trails on multigen sequential (0.80x) and banks-in-turn (0.79x). The pool age as built, in simulation on the 285-cell suite: 0.999x bandwidth, 0.959x mean read latency and 0.941x worst read latency against ages off, every cell 0 mismatched (`granite_char_perf_mc058_ret.csv`). Against the same-cycle retirement: 1.000x bandwidth, 1.003x mean and 1.015x worst read latency, 147 cells identical |
| Component tests | `perf-efficient-ip/granite-ddr2-lpddr2/dv/tests/top/`: 49 passed, 5 skipped, 1 expected failure; `common-ip/dv/tests/macro/`: 70 passed, 6 expected failures; both after `make clean-all` on the documented tree (2026-12-26) |
| Formal | the end-of-updates pass is not yet run; no property covers the pool age yet |

: Table 16.3: Verification and board status
