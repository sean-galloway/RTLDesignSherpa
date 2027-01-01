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

# The Core, `diorite_core`

## Block diagram

### Figure 5.1: diorite_core: the axi4-plane, the store, the scheduler, the maintenance blocks, the DFI plane and the observers, and the three flows between them

![diorite_core block diagram](../assets/graphviz/31_diorite_core.png)

**Source:** [31_diorite_core.dot](../assets/graphviz/31_diorite_core.dot)

The centre flow is the command path: AXI records into the bank queues, head
records into the scheduler, one DDR command word per cycle into the DFI plane.
The init sequencer and mode register, the refresh controller, the ZQ controller
and the training plane sit in one row beside the queues and feed the
scheduler's wide input. The read return, in green, climbs the right edge: the
DFI plane's read aligner hands words back, and the axi4-plane's return ring
turns them into AXI R beats. The two observers are dashed.

## Purpose

`diorite_core` composes the planes into one controller with fixed 256-bit AXI
and one DFI word per DRAM burst (`diorite_core.sv:1-75`). The top
(Chapter 4) adds the host width gearing, the resets and the CSR block. The core
has no behaviour of its own beyond its glue (below): every function is in an
instance.

## Hierarchy

The instances, in the order of the file:

| Order | Instance | Module | Lines |
|---|---|---|---|
| 1 | `u_axi_plane` | `mc_axi4_plane` | `diorite_core.sv:553-574` |
| 2 | `g_fifo_store.u_fifo_store` | `mc_store_bank_fifo` | `:673-678` |
| 3 | `u_init` | `mc_xddr4_init_sequencer` | `:804-858` |
| 4 | `u_mode_reg` | `mc_xddr4_mode_register` | `:867-893` |
| 5 | `u_refresh` | `mc_xddr4_refresh_ctrl` | `:906-950` |
| 6 | `u_zq` | `mc_xddr4_zq_ctrl` | `:952-974` |
| 7 | `u_sched_plane` | `mc_scheduler_plane` | `:978-1246` |
| 8 | `u_train_plane` | `mc_xddr4_training_plane` | `:1255-1330` |
| 9 | `u_dfi_plane` | `mc_dfi_4p0_plane` | `:1346-1422` |
| 10 | write-data offset | delay line (`r_wrdata_dly`) | `:1428-1451` |
| 11 | `g_perf.u_perf`, `u_age_perf` or `g_no_perf` | `mc_perf_counters`, `mc_age_perf_counters` | `:1456-1519` |
| 12 | `u_ocelus_plane` | `mc_ocelus_plane` | `:1521-1614` |

: Table 5.1: Instances in `diorite_core`

There is no storage plane other than the FIFO store, no RAS plane and no CAM
store (`diorite_core.sv:22-31`); the other store backends are not built.

## Parameters

The defaults of `diorite_core` (`diorite_core.sv:77-183`); `diorite_top_geared`
forwards each one with the same default (Chapter 4).

### Geometry (from `diorite_pkg`)

| Parameter | Default | Meaning |
|---|---|---|
| `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH` | 8, 32 | host ids and addresses |
| `NUM_RANKS`, `NUM_CS` | 1, 1 | ranks and chip selects |
| `NUM_BANKS` | 16 | flat {BG[1:0], BA[1:0]} |
| `NUM_BG` | 4 | bank groups |
| `ROW_WIDTH`, `COL_WIDTH`, `ADDR_WIDTH` | 15, 10, 18 | row, column and DFI address bits |
| `DFI_RATE` | 4 | phases per controller clock; must equal the PHY's `nphases` |
| `DRAM_BEAT_WIDTH`, `DRAM_DEVICE_WIDTH`, `DRAM_BL` | 64, 32, 8 | DFI data per phase, DQ width, BL8 |

: Table 5.2: Geometry parameters

### Store and scheduler

| Parameter | Default | Meaning |
|---|---|---|
| `NUM_ENTRIES` | `CFG_NUM_ENTRIES` (16) | pool entries per direction; a settings-file value |
| `RD_RET_DEPTH` | 32 | return-ring depth |
| `CMD_DELAY` | 0 | 0 selects the derived `CMD_DELAY_EFF` = 5 + 2 x `BURST_WORDS` = 7 (`:396`) |
| `AGE_WIDTH` | 16 | age counter width |
| `STORE_BACKEND`, `STORE_QUEUES` | 1, 0 | the FIFO store; one queue per bank |
| `BANK_FIFO_DEPTH`, `HEAD2_EN` | 8, 1 | bank queue depth; the second head record is exposed |
| `BANK_CAP_MIXED`, `HAS_AGE` | 6, 1 | mixed-direction cap; the pool age is built |
| `FAST_REARM_SPAN` | `CFG_FAST_REARM_SPAN` (1) | |
| `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE`, `BANK_TW`, `BANK_EVT_REG` | settings-file values (1, 1, 5, 1) | |
| `AXI_SKID_DEPTH`, `NARROW_EN` | 2, 0 | plane skids; no narrow-burst support |

: Table 5.3: Store and scheduler parameters

### DFI, observers and timings

| Parameter | Default | Meaning |
|---|---|---|
| `DFI_CDC_EN` | 1 | build the crossing FIFOs |
| `DFI_CMD_FIFO_DEPTH`, `DFI_WD_FIFO_DEPTH`, `DFI_RD_FIFO_DEPTH` | 8, 16, 4 | requested depths; with `DFI_CDC_EN` 1 the effective depths are 32, 16 and `RD_RET_DEPTH` x `BURST_WORDS` = 32 (`:1334-1340`) |
| `DIORITE_PERF_CNT` | 0 | build the performance counters |
| `HAS_MON`, `MON_ACLK_MHZ`, `MON_UNIT_ID`, `MON_AGENT_RD/WR/CORE` | 0, 200, 0x20, 0x0010 / 0x0011 / 0x0012 | Ocelus plane and its ids |
| `FIXED_TIMINGS` | 0 | 1: the `T_*` constants replace the TIMINGS CSRs in the scheduler, and those read back the constants; tREFI stays a register |
| `T_RCD` `T_RP` `T_RAS` `T_RC` `T_WR` `T_RTP` | 3, 3, 7, 10, 7, 2 | mc_clk cycles |
| `T_FAW` `T_RRD` `T_WTR` `T_RTW` `T_CCD` | 5, 1, 5, 2, 1 | mc_clk cycles |
| `T_RRD_L` `T_CCD_L` | 2, 2 | the same-bank-group values |
| `T_RFC`, `T_RFC_2X`, `T_RFC_4X` | 52, 32, 22 | mc_clk cycles; the 1x, 2x and 4x refresh recoveries |
| `T_RP_AP_RD` `T_RP_AP_WR` | 3, 3 | tRP after an auto-precharge read / write |

: Table 5.4: DFI, observer and timing parameters

The `T_*` defaults are the simulation design point: DDR4-1600 (x8, 4 Gb, 1 KB
page) at a 200 MHz `mc_clk`, 4 CK per `mc_clk` cycle, each nanosecond minimum
rounded up to controller cycles; `tWR` and `tWTR` are command to command (the
comment at `diorite_core.sv:147-157` gives the derivation: tWR 15 ns is 25 nCK =
31.25 ns, 7 cycles; tWTR_L 7.5 ns is 19 nCK, 5 cycles). They are not
board-validated. The registers' reset values equal them (Chapter 22).

### Derived localparams

| Localparam | Value | Line |
|---|---|---|
| `BYTE_OFFSET_WIDTH` | `$clog2(DRAM_DEVICE_WIDTH/8)` = 2 | `:162` |
| `BL_SHIFT` | 1 (`DRAM_BEAT_WIDTH > DRAM_DEVICE_WIDTH`) | `:163` |
| `BL_PUMICE` | `DRAM_BL >> BL_SHIFT` = 4 | `:165` |
| `BURST_WORDS` | `BL_PUMICE / DFI_RATE` when at least `DFI_RATE`, else 1: 1 | `:166` |
| `RD_EN_CYC_CORE` | `(BL_PUMICE + DFI_RATE - 1) / DFI_RATE` = 1 | `:169` |
| `DFI_DATA_WIDTH` = `DW` | `DRAM_BEAT_WIDTH * DFI_RATE` = 256 | `:171-172` |
| `SW`, `DFI_STRB_WIDTH` | `DW/8` = 32 | |
| `RKW`, `BKW`, `BGW`, `PHW` | 1, 4, 2, 2 | |
| `CMD_DW` | `$bits(dram_op_e) + RKW + BKW + BGW + ROW_WIDTH + COL_WIDTH + 1` | `:395` |
| `CMD_DELAY_EFF` | 7 | `:396` |
| `TINIT_W` | 17: holds tINIT3 = 2 x `t_init_wait` | `:398` |

: Table 5.5: Derived localparams

## Ports

The core's ports are the top's ports (Chapter 4) with the CSR fields as plain
inputs and the status as plain outputs (`diorite_core.sv:184-395`). The groups:

| Group | Ports |
|---|---|
| Clocks and resets | `aclk`, `aresetn`, `dfi_clk`, `dfi_rstn` |
| Memory type and page policy | `memtype_i`, `page_policy_i`, `page_mode_i`, `page_tr_init_i` |
| Scheduler policy | `sched_order_mode_i`, `sched_row_sel_i`, `sched_col_sel_i`, `sched_access_pref_i`, `sched_wr_high_wm_i`, `sched_wr_batch_max_i`, `sched_wr_low_wm_i`, `sched_rd_prio_en_i`, `sched_wr_starve_i`, `sched_wr_burst_i`, `sched_prio_sub_i`, `sched_qos_en_i`, `sched_age_thresh_i` |
| Address map | `bank_lsb_i`, `hash_en_i`, `hash_seed_i` |
| Timings | `t_rcd_i` ... `t_rrd_s_i` (19 values: the 8-bit set in Table 4.9), `t_refi_i`, `t_rfc_i` |
| Refresh | `refi_reload_i`, `fgr_factor_i`, `t_rfc_2x_i`, `t_rfc_4x_i`, `refresh_burst_i`, `ref_postpone_i`, `ref_pullin_i`, `ref_elastic_en_i`, `ref_pullin_idle_streak_i`, `ref_postpone_demand_streak_i`, `ref_tcr_en_i`, `ref_trefi_derate_i`; outputs `ref_pending_o`, `obs_ref_*_o` |
| Init and mode registers | `t_init_wait_i`, `t_dll_wait_i`, `t_mrd_wait_i`, `t_cke_wait_i`, `t_mod_wait_i`, `t_zqinit_wait_i`, `mr0_i` to `mr6_i`, `init_restart_i`; outputs `wrlvl_en_o`, `init_done_o`, `init_err_o`, `rtt_nom_o`, `rtt_wr_o`, `rtt_park_o`, `rd_dbi_en_o`, `wr_dbi_en_o`, `parity_enable_o` |
| DFI framing | `rd_phase_i`, `wr_phase_i`, `fast_rd_en_i`, `fast_rearm_span_i`, `t_phy_wrlat_i`, `t_rddata_en_i`, `t_phy_wrdata_i`, `odt_static_i`, `gear_i` |
| ZQ | `zq_en_i`, `zq_interval_i`, `t_zqcs_i`, `zq_placement_i`, `zq_overdue_max_i`, `t_zq_i`, `zq_mpc_opcode_i`; outputs `zq_busy_o`, `zq_total_o`, `zq_interval_cnt_o`, `zq_overdue_o` |
| Write leveling | `wrlvl_strobe_i`, `wrlvl_cs_sel_i`, `t_wldqsen_i`, `t_wlmrd_i`, `t_wlmrd_max_i`, `t_wlo_i`, `t_wloe_i`; outputs `wrlvl_result_valid_o`, `wrlvl_result_o`, `wrlvl_attempts_o`, `wrlvl_flips_o`, `wrlvl_timeout_o`, `wrlvl_ever_done_o`, `wrlvl_state_o` |
| Observers | `perf_snap_i`, `perf_qd_wr_thresh_i`, `perf_qd_rd_thresh_i`, `perf_stat_o`, `perf_age_stat_o`, `stat_wr_merge_o`, `stat_rd_merge_o`, `mon_cfg_i`, `mon_stat_o`, `mon_irq_o`, `m_axil_mon_*` |
| Host AXI4 | `s_axi_*` at `DW` bits |
| DFI 4.0 | `dfi_*` of Table 4.5 |

: Table 5.6: Port groups of `diorite_core`

## The bank-group fold

NUM_BANKS 16 is the flat index {BG[1:0], BA[1:0]}: bank bits 3:2 are the bank
group, bits 1:0 the bank in the group (`diorite_core.sv:31-48`). The
axi4-plane maps four bank bits with `HAS_BG` 0 (`:553-574`). Its own
bank-group field (`HAS_BG` 1) is not used: `mc_rec_wr_intake` and
`mc_rec_rd_intake` leave the mapper's `bg_o` unconnected, so a BG address
field would be dropped and addresses that differ only in BG would alias onto
one {bank, row, col} (MC-066). Folding the group into the bank index keeps
every address distinct, and it is the layout the scheduler plane's bank-group
stand-in assumes: `cmd_bg_o = cmd_bank_o[BKW-1 -: BGW]` (`:1241-1242`).
`dfi_bank_o` carries the 4-bit flat index and `dfi_bg_o` the group; a PHY takes
BA as `dfi_bank_o[1:0]`.

Checked at a non-symmetric input: flat bank 4'b1001 is BG 2'b10, BA 2'b01 (not
BG 01 and BA 10, which a reversed slice would give). The init MRS index i
(0 to 6) rides the flat bank as {1'b0, i}: MR4 is 3'b100, flat 4'b0100, BG
2'b01, BA 2'b00, which is JESD79-4's MR4 address (BG0 = 1, BA1:BA0 = 00); MR3
is 3'b011, BG 00, BA 11.

The elaboration guard `g_bad_geo` (`:400`) raises an `$error` unless
`NUM_BANKS` is 16, `NUM_BG` 4, `BKW` 4 and `BGW` 2: the fold is only built
for the x8 4-bank-group geometry (memory-controllers BUG-026). The scheduler
has no bank-group awareness beyond the stand-in: every command pair is spaced
at the larger of the plain and the `_L` value (Chapter 9).

## Glue logic

### Figure 5.2: diorite_core glue logic on aclk: timing select and tCCD floor, init mode-register images, init acknowledge, demand, command word

![diorite_core glue logic](../assets/graphviz/32_diorite_core_glue.png)

**Source:** [32_diorite_core_glue.dot](../assets/graphviz/32_diorite_core_glue.dot)

| Glue | Rule | Lines |
|---|---|---|
| Timing select | with `FIXED_TIMINGS` 1 the `T_*` constants, else the `t_*_i` ports; 19 values | `:407-427` |
| tCCD floor | `t_ccd_i` to the scheduler = max(`tCCD`, `BURST_WORDS`): a column never spaced below its DQ occupancy; the DFI command path does not pace columns | `:431-434` |
| Init image fix | the MR0 image is ORed with `MR0_DLL_RESET` 0x0100 (the controller sets A8, the DLL reset, on the wire); the MR5 image is ANDed with ~`MR5_DBI_BITS` 0x1800 (DBI off). So MR0 0x0210 reaches the pins as 0x0310, and a software write of the DBI bits is masked | `:798-802` |
| Init acknowledge | the init command is accepted when the scheduler accepts an `OP_MRS` or `OP_ZQCL` | `:860` |
| Demand | OR of the valid bits of every head record, both directions, all 16 banks (and of the per-entry vectors, tied 0); this is what the refresh and ZQ controllers use to defer | `:899-904` |
| Command word | `{ap, col, row, bg, bank, rank, op}`, `CMD_DW` bits | `:483` |

: Table 5.7: Glue in `diorite_core`

The tINIT3 wait is `{t_init_wait_i, 1'b0}`, twice the register value, in a
17-bit counter (`:503`; `INIT_TIMING0.t_init_wait` resets to 0xC350 = 50,000,
so tINIT3 is 100,000 controller cycles).

## Clocks and resets

The core has two clocks, `aclk` and `dfi_clk`, and two resets, `aresetn` and
`dfi_rstn`, used as given: the top synchronizes them (Chapter 4). At the
design point the two clocks are one clock. The core still builds the crossing
FIFOs of `mc_dfi_4p0_plane`, the aclk-to-dfi_clk synchronizers inside the
training plane and, inside `mc_dfi_4p0_plane`, the ODT synchronizer. `dfi_cke_o` is registered onto
`dfi_clk` inside the DFI plane; `dfi_reset_n_o` is not, it is an `aclk`-domain
level, and a split-clock integration must treat RESET_n as a quasi-static
level (`diorite_core.sv:59-64`).

## Tie-offs and gaps

The core ties what the shared blocks have and diorite cannot use. Each of
these is wired as the block allows and named MC-066 where it sits below
(`diorite_core.sv:65-72`):

| Item | Where | Value |
|---|---|---|
| `csr_geardown_en`, `csr_parity_en` | `u_init` | 0 (no geardown, no CA parity on this SKU, `:814`) |
| `parity_alert_i` | `u_init` | 0: the init sequencer's recovery sub-FSM is never entered (`:830`) |
| `ev_init_state_i` | `u_ocelus_plane` | 5'd0: the sequencer exports no state (`:1564`) |
| `ev_rd_beat_lost_i` | `u_ocelus_plane` | 1'b0: the DFI 4.0 plane has no lost-beat event (`:1561`) |
| `rd_ret_busy_i` | `u_sched_plane` | 1'b0: no read-return busy (`:1190`) |
| rdlvl, CA-training inputs | `u_train_plane` | 0 |
| `stat_wr_merge_o`, `stat_rd_merge_o` | core outputs | 0: diorite does not combine |
| `ref_postpone_i`, `ref_pullin_i` | `u_sched_plane` | 4'd0 (the refresh controller is external, `:1113-1114`) |
| `wd_dbi_i`, `rd_dbi_en_i`, `wr_dbi_en_i` | `u_dfi_plane` | 0; `rd_dbi_o` open (BUG-028, `:1373-1387`) |

: Table 5.8: Tie-offs in `diorite_core`

Two behaviours follow from the DDR4 blocks as moved: the init sequencer starts
out of reset without waiting for `dfi_init_complete`, and has no restart
quiesce; and the training plane's MPC opcode has no slot in the DFI 4.0
command word (`:65-72`).

## Open questions and stale comments

- Whether a 16-bank device wants a pool of 32 per direction instead of 16 is
  not measured on DDR4 and has not been priced in the model (MC-065; the
  comment at `diorite_sched_cfg.svh`, `CFG_NUM_ENTRIES`).
- `dfi_init_complete_i` is read by no block inside the plane (MC-066), so the
  PHY's init handshake does not gate anything.
