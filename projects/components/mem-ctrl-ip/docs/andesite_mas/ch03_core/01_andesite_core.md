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

# The Core, `andesite_core`

`andesite_core` (`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv`)
is the controller. It instantiates six modules, two reset synchronizers and a
few lines of combinational glue. It has no register of its own:
`andesite_top` puts the register block in front of its ports
(`andesite_core.sv:52-58`).

### Figure 4.1: andesite_core: six instances, the record interface, the head-record contract and the two clocks

![andesite_core: six instances, the record interface, the head-record contract and the two clocks](../assets/graphviz/31_andesite_core.png)

**Source:** [31_andesite_core.dot](../assets/graphviz/31_andesite_core.dot)

Figure 4.1 shows the six instances. `u_axi_plane` and `u_store` are joined
by the record interface (Table 4.5). `u_store` and `u_sched_plane` are
joined by the head-record contract (Table 4.6). `u_sched_plane` sends the
command word to `u_dfi_plane`; `u_store` sends the committed write data to
`u_dfi_plane`; `u_dfi_plane` returns the read beats to `u_axi_plane`.
`u_train_plane` sends its commands to `u_sched_plane` and drives the
leveling pins. Everything except the pin side of `u_dfi_plane` and the pin
synchronizers of `u_train_plane` runs on `aclk`.

## Geometry: 16 flat banks

`NUM_BANKS` is 16 and `NUM_BG` is 4: the bank index is the flat
`{BG[1:0], BA[1:0]}` of a x8 DDR4 part, 4 groups of 4 banks
(`andesite_core.sv:75-76`). The axi4-plane maps 4 bank bits with `HAS_BG` 0
(`:575`); the scheduler's bank-group stand-in takes `cmd_bg_o` from the upper
two bits of `cmd_bank_o`; `dfi_bank_o` carries the 4-bit flat index and
`dfi_bg_o` the group, and a PHY takes BA from `dfi_bank_o[1:0]`
(`:30-44`). The init sequencer's mode-register index `i` (0 to 6) rides the
flat bank as `{1'b0, i}`, so MR4 lands on BG 01, BA 00, which is JESD79-4's
MR4 address.

The elaboration guard `g_bad_geo` is an `$error` for any other geometry:
`NUM_BANKS` not 16, `NUM_BG` not 4, `BKW` not 4 or `BGW` not 2
(`:412-414`). The same guard is in `andesite_top` (`andesite_top.sv:177`) and
`andesite_top_geared` (`andesite_top_geared.sv:179`). Until BUG-026 (closed
2026-12-29) the default was 8 banks with 4 groups, which no DDR4 part has:
the group came out as `bank[2:1]` and the init images landed on the wrong
mode registers (MR3 on MR7, MR5 on MR1, MR4 on MR0, MR2 on MR6), and two
addresses a bank group apart aliased.

## Parameters

| Parameter | Default | Meaning |
|---|---|---|
| `AXI_ID_WIDTH` | 8 | Host id width (`andesite_core.sv:71`) |
| `AXI_ADDR_WIDTH` | 32 | Host address width (`:72`) |
| `NUM_RANKS` | 1 | Ranks (`:73`) |
| `NUM_CS` | `NUM_RANKS` | Chip selects on the leveling pins (`:74`) |
| `NUM_BANKS`, `NUM_BG` | 16, 4 | The flat bank index and the bank groups; any other value is an `$error` (`:75-76`) |
| `ROW_WIDTH`, `COL_WIDTH` | 14, 10 | DRAM geometry (`:77-78`) |
| `ADDR_WIDTH` | 18 | Width of `dfi_address_o` (`:79`) |
| `DFI_RATE` | 2 | DFI phases per `dfi_clk` cycle (`:80`) |
| `DRAM_BEAT_WIDTH` | 64 | Data bits per DRAM beat (`:81`) |
| `DRAM_DEVICE_WIDTH` | `DRAM_BEAT_WIDTH` | Device word, sets the byte offset (`:82`) |
| `DRAM_BL` | 8 | DRAM burst length (`:83`) |
| `NUM_ENTRIES` | `CFG_NUM_ENTRIES`: 16 | Records per direction in the store (`:84`) |
| `REC_MAX_BURSTS` | 255 | Longest record, in DRAM bursts (`:87`) |
| `REC_FAIR_AGE` | `CFG_REC_FAIR_AGE`: 2048 | The record lock's age gate, passed to the store as `FAIR_OLD_AGE` (`:88`) |
| `N_SRAM_SLOTS` | `NUM_ENTRIES` | Write-data slots in the store (`:89`) |
| `RD_RET_DEPTH` | 32 | Read bursts in flight from issue to R; a power of 2 (`:90`) |
| `CMD_DELAY` | 0 | Command release delay; 0 selects `5 + 2 * BURST_WORDS` (`:91`, `:460`) |
| `AGE_WIDTH` | 16 | Age counter width in the store (`:92`) |
| `CMD_HISTORY_EN` | 0 | Nonzero builds the command-history checker (`:93`) |
| `HIST_T_RFC_CORE`, `HIST_T_RTW_CORE`, `HIST_T_WTR_CORE` | 0 | The three windows the core passes to the checker (`:94-96`) |

: Table 4.1: Parameters of `andesite_core` (`andesite_core.sv:71-96`)

`NUM_ENTRIES` and `REC_FAIR_AGE` are read from andesite's scheduler
settings file,
`research-ip/andesite-ddr4-lpddr4/rtl/includes/andesite_sched_cfg.svh`,
included at the head of the parameter list (`andesite_core.sv:69-70`). The
other settings of the file are used by `andesite_scheduler_plane`, which
includes the same file. The values are pumice's and are unmeasured on DDR4:
there is no DDR4 model and no DDR4 board. How the controllers' files are
compared is in the shared chapter, section
[Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what).

The module also declares derived values as parameters (`:98-122`). They are
not meant to be overridden.

| Derived | Expression | Value at the defaults |
|---|---|---|
| `BYTE_OFFSET_WIDTH` | `$clog2(DRAM_DEVICE_WIDTH / 8)` | 3 |
| `BL_SHIFT` | 0 unless the beat is wider than the device word | 0 |
| `BL_PUMICE` | `DRAM_BL >> BL_SHIFT` | 8 |
| `BURST_WORDS` | `BL_PUMICE / DFI_RATE` (at least 1): DFI words, and AXI beats, in one DRAM burst | 4 |
| `RD_EN_CYC_CORE` | `(DRAM_BL + DFI_RATE - 1) / DFI_RATE` | 4 |
| `DFI_DATA_WIDTH`, `DW` | `DRAM_BEAT_WIDTH * DFI_RATE`: one AXI beat is one DFI word | 128 |
| `BKW`, `BGW`, `RKW` | bank, bank-group and rank index widths | 4, 2, 1 |
| `PHW` | DFI phase index width | 1 |

: Table 4.2: Derived values (`andesite_core.sv:98-122`)

The name `BL_PUMICE` is inherited from the pumice core the file was ported
from; it is the DRAM burst length in device words.

## Ports

Every configuration value is an input port. The groups, in file order:

| Group | Ports | Lines |
|---|---|---|
| Clocks and resets | `aclk`, `aresetn`, `dfi_clk`, `dfi_rstn` | `:124-129` |
| Memory type and page policy | `memtype_i`, `page_policy_i`, `page_mode_i`, `page_tr_init_i` | `:131-137` |
| Scheduler policy | `sched_order_mode_i`, `sched_row_sel_i`, `sched_col_sel_i`, `sched_access_pref_i`, the write watermarks, `sched_prio_sub_i`, `sched_qos_en_i`, `sched_age_thresh_i` | `:138-147` |
| **Run-time scheduler knobs (37 new inputs)** | see Table 4.3a; each defaults to its `CFG_*` setting, so an unconnected bench runs the settings | `:149-195` |
| Stall and page counters (outputs) | `stall_*_o` (8), `stat_page_hit_o`, `stat_row_hit_o[NUM_BANKS]`, `stat_page_miss_o`, `stat_page_empty_o`, `stat_act_o`, `stat_pre_o`, `stat_ref_o`, `stat_ref_busy_o` | `:197-213` |
| Address map | `bank_lsb_i`, `hash_en_i`, `hash_seed_i` | `:215-217` |
| DRAM timings | `t_rcd_i`, `t_rp_i`, `t_ras_i`, `t_rc_i`, `t_wr_i`, `t_rtp_i`, `t_faw_i`, `t_rrd_i`, `t_wtr_i`, `t_rtw_i`, `t_ccd_i` | `:218-219` |
| Bank-group timings | `t_ccd_l_i`, `t_ccd_s_i`, `t_rrd_l_i`, `t_rrd_s_i` | `:220-224` |
| Refresh | `t_refi_i`, `refi_reload_i`, `t_rfc_i`, `fgr_factor_i`, `t_rfc_2x_i`, `t_rfc_4x_i`, `refresh_burst_i`, `ref_postpone_i`, `ref_pullin_i`, `ref_mode_i`, the per-bank values | `:225-237` |
| Init waits | `t_init_wait_i`, `t_dll_wait_i`, `t_mrd_wait_i`, `t_rfc_wait_i`, `t_cke_wait_i`, `t_mod_wait_i`, `t_zqinit_wait_i`; output `dfi_reset_n_o`. There is no `t_rp_wait_i`: tINIT3 is 2 x `t_init_wait_i`, formed in the scheduler plane (BUG-032, closed) | `:238-245` |
| ZQ | `zq_enable_i`, `zq_interval_i`, `t_zqcs_i`, `t_zq_i`, `zq_mpc_opcode_i`; outputs `zq_busy_o`, `zq_total_o`, `zq_interval_cnt_o`, `zq_overdue_o` | `:246-257` |
| Refresh and ZQ modes | `ref_elastic_en_i`, the two streak values, `ref_tcr_en_i`, `ref_trefi_derate_i`, `zq_placement_i`, `zq_overdue_max_i`; outputs `obs_ref_postpone_events_o`, `obs_ref_pullin_events_o` | `:258-267` |
| Write leveling | `wrlvl_strobe_i`, `wrlvl_cs_sel_i`, five waits, `dfi_prime_dq_i`, the DFI leveling pins; **status outputs** `wrlvl_en_o`, `wrlvl_result_valid_o`, `wrlvl_result_o`, `wrlvl_attempts_o`, `wrlvl_flips_o`, `wrlvl_timeout_o`, `wrlvl_ever_done_o`, `wrlvl_state_o` | `:269-290` |
| Read leveling | `rdlvl_en_i`, `rdlvl_cs_sel_i`, the two MR3 images, four waits, `t_rdlvl_timeout_i`, `mpr_pattern_i`, the DFI leveling pins; **status outputs** `rdlvl_result_valid_o`, `rdlvl_result_o`, `rdlvl_status_o`, `rdlvl_attempts_o`, `rdlvl_results_o`, `rdlvl_timeouts_o`, `rdlvl_state_o` | `:291-312` |
| CA and write-DQ training | `ca_train_en_i`, `wdq_cal_en_i`, `chan_sel_i`, four MPC images, three waits, `ca_sample_i`, `wdq_sample_i`; **status outputs** `ca_train_result_valid_o`, `ca_train_result_o`, `ca_train_status_o`, `ca_train_attempts_o`, `ca_train_results_o`, `ca_train_timeouts_o`, `ca_train_state_o` | `:313-333` |
| Mode-register images | `mr0_i` to `mr6_i`, `init_restart_i` | `:334-338` |
| PHY placement | `rd_phase_i`, `wr_phase_i`, `t_phy_wrlat_i`, `t_rddata_en_i`, `odt_static_i` (`PHY_TIMING.odt_static`, `:347`), `gear_i`, `bl_i` | `:339-350` |
| Status and policy outputs | `init_done_o`, `init_err_o`, `rtt_nom_o`, `rtt_wr_o`, `rtt_park_o`, `rd_dbi_en_o`, `wr_dbi_en_o`, `parity_enable_o` | `:347-358` |
| Host AXI4 | `s_axi_*`, data width `DW` | `:359-384` |
| DFI 4.0 pins | `dfi_address_o`, `dfi_bank_o`, `dfi_bg_o`, `dfi_act_n_o`, `dfi_ras_n_o`, `dfi_cas_n_o`, `dfi_we_n_o`, `dfi_cs_o`, `dfi_cke_o`, `dfi_parity_in_o`, `dfi_odt_o` (`NUM_RANKS` bits, `dfi_clk` domain, `:400`), write data, read data, `dfi_init_start_o`, `dfi_init_complete_i` | `:385-410` |

: Table 4.3: Port groups of `andesite_core` (`andesite_core.sv:123-406`)

The 37 run-time scheduler inputs (the previous revision of the core had
none: the knob latch's inputs were tied to the settings) and the 22
training-status outputs (previously left open at the instance) are what
`andesite_top` connects to registers.

| Registers they carry (CSR map chapter) | Inputs | Lines |
|---|---|---|
| `SCHED_POLICY` | `dual_issue_en_i` (inert: no row lane), `fast_rd_en_i`, `fast_rearm_span_i` | `:152-155` |
| `SCHED_KNOBS` | 17 one-bit and 8-bit knobs: `close_on_drain_i`, `fr_prepick_ap_last_i`, `fr_ap_next_row_early_i`, `fr_ap_guard_same_row_i`, `fr_pre_early_i`, `fr_ap_on_conflict_i`, `fr_ap_drain_open_i`, `fr_anre_lane_i`, `fr_ref_early_i`, `fr_pre_hold_hit_i`, `fr_rd_prio_i`, `pp_open_drain_arm_i`, `bank_ap_drain_armed_i`, `bank_ap_sibling_hold_i`, `bank_row_fire_stale_i`, `bank_dir_owns_rows_i`, `bank_dir_hold_idle_i` | `:156-173` |
| `SCHED_FR_DIR` | `fr_wr_starve_i`, `fr_wr_burst_i`, `fr_dir_idle_i` | `:174-177` |
| `SCHED_POLICY.dir_mode`, `SCHED_DIR_RP` | `sched_rd_prio_en_i`, `sched_wr_starve_i`, `sched_wr_burst_i` | `:178-181` |
| `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE` | `dir_adapt_en_i`, `dir_wr_hi_i`, `dir_wr_lo_i`, `dir_idle_i`, `dir_close_i`, `dir_close_excl_i`, `dir_starve_i` | `:182-189` |
| `SCHED_FAIR_CFG` | `fair_en_i`, `fair_cap_i` | `:190-192` |
| `TIMINGS_RP_AP` | `t_rp_ap_rd_i`, `t_rp_ap_wr_i` (default 3 each) | `:193-195` |

: Table 4.3a: The 37 run-time scheduler inputs (3 + 17 + 3 + 3 + 7 + 2 + 2)

`w_knobs` packs the 20 pick-knob inputs of `SCHED_KNOBS` and `SCHED_FR_DIR`
into one `mc_sched_knobs_t` for the scheduler plane's knob latch
(`:795-820`); the other 17 inputs go to the plane by name.

## Instances

| Instance | Module | Lines | Clock |
|---|---|---|---|
| `u_reset_sync` | `reset_sync`, 3 flops | `:433-445` | `aclk` |
| `u_reset_sync_dfi` | `reset_sync`, 3 flops | `:446-458` | `dfi_clk` |
| `u_axi_plane` | `mc_axi4_plane` | `:565-681` | `aclk` |
| `u_store` | `mc_store_cam` | `:689-793` | `aclk` |
| `u_sched_plane` | `andesite_scheduler_plane`; the settings come from the settings file inside the wrapper; the core passes `NUM_ENTRIES` (the same setting on both sides) | `:832-1042` | `aclk` |
| `u_train_plane` | `mc_xddr4_training_plane` (common-ip), `NUM_CS` the core's | `:1047-1119` | `aclk`, pins on `dfi_clk` |
| `u_dfi_plane` | `mc_dfi_4p0_plane` | `:1133-1203` | `aclk` and `dfi_clk` |

: Table 4.4: Instances in `andesite_core`

## The record interface: `u_axi_plane` to `u_store`

The record interface is the one defined by `mc_rec_pkg` and described in
the shared chapter on `mc_axi4_plane`, section "The record interface".
andesite wires it port to port with no logic between; the nets are declared
at `:543-556`.

| Signal group | Net in the core | From | To |
|---|---|---|---|
| Write record | `w_aw_rec_v`, `w_aw_rec_rdy`, `w_aw_rec` | plane | store |
| Padded write data | `w_swd_v`, `w_swd_rdy`, `w_swd_data`, `w_swd_strb`, `w_swd_last` | plane | store |
| Write done (one per AW) | `w_wdone_v`, `w_wdone_rdy`, `w_wdone_id` | store | plane |
| Read record | `w_ar_rec_v`, `w_ar_rec_rdy`, `w_ar_rec`, `w_ar_rec_mlast` | plane | store |
| Return entry (one per issued read burst) | `w_rda_v`, `w_rda_rdy`, `w_rda_id`, `w_rda_skip`, `w_rda_keep`, `w_rda_last`, `w_rda_mlast` | store | plane |
| Live record counts | `w_wr_live`, `w_rd_live` | store | plane |

: Table 4.5: The record interface as wired in `andesite_core` (plane side `:565-681`, store side `:689-793`)

Ports of the plane that belong to the ring form or to the aggregation CAM
are tied off: `rd_alloc_ticket_o` open, `rd_iss_valid_i` 0 (`:657-660`),
`agg_enable_i` 0 (`:675-680`).

## The head-record contract: `u_store` to `u_sched_plane`

| Signal group | Net in the core | Direction |
|---|---|---|
| Exact head records per bank: head, second head, lookup lane | `w_wr_head`, `w_wr_head2`, `w_rd_head`, `w_rd_head2`, `w_wr_lu`, `w_rd_lu` (`:533-534`) | store to scheduler |
| Per-slot vectors: valid, pending, bank, row, column, older, age, QoS | `w_wr_sch_*`, `w_rd_sch_*` (`:479-492`) | store to scheduler |
| Slot facts and push ids | `w_rd_slot_x`, `w_wr_slot_x`, `w_rd_push_id`, `w_wr_push_id` (`:528-530`) | store to scheduler |
| Insert hold | `w_ins_hold` (`:540`) | store to scheduler |
| Row image, rank 0 | `w_bank_row_active[0]`, `w_bank_open_row[0]` (`:535-536`, `:757`) | scheduler to store |
| Block masks of the streak cap | `w_wr_sch_blk`, `w_rd_sch_blk`, `w_sch_blk_act`, `w_sch_blk_chg`, `w_rd_opening`, `w_sch_blk_chg_rd_bank`, `w_sch_blk_chg_wr_bank` (`:538-540`) | scheduler to store |
| Winner bank | `w_cand_bank` into `iss_bank_i` (`:541`, `:775`) | scheduler to store |
| Write commit | `w_wr_commit_v`, `w_wr_commit_slot`, `w_wr_commit_rdy`, `w_wr_commit_rdy_now` (`:489-491`) | scheduler to store, ready back |
| Read issue | `w_rd_issue_v`, `w_rd_issue_slot`, `w_rd_issue_rdy` (`:492-493`) | scheduler to store, ready back |

: Table 4.6: The head-record contract as wired in `andesite_core`

The record `mc_head_rec_t` and the rules of the contract are in the shared
chapter on `mc_store_cam`, section "The head-record contract:
`mc_head_rec_t`".

The store's committed write data goes straight to the DFI plane:
`w_cm_v`, `w_cm_rdy`, `w_cm_data`, `w_cm_strb`, `w_cm_last`
(`:494-497`, `:785-791`, `:1154`).

## Core glue

| Net | Expression | Lines |
|---|---|---|
| `CMD_DELAY_EFF` | `CMD_DELAY`, or `5 + 2 * BURST_WORDS` when `CMD_DELAY` is 0 | `:460` |
| `w_t_ccd_eff` | the larger of `t_ccd_i` and `BURST_WORDS`: two column commands are never closer than one burst of DFI words | `:461-462` |
| `w_cmd_data` | `{ap, col, row, bg, bank, rank, op}`, the command word to the DFI plane | `:511-512` |
| `w_init_busy` | not `init_done_o` | `:523` |
| `dfi_reset_n_o` | the init sequencer's DRAM reset output `dram_reset_n_o` | `:524` |
| `w_knobs` | the 20 pick-knob inputs packed for the knob latch | `:795-820` |
| DBI enables of `u_dfi_plane` | tied to 0 whatever MR5 holds (BUG-028) | `:1170-1171` |

: Table 4.7: Combinational glue in `andesite_core`

Lines `:463-477` compute four more nets from `bl_i` and `gear_i`
(`w_bl_pumice`, `w_n_subcmd`, `w_sub_col_stride`, `w_sub_phase_stride`).
No other line of the file reads them.

## Clocks and resets

| Domain | Clock | Reset as used | What runs on it |
|---|---|---|---|
| Controller | `aclk` | `w_aresetn`: `aresetn` through `u_reset_sync` | The axi4-plane, the store, the scheduler plane, the control side of the training plane, the controller side of the DFI plane |
| PHY | `dfi_clk` | `w_aresetn_dfi`: `dfi_rstn` through `u_reset_sync_dfi` | The pin side of the DFI plane, the pin side of the training synchronizers |

: Table 4.8: Clock and reset domains

Both reset inputs are treated as asynchronous at assertion; each
synchronizer releases its reset on its own clock (`:426-458`). The two
domains meet in three places: the asynchronous FIFOs inside
`mc_dfi_4p0_plane`, the single flop that drives `dfi_cke_o`, and the
synchronizers of the training plane. `dfi_reset_n_o` is an `aclk` flop
driven straight to the pin (`:524`). These crossings are ISSUE-035 and
ISSUE-036 in the last chapter.
