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
is the top of andesite. It instantiates six modules and a few lines of
combinational glue. It has no register of its own.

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

## Parameters

| Parameter | Default | Meaning |
|---|---|---|
| `AXI_ID_WIDTH` | 8 | Host id width (`andesite_core.sv:51`) |
| `AXI_ADDR_WIDTH` | 32 | Host address width (`:52`) |
| `NUM_RANKS` | 1 | Ranks (`:53`) |
| `NUM_CS` | `NUM_RANKS` | Chip selects on the leveling pins (`:54`) |
| `NUM_BANKS` | 8 | Banks the scheduler tracks (`:55`) |
| `NUM_BG` | 4 | Bank groups (`:56`) |
| `ROW_WIDTH`, `COL_WIDTH` | 14, 10 | DRAM geometry (`:57-58`) |
| `ADDR_WIDTH` | 18 | Width of `dfi_address_o` (`:59`) |
| `DFI_RATE` | 2 | DFI phases per `dfi_clk` cycle (`:60`) |
| `DRAM_BEAT_WIDTH` | 64 | Data bits per DRAM beat (`:61`) |
| `DRAM_DEVICE_WIDTH` | `DRAM_BEAT_WIDTH` | Device word, sets the byte offset (`:62`) |
| `DRAM_BL` | 8 | DRAM burst length (`:63`) |
| `NUM_ENTRIES` | `CFG_NUM_ENTRIES`: 16 (8 until 2026-12-28) | Records per direction in the store (`:64`) |
| `REC_MAX_BURSTS` | 255 | Longest record, in DRAM bursts (`:67`) |
| `REC_FAIR_AGE` | `CFG_REC_FAIR_AGE`: 2048 | The record lock's age gate, passed to the store as `FAIR_OLD_AGE` (`:68`) |
| `N_SRAM_SLOTS` | `NUM_ENTRIES` | Write-data slots in the store (`:69`) |
| `RD_RET_DEPTH` | 32 | Read bursts in flight from issue to R; a power of 2 (`:70`) |
| `CMD_DELAY` | 0 | Command release delay; 0 selects `5 + 2 * BURST_WORDS` (`:71`, `:363`) |
| `AGE_WIDTH` | 16 | Age counter width in the store (`:72`) |
| `CMD_HISTORY_EN` | 0 | Nonzero builds the command-history checker (`:73`) |
| `HIST_T_RFC_CORE`, `HIST_T_RTW_CORE`, `HIST_T_WTR_CORE` | 0 | The three windows the core passes to the checker (`:74-76`) |

: Table 4.1: Parameters of `andesite_core` (`andesite_core.sv:51-76`)

Two defaults of Table 4.1, `NUM_ENTRIES` and `REC_FAIR_AGE`, are read from
andesite's scheduler settings file,
`research-ip/andesite-ddr4-lpddr4/rtl/includes/andesite_sched_cfg.svh`,
which is included at the head of the parameter list
(`andesite_core.sv:49-50`). The other settings of the file are used by
`andesite_scheduler_plane`, which includes the same file (the scheduler
plane chapter, "The scheduler settings file"). The values are pumice's and
are unmeasured on DDR4: there is no DDR4 model and no DDR4 board. How the
files of the controllers are compared is in the shared chapter, section
[Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what).

The module also declares derived values as parameters (`:78-102`). They are
not meant to be overridden.

| Derived | Expression | Value at the defaults |
|---|---|---|
| `BYTE_OFFSET_WIDTH` | `$clog2(DRAM_DEVICE_WIDTH / 8)` | 3 |
| `BL_SHIFT` | 0 unless the beat is wider than the device word | 0 |
| `BL_PUMICE` | `DRAM_BL >> BL_SHIFT` | 8 |
| `BURST_WORDS` | `BL_PUMICE / DFI_RATE` (at least 1): DFI words, and AXI beats, in one DRAM burst | 4 |
| `RD_EN_CYC_CORE` | `(DRAM_BL + DFI_RATE - 1) / DFI_RATE` | 4 |
| `DFI_DATA_WIDTH`, `DW` | `DRAM_BEAT_WIDTH * DFI_RATE`: one AXI beat is one DFI word | 128 |
| `BKW`, `BGW`, `RKW` | bank, bank-group and rank index widths | 3, 2, 1 |
| `PHW` | DFI phase index width | 1 |

: Table 4.2: Derived values (`andesite_core.sv:78-102`)

The name `BL_PUMICE` is inherited from the pumice core the file was ported
from; it is the DRAM burst length in device words.

## Ports

Every configuration value is an input port. The groups, in file order:

| Group | Ports | Lines |
|---|---|---|
| Clocks and resets | `aclk`, `aresetn`, `dfi_clk`, `dfi_rstn` | `:105-109` |
| Memory type and page policy | `memtype_i`, `page_policy_i`, `page_mode_i`, `page_tr_init_i` | `:112-117` |
| Scheduler policy | `sched_order_mode_i`, `sched_row_sel_i`, `sched_col_sel_i`, `sched_access_pref_i`, the write watermarks, `sched_prio_sub_i`, `sched_qos_en_i`, `sched_age_thresh_i` | `:118-127` |
| Stall and page counters (outputs) | `stall_*_o` (8), `stat_page_hit_o`, `stat_row_hit_o[NUM_BANKS]`, `stat_page_miss_o`, `stat_page_empty_o`, `stat_act_o`, `stat_pre_o`, `stat_ref_o`, `stat_ref_busy_o` | `:130-145` |
| Address map | `bank_lsb_i`, `hash_en_i`, `hash_seed_i` | `:147-149` |
| DRAM timings | `t_rcd_i`, `t_rp_i`, `t_ras_i`, `t_rc_i`, `t_wr_i`, `t_rtp_i`, `t_faw_i`, `t_rrd_i`, `t_wtr_i`, `t_rtw_i`, `t_ccd_i` | `:150-151` |
| Bank-group timings | `t_ccd_l_i`, `t_ccd_s_i`, `t_rrd_l_i`, `t_rrd_s_i` | `:153-156` |
| Refresh | `t_refi_i`, `refi_reload_i`, `t_rfc_i`, `fgr_factor_i`, `t_rfc_2x_i`, `t_rfc_4x_i`, `refresh_burst_i`, `ref_postpone_i`, `ref_pullin_i`, `ref_mode_i`, the per-bank values | `:157-169` |
| Init waits | `t_init_wait_i`, `t_dll_wait_i`, `t_mrd_wait_i`, `t_rp_wait_i`, `t_rfc_wait_i`, `t_cke_wait_i`, `t_mod_wait_i`, `t_zqinit_wait_i`; output `dfi_reset_n_o` | `:171-176` |
| ZQ | `zq_enable_i`, `zq_interval_i`, `t_zqcs_i`, `t_zq_i`, `zq_mpc_opcode_i`; outputs `zq_busy_o`, `zq_total_o`, `zq_interval_cnt_o`, `zq_overdue_o` | `:179-188` |
| Refresh and ZQ modes | `ref_elastic_en_i`, the two streak values, `ref_tcr_en_i`, `ref_trefi_derate_i`, `zq_placement_i`, `zq_overdue_max_i`; outputs `obs_ref_postpone_events_o`, `obs_ref_pullin_events_o` | `:191-199` |
| Write leveling | `wrlvl_strobe_i`, `wrlvl_cs_sel_i`, five waits, `dfi_prime_dq_i`, and the DFI leveling pins | `:202-213` |
| Read leveling | `rdlvl_en_i`, `rdlvl_cs_sel_i`, the two MR3 images, four waits, `t_rdlvl_timeout_i`, `mpr_pattern_i`, and the DFI leveling pins | `:216-228` |
| CA and write-DQ training | `ca_train_en_i`, `wdq_cal_en_i`, `chan_sel_i`, four MPC images, three waits, `ca_sample_i`, `wdq_sample_i` | `:231-242` |
| Mode-register images | `mr0_i` to `mr6_i`, `init_restart_i` | `:245-247` |
| PHY placement | `rd_phase_i`, `wr_phase_i`, `t_phy_wrlat_i`, `t_rddata_en_i`, `gear_i`, `bl_i` | `:250-255` |
| Status and policy outputs | `init_done_o`, `init_err_o`, `rtt_nom_o`, `rtt_wr_o`, `rtt_park_o`, `rd_dbi_en_o`, `wr_dbi_en_o`, `parity_enable_o` | `:258-267` |
| Host AXI4 | `s_axi_*`, data width `DW` | `:270-293` |
| DFI 4.0 pins | `dfi_address_o`, `dfi_bank_o`, `dfi_bg_o`, `dfi_act_n_o`, `dfi_ras_n_o`, `dfi_cas_n_o`, `dfi_we_n_o`, `dfi_cs_o`, `dfi_cke_o`, `dfi_parity_in_o`, write data, read data, `dfi_init_start_o`, `dfi_init_complete_i` | `:296-316` |

: Table 4.3: Port groups of `andesite_core` (`andesite_core.sv:104-317`)

## Instances

| Instance | Module | Lines | Clock |
|---|---|---|---|
| `u_reset_sync` | `reset_sync`, 3 flops | `:336-346` | `aclk` |
| `u_reset_sync_dfi` | `reset_sync`, 3 flops | `:349-359` | `dfi_clk` |
| `u_axi_plane` | `mc_axi4_plane` | `:468-586` | `aclk` |
| `u_store` | `mc_store_cam` | `:594-698` | `aclk` |
| `u_sched_plane` | `andesite_scheduler_plane`; the scheduler policy parameters come from the settings file inside the wrapper; the core passes one of them, `NUM_ENTRIES`, which is the same setting (`CFG_NUM_ENTRIES`) on both sides (`:64`, `:710-726`) | `:710-902` | `aclk` |
| `u_train_plane` | `andesite_training_plane` | `:907-979` | `aclk`, pins on `dfi_clk` |
| `u_dfi_plane` | `mc_dfi_4p0_plane` | `:992-1060` | `aclk` and `dfi_clk` |

: Table 4.4: Instances in `andesite_core`

## The record interface: `u_axi_plane` to `u_store`

The record interface is the one defined by `mc_rec_pkg` and described in
the shared chapter on `mc_axi4_plane`, section "The record interface".
andesite wires it port to port with no logic between.

| Signal group | Net in the core | From | To | Lines |
|---|---|---|---|---|
| Write record | `w_aw_rec_v`, `w_aw_rec_rdy`, `w_aw_rec` | plane | store | `:539-541`, `:614-616` |
| Padded write data | `w_swd_v`, `w_swd_rdy`, `w_swd_data`, `w_swd_strb`, `w_swd_last` | plane | store | `:542-546`, `:617-621` |
| Write done (one per AW) | `w_wdone_v`, `w_wdone_rdy`, `w_wdone_id` | store | plane | `:547-549`, `:622-624` |
| Read record | `w_ar_rec_v`, `w_ar_rec_rdy`, `w_ar_rec`, `w_ar_rec_mlast` | plane | store | `:551-554`, `:625-628` |
| Return entry (one per issued read burst) | `w_rda_v`, `w_rda_rdy`, `w_rda_id`, `w_rda_skip`, `w_rda_keep`, `w_rda_last`, `w_rda_mlast` | store | plane | `:555-561`, `:629-635` |
| Live record counts | `w_wr_live`, `w_rd_live` | store | plane | `:566-567`, `:636-637` |

: Table 4.5: The record interface as wired in `andesite_core`

Ports of the plane that belong to the ring form or to the aggregation CAM
are tied off: `rd_alloc_ticket_o` open, `rd_iss_valid_i` 0 (`:562-565`),
`agg_enable_i` 0 (`:580-585`).

## The head-record contract: `u_store` to `u_sched_plane`

| Signal group | Net in the core | Direction | Lines |
|---|---|---|---|
| Exact head records per bank: head, second head, lookup lane | `w_wr_head`, `w_wr_head2`, `w_rd_head`, `w_rd_head2`, `w_wr_lu`, `w_rd_lu` | store to scheduler | `:664-669` |
| Per-slot vectors: valid, pending, bank, row, column, older, age, QoS | `w_wr_sch_*`, `w_rd_sch_*` | store to scheduler | `:640-656` |
| Slot facts and push ids | `w_rd_slot_x`, `w_wr_slot_x`, `w_rd_push_id`, `w_wr_push_id` | store to scheduler | `:657-660` |
| Insert hold | `w_ins_hold` | store to scheduler | `:679` |
| Row image, rank 0 | `w_bank_row_active[0]`, `w_bank_open_row[0]` | scheduler to store | `:662-663` |
| Block masks of the streak cap | `w_wr_sch_blk`, `w_rd_sch_blk`, `w_sch_blk_act`, `w_sch_blk_chg`, `w_rd_opening`, `w_sch_blk_chg_rd_bank`, `w_sch_blk_chg_wr_bank` | scheduler to store | `:672-678` |
| Winner bank | `w_cand_bank` into `iss_bank_i` | scheduler to store | `:680` |
| Write commit | `w_wr_commit_v`, `w_wr_commit_slot`, `w_wr_commit_rdy`, `w_wr_commit_rdy_now` | scheduler to store, ready back | `:682-685` |
| Read issue | `w_rd_issue_v`, `w_rd_issue_slot`, `w_rd_issue_rdy` | scheduler to store, ready back | `:686-688` |

: Table 4.6: The head-record contract as wired in `andesite_core`

The record `mc_head_rec_t` and the rules of the contract are in the shared
chapter on `mc_store_cam`, section "The head-record contract:
`mc_head_rec_t`".

The store's committed write data goes straight to the DFI plane:
`w_cm_v`, `w_cm_rdy`, `w_cm_data`, `w_cm_strb`, `w_cm_last` (`:690-694`).

## Core glue

| Net | Expression | Lines |
|---|---|---|
| `CMD_DELAY_EFF` | `CMD_DELAY`, or `5 + 2 * BURST_WORDS` when `CMD_DELAY` is 0 | `:363` |
| `w_t_ccd_eff` | the larger of `t_ccd_i` and `BURST_WORDS`: two column commands are never closer than one burst of DFI words | `:364-365` |
| `w_cmd_data` | `{ap, col, row, bg, bank, rank, op}`, the command word to the DFI plane | `:415` |
| `w_init_busy` | not `init_done_o` | `:426` |
| `dfi_reset_n_o` | the init sequencer's DRAM reset output | `:427` |

: Table 4.7: Combinational glue in `andesite_core`

Lines `:366-380` compute four more nets from `bl_i` and `gear_i`
(`w_bl_pumice`, `w_n_subcmd`, `w_sub_col_stride`, `w_sub_phase_stride`).
No other line of the file reads them.

## Clocks and resets

| Domain | Clock | Reset as used | What runs on it |
|---|---|---|---|
| Controller | `aclk` | `w_aresetn`: `aresetn` through `u_reset_sync` | The axi4-plane, the store, the scheduler plane, the control side of the training plane, the controller side of the DFI plane |
| PHY | `dfi_clk` | `w_aresetn_dfi`: `dfi_rstn` through `u_reset_sync_dfi` | The pin side of the DFI plane, the pin side of the training synchronizers |

: Table 4.8: Clock and reset domains

Both reset inputs are treated as asynchronous at assertion; each
synchronizer releases its reset on its own clock (`:331-359`). The two
domains meet in three places: the asynchronous FIFOs inside
`mc_dfi_4p0_plane`, the single flop that drives `dfi_cke_o`, and the
synchronizers of the training plane. `dfi_reset_n_o` is an `aclk` flop
driven straight to the pin (`:427`).
