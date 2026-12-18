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

# Top-Level Integration (`pumice_core` / `pumice_top`)

**Modules:** `pumice_core.sv`, `pumice_top.sv`
**Location:** `rtl/top/`
**Category:** Integration (structural wiring)
**Status:** Implemented

> **Note:** the early SWAG used a five-`*_macro` hierarchy
> (`pumice_core_macro`, `axi_frontend_macro`, `command_scheduler_macro`,
> `data_path_macro`, `dfi_v21_interface_macro`). That naming is retired. The
> live controller is a stack of common-ip planes instantiated directly by
> `pumice_core` (no pumice-local plane or wrapper), wrapped by `pumice_top`
> (which adds the PeakRDL CSR block) and optionally by `pumice_top_geared`
> (which adds a host-width AXI dwidth shim). Since memory-controllers MC-043
> (2026-12-12/13) the host side is the record store, `mc_axi4_rec_plane`;
> `mc_axi4_plane` and `mc_storage_plane` are not built by pumice.

---

## Purpose

The controller top is structural wiring plus a small amount of per-build
arithmetic; every behavioural statement lives in a FUB or a plane macro. Two
files make up the top:

- **`pumice_core`** -- wires the common-ip planes on their two clocks and
  exposes host AXI4, the DFI 2.1 pin bus, and the Ocelus packet writer.
  Config arrives on ports.
- **`pumice_top`** -- instantiates `pumice_core` plus the PeakRDL-generated
  `pumice_csr` register block, and drives every core config port **by name**
  from the CSR `hwif_out.*` decode. It exposes the register cpuif, host AXI4,
  the DFI pin bus and the `m_axil_mon_*` packet writer.

An optional third file, `pumice_top_geared`, wraps `pumice_top` with a free
`HOST_AXI_DATA_WIDTH` and inserts the repo's formally-verified
`axi4_dwidth_converter_wr` / `axi4_dwidth_converter_rd` between a host-width AXI
slave and the fixed-`DW` core (`rtl/top/pumice_top_geared.sv:277`, `:338`,
`:394`). `HOST == DW` is a generate bypass (bit-identical).
See [`docs/AXI_DRAM_GEARING_SCOPE.md`](../../AXI_DRAM_GEARING_SCOPE.md).

## `pumice_core` -- the planes

`pumice_core` instantiates six plane modules from `common-ip/rtl/macro/`, the
optional `mc_perf_counters` FUB, and the nets between them. There is no FSM
and no CSR decode.

```
pumice_core
+-- u_rec_plane    : mc_axi4_rec_plane  (host AXI, record intakes + CAMs,
|                                        head records, read return FIFO,
|                                        optional aggregation CAM)          [aclk]
+-- u_init_plane   : mc_init_plane      (JEDEC init sequencer + MR shadow)  [aclk]
+-- u_sched_plane  : mc_scheduler_plane (mc_cmd_arb_bank + timers + refresh +
|                                        page policy + release; external-
|                                        init mode)                         [aclk]
+-- u_train_plane  : mc_training_plane  (ZQ + DQ cal + trn_cmd mux + CDC,
|                                        HAS_LP_ZQ = HAS_LP_DQ_CAL = HAS_LPDDR2) [aclk -> dfi_clk]
+-- u_dfi_plane    : mc_dfi_2p1_plane   (single async CDC + DFI datapath)   [aclk -> dfi_clk]
+-- g_perf.u_perf  : mc_perf_counters   (PUMICE_PERF_CNT = 1 only)          [aclk]
+-- u_ocelus_plane : mc_ocelus_plane    (port monitors + internal events,
                                         pruned at HAS_MON = 0)             [aclk]
```

- Host AXI, the record store, the init plane and the scheduler run on
  **`aclk`** (`aresetn`).
- The DFI phase-packer and PHY interface run on **`dfi_clk`** (`dfi_rstn`).
- The datapath clock crossing is inside `mc_dfi_2p1_plane` (async gaxi FIFOs
  only); it is instantiated with `.ctl_clk(aclk)` / `.ctl_rstn(aresetn)` on
  the control side and `.dfi_clk` / `.dfi_rstn` on the PHY side
  (`rtl/top/pumice_core.sv:1375-1391`). The training plane owns a second,
  sideband-only crossing in `mc_training_shell` (cal_expect down / captured
  data up for the read-aligner calibration capture) -- see
  [Training Plane](../ch02_macros/05_training_plane_macro.md).

The internal data unit is the **DFI word** (`DFI_DATA_WIDTH = DRAM_BEAT_WIDTH *
DFI_RATE`, default 128). The host AXI data width equals the DFI word; a host
that runs a different AXI width uses the external `pumice_top_geared` shim.

### Plane instantiation inventory (`pumice_core`)

| Instance   | Module                        | Lines | Clock              | Role                                            |
|------------|-------------------------------|-------|--------------------|-------------------------------------------------|
| `u_rec_plane`    | `mc_axi4_rec_plane`   | 832-957   | `aclk`             | `mc_rec_wr_intake` / `mc_rec_rd_intake` (each with `mc_rec_page_split` and `mc_addr_mapper`), `mc_rec_wr_cam`, `mc_rec_rd_cam`, `mc_rec_rd_return`, two `mc_bank_head_records`; `mc_agg_wr` / `mc_agg_rd` when `AGG_DEPTH > 0` |
| `u_init_plane`   | `mc_init_plane`       | 999-1035  | `aclk`             | `mc_xddr2_init_sequencer` + `mc_xddr2_mode_register`; drives the PHY init handshake and the scheduler's external init port |
| `u_sched_plane`  | `mc_scheduler_plane`  | 1041-1291 | `aclk`             | `mc_cmd_arb_bank` (+ `mc_sched_blk_mask`) + `mc_bank_timers` + `mc_global_timers` + `mc_xddr2_refresh_ctrl` + `mc_page_policy` + `mc_cmd_release` |
| `u_train_plane`  | `mc_training_plane`   | 1296-1339 | `aclk` -> `dfi_clk` | `mc_lpddr2_zq_ctrl` + `mc_lpddr2_dq_cal` + `mc_training_shell` (slot mux + cal sideband CDC) |
| `u_dfi_plane`    | `mc_dfi_2p1_plane`    | 1344-1420 | `aclk` -> `dfi_clk` | Single async CDC + DFI cmd/wr/rd datapath       |
| `g_perf.u_perf`  | `mc_perf_counters`    | 1439-1489 | `aclk`             | PERF_* counters (`PUMICE_PERF_CNT`, default 0; otherwise `perf_stat_o = '0`) |
| `u_ocelus_plane` | `mc_ocelus_plane`     | 1495-1587 | `aclk`             | Ocelus monitors on `s_axi_*` + internal events; `HAS_MON = 0` prunes it |

: Table 2.1.1: pumice_core instance inventory (line numbers in rtl/top/pumice_core.sv)

Besides the instances, `pumice_core` holds three small `generate` blocks:
the elaboration guards that refuse a retired path (`:603-622`, see
[Architecture](../ch01_overview/01_architecture.md)), the aggregation merge
counters behind `stat_merge_o` / `stat_rd_merge_o` (`g_agg_cnt`, `:814-830`;
0 without the aggregation CAM, since the record store does no combining),
and the `RESTART_QUIESCE` in-flight counters (`g_rq`, `:973-997`). Per-(rank,
bank) fan-out (the bank timers) happens inside `mc_scheduler_plane`.

### Effective scheduler configuration

`pumice_core` does not forward most of its BANK_PICK knobs: it binds the
scheduler plane to the record-store configuration through local parameters
(`:629-645`, bound at `:1055-1089`).

| `mc_scheduler_plane` parameter | Bound value | Source |
|---|---|---|
| `SCHED_CORE` | `MC_SCHED_BANK_PICK` | `SCHED_CORE_EFF` |
| `HEAD_EXACT` | 1 | `HR_EXACT` |
| `REC_LOCK` | 1 | constant (MC-043 record lock) |
| `HAS_STREAK_CAP` | 1 | constant (ruled Q6) |
| `CAM_LOOKUP` | `CAM_LOOKUP` (default: the row-hit lane) | `HR_LOOKUP` |
| `BANK_AP_DRAIN_ARMED`, `BANK_DRAIN_CLOSE_ARMED`, `BANK_AP_SIBLING_HOLD`, `BANK_ROW_FIRE_STALE` | 1 | `BP_*` |
| `HAS_RD_PRIO` | 1 | `BP_RD_PRIO`; `sched_rd_prio_en_i` tied to the same constant, `sched_wr_starve_i` = `BANK_WR_STARVE` (512), `sched_wr_burst_i` = `BANK_WR_BURST` (128) |
| `DIR_ADAPT` | 1 | `BP_DIR_ADAPT`; thresholds on the `dir_*` ports |
| `DIR_OWNS_ROWS`, `DIR_HOLD_IDLE` | `BANK_DIR_OWNS_ROWS` (0), `BANK_DIR_HOLD_IDLE` (0) | forwarded |
| `DEMAND_PIPE` | 1 | constant |
| `HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER` | 0 | init lives in `mc_init_plane` |
| `CMD_DELAY` | `CMD_DELAY_EFF` = `5 + 2*BURST_WORDS` when `CMD_DELAY` = 0 | `:670` |
| `FAST_RD_RELEASE`, `FAST_REARM_SPAN`, `DUAL_ISSUE`, `CLOSE_ON_DRAIN`, `RESTART_QUIESCE`, `RUNTIME_PICK_MODES` | forwarded | `pumice_core` parameters |

: Table 2.1.2: Scheduler plane binding in pumice_core

The FR-FCFS knobs (`PREPICK_AP_LAST`, `AP_NEXT_ROW_EARLY`, `AP_GUARD_SAME_ROW`,
`PRE_EARLY`, `AP_ON_CONFLICT`, `FR_*`, `ROW_HIT_HELD`, `PP_OPEN_DRAIN_ARM`) are
still forwarded to the plane, but they shape `mc_cmd_arb_frfcfs` and
`mc_row_hit_track`, which the BANK_PICK build does not instantiate.

The record plane is bound at `:832-857` with `AXI_BEATS_PER_BURST = BURST_WORDS`,
`COL_STRIDE = REC_COL_STRIDE` (`(BURST_WORDS * DW/8) >> BYTE_OFFSET_WIDTH`,
`:650`), `NUM_ENTRIES`, `REC_MAX_BURSTS`, `FAIR_OLD_AGE = REC_FAIR_AGE`
(2048), `N_SRAM_SLOTS`, `RD_RET_DEPTH`, `BANK_CNT = 1`, `ISS_FROM_BANK = 1`,
`AGG_DEPTH` and `RD_ISS_PIPE`; the plane's `HR_ISS_OH`, `HR_GS_REG` and
`HR_INS_TOT` (MC-049) take their defaults (1).

### Inter-plane nets

`pumice_core` declares and wires these net groups:

1. **Record store -> scheduler** -- the per-slot vectors (`w_wr_sch_*`,
   `w_rd_sch_*`: valid, pending, bank, row, column, older matrix,
   age-exceeded, age-gate `old`, qos), the per-slot record-lock facts
   (`w_rd_slot_x`, `w_wr_slot_x`), the pushed record's id (`w_rd_push_id`,
   `w_wr_push_id`) for the streak cap, the per-bank head records
   (`w_wr_head`, `w_wr_head2`, `w_rd_head`, `w_rd_head2`), the lookup lanes
   (`w_wr_lu`, `w_rd_lu`) and the insert hold (`w_ins_hold`).
2. **Scheduler -> record store** -- the write commit handshake
   (`w_wr_commit_*`, with `wr_commit_ready_now`), the read issue handshake
   (`w_rd_issue_*`), the winner bank (`w_cand_bank`, which `ISS_FROM_BANK`
   uses), the read-row opening vector (`w_rd_opening`), the streak-block mask
   and its change events (`w_*_sch_blk`, `w_sch_blk_act`, `w_sch_blk_chg`,
   `w_sch_blk_chg_{rd,wr}_bank`), and the registered bank image
   (`w_bank_row_active`, `w_bank_open_row`) from which the head records
   classify their hit.
3. **Write data -> DFI wrdata** (`w_cm_*`: valid/ready/data/strb/last) and
   **DFI rddata -> read return** (`w_ret_*`: valid/ready/data/resp/last), plus
   `w_rd_ret_busy` back to the scheduler.
4. **Scheduler command stream -> DFI** -- the abstract command
   `{mrr, ap, col, row, bank, rank, op}`, with `DUAL_ISSUE` prefixed by the
   row lane `{cmd2_act, cmd2_pre, cmd2_bank, cmd2_row}`, flattened into
   `w_cmd_data` (width `CMD_DW`, `:651-652`) in `g_cmd2_word` / `g_cmd1_word`
   (`:748-754`); `mrr` comes back from the scheduler's maintenance slot as
   `cmd_extra_o`. The scheduler's `pick_evt_o` (`w_pick_evt`) feeds the
   performance counters.
5. **Init plane -> scheduler and DFI** -- the init command injection
   (`w_init_cmd_*`) on the scheduler's external init port, `init_done_o` to
   the scheduler and training plane, and the PHY handshake `w_init_start` /
   `w_init_complete` with the DFI plane.
6. **Scheduler <-> training plane** -- the `trn_cmd_*` channel (`w_trn_*`)
   onto the scheduler's generic `maint_*` slot, and `w_cal_busy` onto
   `maint_busy_i`.
7. **DFI plane <-> training plane** -- the calibration sideband
   (`w_cal_expect`, `w_cal_data`, `w_cal_valid`).
8. **Observability taps** -- `w_ev_*` from the record plane, the scheduler,
   the init plane and the DFI plane into `mc_ocelus_plane`.

Note the burst-length mapping at the plane boundaries: `mc_axi4_rec_plane`
receives `.AXI_BEATS_PER_BURST(BURST_WORDS)` (the record store's view of a
burst is in DFI words), while `mc_dfi_2p1_plane` receives
`.DFI_BEATS_PER_BURST(BL_PUMICE)` (DRAM beats) plus the `N_SUBCMD` sub-burst
packing parameters. Small per-build arithmetic on config ports also lives in
the core: the `t_ccd_i` floor at `BURST_WORDS` (`:676-677`), the active
sub-command count and strides from `bl_i` and `gear_i` (`:678-694`), and the
`DUAL_ISSUE` effective enable `w_dual_en` (DDR2, row phase clear of both
column phases, one column command per DFI word; `:700-703`).

## `pumice_top` -- CSR + by-name config

`pumice_top` adds the register block and the config fan-out:

1. Instantiates `pumice_csr` (PeakRDL passthrough cpuif, `rtl/top/pumice_top.sv:347`)
   with the `hwif_in` / `hwif_out` struct pair. `hwif_in` defaults to
   `'{default:'0}` and the live telemetry members (stall counters, page and
   row-hit statistics, the per-bank record counts `SCHED_BANK_CNT_*`, the
   PERF_* shadows, the Ocelus status, training-plane status and MRR data,
   `STATUS.init_done`) are assigned over it in one `always_comb` (`:232`).
2. Instantiates `pumice_core` (`:426-475`) and drives **every** config port by
   name from the decoded `hwif_out.*` fields. Representative mappings:

| Core port            | CSR field (`hwif_out.*`)                         |
|----------------------|--------------------------------------------------|
| `memtype_i`          | `PHY_TIMING.memtype` (0 = DDR2, 1 = LPDDR2; mapped onto the family `memtype_e`, `:372`) |
| `page_policy_i`      | `REFRESH_TUNING.page_policy_or` (software encoding; 0 and 3 = build default OPEN, `:380-388`) |
| `page_mode_i` / `page_tr_init_i` | `PAGE_POLICY_CFG.policy_mode` / `PAGE_TIMEOUT_CFG.tr_init` |
| `bank_lsb_i` / `hash_en_i` / `hash_seed_i` | `ADDR_MAP.*`                 |
| `t_rcd_i/t_rp_i/t_ras_i/t_rc_i` | `TIMINGS_RC_RCD_RP_RAS.*`             |
| `t_rp_ap_rd_i/t_rp_ap_wr_i` | `TIMINGS_RP_AP.*`                         |
| `t_wr_i`             | `TIMINGS_CL_CWL_WR.tWR`                          |
| `t_rtp_i`            | `TIMINGS_RTP_RTW.tRTP`                           |
| `t_rtw_i`            | `TIMINGS_RTP_RTW.tRTW`, floored at the read window (`w_t_rtw_eff`, `:418-424`) |
| `t_faw_i/t_rrd_i/t_wtr_i/t_ccd_i` | `TIMINGS_RRD_FAW_WTR_CCD.*`         |
| `t_refi_i` / `t_rfc_i` | `TIMINGS_RFC_REFI.*`                           |
| `refresh_burst_i`    | `PHY_TIMING.refresh_burst`                       |
| `ref_*_i`            | `REF_CTRL.*`, `REF_TIMING_PB.*`                  |
| `t_init_wait_i/t_dll_wait_i` | `INIT_TIMING0.*`                         |
| `t_mrd_wait_i/t_rp_wait_i/t_rfc_wait_i` | `INIT_TIMING1.*`              |
| `mr0_i..mr3_i`, `lp_mr*_op_i` | `MR0..MR3.VAL`, `LP_MR1/2/3_OP.VAL`     |
| `init_restart_i` / `restart_quiesce_en_i` | `CTRL.init_force_restart` / `CTRL.restart_quiesce_en` |
| `rd_phase_i/wr_phase_i/row_phase_i` | `DFI_PHASE.*` (sliced to `[PHW-1:0]`) |
| `gear_i` / `bl_i`    | the build constant `GEAR_RATIO` = log2(`DFI_RATE`), not a CSR (`:578-580`; `DFI_PHASE.gear_ratio` reports it read-only, `:247`) / `DFI_PHASE.bl` |
| `t_phy_wrlat_i/t_rddata_en_i` | `PHY_TIMING.*`                          |
| `sched_*_i`          | `SCHED_POLICY.*`, `SCHED_WR_WM.*`                |
| `dual_issue_en_i` / `fast_rd_en_i` / `fast_rearm_span_i` | `SCHED_POLICY.dual_issue` / `.fast_rd_release` / `.fast_rearm_span` |
| `fair_en_i` / `fair_cap_i` | `SCHED_FAIR_CFG.streak_en` / `.streak_cap` |
| `dir_adapt_en_i`, `dir_wr_hi_i`, `dir_wr_lo_i`, `dir_idle_i`, `dir_close_i`, `dir_close_excl_i` | `SCHED_DIR_ADAPT.*` |
| `dir_starve_i`       | `SCHED_DIR_STARVE.starve`                        |
| `agg_*_i`            | `AGG.enable` / `.age` / `.bypass_thresh` / `.idle` |
| `perf_snap_i`        | `PERF_CTRL.snap`                                 |
| `zq_*_i`, `t_zq*_i`, `cal_*_i`, `t_mrr_i`, `t_readout_i` | `CAL_CTRL.*`, `CAL_ZQ_INTERVAL`, `CAL_ZQ_TIMING.*`, `CAL_TRAIN_TIMING.*`; `cal_start_i` / `cal_abort_i` take the `singlepulse` fields' `.value` (`:592-596`, memory-controllers BUG-017) |
| `mon_cfg_i`          | `MON_CTRL`, `MON_CORE_EV`, `MON_ROUTE`, `MON_*_ADDR`, `MON_WATERMARK`, `MON_LATENCY_THRESH` (`:205-226`) |

: Table 2.1.3: Representative core-port to CSR-field mapping in pumice_top

`refi_reload_i` is tied to 0 in `pumice_top` (a DV-only knob); `cl_o`,
`cwl_o` and `bl_o` are left unconnected. The CSR block is clocked on `aclk`
with `.rst(~aresetn)` (PeakRDL uses an active-high reset; the top inverts
`aresetn`). See [`rtl/macro/pumice_csr.rdl`](../../../rtl/macro/pumice_csr.rdl)
for the full field list.

## What the top does not do

- No datapath logic: `pumice_core` holds the command-word `assign`, the
  config-port arithmetic and the counters noted above; `pumice_top` holds the
  by-name field selects, the telemetry `hwif_in` assignments, the
  memtype/page-policy decode and the tRTW floor.
- No CSR field expansion in `pumice_core` (that is `pumice_csr`'s job; the top
  only reads decoded `hwif_out` fields).
- No clock gating (a synthesis-script concern).
- No reset synchronization in the top -- each plane takes its own domain reset
  (`aresetn` for `aclk` logic, `dfi_rstn` for the PHY domain); the CDC inside
  `mc_dfi_2p1_plane` owns the cross-domain reset discipline.
