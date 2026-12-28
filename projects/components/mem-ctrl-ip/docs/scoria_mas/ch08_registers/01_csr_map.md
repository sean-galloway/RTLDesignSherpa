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


# The CSR Map: `scoria_csr`

scoria's registers are one PeakRDL block, `scoria_csr`, generated from
`research-ip/scoria-ddr3-lpddr3/rtl/macro/scoria_csr.rdl` and instantiated
as `u_csr` in `scoria_top` (`scoria_top.sv:401-418`). The block is on
`aclk`. The register port is `s_cpuif_*`, a 12-bit address and 32-bit data.
`scoria_core` has no registers of its own: `scoria_top` drives every
configuration port of the core from this block by field name
(`scoria_top.sv:520-672`) and returns status into it (`:300-399`).

The map has 89 register instances and 227 fields, not counting
reserved fields. This chapter lists them and says, for every run-time knob,
whether it is live or inert on this build.

### Figure 17.1: scoria_csr: the register groups and the plane each group feeds or reads

![scoria_csr: the register groups and the plane each group feeds or reads](../assets/graphviz/85_scoria_csr.png)

**Source:** [85_scoria_csr.dot](../assets/graphviz/85_scoria_csr.dot)

Figure 17.1 groups the registers by the block they feed. Configuration
fields leave the block as sideband levels; status fields and counters return
the same way. A host should use the generated register map by name: offsets
are assigned in the `.rdl` and are listed here only for reference.

## Registers

| Register | Address | Purpose | `scoria_csr.rdl` line |
|---|---|---|---|
| `CTRL` | `0x000` | Control Register | `:101` |
| `STATUS` | `0x004` | Status Register | `:152` |
| `STATUS_HISTORY` | `0x008` | Status History | `:163` |
| `TIMINGS_RC_RCD_RP_RAS` | `0x010` | Timings: tRC / tRCD / tRP / tRAS | `:187` |
| `TIMINGS_RFC_REFI` | `0x014` | Timings: tRFC / tREFI | `:199` |
| `TIMINGS_RRD_FAW_WTR_CCD` | `0x018` | Timings: tRRD / tFAW / tWTR / tCCD | `:210` |
| `TIMINGS_CL_CWL_WR` | `0x01C` | Timings: CL / CWL / tWR | `:226` |
| `MR0` | `0x020` | Mode Register 0 | `:327` |
| `MR1` | `0x024` | Mode Register 1 | `:336` |
| `MR2` | `0x028` | Mode Register 2 | `:345` |
| `MR3` | `0x02C` | Mode Register 3 | `:354` |
| `PASR_BANK_MASK_RANK0` | `0x030` | PASR Bank Mask Rank 0 | `:367` |
| `PASR_SEG_MASK_RANK0` | `0x034` | PASR Segment Mask Rank 0 | `:376` |
| `TEMP_DERATE_RANK0` | `0x038` | Temperature Derate Rank 0 | `:389` |
| `SCHED_TUNING` | `0x040` | Scheduler Tuning | `:401` |
| `REFRESH_TUNING` | `0x048` | Refresh Tuning | `:422` |
| `ADDR_MAP` | `0x04C` | Address Map | `:478` |
| `INIT_TUNING` | `0x050` | Init Tuning | `:489` |
| `TIMINGS_RTP_RTW` | `0x054` | Timings: tRTP / tRTW | `:238` |
| `INIT_TIMING0` | `0x058` | Init Timing 0: tINIT / tDLLK | `:499` |
| `INIT_TIMING1` | `0x05C` | Init Timing 1: tMRD / tRP / tRFC (init) | `:511` |
| `DFI_PHASE` | `0x060` | DFI Command Phase Placement | `:275` |
| `PHY_TIMING` | `0x064` | PHY / DFI data timing + memory config | `:309` |
| `SCHED_POLICY` | `0x068` | Scheduler Policy | `:745` |
| `SCHED_WR_WM` | `0x06C` | Scheduler Write Watermarks | `:797` |
| `PAGE_POLICY_CFG` | `0x070` | Page Policy Config | `:818` |
| `PAGE_TIMEOUT_CFG` | `0x074` | Page Timeout Config | `:829` |
| `TIMINGS_RP_AP` | `0x078` | Timings: auto-precharge tRP per path | `:840` |
| `OBS_ROW_HIT.ROW_HIT` | `0x080` | ROW_HIT | `:641` |
| `INIT_TIMING2` | `0x0C0` | Init Timings 2 (DDR3) | `:526` |
| `ZQ_CFG` | `0x0C4` | ZQ Calibration Config | `:535` |
| `ZQ_INTERVAL` | `0x0C8` | ZQ Calibration Interval | `:541` |
| `ZQ_STATUS` | `0x0CC` | ZQ Calibration Status | `:549` |
| `WRLVL_CFG` | `0x0D0` | Write Leveling Config | `:561` |
| `WRLVL_TIMING0` | `0x0D4` | Write Leveling Timings 0 | `:568` |
| `WRLVL_TIMING1` | `0x0D8` | Write Leveling Timings 1 | `:575` |
| `WRLVL_TIMING2` | `0x0DC` | Write Leveling Timings 2 | `:581` |
| `WRLVL_STATUS0` | `0x0E0` | Write Leveling Status | `:588` |
| `WRLVL_STATUS1` | `0x0E4` | Write Leveling Status 1 | `:600` |
| `ZQ_OBS_INTERVAL` | `0x0E8` | ZQ Calibration Interval Observation | `:614` |
| `REF_CTRL` | `0x140` | Refresh Mode Control | `:898` |
| `REF_TIMING_PB` | `0x144` | Per-Bank Refresh Timing | `:908` |
| `PAGE_STATS_HIT` | `0x148` | Page Stats: Column Ops (misnamed 'Hits') | `:934` |
| `PAGE_STATS_MISS` | `0x14C` | Page Stats: Misses | `:939` |
| `PAGE_STATS_EMPTY` | `0x150` | Page Stats: Empties | `:944` |
| `SCHED_STATS_ACT` | `0x154` | Sched Stats: Activates | `:949` |
| `SCHED_STATS_PRE` | `0x158` | Sched Stats: Precharges | `:954` |
| `REF_STATS_REF` | `0x15C` | Refresh Stats: Refreshes | `:959` |
| `STALL_BP` | `0x160` | Stall: DFI backpressure | `:983` |
| `STALL_REFRESH` | `0x164` | Stall: refresh | `:988` |
| `STALL_TURNAROUND` | `0x168` | Stall: bus turnaround | `:993` |
| `STALL_TCCD` | `0x16C` | Stall: column spacing | `:998` |
| `STALL_ACTLIMIT` | `0x170` | Stall: activate rate limit | `:1003` |
| `STALL_BANKTIMER` | `0x174` | Stall: per-bank timer | `:1008` |
| `STALL_NOREQ` | `0x178` | Stall: nothing pending | `:1013` |
| `REF_STATS_REF_BUSY` | `0x17C` | Refresh Stats: Refreshes with demand | `:1038` |
| `STALL_ZQ` | `0x180` | Stall: ZQ calibration | `:1032` |
| `REF_STATS_POSTPONE` | `0x184` | Refresh Stats: Postpone Events | `:1044` |
| `REF_STATS_PULLIN` | `0x188` | Refresh Stats: Pull-In Events | `:1050` |
| `STORE_STATS_MERGE` | `0x18C` | Store Stats: Write Merges | `:1060` |
| `STORE_STATS_RD_MERGE` | `0x190` | Store Stats: Read Merges | `:1067` |
| `REF_STATUS` | `0x198` | Refresh Status | `:1079` |
| `SCHED_KNOBS` | `0x1A0` | Scheduler Knobs | `:1125` |
| `SCHED_FR_DIR` | `0x1A4` | Scheduler FR-FCFS Direction | `:1134` |
| `SCHED_BANK_DIR` | `0x1A8` | Scheduler BANK_PICK Direction | `:1143` |
| `SCHED_FAIR_CFG` | `0x1AC` | Scheduler Fairness (MC-037) | `:1163` |
| `SCHED_BANK_CNT_RD0` | `0x1B0` | Scheduler: Per-Bank CAM Entries | `:1185` |
| `SCHED_BANK_CNT_RD1` | `0x1B4` | Scheduler: Per-Bank CAM Entries | `:1186` |
| `SCHED_BANK_CNT_RD2` | `0x1B8` | Scheduler: Per-Bank CAM Entries | `:1187` |
| `SCHED_BANK_CNT_RD3` | `0x1BC` | Scheduler: Per-Bank CAM Entries | `:1188` |
| `SCHED_BANK_CNT_WR0` | `0x1C0` | Scheduler: Per-Bank CAM Entries | `:1189` |
| `SCHED_BANK_CNT_WR1` | `0x1C4` | Scheduler: Per-Bank CAM Entries | `:1190` |
| `SCHED_BANK_CNT_WR2` | `0x1C8` | Scheduler: Per-Bank CAM Entries | `:1191` |
| `SCHED_BANK_CNT_WR3` | `0x1CC` | Scheduler: Per-Bank CAM Entries | `:1192` |
| `MON_CTRL` | `0x200` | Ocelus: Control | `:1211` |
| `MON_LATENCY_THRESH` | `0x204` | Ocelus: Latency Threshold | `:1217` |
| `MON_ROUTE` | `0x208` | Ocelus: Packet Routing | `:1226` |
| `MON_CORE_EV` | `0x20C` | Ocelus: Internal Events | `:1234` |
| `MON_BASE_ADDR` | `0x210` | Ocelus: Trace Window Base | `:1236` |
| `MON_LIMIT_ADDR` | `0x214` | Ocelus: Trace Window Limit | `:1237` |
| `MON_ERR_BASE_ADDR` | `0x218` | Ocelus: Error Window Base | `:1238` |
| `MON_ERR_LIMIT_ADDR` | `0x21C` | Ocelus: Error Window Limit | `:1239` |
| `MON_WATERMARK` | `0x220` | Ocelus: Flush Watermarks | `:1246` |
| `MON_ERR_STATUS` | `0x224` | Ocelus: Error Records | `:1253` |
| `MON_RD_STATS` | `0x228` | Ocelus: Read Monitor Stats | `:1259` |
| `MON_WR_STATS` | `0x22C` | Ocelus: Write Monitor Stats | `:1265` |
| `MON_CORE_STATS` | `0x230` | Ocelus: Internal Event Stats | `:1271` |
| `ID` | `0xFF0` | Module ID | `:1286` |
| `BUILD` | `0xFF4` | Build Hash | `:1291` |

: Table 17.1: scoria_csr registers

## Live and inert fields

A field is **live** if writing it changes what this build does, **inert** if
it is stored (and, for knob-latch fields, latched) but nothing in this build
reads it, and **not connected** if `scoria_top` neither reads nor drives it.

| Fields | State on scoria | Reason |
|---|---|---|
| `CTRL.init_force_restart`, `CTRL.restart_quiesce_en` | live | restart and the quiesce enable (`scoria_core.sv:968-969`) |
| `CTRL.init_start`, `CTRL.pwr_req_low_power`, `pwr_req_dpd`, `pwr_req_active`, `pwr_req_self_refresh`, `CTRL.soft_reset` | not connected | no reference in `scoria_top.sv` |
| `STATUS.init_done` | live | from the init sequencer |
| `STATUS.init_error`, `power_state`, `pasr_active`, `init_step_dbg`, `version_match`; `STATUS_HISTORY` | read 0 | `hwif_in` is defaulted to 0 and these are not assigned |
| `PASR_BANK_MASK_RANK0`, `PASR_SEG_MASK_RANK0`, `TEMP_DERATE_RANK0`, `INIT_TUNING` | not connected | no reference in `scoria_top.sv` |
| `SCHED_TUNING` | reserved | every field is reserved |
| `TIMINGS_*`, `MR0`-`MR3`, `INIT_TIMING0`-`2`, `DFI_PHASE`, `PHY_TIMING`, `ADDR_MAP` | live | see the init, DFI and axi4-plane chapters for each field. `INIT_TIMING1.t_rp_wait` and `t_rfc_wait` are wired to the init sequencer but never loaded there |
| `SCHED_POLICY.dual_issue`, `fast_rd_release`, `age_thresh` | live | row lane enable (DDR3 only), fast read release, head-record age |
| `SCHED_POLICY.order_mode`, `prio_sub`, `row_sel`, `col_sel`, `access_pref`, `qos_en` | inert | unread on BANK_PICK (`common-ip/rtl/macro/mc_scheduler_plane.sv:1667-1677`) |
| `SCHED_WR_WM.wr_batch_max` | live | the direction batch limit |
| `SCHED_WR_WM.wr_high_wm`, `wr_low_wm` | inert | unread on BANK_PICK |
| `PAGE_POLICY_CFG.policy_mode`, `PAGE_TIMEOUT_CFG`, `TIMINGS_RP_AP` | live | the page policy and timers |
| `SCHED_KNOBS.close_on_drain`, `pp_open_drain_arm`, `bank_ap_drain_armed`, `bank_ap_sibling_hold`, `bank_row_fire_stale`, `bank_dir_owns_rows`, `bank_rd_prio` | live, through the knob latch | applied only after 512 quiet cycles |
| `SCHED_KNOBS.bank_dir_hold_idle` | no effect on this build | the adaptive read / write switch is held on; see the scheduler chapter |
| `SCHED_KNOBS.fr_prepick_ap_last`, `fr_ap_next_row_early`, `fr_ap_guard_same_row`, `fr_pre_early`, `fr_ap_on_conflict`, `fr_ap_drain_open`, `fr_anre_lane`, `fr_ref_early`, `fr_pre_hold_hit`, `fr_rd_prio` | inert | latched by the scheduler plane; read only by the FR-FCFS core, which cannot be built |
| `SCHED_FR_DIR.*` | inert | same |
| `SCHED_BANK_DIR.wr_starve`, `wr_burst` | live, through the knob latch | read-priority thresholds |
| `SCHED_FAIR_CFG.streak_en`, `streak_cap` | live | the streak cap |
| `SCHED_FAIR_CFG.bc4_otf` | 1 turns the streak cap off | burst chop is not built |
| `REFRESH_TUNING`, `REF_CTRL`, `REF_TIMING_PB`, `REF_STATUS`, `REF_STATS_*` | live | the refresh chapter. `REF_CTRL.mode` 2 (per-bank) is honored only for LPDDR3 |
| `ZQ_CFG`, `ZQ_INTERVAL`, `ZQ_STATUS`, `ZQ_OBS_INTERVAL`, `WRLVL_*` | live | the training chapter lists the fields that have no effect there |
| `OBS_ROW_HIT[8]`, `PAGE_STATS_*`, `SCHED_STATS_*`, `STALL_*` | live status | from the scheduler plane |
| `STORE_STATS_MERGE`, `STORE_STATS_RD_MERGE` | read 0 | no merge (`scoria_core.sv:606-607`) |
| `SCHED_BANK_CNT_RD0`-`3`, `SCHED_BANK_CNT_WR0`-`3` | live status | per-bank record counts from the store |
| `MON_*` | live only when `HAS_MON` = 1 | the Ocelus plane |
| `ID`, `BUILD` | constants | `ID.module_id` `0xD4`, `ID.n_phases` 4, `ID.memtype` 0, `ID.version` 1 are fixed in the `.rdl` and do not follow the build parameters |

: Table 17.2: Live and inert fields of scoria_csr

## Knob resets

The scheduler knob fields reset to the values the scheduler plane's knob
latch also resets to, so the first load of the latch changes nothing, with
one exception: the latch resets its read-priority enable to 0 and
`SCHED_KNOBS.bank_rd_prio` resets to 1, so read priority turns on at the
first load (the scheduler chapter).

scoria's scheduler settings are in one file,
`research-ip/scoria-ddr3-lpddr3/rtl/includes/scoria_sched_cfg.svh`, included
at the head of the parameter list of `scoria_core`, `scoria_top` and
`scoria_top_geared`. It declares the same 29 `CFG_*` names, in the same
order, as every other controller's file; the reference for the research
class is pumice's. One scoria value differs from pumice's:
`CFG_RESTART_QUIESCE` is 1 (pumice 0), because a DDR3 restart drops RESET#
and the banks must be closed first. The shared scheduler chapter's section
["Which controller sets what"](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md)
(Tables SP.2a, SP.2b and SP.2) compares the files.
The resets of `SCHED_KNOBS`, `SCHED_BANK_DIR` and `SCHED_FAIR_CFG` in
Table 17.3 equal that file's values;
`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` holds them equal.

| Field | Reset |
|---|---|
| `SCHED_KNOBS.close_on_drain` | 1 |
| `SCHED_KNOBS.pp_open_drain_arm` | 1 |
| `SCHED_KNOBS.bank_ap_drain_armed`, `bank_ap_sibling_hold`, `bank_row_fire_stale` | 1, 1, 1 (0 until 2026-12-28) |
| `SCHED_KNOBS.bank_dir_owns_rows`, `bank_dir_hold_idle` | 0, 0 |
| `SCHED_KNOBS.bank_rd_prio` | 1 (0 until 2026-12-28) |
| `SCHED_KNOBS.fr_ap_next_row_early`, `fr_ap_guard_same_row`, `fr_pre_early`, `fr_ap_on_conflict`, `fr_anre_lane`, `fr_ref_early`, `fr_pre_hold_hit`, `fr_rd_prio` | 1 each (inert) |
| `SCHED_KNOBS.fr_prepick_ap_last`, `fr_ap_drain_open` | 0, 0 (inert) |
| `SCHED_FR_DIR` | 512, 128, 32 (inert) |
| `SCHED_BANK_DIR.wr_starve`, `wr_burst` | 512, 128 |
| `SCHED_FAIR_CFG.bc4_otf`, `streak_en`, `streak_cap` | 0, 1, 32 (16 until 2026-12-28) |
| `SCHED_POLICY.dual_issue`, `fast_rd_release` | 0, 1 |
| `SCHED_WR_WM` (high, low, batch) | 2, 1, 16 |
| `PAGE_POLICY_CFG.policy_mode` | 3 |
| `PHY_TIMING.odt_static`, `t_phy_wrdata`, `memtype` | 1, 0, 0 |
| `DFI_PHASE.gear_ratio`, `bl` | 2, 8 |
| `ADDR_MAP.bank_lsb` | 10 |

: Table 17.3: Reset values of the policy and framing knobs

`SCHED_POLICY.dual_issue` resets to 0: the row lane is built
(`DUAL_ISSUE` = 1) but off until a host sets the field.

## Every field

Table 17.4 lists every field except the reserved ones. "status" in the
reset column marks a field driven by hardware. The last column says whether
`scoria_top.sv` refers to the field at all.

| Register | Field | Bits | Access | Reset | Connected in `scoria_top` |
|---|---|---|---|---|---|
| `CTRL` | `init_start` | [0] | read / write | `0x0` | no |
| `CTRL` | `init_force_restart` | [1] | read / write | `0x0` | yes |
| `CTRL` | `pwr_req_low_power` | [4] | read / write | `0x0` | no |
| `CTRL` | `pwr_req_dpd` | [5] | read / write | `0x0` | no |
| `CTRL` | `pwr_req_active` | [6] | read / write | `0x0` | no |
| `CTRL` | `pwr_req_self_refresh` | [7] | read / write | `0x0` | no |
| `CTRL` | `restart_quiesce_en` | [8] | read / write | `0x0` | yes |
| `CTRL` | `soft_reset` | [31] | read / write | `0x0` | no |
| `STATUS` | `init_done` | [0] | read only | status | yes |
| `STATUS` | `init_error` | [1] | read only | status | no |
| `STATUS` | `power_state` | [7:4] | read only | status | no |
| `STATUS` | `pasr_active` | [8] | read only | status | no |
| `STATUS` | `init_step_dbg` | [23:16] | read only | status | no |
| `STATUS` | `version_match` | [31] | read only | status | no |
| `STATUS_HISTORY` | `history` | [31:0] | read only | status | no |
| `TIMINGS_RC_RCD_RP_RAS` | `tRC` | [7:0] | read / write | `0x6` | yes |
| `TIMINGS_RC_RCD_RP_RAS` | `tRCD` | [15:8] | read / write | `0x3` | yes |
| `TIMINGS_RC_RCD_RP_RAS` | `tRP` | [23:16] | read / write | `0x3` | yes |
| `TIMINGS_RC_RCD_RP_RAS` | `tRAS` | [31:24] | read / write | `0x5` | yes |
| `TIMINGS_RFC_REFI` | `tRFC` | [15:0] | read / write | `0x1b` | yes |
| `TIMINGS_RFC_REFI` | `tREFI` | [31:16] | read / write | `0x270` | yes |
| `TIMINGS_RRD_FAW_WTR_CCD` | `tRRD` | [7:0] | read / write | `0x2` | yes |
| `TIMINGS_RRD_FAW_WTR_CCD` | `tFAW` | [15:8] | read / write | `0x6` | yes |
| `TIMINGS_RRD_FAW_WTR_CCD` | `tWTR` | [23:16] | read / write | `0x4` | yes |
| `TIMINGS_RRD_FAW_WTR_CCD` | `tCCD` | [31:24] | read / write | `0x1` | yes |
| `TIMINGS_CL_CWL_WR` | `CL` | [7:0] | read only | status | yes |
| `TIMINGS_CL_CWL_WR` | `CWL` | [15:8] | read only | status | yes |
| `TIMINGS_CL_CWL_WR` | `tWR` | [23:16] | read / write | `0x5` | yes |
| `TIMINGS_CL_CWL_WR` | `bl_dec` | [27:24] | read only | status | yes |
| `MR0` | `VAL` | [15:0] | read / write | `0x420` | yes |
| `MR1` | `VAL` | [15:0] | read / write | `0x6` | yes |
| `MR2` | `VAL` | [15:0] | read / write | `0x200` | yes |
| `MR3` | `VAL` | [15:0] | read / write | `0x0` | yes |
| `PASR_BANK_MASK_RANK0` | `pasr_banks` | [7:0] | read / write | `0x0` | no |
| `PASR_SEG_MASK_RANK0` | `pasr_segs` | [7:0] | read / write | `0x0` | no |
| `TEMP_DERATE_RANK0` | `temp_class` | [1:0] | read only | status | no |
| `REFRESH_TUNING` | `page_policy_or` | [3:2] | read / write | `0x0` | yes |
| `ADDR_MAP` | `bank_lsb` | [4:0] | read / write | `0xa` | yes |
| `ADDR_MAP` | `hash_en` | [8] | read / write | `0x0` | yes |
| `ADDR_MAP` | `hash_seed` | [23:16] | read / write | `0x0` | yes |
| `INIT_TUNING` | `zq_retries` | [3:0] | read / write | `0x3` | no |
| `INIT_TUNING` | `init_timeout_ms` | [15:8] | read / write | `0xa` | no |
| `TIMINGS_RTP_RTW` | `tRTP` | [7:0] | read / write | `0x2` | yes |
| `TIMINGS_RTP_RTW` | `tRTW` | [15:8] | read / write | `0x8` | yes |
| `INIT_TIMING0` | `t_init_wait` | [15:0] | read / write | `0xc350` | yes |
| `INIT_TIMING0` | `t_dll_wait` | [31:16] | read / write | `0x80` | yes |
| `INIT_TIMING1` | `t_mrd_wait` | [7:0] | read / write | `0x4` | yes |
| `INIT_TIMING1` | `t_rp_wait` | [15:8] | read / write | `0x8` | yes |
| `INIT_TIMING1` | `t_rfc_wait` | [23:16] | read / write | `0x10` | yes |
| `DFI_PHASE` | `rd_phase` | [2:0] | read / write | `0x0` | yes |
| `DFI_PHASE` | `wr_phase` | [6:4] | read / write | `0x0` | yes |
| `DFI_PHASE` | `gear_ratio` | [8:7] | read / write | `0x2` | yes |
| `DFI_PHASE` | `bl` | [12:9] | read / write | `0x8` | yes |
| `DFI_PHASE` | `row_phase` | [15:13] | read / write | `0x0` | yes |
| `PHY_TIMING` | `t_phy_wrlat` | [7:0] | read / write | `0x1` | yes |
| `PHY_TIMING` | `t_rddata_en` | [15:8] | read / write | `0x6` | yes |
| `PHY_TIMING` | `memtype` | [16] | read / write | `0x0` | yes |
| `PHY_TIMING` | `refresh_burst` | [23:20] | read / write | `0x1` | yes |
| `PHY_TIMING` | `t_phy_wrdata` | [25:24] | read / write | `0x0` | yes |
| `PHY_TIMING` | `odt_static` | [28] | read / write | `0x1` | yes |
| `SCHED_POLICY` | `order_mode` | [1:0] | read / write | `0x0` | yes |
| `SCHED_POLICY` | `prio_sub` | [3:2] | read / write | `0x0` | yes |
| `SCHED_POLICY` | `row_sel` | [5:4] | read / write | `0x0` | yes |
| `SCHED_POLICY` | `col_sel` | [7:6] | read / write | `0x0` | yes |
| `SCHED_POLICY` | `access_pref` | [9:8] | read / write | `0x0` | yes |
| `SCHED_POLICY` | `qos_en` | [11] | read / write | `0x0` | yes |
| `SCHED_POLICY` | `dual_issue` | [12] | read / write | `0x0` | yes |
| `SCHED_POLICY` | `fast_rd_release` | [13] | read / write | `0x1` | yes |
| `SCHED_POLICY` | `age_thresh` | [23:16] | read / write | `0x0` | yes |
| `SCHED_WR_WM` | `wr_high_wm` | [7:0] | read / write | `0x2` | yes |
| `SCHED_WR_WM` | `wr_low_wm` | [15:8] | read / write | `0x1` | yes |
| `SCHED_WR_WM` | `wr_batch_max` | [23:16] | read / write | `0x10` | yes |
| `PAGE_POLICY_CFG` | `policy_mode` | [2:0] | read / write | `0x3` | yes |
| `PAGE_TIMEOUT_CFG` | `tr_init` | [7:0] | read / write | `0x2` | yes |
| `TIMINGS_RP_AP` | `tRP_AP_RD` | [7:0] | read / write | `0x3` | yes |
| `TIMINGS_RP_AP` | `tRP_AP_WR` | [15:8] | read / write | `0x3` | yes |
| `OBS_ROW_HIT.ROW_HIT` | `VAL` | [31:0] | read only | status | yes |
| `INIT_TIMING2` | `t_xpr_wait` | [15:0] | read / write | `0x1c` | yes |
| `INIT_TIMING2` | `t_zqinit_wait` | [31:16] | read / write | `0x80` | yes |
| `ZQ_CFG` | `zq_enable` | [0] | read / write | `0x0` | yes |
| `ZQ_CFG` | `placement` | [2:1] | read / write | `0x0` | yes |
| `ZQ_CFG` | `overdue_max` | [15:3] | read / write | `0x0` | yes |
| `ZQ_CFG` | `t_zqcs` | [31:16] | read / write | `0x10` | yes |
| `ZQ_INTERVAL` | `zq_interval` | [31:0] | read / write | `0x0` | yes |
| `ZQ_STATUS` | `zqcs_total` | [15:0] | read only | `0x0` | yes |
| `ZQ_STATUS` | `zq_busy` | [16] | read only | `0x0` | yes |
| `ZQ_STATUS` | `zq_overdue` | [17] | read only | `0x0` | yes |
| `WRLVL_CFG` | `wrlvl_cs_sel` | [7:4] | read / write | `0x0` | yes |
| `WRLVL_TIMING0` | `t_wldqsen` | [15:0] | read / write | `0x7` | yes |
| `WRLVL_TIMING0` | `t_wlmrd` | [31:16] | read / write | `0xb` | yes |
| `WRLVL_TIMING1` | `t_wlmrd_max` | [15:0] | read / write | `0x1000` | yes |
| `WRLVL_TIMING1` | `t_wlo` | [31:16] | read / write | `0x2` | yes |
| `WRLVL_TIMING2` | `t_wloe` | [15:0] | read / write | `0x1` | yes |
| `WRLVL_STATUS0` | `wrlvl_attempts` | [15:0] | read only | `0x0` | yes |
| `WRLVL_STATUS0` | `wrlvl_flips` | [31:16] | read only | `0x0` | yes |
| `WRLVL_STATUS1` | `wrlvl_result` | [0] | read only | `0x0` | yes |
| `WRLVL_STATUS1` | `wrlvl_result_valid` | [1] | read only | `0x0` | yes |
| `WRLVL_STATUS1` | `wrlvl_timeout` | [2] | read only | `0x0` | yes |
| `WRLVL_STATUS1` | `wrlvl_ever_done` | [3] | read only | `0x0` | yes |
| `WRLVL_STATUS1` | `wrlvl_state` | [6:4] | read only | `0x0` | yes |
| `WRLVL_STATUS1` | `mr_wr` | [12:8] | read only | `0x0` | yes |
| `WRLVL_STATUS1` | `wrlvl_en` | [16] | read only | `0x0` | yes |
| `ZQ_OBS_INTERVAL` | `zq_interval_cnt` | [31:0] | read only | `0x0` | yes |
| `REF_CTRL` | `mode` | [1:0] | read / write | `0x0` | yes |
| `REF_CTRL` | `postpone_limit` | [7:4] | read / write | `0x0` | yes |
| `REF_CTRL` | `pullin_limit` | [11:8] | read / write | `0x0` | yes |
| `REF_CTRL` | `perbank_supported` | [12] | read only | status | yes |
| `REF_CTRL` | `elastic_en` | [13] | read / write | `0x0` | yes |
| `REF_CTRL` | `tcr_en` | [14] | read / write | `0x0` | yes |
| `REF_CTRL` | `trefi_derate` | [16:15] | read / write | `0x0` | yes |
| `REF_CTRL` | `pullin_idle_streak` | [24:17] | read / write | `0x10` | yes |
| `REF_CTRL` | `postpone_demand_streak` | [31:25] | read / write | `0x1` | yes |
| `REF_TIMING_PB` | `trefi_pb` | [15:0] | read / write | `0x0` | yes |
| `REF_TIMING_PB` | `trfc_pb` | [23:16] | read / write | `0x0` | yes |
| `PAGE_STATS_HIT` | `VAL` | [31:0] | read only | status | yes |
| `PAGE_STATS_MISS` | `VAL` | [31:0] | read only | status | yes |
| `PAGE_STATS_EMPTY` | `VAL` | [31:0] | read only | status | yes |
| `SCHED_STATS_ACT` | `VAL` | [31:0] | read only | status | yes |
| `SCHED_STATS_PRE` | `VAL` | [31:0] | read only | status | yes |
| `REF_STATS_REF` | `VAL` | [31:0] | read only | status | yes |
| `STALL_BP` | `VAL` | [31:0] | read only | status | yes |
| `STALL_REFRESH` | `VAL` | [31:0] | read only | status | yes |
| `STALL_TURNAROUND` | `VAL` | [31:0] | read only | status | yes |
| `STALL_TCCD` | `VAL` | [31:0] | read only | status | yes |
| `STALL_ACTLIMIT` | `VAL` | [31:0] | read only | status | yes |
| `STALL_BANKTIMER` | `VAL` | [31:0] | read only | status | yes |
| `STALL_NOREQ` | `VAL` | [31:0] | read only | status | yes |
| `REF_STATS_REF_BUSY` | `VAL` | [31:0] | read only | status | yes |
| `STALL_ZQ` | `VAL` | [31:0] | read only | status | yes |
| `REF_STATS_POSTPONE` | `VAL` | [31:0] | read only | status | yes |
| `REF_STATS_PULLIN` | `VAL` | [31:0] | read only | status | yes |
| `STORE_STATS_MERGE` | `VAL` | [31:0] | read only | status | yes |
| `STORE_STATS_RD_MERGE` | `VAL` | [31:0] | read only | status | yes |
| `REF_STATUS` | `ref_pending` | [3:0] | read only | status | yes |
| `REF_STATUS` | `drain_remaining` | [7:4] | read only | status | yes |
| `REF_STATUS` | `pullin_credit` | [11:8] | read only | status | yes |
| `REF_STATUS` | `refi_cnt` | [31:16] | read only | status | yes |
| `SCHED_KNOBS` | `close_on_drain` | [0] | read / write | `0x1` | yes |
| `SCHED_KNOBS` | `fr_prepick_ap_last` | [1] | read / write | `0x0` | yes |
| `SCHED_KNOBS` | `fr_ap_next_row_early` | [2] | read / write | `0x1` | yes |
| `SCHED_KNOBS` | `fr_ap_guard_same_row` | [3] | read / write | `0x1` | yes |
| `SCHED_KNOBS` | `fr_pre_early` | [4] | read / write | `0x1` | yes |
| `SCHED_KNOBS` | `fr_ap_on_conflict` | [5] | read / write | `0x1` | yes |
| `SCHED_KNOBS` | `fr_ap_drain_open` | [6] | read / write | `0x0` | yes |
| `SCHED_KNOBS` | `fr_anre_lane` | [7] | read / write | `0x1` | yes |
| `SCHED_KNOBS` | `fr_ref_early` | [8] | read / write | `0x1` | yes |
| `SCHED_KNOBS` | `fr_pre_hold_hit` | [9] | read / write | `0x1` | yes |
| `SCHED_KNOBS` | `fr_rd_prio` | [10] | read / write | `0x1` | yes |
| `SCHED_KNOBS` | `pp_open_drain_arm` | [11] | read / write | `0x1` | yes |
| `SCHED_KNOBS` | `bank_ap_drain_armed` | [16] | read / write | `0x1` | yes |
| `SCHED_KNOBS` | `bank_ap_sibling_hold` | [17] | read / write | `0x1` | yes |
| `SCHED_KNOBS` | `bank_row_fire_stale` | [18] | read / write | `0x1` | yes |
| `SCHED_KNOBS` | `bank_dir_owns_rows` | [19] | read / write | `0x0` | yes |
| `SCHED_KNOBS` | `bank_rd_prio` | [20] | read / write | `0x1` | yes |
| `SCHED_KNOBS` | `bank_dir_hold_idle` | [31:24] | read / write | `0x0` | yes |
| `SCHED_FR_DIR` | `wr_starve` | [11:0] | read / write | `0x200` | yes |
| `SCHED_FR_DIR` | `wr_burst` | [23:16] | read / write | `0x80` | yes |
| `SCHED_FR_DIR` | `dir_idle` | [31:24] | read / write | `0x20` | yes |
| `SCHED_BANK_DIR` | `wr_starve` | [11:0] | read / write | `0x200` | yes |
| `SCHED_BANK_DIR` | `wr_burst` | [23:16] | read / write | `0x80` | yes |
| `SCHED_FAIR_CFG` | `bc4_otf` | [0] | read / write | `0x0` | yes |
| `SCHED_FAIR_CFG` | `streak_en` | [1] | read / write | `0x1` | yes |
| `SCHED_FAIR_CFG` | `streak_cap` | [15:8] | read / write | `0x20` | yes |
| `SCHED_BANK_CNT_RD0` | `b0` | [7:0] | read only | status | yes |
| `SCHED_BANK_CNT_RD0` | `b1` | [15:8] | read only | status | yes |
| `SCHED_BANK_CNT_RD0` | `b2` | [23:16] | read only | status | yes |
| `SCHED_BANK_CNT_RD0` | `b3` | [31:24] | read only | status | yes |
| `SCHED_BANK_CNT_RD1` | `b0` | [7:0] | read only | status | yes |
| `SCHED_BANK_CNT_RD1` | `b1` | [15:8] | read only | status | yes |
| `SCHED_BANK_CNT_RD1` | `b2` | [23:16] | read only | status | yes |
| `SCHED_BANK_CNT_RD1` | `b3` | [31:24] | read only | status | yes |
| `SCHED_BANK_CNT_RD2` | `b0` | [7:0] | read only | status | yes |
| `SCHED_BANK_CNT_RD2` | `b1` | [15:8] | read only | status | yes |
| `SCHED_BANK_CNT_RD2` | `b2` | [23:16] | read only | status | yes |
| `SCHED_BANK_CNT_RD2` | `b3` | [31:24] | read only | status | yes |
| `SCHED_BANK_CNT_RD3` | `b0` | [7:0] | read only | status | yes |
| `SCHED_BANK_CNT_RD3` | `b1` | [15:8] | read only | status | yes |
| `SCHED_BANK_CNT_RD3` | `b2` | [23:16] | read only | status | yes |
| `SCHED_BANK_CNT_RD3` | `b3` | [31:24] | read only | status | yes |
| `SCHED_BANK_CNT_WR0` | `b0` | [7:0] | read only | status | yes |
| `SCHED_BANK_CNT_WR0` | `b1` | [15:8] | read only | status | yes |
| `SCHED_BANK_CNT_WR0` | `b2` | [23:16] | read only | status | yes |
| `SCHED_BANK_CNT_WR0` | `b3` | [31:24] | read only | status | yes |
| `SCHED_BANK_CNT_WR1` | `b0` | [7:0] | read only | status | yes |
| `SCHED_BANK_CNT_WR1` | `b1` | [15:8] | read only | status | yes |
| `SCHED_BANK_CNT_WR1` | `b2` | [23:16] | read only | status | yes |
| `SCHED_BANK_CNT_WR1` | `b3` | [31:24] | read only | status | yes |
| `SCHED_BANK_CNT_WR2` | `b0` | [7:0] | read only | status | yes |
| `SCHED_BANK_CNT_WR2` | `b1` | [15:8] | read only | status | yes |
| `SCHED_BANK_CNT_WR2` | `b2` | [23:16] | read only | status | yes |
| `SCHED_BANK_CNT_WR2` | `b3` | [31:24] | read only | status | yes |
| `SCHED_BANK_CNT_WR3` | `b0` | [7:0] | read only | status | yes |
| `SCHED_BANK_CNT_WR3` | `b1` | [15:8] | read only | status | yes |
| `SCHED_BANK_CNT_WR3` | `b2` | [23:16] | read only | status | yes |
| `SCHED_BANK_CNT_WR3` | `b3` | [31:24] | read only | status | yes |
| `MON_CTRL` | `RD_EN` | [0] | read / write | `0x0` | yes |
| `MON_CTRL` | `WR_EN` | [1] | read / write | `0x0` | yes |
| `MON_CTRL` | `CORE_EN` | [2] | read / write | `0x0` | yes |
| `MON_CTRL` | `ERROR_EN` | [3] | read / write | `0x1` | yes |
| `MON_CTRL` | `COMPL_EN` | [4] | read / write | `0x0` | yes |
| `MON_CTRL` | `TIMEOUT_EN` | [5] | read / write | `0x1` | yes |
| `MON_CTRL` | `THRESH_EN` | [6] | read / write | `0x0` | yes |
| `MON_CTRL` | `FREQ_SEL` | [11:8] | read / write | `0x0` | yes |
| `MON_CTRL` | `TIMEOUT_US` | [31:16] | read / write | `0x3e8` | yes |
| `MON_LATENCY_THRESH` | `VAL` | [31:0] | read / write | `0x1000` | yes |
| `MON_ROUTE` | `PKT_MASK` | [15:0] | read / write | `0x0` | yes |
| `MON_ROUTE` | `ERR_SELECT` | [31:16] | read / write | `0x9` | yes |
| `MON_CORE_EV` | `EV_EN` | [15:0] | read / write | `0x7f` | yes |
| `MON_CORE_EV` | `ACTIVE_THRESH` | [31:16] | read / write | `0x8` | yes |
| `MON_BASE_ADDR` | `VAL` | [31:0] | read / write | `0x0` | yes |
| `MON_LIMIT_ADDR` | `VAL` | [31:0] | read / write | `0x0` | yes |
| `MON_ERR_BASE_ADDR` | `VAL` | [31:0] | read / write | `0x0` | yes |
| `MON_ERR_LIMIT_ADDR` | `VAL` | [31:0] | read / write | `0x0` | yes |
| `MON_WATERMARK` | `FLUSH` | [15:0] | read / write | `0x8` | yes |
| `MON_WATERMARK` | `ERR_FLUSH` | [31:16] | read / write | `0x3` | yes |
| `MON_ERR_STATUS` | `REC_COUNT` | [15:0] | read only | status | yes |
| `MON_ERR_STATUS` | `DROPPED` | [31:16] | read only | status | yes |
| `MON_RD_STATS` | `ERRORS` | [15:0] | read only | status | yes |
| `MON_RD_STATS` | `COMPLETIONS` | [31:16] | read only | status | yes |
| `MON_WR_STATS` | `ERRORS` | [15:0] | read only | status | yes |
| `MON_WR_STATS` | `COMPLETIONS` | [31:16] | read only | status | yes |
| `MON_CORE_STATS` | `ERRORS` | [15:0] | read only | status | yes |
| `ID` | `version` | [7:0] | read only | `0x1` | no |
| `ID` | `memtype` | [15:8] | read only | `0x0` | no |
| `ID` | `n_phases` | [23:16] | read only | `0x4` | no |
| `ID` | `module_id` | [31:24] | read only | `0xd4` | no |
| `BUILD` | `VAL` | [31:0] | read only | `0x0` | no |

: Table 17.4: Every field of scoria_csr

## Open questions

- The fields marked "not connected" are declared in the map and do nothing.
  Whether they are placeholders to keep or to remove is not recorded.
- `ID.n_phases` and `ID.memtype` are constants in the `.rdl`; a host cannot
  read the built `DFI_RATE` from them.
- `WRLVL_CFG.wrlvl_strobe` is a single-pulse field.
