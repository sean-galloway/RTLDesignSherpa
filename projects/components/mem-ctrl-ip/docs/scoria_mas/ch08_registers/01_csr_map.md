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
as `u_csr` in `scoria_top` (`scoria_top.sv:406-423`). The block is on
`aclk`. The register port is `s_cpuif_*`, a 12-bit address and 32-bit data.
`scoria_core` has no registers of its own: `scoria_top` drives every
configuration port of the core from this block by field name
(`scoria_top.sv:525-685`) and returns status into it (`:303-404`).

The map has 91 register instances and 236 fields, not counting
reserved fields (the eight `OBS_ROW_HIT` registers counted once). This chapter lists them and says, for every run-time knob,
whether it is live or inert on this build.

### Figure 17.1: scoria_csr: the register groups and the plane each group feeds or reads

![scoria_csr: the register groups and the plane each group feeds or reads](../assets/graphviz/85_scoria_csr.png)

**Source:** [85_scoria_csr.dot](../assets/graphviz/85_scoria_csr.dot)

Figure 17.1 groups the registers by the block they feed. Configuration
fields leave the block as sideband levels; status fields and counters return
the same way. A host should use the generated register map by name: offsets
are assigned in the `.rdl` and are listed here only for reference. Every
offset, bit range, access and reset in this chapter was checked against the
generated map of 2026-12-28
(`research-ip/scoria-ddr3-lpddr3/regs/generated/scoria_csr_regmap.py`).
memory-controllers MC-063 moved seven registers and changed two resets;
the section "What MC-063 changed in this map" lists them.

## Registers

| Register | Address | Purpose | `scoria_csr.rdl` line |
|---|---|---|---|
| `CTRL` | `0x000` | Control Register | `:103` |
| `STATUS` | `0x004` | Status Register | `:154` |
| `STATUS_HISTORY` | `0x008` | Status History | `:165` |
| `TIMINGS_RC_RCD_RP_RAS` | `0x010` | Timings: tRC / tRCD / tRP / tRAS | `:189` |
| `TIMINGS_RFC_REFI` | `0x014` | Timings: tRFC / tREFI | `:201` |
| `TIMINGS_RRD_FAW_WTR_CCD` | `0x018` | Timings: tRRD / tFAW / tWTR / tCCD | `:212` |
| `TIMINGS_CL_CWL_WR` | `0x01C` | Timings: CL / CWL / tWR | `:228` |
| `MR0` | `0x020` | Mode Register 0 | `:332` |
| `MR1` | `0x024` | Mode Register 1 | `:341` |
| `MR2` | `0x028` | Mode Register 2 | `:350` |
| `MR3` | `0x02C` | Mode Register 3 | `:359` |
| `PASR_BANK_MASK_RANK0` | `0x030` | PASR Bank Mask Rank 0 | `:372` |
| `PASR_SEG_MASK_RANK0` | `0x034` | PASR Segment Mask Rank 0 | `:381` |
| `TEMP_DERATE_RANK0` | `0x038` | Temperature Derate Rank 0 | `:394` |
| `SCHED_TUNING` | `0x040` | Scheduler Tuning | `:406` |
| `REFRESH_TUNING` | `0x048` | Refresh Tuning | `:427` |
| `ADDR_MAP` | `0x04C` | Address Map | `:483` |
| `INIT_TUNING` | `0x050` | Init Tuning | `:494` |
| `TIMINGS_RTP_RTW` | `0x054` | Timings: tRTP / tRTW | `:240` |
| `INIT_TIMING0` | `0x058` | Init Timing 0: tINIT / tDLLK | `:504` |
| `INIT_TIMING1` | `0x05C` | Init Timing 1: tMRD / tRP / tRFC (init) | `:516` |
| `DFI_PHASE` | `0x060` | DFI Command Phase Placement | `:280` |
| `PHY_TIMING` | `0x064` | PHY / DFI data timing + memory config | `:314` |
| `SCHED_POLICY` | `0x068` | Scheduler Policy | `:717` |
| `SCHED_WR_WM` | `0x06C` | Scheduler Write Watermarks | `:724` |
| `PAGE_POLICY_CFG` | `0x070` | Page Policy Config | `:728` |
| `PAGE_TIMEOUT_CFG` | `0x074` | Page Timeout Config | `:732` |
| `TIMINGS_RP_AP` | `0x078` | Timings: auto-precharge tRP per path | `:737` |
| `OBS_ROW_HIT.ROW_HIT` | `0x080` | ROW_HIT | `:651` |
| `INIT_TIMING2` | `0x0C0` | Init Timings 2 (DDR3) | `:535` |
| `ZQ_CFG` | `0x0C4` | ZQ Calibration Config | `:544` |
| `ZQ_INTERVAL` | `0x0C8` | ZQ Calibration Interval | `:550` |
| `ZQ_STATUS` | `0x0CC` | ZQ Calibration Status | `:558` |
| `WRLVL_CFG` | `0x0D0` | Write Leveling Config | `:570` |
| `WRLVL_TIMING0` | `0x0D4` | Write Leveling Timings 0 | `:577` |
| `WRLVL_TIMING1` | `0x0D8` | Write Leveling Timings 1 | `:584` |
| `WRLVL_TIMING2` | `0x0DC` | Write Leveling Timings 2 | `:590` |
| `WRLVL_STATUS0` | `0x0F4` | Write Leveling Status | `:597` |
| `WRLVL_STATUS1` | `0x0F8` | Write Leveling Status 1 | `:609` |
| `ZQ_OBS_INTERVAL` | `0x0FC` | ZQ Calibration Interval Observation | `:622` |
| `REF_CTRL` | `0x140` | Refresh Mode Control | `:793` |
| `REF_TIMING_PB` | `0x144` | Per-Bank Refresh Timing | `:803` |
| `PAGE_STATS_HIT` | `0x148` | Page Stats: Column Ops (misnamed 'Hits') | `:829` |
| `PAGE_STATS_MISS` | `0x14C` | Page Stats: Misses | `:834` |
| `PAGE_STATS_EMPTY` | `0x150` | Page Stats: Empties | `:839` |
| `SCHED_STATS_ACT` | `0x154` | Sched Stats: Activates | `:844` |
| `SCHED_STATS_PRE` | `0x158` | Sched Stats: Precharges | `:849` |
| `REF_STATS_REF` | `0x15C` | Refresh Stats: Refreshes | `:854` |
| `STALL_BP` | `0x160` | Stall: DFI backpressure | `:878` |
| `STALL_REFRESH` | `0x164` | Stall: refresh | `:883` |
| `STALL_TURNAROUND` | `0x168` | Stall: bus turnaround | `:888` |
| `STALL_TCCD` | `0x16C` | Stall: column spacing | `:893` |
| `STALL_ACTLIMIT` | `0x170` | Stall: activate rate limit | `:898` |
| `STALL_BANKTIMER` | `0x174` | Stall: per-bank timer | `:903` |
| `STALL_NOREQ` | `0x178` | Stall: nothing pending | `:908` |
| `REF_STATS_REF_BUSY` | `0x17C` | Refresh Stats: Refreshes with demand | `:933` |
| `STORE_STATS_MERGE` | `0x18C` | Store Stats: Write Merges | `:955` |
| `STORE_STATS_RD_MERGE` | `0x190` | Store Stats: Read Merges | `:962` |
| `SCHED_DIR_RP` | `0x194` | Scheduler Read-Priority Direction Register | `:996` |
| `REF_STATUS` | `0x198` | Refresh Status | `:974` |
| `SCHED_KNOBS` | `0x1A0` | Scheduler Knobs | `:1016` |
| `SCHED_FR_DIR` | `0x1A4` | Scheduler FR-FCFS Direction | `:1022` |
| `SCHED_FAIR_CFG` | `0x1AC` | Scheduler Fairness (MC-037) | `:1031` |
| `SCHED_BANK_CNT_RD0` | `0x1B0` | Scheduler: Per-Bank CAM Entries | `:1066` |
| `SCHED_BANK_CNT_RD1` | `0x1B4` | Scheduler: Per-Bank CAM Entries | `:1067` |
| `SCHED_BANK_CNT_RD2` | `0x1B8` | Scheduler: Per-Bank CAM Entries | `:1068` |
| `SCHED_BANK_CNT_RD3` | `0x1BC` | Scheduler: Per-Bank CAM Entries | `:1069` |
| `SCHED_BANK_CNT_WR0` | `0x1C0` | Scheduler: Per-Bank CAM Entries | `:1070` |
| `SCHED_BANK_CNT_WR1` | `0x1C4` | Scheduler: Per-Bank CAM Entries | `:1071` |
| `SCHED_BANK_CNT_WR2` | `0x1C8` | Scheduler: Per-Bank CAM Entries | `:1072` |
| `SCHED_BANK_CNT_WR3` | `0x1CC` | Scheduler: Per-Bank CAM Entries | `:1073` |
| `SCHED_DIR_ADAPT` | `0x1D0` | Scheduler: Adaptive Direction Switch | `:1040` |
| `SCHED_DIR_STARVE` | `0x1D4` | Scheduler: Adaptive Direction Starvation Bound | `:1044` |
| `REF_STATS_POSTPONE` | `0x1D8` | Refresh Stats: Postpone Events | `:939` |
| `REF_STATS_PULLIN` | `0x1DC` | Refresh Stats: Pull-In Events | `:945` |
| `STALL_ZQ` | `0x1E0` | Stall: ZQ calibration | `:927` |
| `MON_CTRL` | `0x200` | Ocelus: Control | `:1092` |
| `MON_LATENCY_THRESH` | `0x204` | Ocelus: Latency Threshold | `:1098` |
| `MON_ROUTE` | `0x208` | Ocelus: Packet Routing | `:1107` |
| `MON_CORE_EV` | `0x20C` | Ocelus: Internal Events | `:1115` |
| `MON_BASE_ADDR` | `0x210` | Ocelus: Trace Window Base | `:1117` |
| `MON_LIMIT_ADDR` | `0x214` | Ocelus: Trace Window Limit | `:1118` |
| `MON_ERR_BASE_ADDR` | `0x218` | Ocelus: Error Window Base | `:1119` |
| `MON_ERR_LIMIT_ADDR` | `0x21C` | Ocelus: Error Window Limit | `:1120` |
| `MON_WATERMARK` | `0x220` | Ocelus: Flush Watermarks | `:1127` |
| `MON_ERR_STATUS` | `0x224` | Ocelus: Error Records | `:1134` |
| `MON_RD_STATS` | `0x228` | Ocelus: Read Monitor Stats | `:1140` |
| `MON_WR_STATS` | `0x22C` | Ocelus: Write Monitor Stats | `:1146` |
| `MON_CORE_STATS` | `0x230` | Ocelus: Internal Event Stats | `:1152` |
| `ID` | `0xFF0` | Module ID | `:1167` |
| `BUILD` | `0xFF4` | Build Hash | `:1172` |

: Table 17.1: scoria_csr registers

The line column is the line of the register's instance in `scoria_csr.rdl`.
The eleven scheduler registers (`SCHED_POLICY` to `TIMINGS_RP_AP`,
`SCHED_DIR_RP`, `SCHED_KNOBS`, `SCHED_FR_DIR`, `SCHED_FAIR_CFG`,
`SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`) are instances of types defined in
`common-ip/regs/mc_sched_csr.rdl`, which `scoria_csr.rdl:27` includes; their
fields are defined there, not in scoria's file.

## Live and inert fields

A field is **live** if writing it changes what this build does, **inert** if
it is stored (and, for knob-latch fields, latched) but nothing in this build
reads it, and **not connected** if `scoria_top` neither reads nor drives it.

| Fields | State on scoria | Reason |
|---|---|---|
| `CTRL.init_force_restart`, `CTRL.restart_quiesce_en` | live | restart and the quiesce enable (`scoria_core.sv:974-975`) |
| `CTRL.init_start`, `CTRL.pwr_req_low_power`, `pwr_req_dpd`, `pwr_req_active`, `pwr_req_self_refresh`, `CTRL.soft_reset` | not connected | no reference in `scoria_top.sv` |
| `STATUS.init_done` | live | from the init sequencer |
| `STATUS.init_error`, `power_state`, `pasr_active`, `init_step_dbg`, `version_match`; `STATUS_HISTORY` | read 0 | `hwif_in` is defaulted to 0 and these are not assigned |
| `PASR_BANK_MASK_RANK0`, `PASR_SEG_MASK_RANK0`, `TEMP_DERATE_RANK0`, `INIT_TUNING` | not connected | no reference in `scoria_top.sv` |
| `SCHED_TUNING` | reserved | every field is reserved |
| `TIMINGS_*`, `MR0`-`MR3`, `INIT_TIMING0`-`2`, `DFI_PHASE`, `PHY_TIMING`, `ADDR_MAP` | live | see the init, DFI and axi4-plane chapters for each field. `INIT_TIMING1.t_rp_wait` and `t_rfc_wait` are wired to the init sequencer but never loaded there |
| `SCHED_POLICY.dual_issue`, `fast_rd_release`, `fast_rearm_span`, `age_thresh` | live | row lane enable (DDR3 only, and only once `DFI_PHASE.row_phase` differs from both column phases), fast read release, its re-arm rule, head-record age |
| `SCHED_POLICY.dir_mode` | live, through the knob latch | read-priority enable (`sched_rd_prio_en_i`); applied only after 512 quiet cycles. Was `SCHED_KNOBS.bank_rd_prio` until MC-063 |
| `SCHED_POLICY.order_mode`, `prio_sub`, `row_sel`, `col_sel`, `access_pref`, `qos_en` | inert | unread on BANK_PICK (`common-ip/rtl/macro/mc_scheduler_plane.sv:1725-1735`) |
| `SCHED_WR_WM.wr_batch_max` | live | the direction batch limit |
| `SCHED_WR_WM.wr_high_wm`, `wr_low_wm` | inert | unread on BANK_PICK |
| `PAGE_POLICY_CFG.policy_mode`, `PAGE_TIMEOUT_CFG`, `TIMINGS_RP_AP` | live | the page policy and timers |
| `SCHED_KNOBS.close_on_drain`, `pp_open_drain_arm`, `bank_ap_drain_armed`, `bank_ap_sibling_hold`, `bank_row_fire_stale`, `bank_dir_owns_rows` | live, through the knob latch | applied only after 512 quiet cycles |
| `SCHED_KNOBS.bank_dir_hold_idle` | no effect at the reset values | the idle hold is not reached while the adaptive read / write switch is on (`SCHED_DIR_ADAPT.en`, reset 1); see the scheduler chapter |
| `SCHED_KNOBS.fr_prepick_ap_last`, `fr_ap_next_row_early`, `fr_ap_guard_same_row`, `fr_pre_early`, `fr_ap_on_conflict`, `fr_ap_drain_open`, `fr_anre_lane`, `fr_ref_early`, `fr_pre_hold_hit`, `fr_rd_prio` | inert | latched by the scheduler plane; read only by the FR-FCFS core, which cannot be built |
| `SCHED_FR_DIR.*` | inert | same |
| `SCHED_DIR_RP.wr_starve`, `wr_burst` | live, through the knob latch | read-priority thresholds (`sched_wr_starve_i`, `sched_wr_burst_i`). The register was `SCHED_BANK_DIR` at `0x1A8` until MC-063 |
| `SCHED_DIR_ADAPT.en`, `close_excl`, `close`, `wr_hi`, `wr_lo`, `idle`; `SCHED_DIR_STARVE.starve` | live, read directly by the pick core | the adaptive read / write switch (`dir_*_i`); not through the knob latch, so change them only while the controller is idle. Build constants until MC-063 |
| `SCHED_FAIR_CFG.streak_en`, `streak_cap` | live | the streak cap |
| `SCHED_FAIR_CFG.bc4_otf` | 1 turns the streak cap off | burst chop is not built |
| `REFRESH_TUNING`, `REF_CTRL`, `REF_TIMING_PB`, `REF_STATUS`, `REF_STATS_*` | live | the refresh chapter. `REF_CTRL.mode` 2 (per-bank) is honored only for LPDDR3 |
| `ZQ_CFG`, `ZQ_INTERVAL`, `ZQ_STATUS`, `ZQ_OBS_INTERVAL`, `WRLVL_*` | live | the training chapter lists the fields that have no effect there |
| `OBS_ROW_HIT[8]`, `PAGE_STATS_*`, `SCHED_STATS_*`, `STALL_*` | live status | from the scheduler plane |
| `STORE_STATS_MERGE`, `STORE_STATS_RD_MERGE` | read 0 | no merge (`scoria_core.sv:612-613`) |
| `SCHED_BANK_CNT_RD0`-`3`, `SCHED_BANK_CNT_WR0`-`3` | live status | per-bank record counts from the store |
| `MON_*` | live only when `HAS_MON` = 1 | the Ocelus plane |
| `ID`, `BUILD` | constants | `ID.module_id` `0xD4`, `ID.n_phases` 4, `ID.memtype` 0, `ID.version` 1 are fixed in the `.rdl` and do not follow the build parameters |

: Table 17.2: Live and inert fields of scoria_csr

## Knob resets

The scheduler knob fields reset to the values the scheduler plane's knob
latch also resets to, so the first load of the latch changes nothing. That
now includes read priority: the latch resets its read-priority enable, starve
and burst registers to the plane parameters `RD_PRIO_EN`, `WR_STARVE` and
`WR_BURST`, which scoria binds to `CFG_RD_PRIO_EN` (1), `CFG_WR_STARVE` (512)
and `CFG_WR_BURST` (128), and `SCHED_POLICY.dir_mode` and `SCHED_DIR_RP`
reset to the same three values. Until memory-controllers MC-063 the latch
reset the enable to the literal 0 while the register reset to 1, so read
priority was off from reset to the first quiet point (512 idle cycles) and
on after it.

scoria's scheduler settings are in one file,
`research-ip/scoria-ddr3-lpddr3/rtl/includes/scoria_sched_cfg.svh`, included
at the head of the parameter list of `scoria_core`, `scoria_top` and
`scoria_top_geared`. It declares the same 57 `CFG_*` names (29 until
MC-063), in the same order, as every other controller's file; the reference
for the research class is pumice's. Three scoria values differ from pumice's,
each with its reason in the file: `CFG_RESTART_QUIESCE` is 1 (pumice 0),
because a DDR3 restart drops RESET# and the banks must be closed first;
`CFG_RUNTIME_PICK_MODES` is 1 (pumice 0) and `CFG_FR_FAST_CLASSIFY` is 1
(pumice 0), both "not yet aligned" and both read by the per-entry core only,
which scoria does not build. The shared scheduler chapter's section
["Which controller sets what"](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md)
(Tables 8.2a, 8.2b and 8.2 of the common-ip MAS) compares the files; Table 8.2c there lists
all 57 values.
The resets of `SCHED_KNOBS`, `SCHED_FR_DIR`, `SCHED_DIR_RP`,
`SCHED_FAIR_CFG`, `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE` and of
`SCHED_POLICY.dual_issue`, `fast_rd_release`, `fast_rearm_span` and
`dir_mode` in Table 17.3 equal that file's values;
`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` holds them equal.

| Field | Reset |
|---|---|
| `SCHED_KNOBS.close_on_drain` | 1 |
| `SCHED_KNOBS.pp_open_drain_arm` | 1 |
| `SCHED_KNOBS.bank_ap_drain_armed`, `bank_ap_sibling_hold`, `bank_row_fire_stale` | 1, 1, 1 (0 until 2026-12-28) |
| `SCHED_KNOBS.bank_dir_owns_rows`, `bank_dir_hold_idle` | 0, 0 |
| `SCHED_KNOBS.fr_ap_next_row_early`, `fr_ap_guard_same_row`, `fr_pre_early`, `fr_ap_on_conflict`, `fr_anre_lane`, `fr_ref_early`, `fr_pre_hold_hit`, `fr_rd_prio` | 1 each (inert) |
| `SCHED_KNOBS.fr_prepick_ap_last`, `fr_ap_drain_open` | 0, 0 (inert) |
| `SCHED_FR_DIR` | 512, 128, 32 (inert) |
| `SCHED_DIR_RP.wr_starve`, `wr_burst` | 512, 128 |
| `SCHED_DIR_ADAPT.en`, `close_excl`, `close`, `wr_hi`, `wr_lo`, `idle` | 1, 0, 0, 0, 4, 32 |
| `SCHED_DIR_STARVE.starve` | 128 |
| `SCHED_FAIR_CFG.streak_en`, `bc4_otf`, `streak_cap` | 1, 0, 32 (16 until 2026-12-28) |
| `SCHED_POLICY.dual_issue`, `fast_rd_release`, `fast_rearm_span`, `dir_mode` | 1 (0 until MC-063), 1, 1, 1 |
| `SCHED_WR_WM` (high, low, batch) | 2, 1, 16 |
| `PAGE_POLICY_CFG.policy_mode` | 3 |
| `PAGE_TIMEOUT_CFG.tr_init` | 0 (2 until MC-063) |
| `PHY_TIMING.odt_static`, `t_phy_wrdata`, `memtype` | 1, 0, 0 |
| `DFI_PHASE.bl` | 8 |
| `DFI_PHASE.gear_ratio` | not a reset: read-only, log2(`DFI_RATE`) of the build (2 on the board); read / write with reset 2 until 2026-12-28 |
| `ADDR_MAP.bank_lsb` | 10 |

: Table 17.3: Reset values of the policy and framing knobs

`SCHED_POLICY.dual_issue` resets to 1 (0 until MC-063). The row lane is
built (`DUAL_ISSUE` = 1) but still does not run out of reset: the core
enables it only when `DFI_PHASE.row_phase` differs from both `rd_phase` and
`wr_phase`, one column command is packed per DFI word and
`PHY_TIMING.memtype` is DDR3 (`scoria_core.sv:571-573`), and the three phase
fields all reset to 0. The lane starts when a host programs a row phase clear
of the column phases.

`PAGE_TIMEOUT_CFG.tr_init` resets to 0, pumice's value: no idle timer. It
reset to 2 idle controller cycles before.

## Every field

Table 17.4 lists every field except the reserved ones, in offset order.
`WRLVL_CFG.wrlvl_strobe` is a single-pulse, write-only field. "status" in the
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
| `DFI_PHASE` | `gear_ratio` | [8:7] | read only | status: the build's log2(`DFI_RATE`) (`scoria_top.sv:308`); read / write, reset `0x2`, until 2026-12-28 | yes |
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
| `SCHED_POLICY` | `dual_issue` | [12] | read / write | `0x1` | yes |
| `SCHED_POLICY` | `fast_rd_release` | [13] | read / write | `0x1` | yes |
| `SCHED_POLICY` | `fast_rearm_span` | [14] | read / write | `0x1` | yes |
| `SCHED_POLICY` | `age_thresh` | [23:16] | read / write | `0x0` | yes |
| `SCHED_POLICY` | `dir_mode` | [24] | read / write | `0x1` | yes |
| `SCHED_WR_WM` | `wr_high_wm` | [7:0] | read / write | `0x2` | yes |
| `SCHED_WR_WM` | `wr_low_wm` | [15:8] | read / write | `0x1` | yes |
| `SCHED_WR_WM` | `wr_batch_max` | [23:16] | read / write | `0x10` | yes |
| `PAGE_POLICY_CFG` | `policy_mode` | [2:0] | read / write | `0x3` | yes |
| `PAGE_TIMEOUT_CFG` | `tr_init` | [7:0] | read / write | `0x0` | yes |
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
| `WRLVL_CFG` | `wrlvl_strobe` | [0] | write only | `0x0` | yes |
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
| `STORE_STATS_MERGE` | `VAL` | [31:0] | read only | status | yes |
| `STORE_STATS_RD_MERGE` | `VAL` | [31:0] | read only | status | yes |
| `SCHED_DIR_RP` | `wr_starve` | [11:0] | read / write | `0x200` | yes |
| `SCHED_DIR_RP` | `wr_burst` | [23:16] | read / write | `0x80` | yes |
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
| `SCHED_KNOBS` | `bank_dir_hold_idle` | [31:24] | read / write | `0x0` | yes |
| `SCHED_FR_DIR` | `wr_starve` | [11:0] | read / write | `0x200` | yes |
| `SCHED_FR_DIR` | `wr_burst` | [23:16] | read / write | `0x80` | yes |
| `SCHED_FR_DIR` | `dir_idle` | [31:24] | read / write | `0x20` | yes |
| `SCHED_FAIR_CFG` | `streak_en` | [0] | read / write | `0x1` | yes |
| `SCHED_FAIR_CFG` | `bc4_otf` | [1] | read / write | `0x0` | yes |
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
| `SCHED_DIR_ADAPT` | `en` | [0] | read / write | `0x1` | yes |
| `SCHED_DIR_ADAPT` | `close_excl` | [1] | read / write | `0x0` | yes |
| `SCHED_DIR_ADAPT` | `close` | [7:4] | read / write | `0x0` | yes |
| `SCHED_DIR_ADAPT` | `wr_hi` | [13:8] | read / write | `0x0` | yes |
| `SCHED_DIR_ADAPT` | `wr_lo` | [21:16] | read / write | `0x4` | yes |
| `SCHED_DIR_ADAPT` | `idle` | [31:24] | read / write | `0x20` | yes |
| `SCHED_DIR_STARVE` | `starve` | [11:0] | read / write | `0x80` | yes |
| `REF_STATS_POSTPONE` | `VAL` | [31:0] | read only | status | yes |
| `REF_STATS_PULLIN` | `VAL` | [31:0] | read only | status | yes |
| `STALL_ZQ` | `VAL` | [31:0] | read only | status | yes |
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

## The scheduler register block

The scheduler registers are one block, defined once in `common-ip/regs/mc_sched_csr.rdl` and placed at the same offsets in every controller's map. The block, its rules, every field and every reset are described in the shared chapter [The scheduler register block](../../shared_mas/ch_sched_registers/01_sched_registers.md). This section gives what is particular to scoria: which fields are live in this build and where each is wired.

scoria is a research-class controller and builds all eleven registers of the
block. Table 17.5 gives each field once more with the `scoria_core` port it
drives (`scoria_top.sv:528-576`, `:607-608`) and how a write reaches the
scheduler. "latch" means the field is taken by the scheduler plane's knob
latch at the next quiet point: the first cycle outside a refresh or ZQCS
window after 512 consecutive controller cycles with no queued demand and
no command other than a refresh or a ZQCS (memory-controllers BUG-023).

| Register | Offset | Field | Bits | Access | Reset | `scoria_core` port | On scoria |
|---|---|---|---|---|---|---|---|
| `SCHED_POLICY` | `0x068` | `order_mode` | [1:0] | read / write | 0 | `sched_order_mode_i` | inert: per-entry core only |
| `SCHED_POLICY` | `0x068` | `prio_sub` | [3:2] | read / write | 0 | `sched_prio_sub_i` | inert |
| `SCHED_POLICY` | `0x068` | `row_sel` | [5:4] | read / write | 0 | `sched_row_sel_i` | inert |
| `SCHED_POLICY` | `0x068` | `col_sel` | [7:6] | read / write | 0 | `sched_col_sel_i` | inert |
| `SCHED_POLICY` | `0x068` | `access_pref` | [9:8] | read / write | 0 | `sched_access_pref_i` | inert |
| `SCHED_POLICY` | `0x068` | `qos_en` | [11] | read / write | 0 | `sched_qos_en_i` | inert |
| `SCHED_POLICY` | `0x068` | `dual_issue` | [12] | read / write | 1 | `dual_issue_en_i` | live, direct; the lane also needs DDR3 and a row phase clear of the column phases |
| `SCHED_POLICY` | `0x068` | `fast_rd_release` | [13] | read / write | 1 | `fast_rd_en_i` | live, direct |
| `SCHED_POLICY` | `0x068` | `fast_rearm_span` | [14] | read / write | 1 | `fast_rearm_span_i` | live, direct |
| `SCHED_POLICY` | `0x068` | `age_thresh` | [23:16] | read / write | 0 | `sched_age_thresh_i` | live, direct |
| `SCHED_POLICY` | `0x068` | `dir_mode` | [24] | read / write | 1 | `sched_rd_prio_en_i` | live, latch |
| `SCHED_WR_WM` | `0x06C` | `wr_high_wm` | [7:0] | read / write | 2 | `sched_wr_high_wm_i` | inert |
| `SCHED_WR_WM` | `0x06C` | `wr_low_wm` | [15:8] | read / write | 1 | `sched_wr_low_wm_i` | inert |
| `SCHED_WR_WM` | `0x06C` | `wr_batch_max` | [23:16] | read / write | 16 | `sched_wr_batch_max_i` | live, direct |
| `PAGE_POLICY_CFG` | `0x070` | `policy_mode` | [2:0] | read / write | 3 | `page_mode_i` | live, direct |
| `PAGE_TIMEOUT_CFG` | `0x074` | `tr_init` | [7:0] | read / write | 0 | `page_tr_init_i` | live, direct |
| `TIMINGS_RP_AP` | `0x078` | `tRP_AP_RD` | [7:0] | read / write | 3 | `t_rp_ap_rd_i` | live, direct |
| `TIMINGS_RP_AP` | `0x078` | `tRP_AP_WR` | [15:8] | read / write | 3 | `t_rp_ap_wr_i` | live, direct |
| `SCHED_DIR_RP` | `0x194` | `wr_starve` | [11:0] | read / write | 512 | `sched_wr_starve_i` | live, latch |
| `SCHED_DIR_RP` | `0x194` | `wr_burst` | [23:16] | read / write | 128 | `sched_wr_burst_i` | live, latch |
| `SCHED_KNOBS` | `0x1A0` | `close_on_drain`, `pp_open_drain_arm` | [0], [11] | read / write | 1, 1 | `close_on_drain_i`, `pp_open_drain_arm_i` | live, latch |
| `SCHED_KNOBS` | `0x1A0` | the ten `fr_*` fields | [10:1] | read / write | 0, 1, 1, 1, 1, 0, 1, 1, 1, 1 (bit 1 to bit 10) | `fr_*_i` | inert, latched |
| `SCHED_KNOBS` | `0x1A0` | `bank_ap_drain_armed`, `bank_ap_sibling_hold`, `bank_row_fire_stale`, `bank_dir_owns_rows` | [16], [17], [18], [19] | read / write | 1, 1, 1, 0 | `bank_*_i` | live, latch |
| `SCHED_KNOBS` | `0x1A0` | `bank_dir_hold_idle` | [31:24] | read / write | 0 | `bank_dir_hold_idle_i` | latch; no effect at the reset values |
| `SCHED_FR_DIR` | `0x1A4` | `wr_starve`, `wr_burst`, `dir_idle` | [11:0], [23:16], [31:24] | read / write | 512, 128, 32 | `fr_wr_starve_i`, `fr_wr_burst_i`, `fr_dir_idle_i` | inert, latched |
| `SCHED_FAIR_CFG` | `0x1AC` | `streak_en` | [0] | read / write | 1 | `fair_en_i` | live, immediate |
| `SCHED_FAIR_CFG` | `0x1AC` | `bc4_otf` | [1] | read / write | 0 | `fair_bc4_otf_i` | 1 turns the streak cap off; burst chop is not built |
| `SCHED_FAIR_CFG` | `0x1AC` | `streak_cap` | [15:8] | read / write | 32 | `fair_cap_i` | live, immediate |
| `SCHED_DIR_ADAPT` | `0x1D0` | `en` | [0] | read / write | 1 | `dir_adapt_en_i` | live, direct |
| `SCHED_DIR_ADAPT` | `0x1D0` | `close_excl` | [1] | read / write | 0 | `dir_close_excl_i` | live, direct |
| `SCHED_DIR_ADAPT` | `0x1D0` | `close` | [7:4] | read / write | 0 | `dir_close_i` | live, direct |
| `SCHED_DIR_ADAPT` | `0x1D0` | `wr_hi` | [13:8] | read / write | 0 | `dir_wr_hi_i` | live, direct |
| `SCHED_DIR_ADAPT` | `0x1D0` | `wr_lo` | [21:16] | read / write | 4 | `dir_wr_lo_i` | live, direct |
| `SCHED_DIR_ADAPT` | `0x1D0` | `idle` | [31:24] | read / write | 32 | `dir_idle_i` | live, direct |
| `SCHED_DIR_STARVE` | `0x1D4` | `starve` | [11:0] | read / write | 128 | `dir_starve_i` | live, direct |

: Table 17.5: The scheduler register block in scoria's map

Resets in this table are decimal. "direct" fields are static configuration:
the pick core reads them with no latch, so a host changes them only while the
controller is idle.

## Holes

**The holes rule.** A register is in a controller's map only where the controller builds its feature. A register a controller does not build leaves a hole: its offset stays empty in that map and nothing else is placed there, so an offset means the same register in every controller's map (the Micro Architect, 2026-12-28). No map puts a different register at an offset another map uses.

Table 17.6 lists the offsets that are holes in scoria's map because another
controller's map has a register there.

| Offsets | Register in the other maps | Maps that have it | Why scoria has none |
|---|---|---|---|
| `0x07C` | `AGG` | pumice | pumice's aggregation CAM register (MC-044); scoria has no such block |
| `0x0A0`-`0x0BC` | `CAL_CTRL`, `CAL_ZQ_INTERVAL`, `CAL_ZQ_TIMING`, `CAL_TRAIN_TIMING`, `CAL_MRR32_DATA[0..3]` | pumice, granite | the DDR2 / LPDDR2 calibration block; scoria's DDR3 ZQ and write-levelling registers are at `0x0C0`-`0x0DC` and `0x0F4`-`0x0FC` |
| `0x0E0`-`0x0F0` | `CAL_MRR40_DATA[0..3]`, `CAL_STATUS` | pumice, granite | the same block |
| `0x180`-`0x188` | `LP_MR1_OP`, `LP_MR2_OP`, `LP_MR3_OP` | pumice, granite | LPDDR2 mode-register data |
| `0x1A8` | none | none | empty in every map; scoria's `SCHED_BANK_DIR` was here until MC-063 |
| `0x300`-`0x34C` | `PERF_CTRL` to `PERF_RD_LAT_CNT` | pumice, granite, gabbro | scoria has no `PERF_*` block |
| `0x350`-`0x384` | `PERF_AGE_*`, `PERF_QDEPTH_*` | granite, gabbro | the perf-efficient store's age and queue-depth counters |

: Table 17.6: Offsets that are holes in scoria's map

## What MC-063 changed in this map

Old values are from the generated map at commit `28a9e041e`, new values from
the working tree of 2026-12-28.

| Item | Before | After |
|---|---|---|
| `WRLVL_STATUS0` offset | `0x0E0` | `0x0F4` |
| `WRLVL_STATUS1` offset | `0x0E4` | `0x0F8` |
| `ZQ_OBS_INTERVAL` offset | `0x0E8` | `0x0FC` |
| `STALL_ZQ` offset | `0x180` | `0x1E0` |
| `REF_STATS_POSTPONE` offset | `0x184` | `0x1D8` |
| `REF_STATS_PULLIN` offset | `0x188` | `0x1DC` |
| `SCHED_BANK_DIR` at `0x1A8` | `wr_starve` [11:0], `wr_burst` [23:16], reset `0x00800200` | renamed `SCHED_DIR_RP`, at `0x194`, same fields, reset `0x00800200` |
| Read-priority enable | `SCHED_KNOBS.bank_rd_prio` [20], reset 1 | `SCHED_POLICY.dir_mode` [24], reset 1 |
| `SCHED_KNOBS` reset | `0x00170FBD` | `0x00070FBD` |
| `SCHED_FAIR_CFG` layout | `bc4_otf` [0], `streak_en` [1], reset `0x00002002` | `streak_en` [0], `bc4_otf` [1], reset `0x00002001` |
| `SCHED_POLICY.dual_issue` reset | 0 | 1 |
| `SCHED_POLICY.fast_rearm_span` [14] | no field; the select was tied to `CFG_FAST_REARM_SPAN` (1) | field, reset 1 |
| `SCHED_POLICY` reset | `0x00002000` | `0x01007000` |
| `PAGE_TIMEOUT_CFG.tr_init` reset | 2 | 0 |
| `SCHED_DIR_ADAPT` `0x1D0`, `SCHED_DIR_STARVE` `0x1D4` | not in the map; the thresholds were the settings file's values | registers, resets `0x20040001` and `0x00000080`, the same values |
| Register instances, fields | 89, 228 | 91, 236 |

: Table 17.7: scoria_csr before and after MC-063

The six moved status registers left offsets the DDR2 maps use
(`CAL_MRR40_DATA` at `0x0E0`-`0x0EC`, `LP_MR1_OP` to `LP_MR3_OP` at
`0x180`-`0x188`). Anything that addressed them by offset must be rebuilt
against the regenerated map; access by name through
`scoria_csr_regmap.py` follows the move.

## Open questions

- The fields marked "not connected" are declared in the map and do nothing.
  Whether they are placeholders to keep or to remove is not recorded.
- `ID.n_phases` and `ID.memtype` are constants in the `.rdl`; a host cannot
  read the built `DFI_RATE` from them.
- `WRLVL_CFG.wrlvl_strobe` is a single-pulse field.
- The builds with the moved registers and the new resets have no board
  result yet.
