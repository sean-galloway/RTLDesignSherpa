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

# CSR Register Map

The controller's configuration and observation registers are defined in
`rtl/macro/pumice_csr.rdl` and generated with PeakRDL into a passthrough-cpuif
register block (`bin/peakrdl_generate.py`). The DV mirror is
`dv/tbclasses/pumice_regmap.py`; software addresses every field **by name**
through that generated map; hardcoded offsets are forbidden. The table below
was generated from that map on 2026-12-17; the Notes column records, from
`rtl/top/pumice_top.sv` and the pick core, which fields the current RTL does
not use.

The map occupies a 4 KB space (12-bit address, `CSR_ADDR_W = 12`). All
registers are 32 bits wide, 4-byte aligned. The register bus is the PeakRDL
**passthrough cpuif** (`s_cpuif_*`), not a hand-written APB slave (see §4.3).
Config fields are consumed `hw = r` (`hwif_out.*`); status and observation
fields are `hw = w` (`hwif_in.*`). Access below is the software view: `rw`
if any field is writable, `r` for read-only registers, `w` for `PERF_CTRL`.

## Register Table

| Offset | Register | Access | Reset | Fields (`name[bits]=reset`) | Notes |
|---|---|---|---|---|---|
| 0x000 | `CTRL` | rw | 0x00000000 | `init_start[0]`=0x0, `init_force_restart[1]`=0x0, `pwr_req_low_power[4]`=0x0, `pwr_req_dpd[5]`=0x0, `pwr_req_active[6]`=0x0, `pwr_req_self_refresh[7]`=0x0, `restart_quiesce_en[8]`=0x0, `soft_reset[31]`=0x0 | Read: `init_force_restart`, `restart_quiesce_en`. Not read: `init_start`, `pwr_req_*`, `soft_reset`. |
| 0x004 | `STATUS` | r | 0x00000000 | `init_done[0]`=0x0, `init_error[1]`=0x0, `power_state[7:4]`=0x0, `pasr_active[8]`=0x0, `init_step_dbg[23:16]`=0x00, `version_match[31]`=0x0 | Only `init_done` is driven; the other fields read 0. |
| 0x008 | `STATUS_HISTORY` | r | 0x00000000 | `history[31:0]`=0x00000000 | Not driven; reads 0. |
| 0x010 | `TIMINGS_RC_RCD_RP_RAS` | rw | 0x280F0F3C | `tRC[7:0]`=0x3C, `tRCD[15:8]`=0x0F, `tRP[23:16]`=0x0F, `tRAS[31:24]`=0x28 |  |
| 0x014 | `TIMINGS_RFC_REFI` | rw | 0x079E0010 | `tRFC[15:0]`=0x0010, `tREFI[31:16]`=0x079E |  |
| 0x018 | `TIMINGS_RRD_FAW_WTR_CCD` | rw | 0x04042306 | `tRRD[7:0]`=0x06, `tFAW[15:8]`=0x23, `tWTR[23:16]`=0x04, `tCCD[31:24]`=0x04 |  |
| 0x01C | `TIMINGS_CL_CWL_WR` | rw | 0x460F0406 | `CL[7:0]`=0x06, `CWL[15:8]`=0x04, `tWR[23:16]`=0x0F, `tRFCpb[31:24]`=0x46 | Only `tWR` is read. CL / CWL come from the MR decode; the per-bank recovery is `REF_TIMING_PB.trfc_pb`. |
| 0x020 | `MR0` | rw | 0x00000433 | `VAL[15:0]`=0x0433 | DDR2 init value; MR0 is issued with DLL reset (`| 0x100`) first. |
| 0x024 | `MR1` | rw | 0x00000000 | `VAL[15:0]`=0x0000 |  |
| 0x028 | `MR2` | rw | 0x00000000 | `VAL[15:0]`=0x0000 |  |
| 0x02C | `MR3` | rw | 0x00000000 | `VAL[15:0]`=0x0000 |  |
| 0x030 | `PASR_BANK_MASK_RANK0` | rw | 0x00000000 | `pasr_banks[7:0]`=0x00 | Not read. |
| 0x034 | `PASR_SEG_MASK_RANK0` | rw | 0x00000000 | `pasr_segs[7:0]`=0x00 | Not read. |
| 0x038 | `TEMP_DERATE_RANK0` | r | 0x00000000 | `temp_class[1:0]`=0x0 | Not driven; reads 0. |
| 0x040 | `SCHED_TUNING` | - | 0x00000000 | (all reserved) | Retired 2026-09-09; all reserved. |
| 0x048 | `REFRESH_TUNING` | rw | 0x00000000 | `page_policy_or[3:2]`=0x0 | `page_policy_or`: 0/3 build default (OPEN), 1 OPEN, 2 CLOSE. Other fields retired 2026-09-09. |
| 0x04C | `ADDR_MAP` | rw | 0x0000000A | `bank_lsb[4:0]`=0x0A, `hash_en[8]`=0x0, `hash_seed[23:16]`=0x00 |  |
| 0x050 | `INIT_TUNING` | rw | 0x00000A03 | `zq_retries[3:0]`=0x3, `init_timeout_ms[15:8]`=0x0A | Not read. |
| 0x054 | `TIMINGS_RTP_RTW` | rw | 0x00000604 | `tRTP[7:0]`=0x04, `tRTW[15:8]`=0x06 | `pumice_top` floors tRTW (pumice BUG-014, §5.2). |
| 0x058 | `INIT_TIMING0` | rw | 0x01000200 | `t_init_wait[15:0]`=0x0200, `t_dll_wait[31:16]`=0x0100 |  |
| 0x05C | `INIT_TIMING1` | rw | 0x00100808 | `t_mrd_wait[7:0]`=0x08, `t_rp_wait[15:8]`=0x08, `t_rfc_wait[23:16]`=0x10 |  |
| 0x060 | `DFI_PHASE` | rw | 0x00001000 | `rd_phase[2:0]`=0x0, `wr_phase[6:4]`=0x0, `gear_ratio[8:7]` (r, no reset: the build's log2(`DFI_RATE`)), `bl[12:9]`=0x8, `row_phase[15:13]`=0x0 | `gear_ratio` is read-only and driven by `pumice_top` (Micro Architect CSR reset ruling, 2026-12-17): it reads 1 on the default `DFI_RATE` = 2 build and 2 on the Nexys A7 board build; the DFI plane runs the same constant. |
| 0x064 | `PHY_TIMING` | rw | 0x00100601 | `t_phy_wrlat[7:0]`=0x01, `t_rddata_en[15:8]`=0x06, `memtype[16]`=0x0, `refresh_burst[23:20]`=0x1 |  |
| 0x068 | `SCHED_POLICY` | rw | 0x00007000 | `order_mode[1:0]`=0x0, `prio_sub[3:2]`=0x0, `row_sel[5:4]`=0x0, `col_sel[7:6]`=0x0, `access_pref[9:8]`=0x0, `qos_en[11]`=0x0, `dual_issue[12]`=0x1, `fast_rd_release[13]`=0x1, `fast_rearm_span[14]`=0x1, `age_thresh[23:16]`=0x00 | Read on BANK_PICK: `dual_issue`, `fast_rd_release`, `fast_rearm_span`. The other fields are wired but not read by the core. `dual_issue` resets 1 since the 2026-12-17 CSR reset ruling. |
| 0x06C | `SCHED_WR_WM` | rw | 0x00100102 | `wr_high_wm[7:0]`=0x02, `wr_low_wm[15:8]`=0x01, `wr_batch_max[23:16]`=0x10 | Wired but not read by the BANK_PICK core. |
| 0x070 | `PAGE_POLICY_CFG` | rw | 0x00000003 | `policy_mode[2:0]`=0x3 | §5.4; mode 4 is drain-timeout in RTL (the RDL text calls it retired). |
| 0x074 | `PAGE_TIMEOUT_CFG` | rw | 0x00000000 | `tr_init[7:0]`=0x00 | 0 = no idle timer. |
| 0x078 | `TIMINGS_RP_AP` | rw | 0x00000F0F | `tRP_AP_RD[7:0]`=0x0F, `tRP_AP_WR[15:8]`=0x0F | Precharge time after RDA / WRA. |
| 0x07C | `AGG` | rw | 0x00002021 | `enable[0]`=0x1, `age[6:1]`=0x10, `bypass_thresh[11:7]`=0x00, `idle[15:12]`=0x2 | Read only when `AGG_DEPTH > 0`. |
| 0x080 | `OBS_ROW_HIT0_ROW_HIT` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x084 | `OBS_ROW_HIT1_ROW_HIT` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x088 | `OBS_ROW_HIT2_ROW_HIT` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x08C | `OBS_ROW_HIT3_ROW_HIT` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x090 | `OBS_ROW_HIT4_ROW_HIT` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x094 | `OBS_ROW_HIT5_ROW_HIT` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x098 | `OBS_ROW_HIT6_ROW_HIT` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x09C | `OBS_ROW_HIT7_ROW_HIT` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x0A0 | `CAL_CTRL` | rw | 0x00000000 | `zq_en[0]`=0x0, `zq_defer_en[1]`=0x0, `cal_start[4]`=0x0, `cal_abort[5]`=0x0, `zq_overdue_max[28:16]`=0x0000 | `cal_start` / `cal_abort` are `singlepulse`: write 1 to start / abort, writing 0 does nothing, both read 0 (memory-controllers BUG-017, 2026-12-17). |
| 0x0A4 | `CAL_ZQ_INTERVAL` | rw | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x0A8 | `CAL_ZQ_TIMING` | rw | 0x00000000 | `t_zqcs[15:0]`=0x0000, `t_zqcl[31:16]`=0x0000 |  |
| 0x0AC | `CAL_TRAIN_TIMING` | rw | 0x00000002 | `t_mrr[15:0]`=0x0002, `t_readout[31:16]`=0x0000 |  |
| 0x0B0 | `CAL_MRR32_DATA0_VAL` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x0B4 | `CAL_MRR32_DATA1_VAL` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x0B8 | `CAL_MRR32_DATA2_VAL` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x0BC | `CAL_MRR32_DATA3_VAL` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x0E0 | `CAL_MRR40_DATA0_VAL` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x0E4 | `CAL_MRR40_DATA1_VAL` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x0E8 | `CAL_MRR40_DATA2_VAL` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x0EC | `CAL_MRR40_DATA3_VAL` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x0F0 | `CAL_STATUS` | r | 0x00000000 | `zq_busy[0]`=0x0, `cal_busy[1]`=0x0, `cal_done[2]`=0x0, `cal_err[3]`=0x0, `zq_overdue[4]`=0x0, `zqcs_total[31:16]`=0x0000 |  |
| 0x140 | `REF_CTRL` | rw | 0x00000000 | `mode[1:0]`=0x0, `postpone_limit[7:4]`=0x0, `pullin_limit[11:8]`=0x0, `perbank_supported[12]`=0x0 | `mode` 0/1 REFab, 2 REFpb (LPDDR2); `perbank_supported` is driven `memtype == LPDDR2`. |
| 0x144 | `REF_TIMING_PB` | rw | 0x00000000 | `trefi_pb[15:0]`=0x0000, `trfc_pb[23:16]`=0x00 | `trefi_pb` 0 = tREFI/8. |
| 0x148 | `PAGE_STATS_HIT` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x14C | `PAGE_STATS_MISS` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x150 | `PAGE_STATS_EMPTY` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x154 | `SCHED_STATS_ACT` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x158 | `SCHED_STATS_PRE` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x15C | `REF_STATS_REF` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x160 | `STALL_BP` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x164 | `STALL_REFRESH` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x168 | `STALL_TURNAROUND` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x16C | `STALL_TCCD` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x170 | `STALL_ACTLIMIT` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x174 | `STALL_BANKTIMER` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x178 | `STALL_NOREQ` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x17C | `REF_STATS_REF_BUSY` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x180 | `LP_MR1_OP` | rw | 0x00000023 | `VAL[7:0]`=0x23 |  |
| 0x184 | `LP_MR2_OP` | rw | 0x00000001 | `VAL[7:0]`=0x01 |  |
| 0x188 | `LP_MR3_OP` | rw | 0x00000002 | `VAL[7:0]`=0x02 |  |
| 0x18C | `STORE_STATS_MERGE` | r | 0x00000000 | `VAL[31:0]`=0x00000000 | Aggregation joins when `AGG_DEPTH > 0`; 0 otherwise. |
| 0x190 | `STORE_STATS_RD_MERGE` | r | 0x00000000 | `VAL[31:0]`=0x00000000 | Aggregation joins when `AGG_DEPTH > 0`; 0 otherwise. |
| 0x1AC | `SCHED_FAIR_CFG` | rw | 0x00002001 | `streak_en[0]`=0x1, `streak_cap[15:8]`=0x20 | MC-037 streak cap. |
| 0x1B0 | `SCHED_BANK_CNT_RD0` | r | 0x00000000 | `b0[7:0]`=0x00, `b1[15:8]`=0x00, `b2[23:16]`=0x00, `b3[31:24]`=0x00 |  |
| 0x1B4 | `SCHED_BANK_CNT_RD1` | r | 0x00000000 | `b0[7:0]`=0x00, `b1[15:8]`=0x00, `b2[23:16]`=0x00, `b3[31:24]`=0x00 |  |
| 0x1B8 | `SCHED_BANK_CNT_RD2` | r | 0x00000000 | `b0[7:0]`=0x00, `b1[15:8]`=0x00, `b2[23:16]`=0x00, `b3[31:24]`=0x00 |  |
| 0x1BC | `SCHED_BANK_CNT_RD3` | r | 0x00000000 | `b0[7:0]`=0x00, `b1[15:8]`=0x00, `b2[23:16]`=0x00, `b3[31:24]`=0x00 |  |
| 0x1C0 | `SCHED_BANK_CNT_WR0` | r | 0x00000000 | `b0[7:0]`=0x00, `b1[15:8]`=0x00, `b2[23:16]`=0x00, `b3[31:24]`=0x00 |  |
| 0x1C4 | `SCHED_BANK_CNT_WR1` | r | 0x00000000 | `b0[7:0]`=0x00, `b1[15:8]`=0x00, `b2[23:16]`=0x00, `b3[31:24]`=0x00 |  |
| 0x1C8 | `SCHED_BANK_CNT_WR2` | r | 0x00000000 | `b0[7:0]`=0x00, `b1[15:8]`=0x00, `b2[23:16]`=0x00, `b3[31:24]`=0x00 |  |
| 0x1CC | `SCHED_BANK_CNT_WR3` | r | 0x00000000 | `b0[7:0]`=0x00, `b1[15:8]`=0x00, `b2[23:16]`=0x00, `b3[31:24]`=0x00 |  |
| 0x1D0 | `SCHED_DIR_ADAPT` | rw | 0x20040001 | `en[0]`=0x1, `close_excl[1]`=0x0, `close[7:4]`=0x0, `wr_hi[13:8]`=0x00, `wr_lo[21:16]`=0x04, `idle[31:24]`=0x20 | §3.2. |
| 0x1D4 | `SCHED_DIR_STARVE` | rw | 0x00000200 | `starve[11:0]`=0x200 |  |
| 0x200 | `MON_CTRL` | rw | 0x03E80028 | `RD_EN[0]`=0x0, `WR_EN[1]`=0x0, `CORE_EN[2]`=0x0, `ERROR_EN[3]`=0x1, `COMPL_EN[4]`=0x0, `TIMEOUT_EN[5]`=0x1, `THRESH_EN[6]`=0x0, `FREQ_SEL[11:8]`=0x0, `TIMEOUT_US[31:16]`=0x03E8 |  |
| 0x204 | `MON_LATENCY_THRESH` | rw | 0x00001000 | `VAL[31:0]`=0x00001000 |  |
| 0x208 | `MON_ROUTE` | rw | 0x00090000 | `PKT_MASK[15:0]`=0x0000, `ERR_SELECT[31:16]`=0x0009 |  |
| 0x20C | `MON_CORE_EV` | rw | 0x0008007F | `EV_EN[15:0]`=0x007F, `ACTIVE_THRESH[31:16]`=0x0008 |  |
| 0x210 | `MON_BASE_ADDR` | rw | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x214 | `MON_LIMIT_ADDR` | rw | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x218 | `MON_ERR_BASE_ADDR` | rw | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x21C | `MON_ERR_LIMIT_ADDR` | rw | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x220 | `MON_WATERMARK` | rw | 0x00030008 | `FLUSH[15:0]`=0x0008, `ERR_FLUSH[31:16]`=0x0003 |  |
| 0x224 | `MON_ERR_STATUS` | r | 0x00000000 | `REC_COUNT[15:0]`=0x0000, `DROPPED[31:16]`=0x0000 |  |
| 0x228 | `MON_RD_STATS` | r | 0x00000000 | `ERRORS[15:0]`=0x0000, `COMPLETIONS[31:16]`=0x0000 |  |
| 0x22C | `MON_WR_STATS` | r | 0x00000000 | `ERRORS[15:0]`=0x0000, `COMPLETIONS[31:16]`=0x0000 |  |
| 0x230 | `MON_CORE_STATS` | r | 0x00000000 | `ERRORS[15:0]`=0x0000 |  |
| 0x300 | `PERF_CTRL` | r | 0x00000000 | `snap[0]`=0x0 | Write-only pulse: snapshot and clear. |
| 0x304 | `PERF_INFO` | r | 0x00000000 | `built[0]`=0x0 | `built` = `PUMICE_PERF_CNT`. |
| 0x308 | `PERF_CYCLES_LO` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x30C | `PERF_CYCLES_HI` | r | 0x00000000 | `VAL[15:0]`=0x0000 |  |
| 0x310 | `PERF_CMD_RD` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x314 | `PERF_CMD_RDA` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x318 | `PERF_CMD_WR` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x31C | `PERF_CMD_WRA` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x320 | `PERF_CMD_ACT` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x324 | `PERF_CMD_PRE` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x328 | `PERF_ROW_HIT` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x32C | `PERF_ROW_EMPTY` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x330 | `PERF_ROW_CONFLICT` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x334 | `PERF_AR_STALL` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x338 | `PERF_RDQ_OCC_SUM_LO` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x33C | `PERF_RDQ_OCC_SUM_HI` | r | 0x00000000 | `VAL[15:0]`=0x0000 |  |
| 0x340 | `PERF_RDQ_OCC_MAX` | r | 0x00000000 | `VAL[15:0]`=0x0000 |  |
| 0x344 | `PERF_RD_LAT_SUM_LO` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0x348 | `PERF_RD_LAT_SUM_HI` | r | 0x00000000 | `VAL[15:0]`=0x0000 |  |
| 0x34C | `PERF_RD_LAT_CNT` | r | 0x00000000 | `VAL[31:0]`=0x00000000 |  |
| 0xFF0 | `ID` | r | 0xD2020001 | `version[7:0]`=0x01, `memtype[15:8]`=0x00, `n_phases[23:16]`=0x02, `module_id[31:24]`=0xD2 | Constant (RDL reset values, no hardware input). |
| 0xFF4 | `BUILD` | r | 0x00000000 | `VAL[31:0]`=0x00000000 | Constant 0. |

: pumice_csr register map (generated from `dv/tbclasses/pumice_regmap.py`, 2026-12-17)

## Groups

- **Control and status (0x000-0x00F).** `CTRL.init_force_restart` re-runs init;
  with a `RESTART_QUIESCE = 1` build, `CTRL.restart_quiesce_en` makes it quiesce
  first (§3.5). `STATUS.init_done` is the only driven status field.
- **Timing (0x010-0x01F, 0x054, 0x078).** Every timing is a count of `aclk`
  cycles and must be re-derived if the controller clock changes.
- **Mode registers (0x020-0x02C, 0x180-0x188).** DDR2 `MR0..MR3` and LPDDR2
  `LP_MR1..3_OP`, used at the next init.
- **Scheduler (0x068, 0x06C, 0x1AC, 0x1B0-0x1D4).** On the BANK_PICK core the
  live fields are `SCHED_POLICY.dual_issue` / `fast_rd_release` /
  `fast_rearm_span`, `SCHED_FAIR_CFG`, `SCHED_DIR_ADAPT` and
  `SCHED_DIR_STARVE`. `SCHED_BANK_CNT_RD0..3` / `WR0..3` report the records
  allocated per bank (one byte per bank).
- **Page policy (0x048, 0x070, 0x074).** §5.4.
- **Refresh (0x064 `refresh_burst`, 0x140, 0x144).** §3.4.
- **Statistics (0x080-0x09C, 0x148-0x17C, 0x18C, 0x190).** Free-running; clear
  only on `aresetn`. Read as a delta around a workload. `PAGE_STATS_HIT` counts
  every column command and is a lower bound on hits; `OBS_ROW_HIT0..7` is the
  sound per-bank row-hit count (pumice BUG-020, ISSUE-014).
- **Calibration (0x0A0-0x0F0).** §3.9.
- **Ocelus (0x200-0x230).** Present in every build and inert unless the top is
  built with `HAS_MON = 1`, which builds the monitors in `mc_ocelus_plane` and
  the `m_axil_mon_*` packet writer with `mon_irq_o`. The block matches
  granite's at the same addresses. Every source enable and both windows reset
  to 0; program both windows before enabling a source. Field detail is the
  generated map; the plane is common MAS chapter 11.
- **Performance counters (0x300-0x34C).** Present in every map; a build without
  `PUMICE_PERF_CNT = 1` reads every PERF_* register as 0 (`PERF_INFO.built = 0`).
  Writing `PERF_CTRL.snap` copies every live counter into the read-only
  shadows and clears the live counters in the same cycle, so the shadows hold
  one coherent window (a `_LO` / `_HI` pair cannot tear). Every counter
  saturates. Snap once to start a window, again to end it.
  `PERF_RD_LAT_SUM / PERF_RD_LAT_CNT` is the mean AR-to-first-R latency in
  cycles (Little's law).
- **Identification (0xFF0, 0xFF4).** `ID` reads the constant `0xD2020001`
  (`version` 1, `memtype` 0, `n_phases` 2, `module_id` 0xD2) whatever the
  build or the programmed memtype; `BUILD` reads 0.

## Holes and Retired Registers

Every register carries an explicit absolute offset, so removing one shifts
nothing. Holes in the current map: 0x00C, 0x03C, 0x044 (was
`PAGE_PRED_TUNING`), 0x0C0-0x0DC, 0x0F4-0x13C, 0x194-0x1A8, 0x1D8-0x1FC,
0x234-0x2FC and 0x350-0xFEC.

- `SCHED_TUNING` (0x040) and the refresh fields of `REFRESH_TUNING` (0x048)
  were retired 2026-09-09; the registers stay with their fields reserved.
- `PAGE_ADAPT_CFG` (0x078) was deleted 2026-09-27; 0x078 now holds
  `TIMINGS_RP_AP`. `PAGE_RBL_CFG` (0x07C) was retired 2026-09-26; 0x07C now
  holds `AGG` (MC-044).
- `ADDR_MAP_TUNING` (`scheme_or` / `synth_mask_obs`) was replaced by `ADDR_MAP`
  at 0x04C; no scheme selector exists.
- Twenty-seven `OBS_*` registers were removed on 2026-09-28 (pumice BUG-020):
  nothing drove them, so every one read zero. They were `OBS_REF_LATENCY[8]`
  (0x0C0-0x0DC), `OBS_TXN_QUEUE_DEPTH_{MAX,AVG}` (0x100-0x104),
  `OBS_REFRESH_PENDING_MAX` and `OBS_REFRESH_DEFER_HIST_0..3`
  (0x108-0x118), `OBS_PAGE_PRED_ACCURACY` (0x120), `OBS_AXI_{R,W}_LATENCY_*`
  (0x130-0x138) and `OBS_WORDS[9]` (0x1C0-0x1E0). 0x1C0-0x1D4 were later
  reallocated to `SCHED_BANK_CNT_WR0..3`, `SCHED_DIR_ADAPT` and
  `SCHED_DIR_STARVE`. `OBS_ROW_HIT0..7` at 0x080 was kept and is driven.
- The observation block is single-rank; the per-rank layout of earlier
  revisions is not in the RDL.
