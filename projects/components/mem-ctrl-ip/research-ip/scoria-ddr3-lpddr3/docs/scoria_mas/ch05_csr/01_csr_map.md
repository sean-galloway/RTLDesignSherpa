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

# CSR Map

**Source:** `research-ip/scoria-ddr3-lpddr3/rtl/macro/scoria_csr.rdl`, generated
through `bin/peakrdl_generate.py -o regs/generated` (RTL, documentation and the
Python regmap together). Host code reaches every register **by name** through
the generated regmap, never by offset: offsets move when the RDL does.

TASK-010 regenerated the map: it added pumice's and gabbro's mode and
telemetry registers, moved the timing, mode-register, init, ZQ and
write-leveling resets to the Genesys2 board point at 100 MHz (gabbro_csr's
values; `scoria_csr.rdl:18-25`), and turned CL / CWL into read-only decodes.
The generated register reference, `regs/generated/docs/scoria_csr.md`, is the
field-level authority; this page is the map and the facts that matter for
integration.

## The map

| Group | Registers | Offsets |
|-----------------|----------------------------------------------|------------------|
| control / status | `CTRL`, `STATUS`, `STATUS_HISTORY` | 0x000-0x008 |
| core timings | `TIMINGS_RC_RCD_RP_RAS`, `TIMINGS_RFC_REFI`, `TIMINGS_RRD_FAW_WTR_CCD`, `TIMINGS_CL_CWL_WR`, `TIMINGS_RTP_RTW` | 0x010-0x01C, 0x054 |
| mode registers | `MR0`-`MR3` | 0x020-0x02C |
| PASR / temperature | `PASR_BANK_MASK_RANK0`, `PASR_SEG_MASK_RANK0`, `TEMP_DERATE_RANK0` | 0x030-0x038 |
| tuning and map | `SCHED_TUNING` (all reserved, address kept), `REFRESH_TUNING`, `ADDR_MAP`, `INIT_TUNING` | 0x040-0x050 |
| init timing | `INIT_TIMING0`, `INIT_TIMING1`, `INIT_TIMING2` | 0x058, 0x05C, 0x0C0 |
| DFI / PHY | `DFI_PHASE`, `PHY_TIMING` | 0x060, 0x064 |
| scheduling and paging | `SCHED_POLICY`, `SCHED_WR_WM`, `PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG`, `TIMINGS_RP_AP` | 0x068-0x078 |
| per-bank observation | `OBS_ROW_HIT[0..7]` | 0x080-0x09C |
| ZQ | `ZQ_CFG`, `ZQ_INTERVAL`, `ZQ_STATUS`, `ZQ_OBS_INTERVAL` | 0x0C4-0x0CC, 0x0E8 |
| write leveling | `WRLVL_CFG`, `WRLVL_TIMING0..2`, `WRLVL_STATUS0..1` | 0x0D0-0x0E4 |
| refresh modes | `REF_CTRL`, `REF_TIMING_PB` | 0x140, 0x144 |
| statistics | `PAGE_STATS_HIT/MISS/EMPTY`, `SCHED_STATS_ACT/PRE`, `REF_STATS_REF`, `REF_STATS_REF_BUSY`, `REF_STATS_POSTPONE`, `REF_STATS_PULLIN` | 0x148-0x15C, 0x17C, 0x184, 0x188 |
| stall attribution | `STALL_BP`, `_REFRESH`, `_TURNAROUND`, `_TCCD`, `_ACTLIMIT`, `_BANKTIMER`, `_NOREQ`, `_ZQ` | 0x160-0x178, 0x180 |
| store statistics | `STORE_STATS_MERGE`, `STORE_STATS_RD_MERGE` | 0x18C, 0x190 |
| refresh status | `REF_STATUS` | 0x198 |
| per-bank CAM occupancy (TASK-013) | `SCHED_BANK_CNT_RD0..3`, `SCHED_BANK_CNT_WR0..3` | 0x1B0-0x1BC, 0x1C0-0x1CC |
| Ocelus | `MON_CTRL`, `MON_LATENCY_THRESH`, `MON_ROUTE`, `MON_CORE_EV`, `MON_BASE_ADDR`, `MON_LIMIT_ADDR`, `MON_ERR_BASE_ADDR`, `MON_ERR_LIMIT_ADDR`, `MON_WATERMARK`, `MON_ERR_STATUS`, `MON_RD_STATS`, `MON_WR_STATS`, `MON_CORE_STATS` | 0x200-0x230 |
| identity | `ID`, `BUILD` | 0xFF0, 0xFF4 |

: Table 5.1.1: scoria_csr register groups

## What TASK-010 changed

| Register or field | Offset | From | Change |
|-----------------------------------|----------------|----------|-------------------|
| `SCHED_POLICY.dual_issue` | 0x068 bit 12 | pumice | row-lane runtime enable; reset 0 |
| `SCHED_POLICY.fast_rd_release` | 0x068 bit 13 | pumice | fast read release; reset 1 |
| `DFI_PHASE.row_phase` | 0x060 [15:13] | pumice | phase for every non-column command of the row lane; reset 0 |
| `TIMINGS_RP_AP.tRP_AP_RD`, `.tRP_AP_WR` | 0x078 | pumice | auto-precharge tRP per column path (RDA, WRA), separate from the explicit-PRE tRP; reset 3, 3 |
| `PHY_TIMING.t_phy_wrdata` | 0x064 [25:24] | gabbro | DFI 3.1 `tphy_wrdata`, 0..3; reset 0 (the k7ddrphy host programs 1) |
| `PHY_TIMING.odt_static` | 0x064 bit 28 | gabbro | static ODT after init done; reset 1 |
| `TIMINGS_CL_CWL_WR.CL`, `.CWL`, `.bl_dec` | 0x01C [7:0], [15:8], [27:24] | gabbro | read-only decodes of the mode-register shadow; CL and CWL were writable fields nothing read |
| `TIMINGS_CL_CWL_WR.tRFCpb` | was 0x01C [31:24] | - | removed; the per-bank tRFC the controller consumes is `REF_TIMING_PB.trfc_pb` (`scoria_csr.rdl:200-204`) |
| `STORE_STATS_MERGE`, `STORE_STATS_RD_MERGE` | 0x18C, 0x190 | pumice | CAM-store write and read merge counters |
| `REF_STATUS` | 0x198 | gabbro | live refresh state: refreshes owed, drain remaining, pull-in credit, tREFI countdown |
| `MON_CTRL` ... `MON_CORE_STATS` | 0x200-0x230 | pumice / gabbro | Ocelus plane control, windows and statistics |
| timing, MR, init, ZQ, write-leveling resets | various | gabbro | the Genesys2 board point at 100 MHz (Table 5.1.3) |

: Table 5.1.2: Registers and fields the TASK-010 regeneration added or changed

`SCHED_DIR_RP` (gabbro 0x194) is the BANK_PICK read-priority control; scoria
does not carry it. scoria's FR-FCFS build fixes its direction register by the
`FR_RD_PRIO` parameter, and the BANK_PICK read-priority enable is a build
constant (`scoria_core.sv:1102`).

## Reset values: the Genesys2 board point

A reset-value init is correct on the Genesys2 board at 100 MHz. The sim
testbenches drive `scoria_core`'s ports directly and do not read these resets.

| Register | Field resets |
|------------------|----------------------------------------------------------|
| `TIMINGS_RC_RCD_RP_RAS` | tRC 6, tRCD 3, tRP 3, tRAS 5 |
| `TIMINGS_RFC_REFI` | tRFC 0x1B (27: 260 ns for a 4 Gb part), tREFI 0x270 (624: the 7.8 us count at 80 MHz, gabbro's value, refreshing early at 100 MHz where 780 is exact) |
| `TIMINGS_RRD_FAW_WTR_CCD` | tRRD 2, tFAW 6, tWTR 4, tCCD 1 |
| `TIMINGS_CL_CWL_WR` | tWR 5 (CL, CWL, bl_dec read-only) |
| `TIMINGS_RTP_RTW` | tRTP 2, tRTW 8 |
| `TIMINGS_RP_AP` | tRP_AP_RD 3, tRP_AP_WR 3 |
| `MR0`..`MR3` | 0x0420 (BL8, CL 6, WR 5), 0x0006 (RZQ/6 drive, RTT_nom RZQ/4), 0x0200 (CWL 5), 0x0000 |
| `INIT_TIMING0` | t_init_wait 0xC350, t_dll_wait 0x80 |
| `INIT_TIMING1` | t_mrd_wait 4, t_rp_wait 8, t_rfc_wait 0x10 |
| `INIT_TIMING2` | t_xpr_wait 0x1C, t_zqinit_wait 0x80 |
| `ZQ_CFG`, `ZQ_INTERVAL` | zq_enable 0, placement 0, overdue_max 0, t_zqcs 0x10; zq_interval 0 |
| `WRLVL_TIMING0..2` | t_wldqsen 7, t_wlmrd 0xB, t_wlmrd_max 0x1000, t_wlo 2, t_wloe 1 |
| `DFI_PHASE` | rd_phase 0, wr_phase 0, gear_ratio 2, bl 8, row_phase 0 |
| `PHY_TIMING` | t_phy_wrlat 1, t_rddata_en 6, memtype 0 (DDR3), refresh_burst 1, t_phy_wrdata 0, odt_static 1 |
| `SCHED_POLICY` | all pick knobs 0, dual_issue 0, fast_rd_release 1, age_thresh 0 |
| `SCHED_WR_WM` | wr_high_wm 2, wr_low_wm 1, wr_batch_max 0x10 |
| `PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG` | policy_mode 3, tr_init 2 |
| `ADDR_MAP` | bank_lsb 0xA, hash_en 0, hash_seed 0 |
| `REF_CTRL`, `REF_TIMING_PB` | mode 0, limits 0, elastic_en 0, tcr_en 0, trefi_derate 0, pullin_idle_streak 0x10, postpone_demand_streak 1; trefi_pb 0, trfc_pb 0 |
| `ID` | version 1, memtype 0, n_phases 4, module_id 0xD4 (scoria's own since TASK-012; pumice / granite 0xD2, gabbro 0xD3) |

: Table 5.1.3: scoria_csr reset values (regs/generated/docs/scoria_csr.md)

## Fields with no hardware behind them

`scoria_top` reads `CTRL` only for `init_force_restart` and drives `STATUS`
only for `init_done` (`scoria_top.sv:278`, `:530`). The following fields are
in the map but nothing reads or drives them:

- writable, never read: `CTRL.init_start` (init starts on its own when the PHY
  raises `dfi_init_complete`), `CTRL.pwr_req_low_power`, `pwr_req_dpd`,
  `pwr_req_active`, `pwr_req_self_refresh`, `CTRL.soft_reset`,
  `PASR_BANK_MASK_RANK0`, `PASR_SEG_MASK_RANK0`, `INIT_TUNING.zq_retries`,
  `INIT_TUNING.init_timeout_ms`;
- read-only, always 0: `STATUS.init_error`, `power_state`, `pasr_active`,
  `init_step_dbg`, `version_match`, `STATUS_HISTORY`,
  `TEMP_DERATE_RANK0.temp_class`.

`ID` is a constant, not a build strap: `n_phases` reads 4 and `memtype` 0 in
every build, including the sim default `DFI_RATE = 2` (`scoria_csr.rdl:1157`).

Three traps carried from pumice and gabbro: `PAGE_TIMEOUT_CFG.tr_init = 0`
disables the idle timeout entirely (it is not a "use the default" value);
`ZQ_CFG.placement = 1` is inert until memory-controllers BUG-008 is fixed
(Chapter 2.5); and `REF_CTRL.mode = 2` (REFpb) takes effect only on LPDDR3
(`scoria_core.sv:528`), which `REF_CTRL.perbank_supported` reports.

## Fields the DDR3 modes will need

All **Planned (MC-0xx)**. Names only; no offsets are assigned before the RDL
change, and the HAS and this book will take them from the generated map.

| Mode | Fields | Reset |
|----------------|-------------------------------------------------|--------------|
| MC-037 BC4 on the fly | `BC4_OTF_EN`, qualified by `MR0.BL == 01`; BC4 column counters | 0 (off) |
| MC-038 elastic refresh drain | `ref_soon_thresh`, `ref_soon_drain_en`; reads-delayed-by-refresh counter, `ref_soon` cycle counter | 0 (off) |
| MC-039 row-close predictor | `policy_mode = 5` (predict), `close_thresh`, `pred_out`; predicted close / open / mispredict counters | mode unchanged |
| MC-040 rowhammer guard | `RH_CTRL.mode`, `.para_p`, `.threshold`, table reset period; neighbour refresh and slot-hold counters | 0 (off) |

: Table 5.1.4: Proposed CSR fields for the DDR3 modes

## Frequency rule

Every timing field is a count of `aclk` cycles, correct only at the clock it
was derived for (100 MHz at the board point). A clock change invalidates the
whole set; software re-derives and reprograms it before traffic resumes.
Stale values present as data corruption, not as errors. Init-consumed fields
(`INIT_TIMING*`, `MR0`-`MR3`) take effect only when `CTRL.init_force_restart`
replays the init chain, which is safe only from an idle, precharged controller
(Chapter 2.16).
