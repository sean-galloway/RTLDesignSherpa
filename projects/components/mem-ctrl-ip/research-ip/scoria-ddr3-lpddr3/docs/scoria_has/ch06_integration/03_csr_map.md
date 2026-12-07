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

The register map is generated from `rtl/macro/scoria_csr.rdl` through
`bin/peakrdl_generate.py` into `regs/generated/` (RTL, Markdown reference and
the Python regmap `scoria_csr_regmap.py`). The generated reference is the
field-level authority; this chapter is the register-level map. Host code
addresses registers **by name** through the regmap, never by offset.

> **Warning:** every timing CSR is a count of `aclk` cycles, correct only at
> the controller clock it was derived for. Change the clock and the whole set
> (the JEDEC timings, the init and ZQ waits, the write-leveling windows) must
> be re-derived and reprogrammed before traffic resumes. Stale values present
> as data corruption, not errors.

## The register map

Taken from the regenerated `regs/generated/docs/scoria_csr.md` (TASK-010
working tree, 2026-12-05): 84 registers counting `OBS_ROW_HIT` as eight, in a
4 KB map.

| Offset | Register | Purpose |
|-------------|--------------------------|-------------------------------|
| `0x000` | `CTRL` | Control Register |
| `0x004` | `STATUS` | Status Register |
| `0x008` | `STATUS_HISTORY` | Status History |
| `0x010` | `TIMINGS_RC_RCD_RP_RAS` | Timings: tRC / tRCD / tRP / tRAS |
| `0x014` | `TIMINGS_RFC_REFI` | Timings: tRFC / tREFI |
| `0x018` | `TIMINGS_RRD_FAW_WTR_CCD` | Timings: tRRD / tFAW / tWTR / tCCD |
| `0x01C` | `TIMINGS_CL_CWL_WR` | Timings: CL / CWL / tWR |
| `0x020` | `MR0` | Mode Register 0 |
| `0x024` | `MR1` | Mode Register 1 |
| `0x028` | `MR2` | Mode Register 2 |
| `0x02C` | `MR3` | Mode Register 3 |
| `0x030` | `PASR_BANK_MASK_RANK0` | PASR Bank Mask Rank 0 |
| `0x034` | `PASR_SEG_MASK_RANK0` | PASR Segment Mask Rank 0 |
| `0x038` | `TEMP_DERATE_RANK0` | Temperature Derate Rank 0 |
| `0x040` | `SCHED_TUNING` | Scheduler Tuning |
| `0x048` | `REFRESH_TUNING` | Refresh Tuning |
| `0x04C` | `ADDR_MAP` | Address Map |
| `0x050` | `INIT_TUNING` | Init Tuning |
| `0x054` | `TIMINGS_RTP_RTW` | Timings: tRTP / tRTW |
| `0x058` | `INIT_TIMING0` | Init Timing 0: tINIT / tDLLK |
| `0x05C` | `INIT_TIMING1` | Init Timing 1: tMRD / tRP / tRFC (init) |
| `0x060` | `DFI_PHASE` | DFI Command Phase Placement |
| `0x064` | `PHY_TIMING` | PHY / DFI data timing + memory config |
| `0x068` | `SCHED_POLICY` | Scheduler Policy |
| `0x06C` | `SCHED_WR_WM` | Scheduler Write Watermarks |
| `0x070` | `PAGE_POLICY_CFG` | Page Policy Config |
| `0x074` | `PAGE_TIMEOUT_CFG` | Page Timeout Config |
| `0x078` | `TIMINGS_RP_AP` | Timings: auto-precharge tRP per path |
| `0x080` | `OBS_ROW_HIT[8]` | Per-bank row-hit counters, one per bank |
| `0x0C0` | `INIT_TIMING2` | Init Timings 2 (DDR3) |
| `0x0C4` | `ZQ_CFG` | ZQ Calibration Config |
| `0x0C8` | `ZQ_INTERVAL` | ZQ Calibration Interval |
| `0x0CC` | `ZQ_STATUS` | ZQ Calibration Status |
| `0x0D0` | `WRLVL_CFG` | Write Leveling Config |
| `0x0D4` | `WRLVL_TIMING0` | Write Leveling Timings 0 |
| `0x0D8` | `WRLVL_TIMING1` | Write Leveling Timings 1 |
| `0x0DC` | `WRLVL_TIMING2` | Write Leveling Timings 2 |
| `0x0E0` | `WRLVL_STATUS0` | Write Leveling Status |
| `0x0E4` | `WRLVL_STATUS1` | Write Leveling Status 1 |
| `0x0E8` | `ZQ_OBS_INTERVAL` | ZQ Calibration Interval Observation |
| `0x140` | `REF_CTRL` | Refresh Mode Control |
| `0x144` | `REF_TIMING_PB` | Per-Bank Refresh Timing |
| `0x148` | `PAGE_STATS_HIT` | Page Stats: Column Ops (misnamed 'Hits') |
| `0x14C` | `PAGE_STATS_MISS` | Page Stats: Misses |
| `0x150` | `PAGE_STATS_EMPTY` | Page Stats: Empties |
| `0x154` | `SCHED_STATS_ACT` | Sched Stats: Activates |
| `0x158` | `SCHED_STATS_PRE` | Sched Stats: Precharges |
| `0x15C` | `REF_STATS_REF` | Refresh Stats: Refreshes |
| `0x160` | `STALL_BP` | Stall: DFI backpressure |
| `0x164` | `STALL_REFRESH` | Stall: refresh |
| `0x168` | `STALL_TURNAROUND` | Stall: bus turnaround |
| `0x16C` | `STALL_TCCD` | Stall: column spacing |
| `0x170` | `STALL_ACTLIMIT` | Stall: activate rate limit |
| `0x174` | `STALL_BANKTIMER` | Stall: per-bank timer |
| `0x178` | `STALL_NOREQ` | Stall: nothing pending |
| `0x17C` | `REF_STATS_REF_BUSY` | Refresh Stats: Refreshes with demand |
| `0x180` | `STALL_ZQ` | Stall: ZQ calibration |
| `0x184` | `REF_STATS_POSTPONE` | Refresh Stats: Postpone Events |
| `0x188` | `REF_STATS_PULLIN` | Refresh Stats: Pull-In Events |
| `0x18C` | `STORE_STATS_MERGE` | Store Stats: Write Merges |
| `0x190` | `STORE_STATS_RD_MERGE` | Store Stats: Read Merges |
| `0x198` | `REF_STATUS` | Refresh Status |
| `0x1B0` | `SCHED_BANK_CNT_RD0` | Read CAM entries, banks 0..3 (8-bit lane per bank) |
| `0x1B4` | `SCHED_BANK_CNT_RD1` | Read CAM entries, banks 4..7 (8-bit lane per bank) |
| `0x1B8` | `SCHED_BANK_CNT_RD2` | Read CAM entries, banks 8..11 (8-bit lane per bank) |
| `0x1BC` | `SCHED_BANK_CNT_RD3` | Read CAM entries, banks 12..15 (8-bit lane per bank) |
| `0x1C0` | `SCHED_BANK_CNT_WR0` | Write CAM entries, banks 0..3 (8-bit lane per bank) |
| `0x1C4` | `SCHED_BANK_CNT_WR1` | Write CAM entries, banks 4..7 (8-bit lane per bank) |
| `0x1C8` | `SCHED_BANK_CNT_WR2` | Write CAM entries, banks 8..11 (8-bit lane per bank) |
| `0x1CC` | `SCHED_BANK_CNT_WR3` | Write CAM entries, banks 12..15 (8-bit lane per bank) |
| `0x200` | `MON_CTRL` | Ocelus: Control |
| `0x204` | `MON_LATENCY_THRESH` | Ocelus: Latency Threshold |
| `0x208` | `MON_ROUTE` | Ocelus: Packet Routing |
| `0x20C` | `MON_CORE_EV` | Ocelus: Internal Events |
| `0x210` | `MON_BASE_ADDR` | Ocelus: Trace Window Base |
| `0x214` | `MON_LIMIT_ADDR` | Ocelus: Trace Window Limit |
| `0x218` | `MON_ERR_BASE_ADDR` | Ocelus: Error Window Base |
| `0x21C` | `MON_ERR_LIMIT_ADDR` | Ocelus: Error Window Limit |
| `0x220` | `MON_WATERMARK` | Ocelus: Flush Watermarks |
| `0x224` | `MON_ERR_STATUS` | Ocelus: Error Records |
| `0x228` | `MON_RD_STATS` | Ocelus: Read Monitor Stats |
| `0x22C` | `MON_WR_STATS` | Ocelus: Write Monitor Stats |
| `0x230` | `MON_CORE_STATS` | Ocelus: Internal Event Stats |
| `0xFF0` | `ID` | Module ID |
| `0xFF4` | `BUILD` | Build Hash |

: scoria_csr registers

`OBS_ROW_HIT` is a register array, eight 32-bit counters from `0x080`.
`STALL_ZQ`, `REF_STATS_POSTPONE` and `REF_STATS_PULLIN` at `0x180` .. `0x188`
are scoria's; pumice uses the same offsets for its LPDDR2 `LP_MR*_OP`
registers, which scoria does not have, so the two maps differ there by design.

`SCHED_BANK_CNT_RD0..3` and `SCHED_BANK_CNT_WR0..3` (`0x1B0` .. `0x1CC`, scoria
TASK-013) are read-only debug status from the head-record CAM store: the number
of allocated entries of each bank in the read and the write CAM, 0 to
`NUM_ENTRIES`, one 8-bit lane per bank, four banks per register (bank `4k+i`
in bits `[8i+7:8i]` of register `k`). A write counts from AW admission, data
pending included, until its eviction after the drain; a read from insert to
issue. The counts are flopped in the store on `aclk`, the CSR block's clock, so
there is no crossing; they are status, timed, and never in the false-path set.
Lanes of banks at or above the built `NUM_BANKS` read 0 (banks 8 .. 15 on the
Genesys2 build).

## What the TASK-010 regeneration changed

| Change | Registers / fields | Source |
|--------------------------------------|--------------------------------------------------|--------------|
| added | `TIMINGS_RP_AP` (`0x078`, `tRP_AP_RD` / `tRP_AP_WR`), `SCHED_POLICY.dual_issue` / `fast_rd_release`, `DFI_PHASE.row_phase` | pumice |
| added | `PHY_TIMING.t_phy_wrdata` / `odt_static`, `REF_STATUS` (`0x198`), `STORE_STATS_MERGE` / `STORE_STATS_RD_MERGE` (`0x18C` / `0x190`), the Ocelus block `MON_CTRL` .. `MON_CORE_STATS` (`0x200` .. `0x230`) | gabbro |
| made read-only | `TIMINGS_CL_CWL_WR.CL`, `CWL` and the new `bl_dec`: decoded from the mode-register shadow after init, no longer writable fields nothing read (`scoria_csr.rdl:200-213`) | gabbro |
| removed | `TIMINGS_CL_CWL_WR.tRFCpb`; the LPDDR3 per-bank tRFC is `REF_TIMING_PB.trfc_pb` | |
| resets moved | the JEDEC timing, MR, init, ZQ and write-leveling resets are the Genesys 2 point at 100 MHz, gabbro_csr's values (`scoria_csr.rdl:18-21`) | gabbro |
| identity | `ID.module_id` `0xD4` (scoria's own since TASK-012), `ID.n_phases` 4, `ID.version` 1 | |

: What the TASK-010 regeneration changed

Gabbro's `SCHED_DIR_RP` (BANK_PICK read-priority thresholds at runtime) was
not added: scoria's BANK_PICK direction knobs are build parameters, off by
default (Chapter 5.2).

**Fields carried but not wired.** `scoria_top` connects neither
`CTRL.init_start`, `CTRL.soft_reset` and the `CTRL.pwr_req_*` bits, nor the
`PASR_*`, `TEMP_DERATE_RANK0`, `INIT_TUNING` and `STATUS_HISTORY` registers,
nor `STATUS.init_error`, `power_state`, `pasr_active`, `init_step_dbg` and
`version_match`; `SCHED_TUNING` is all reserved. Writes to them do nothing and
the read-only ones read 0. Init starts when the PHY raises
`dfi_init_complete` (`scoria_top.sv:21-22`), and `STATUS.init_done` is the
only live status bit (`scoria_top.sv:278`).

## Registers the four modes add (Planned, MC-037 .. MC-040)

The fields are listed in Chapter 5.3. No offsets are assigned; each mode's RDL
change lands with its RTL, regenerated through the same wrapper, and the
generated maps are diffed to prove no existing register moved (the rule pumice
followed when it retired `PAGE_ADAPT_CFG`: 81 to 80 registers, zero moved).

## Reset values that matter

| Field | Reset | Why |
|--------------------------|-------------|----------------------------------------------------|
| `TIMINGS_RC_RCD_RP_RAS` | tRC 6, tRCD 3, tRP 3, tRAS 5 | the Genesys 2 point in 10 ns cycles |
| `TIMINGS_RFC_REFI` | tRFC 27, tREFI 624 | 270 ns and 6.24 us at 100 MHz |
| `TIMINGS_RRD_FAW_WTR_CCD` | tRRD 2, tFAW 6, tWTR 4, tCCD 1 | tCCD 4 nCK is one controller cycle at 1:4 |
| `TIMINGS_CL_CWL_WR.tWR`, `TIMINGS_RTP_RTW` | tWR 5; tRTP 2, tRTW 8 | `tRTW` is floored at the PHY read window in `scoria_top` (`scoria_top.sv:374-388`) |
| `TIMINGS_RP_AP` | 3 / 3 | the shared tRP |
| `MR0` .. `MR3` | `0x0420`, `0x0006`, `0x0200`, 0 | BL8 fixed, CL 6, WR 5; RZQ/6 drive, RTT_NOM RZQ/4; CWL 5 |
| `PHY_TIMING` | `t_phy_wrlat` 1, `t_rddata_en` 6, `t_phy_wrdata` 0, `odt_static` 1, `memtype` 0 | the k7ddrphy board tuple's starting point; static ODT on |
| `DFI_PHASE` | `gear_ratio` 2 (1:4), `bl` 8, all phases 0 | the board gear; `row_phase` must be moved off the column phases before `dual_issue` takes effect |
| `ID` | `module_id` `0xD4`, `n_phases` 4, `version` 1 | identity |
| `PAGE_POLICY_CFG.policy_mode` | 3 | fixed open, the measured default |
| `PAGE_TIMEOUT_CFG.tr_init` | 2 | pumice's is now 0; Chapter 5.3 |
| `SCHED_POLICY` | `dual_issue` 0, `fast_rd_release` 1 | as pumice |
| `REF_CTRL` mode fields | 0 | every TASK-001 mode off: baseline behaviour |
| `ZQ_CFG` | `zq_enable` 0, `placement` 0, `t_zqcs` 16; `ZQ_INTERVAL` 0 | periodic ZQCS off until software enables it |
| `WRLVL_TIMING1.t_wlmrd_max` | 4096 | scoria's leveling timeout; 0 disables it |
| `MR0` value bits [1:0] (BL) | must be `00` | on-the-fly would chop every burst (Chapter 3.7); the reset value is BL8 |

: Reset values that matter
