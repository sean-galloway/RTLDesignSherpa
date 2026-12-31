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

# The CSR Map: `andesite_csr`

andesite's registers are one PeakRDL block, `andesite_csr`, generated from
`research-ip/andesite-ddr4-lpddr4/regs/andesite_csr.rdl` and instantiated as
`u_csr` in `andesite_top` (`andesite_top.sv:324-341`). The block is on
`aclk`; the register port is `s_cpuif_*`, a 12-bit address and 32-bit data
(`CSR_ADDR_W` 12, `andesite_top.sv:87`, `:94`). `andesite_core` has no
registers of its own: `andesite_top` drives every configuration port of the
core from this block by field name (`andesite_top.sv:417-615`) and returns
status into it (`:248-322`). Until 2026-12-29 andesite had no register block
and this chapter said so.

The map has 99 register instances (the sixteen `OBS_ROW_HIT` counters counted
individually), 85 entries in Table 8.1, and 199 fields not counting reserved
fields. Every offset, bit range, access and reset in this chapter was
generated from the map of 2026-12-29
(`regs/generated/andesite_csr_regmap.py`, the generated documentation is
`regs/generated/docs/andesite_csr.md`). A host should use the generated
register map by name: offsets are assigned in the `.rdl`.

### Figure 8.1: andesite_csr: the register groups and the block each group feeds or reads

![andesite_csr: the register groups and the block each group feeds or reads](../assets/graphviz/85_andesite_csr.png)

**Source:** [85_andesite_csr.dot](../assets/graphviz/85_andesite_csr.dot)

Figure 8.1 groups the registers by the block they feed. Configuration fields
leave the block as sideband levels; status fields and counters return the
same way.

## The addressing rule

The Micro Architect's rule (2026-12-28, MC-063; `andesite_csr.rdl:12-21`): an
offset means the same register in every controller's map. A register andesite
shares with another controller sits at that controller's offset with that
controller's layout (scoria's, where the concept is the same on DDR3 and
DDR4); an offset another map uses for a register andesite does not build
stays empty (a hole). The scheduler registers are the shared types of
`common-ip/regs/mc_sched_csr.rdl`, at the shared offsets, with andesite's
settings file as resets. The shared block is described in
[The scheduler register block](../../shared_mas/ch_sched_registers/01_sched_registers.md).

## Registers

| Register | Address | Purpose |
|---|---|---|
| `CTRL` | `0x000` | Control Register |
| `STATUS` | `0x004` | Status Register |
| `TIMINGS_RC_RCD_RP_RAS` | `0x010` | Timings: tRC / tRCD / tRP / tRAS |
| `TIMINGS_RFC_REFI` | `0x014` | Timings: tRFC / tREFI |
| `TIMINGS_RRD_FAW_WTR_CCD` | `0x018` | Timings: tRRD / tFAW / tWTR / tCCD |
| `TIMINGS_CL_CWL_WR` | `0x01C` | Timings: tWR |
| `MR0` | `0x020` | Mode Register 0 |
| `MR1` | `0x024` | Mode Register 1 |
| `MR2` | `0x028` | Mode Register 2 |
| `MR3` | `0x02C` | Mode Register 3 |
| `REFRESH_TUNING` | `0x048` | Refresh Tuning |
| `ADDR_MAP` | `0x04C` | Address Map |
| `TIMINGS_RTP_RTW` | `0x054` | Timings: tRTP / tRTW |
| `INIT_TIMING0` | `0x058` | Init Timing 0: tINIT / tDLLK |
| `INIT_TIMING1` | `0x05C` | Init Timing 1: tMRD / tRFC (init); [15:8] a hole |
| `DFI_PHASE` | `0x060` | DFI Command Phase Placement |
| `PHY_TIMING` | `0x064` | PHY / DFI data timing + memory config |
| `SCHED_POLICY` | `0x068` | Scheduler Policy |
| `SCHED_WR_WM` | `0x06C` | Scheduler Write Watermarks |
| `PAGE_POLICY_CFG` | `0x070` | Page Policy Config |
| `PAGE_TIMEOUT_CFG` | `0x074` | Page Timeout Config |
| `TIMINGS_RP_AP` | `0x078` | Timings: auto-precharge tRP per column path |
| `OBS_ROW_HIT[8]` | `0x080` to `0x09C` | Per-bank row hits, flat banks 0 to 7; one 32-bit read-only counter per bank (regmap names `OBS_ROW_HIT0_ROW_HIT` .. `OBS_ROW_HIT7_ROW_HIT`) |
| `INIT_TIMING2` | `0x0C0` | Init Timings 2 |
| `ZQ_CFG` | `0x0C4` | ZQ Calibration Config |
| `ZQ_INTERVAL` | `0x0C8` | ZQ Calibration Interval |
| `ZQ_STATUS` | `0x0CC` | ZQ Calibration Status |
| `WRLVL_CFG` | `0x0D0` | Write Leveling Config |
| `WRLVL_TIMING0` | `0x0D4` | Write Leveling Timings 0 |
| `WRLVL_TIMING1` | `0x0D8` | Write Leveling Timings 1 |
| `WRLVL_TIMING2` | `0x0DC` | Write Leveling Timings 2 |
| `WRLVL_STATUS0` | `0x0F4` | Write Leveling Status |
| `WRLVL_STATUS1` | `0x0F8` | Write Leveling Status 1 |
| `ZQ_OBS_INTERVAL` | `0x0FC` | ZQ Calibration Interval Observation |
| `OBS_ROW_HIT_HI[8]` | `0x100` to `0x11C` | Per-bank row hits, flat banks 8 to 15; one 32-bit read-only counter per bank (regmap names `OBS_ROW_HIT_HI0_ROW_HIT` .. `OBS_ROW_HIT_HI7_ROW_HIT`) |
| `REF_CTRL` | `0x140` | Refresh Mode Control |
| `REF_TIMING_PB` | `0x144` | Per-Bank Refresh Timing |
| `PAGE_STATS_HIT` | `0x148` | Page Stats: Column Ops (misnamed 'Hits') |
| `PAGE_STATS_MISS` | `0x14C` | Page Stats: Misses |
| `PAGE_STATS_EMPTY` | `0x150` | Page Stats: Empties |
| `SCHED_STATS_ACT` | `0x154` | Sched Stats: Activates |
| `SCHED_STATS_PRE` | `0x158` | Sched Stats: Precharges |
| `REF_STATS_REF` | `0x15C` | Refresh Stats: Refreshes |
| `STALL_BP` | `0x160` | Stall: DFI backpressure |
| `STALL_REFRESH` | `0x164` | Stall: refresh |
| `STALL_TURNAROUND` | `0x168` | Stall: bus turnaround |
| `STALL_TCCD` | `0x16C` | Stall: column spacing |
| `STALL_ACTLIMIT` | `0x170` | Stall: activate rate limit |
| `STALL_BANKTIMER` | `0x174` | Stall: per-bank timer |
| `STALL_NOREQ` | `0x178` | Stall: nothing pending |
| `REF_STATS_REF_BUSY` | `0x17C` | Refresh Stats: Refreshes with demand |
| `SCHED_DIR_RP` | `0x194` | Scheduler Read-Priority Direction Register |
| `SCHED_KNOBS` | `0x1A0` | Scheduler Knobs |
| `SCHED_FR_DIR` | `0x1A4` | Scheduler FR-FCFS Direction |
| `SCHED_FAIR_CFG` | `0x1AC` | Scheduler Fairness (MC-037) |
| `SCHED_DIR_ADAPT` | `0x1D0` | Scheduler: Adaptive Direction Switch |
| `SCHED_DIR_STARVE` | `0x1D4` | Scheduler: Adaptive Direction Starvation Bound |
| `REF_STATS_POSTPONE` | `0x1D8` | Refresh Stats: Postpone Events |
| `REF_STATS_PULLIN` | `0x1DC` | Refresh Stats: Pull-In Events |
| `STALL_ZQ` | `0x1E0` | Stall: ZQ calibration |
| `MR4` | `0x240` | Mode Register 4 |
| `MR5` | `0x244` | Mode Register 5 |
| `MR6` | `0x248` | Mode Register 6 |
| `TIMINGS_BG_LS` | `0x24C` | Timings: DDR4 bank-group L / S |
| `REF_FGR_CFG` | `0x250` | Fine-Granularity Refresh Config |
| `TIMINGS_RFC_FGR` | `0x254` | Timings: tRFC 2x / 4x |
| `INIT_TIMING3` | `0x258` | Init Timing 3: DDR4 CKE / tMOD |
| `ZQ_LP4_CFG` | `0x25C` | ZQ Calibration: LPDDR4 MPC |
| `RDLVL_CFG` | `0x260` | Read Leveling Config |
| `RDLVL_MR3` | `0x264` | Read Leveling MR3 Images |
| `RDLVL_TIMING0` | `0x268` | Read Leveling Timings 0 |
| `RDLVL_TIMING1` | `0x26C` | Read Leveling Timings 1 |
| `RDLVL_TIMING2` | `0x270` | Read Leveling Timings 2 |
| `RDLVL_STATUS0` | `0x274` | Read Leveling Status 0 |
| `RDLVL_STATUS1` | `0x278` | Read Leveling Status 1 |
| `CATRN_CFG` | `0x280` | CA / WDQ Training Config |
| `CATRN_MPC_CA` | `0x284` | CA Training MPC Images |
| `CATRN_MPC_WDQ` | `0x288` | WDQ Calibration MPC Images |
| `CATRN_TIMING0` | `0x28C` | CA / WDQ Training Timings 0 |
| `CATRN_TIMING1` | `0x290` | CA / WDQ Training Timings 1 |
| `CATRN_STATUS0` | `0x294` | CA / WDQ Training Status 0 |
| `CATRN_STATUS1` | `0x298` | CA / WDQ Training Status 1 |
| `MR_DECODE` | `0x2A0` | Mode-Register Policy Decode |
| `ID` | `0xFF0` | Module ID |
| `BUILD` | `0xFF4` | Build Hash |

: Table 8.1: andesite_csr registers (offsets from `andesite_csr_regmap.py`)

## Differences from scoria's map

The `.rdl` header lists them (`andesite_csr.rdl:22-47`); the list below was
also computed by name from the two generated regmaps.

**Holes: registers scoria has and andesite does not** (computed by name from the two generated regmaps) (andesite builds no such
feature, so nothing would drive or read the register):

| Offsets | scoria registers | Why a hole |
|---|---|---|
| `0x008` | `STATUS_HISTORY` | not built |
| `0x030` to `0x038` | `PASR_BANK_MASK_RANK0`, `PASR_SEG_MASK_RANK0`, `TEMP_DERATE_RANK0` | no power-state FSM, no PASR |
| `0x040` | `SCHED_TUNING` | not built |
| `0x050` | `INIT_TUNING` | not built |
| `0x18C`, `0x190` | `STORE_STATS_MERGE`, `STORE_STATS_RD_MERGE` | `mc_store_cam` is built without merge |
| `0x198` | `REF_STATUS` | `andesite_scheduler_plane` does not export the refresh control's live state |
| `0x1B0` to `0x1CC` | `SCHED_BANK_CNT_RD0..3`, `SCHED_BANK_CNT_WR0..3` | the store is built with `BANK_CNT` 0 |
| `0x200` to `0x230` | the Ocelus block `MON_*` (12 registers) | `andesite_core` builds no `mc_ocelus_plane` |

: Table 8.2: Offsets that are holes in andesite's map

The `.rdl` header names three more ranges that other controllers' maps use and andesite leaves empty: the LPDDR2 calibration block `0x0A0` to `0x0F0`, `LP_MR1_OP` to `LP_MR3_OP` at `0x180` to `0x188`, and the performance counters `PERF_*` at `0x300` to `0x384` (`andesite_csr.rdl:22-31`). None of them is in scoria's regmap. The `.rdl` range for the LPDDR2 block is loose: the generated map has the `WRLVL_*` registers at `0x0D0` to `0x0F8`, inside it.

**Fields that are holes inside shared registers:** `CTRL.init_start`,
`pwr_req_*`, `soft_reset`, `restart_quiesce_en`; `STATUS.power_state`,
`pasr_active`, `init_step_dbg`, `version_match`;
`TIMINGS_CL_CWL_WR.CL`, `CWL`, `bl_dec` (the DDR4 mode register exports no
CL / CWL decode; only `tWR` remains); `DFI_PHASE.row_phase` (no row lane,
MC-066); `INIT_TIMING1.t_rp_wait` (reserved, `RSVD_15_8`: tINIT3 is
2 x `INIT_TIMING0.t_init_wait`, BUG-032); `PHY_TIMING.t_phy_wrdata` (the DFI 4.0
plane has no write-data offset); `INIT_TIMING2.t_xpr_wait` (the DDR4 sequencer's CKE wait is
`INIT_TIMING3.t_cke_wait`); `WRLVL_STATUS1.mr_wr`;
`SCHED_FAIR_CFG.bc4_otf` (DDR3 only).

**Additions: the DDR4 / LPDDR4 block at `0x240` to `0x2A0`**, an address
range no other controller's map uses: `MR4`, `MR5`, `MR6`
(`0x240`-`0x248`), `TIMINGS_BG_LS` (tCCD_L, tCCD_S, tRRD_L, tRRD_S),
`REF_FGR_CFG`, `TIMINGS_RFC_FGR`, `INIT_TIMING3`, `ZQ_LP4_CFG`,
`RDLVL_CFG` to `RDLVL_STATUS1` (`0x260`-`0x278`), `CATRN_CFG` to
`CATRN_STATUS1` (`0x280`-`0x298`) and `MR_DECODE` (`0x2A0`). One more
addition outside that block: `OBS_ROW_HIT_HI[8]` at `0x100`, banks 8 to 15,
because the flat bank index has 16 banks (BUG-026).

**Different reset values** (the same offset and layout as scoria; andesite's
resets are the DDR4-1600 design point of
`dv/tbclasses/andesite_dram_configs.py`, 200 MHz controller clock, 5.0 ns per
cycle, `DFI_RATE` 2, BL8):

| Register.field | scoria | andesite |
|---|---|---|
| `ID.module_id` | 0xD4 | 0xD5 |
| `ID.n_phases` | 0x04 | 0x02 |
| `TIMINGS_RC_RCD_RP_RAS` tRC, tRAS | 6, 5 | 10, 7 |
| `TIMINGS_RFC_REFI` tRFC, tREFI | 27, 624 | 52, 1560 |
| `TIMINGS_RRD_FAW_WTR_CCD` tRRD, tWTR | 2, 4 | 1, 1 |
| `TIMINGS_CL_CWL_WR.tWR` | 5 | 3 |
| `MR0`, `MR1`, `MR2` | 0x0420, 0x0006, 0x0200 | 0x0210, 0x0001, 0x0000 |
| `INIT_TIMING0.t_dll_wait` | 0x0080 | 0x0096 |
| `INIT_TIMING1` (whole register) | 0x00100804 | 0x00100004 (`t_rp_wait` is a hole; `regs/generated/docs/andesite_csr.md`) |
| `INIT_TIMING2.t_zqinit_wait` | 0x0080 | 0x0100 |
| `ZQ_CFG.t_zqcs` | 0x0010 | 0x0020 |
| `PHY_TIMING.t_phy_wrlat`, `t_rddata_en` | 1, 6 | 0, 0 |
| `SCHED_POLICY.dual_issue` | 1 | 0 (the row lane is not built) |

: Table 8.3: Reset values that differ from scoria's

`PHY_TIMING.t_phy_wrlat` and `t_rddata_en` reset to 0: a PHY needs its own
values written, as the `.rdl` leaves them to the host.

## Mode-register images

The images reset to the set that is identical on andesite and diorite
(BUG-027, BUG-029; `andesite_csr.rdl:234-251`, `:638-669`): `MR0` 0x0210
(BL8, CL 11, WR 12; the controller ORs A8, DLL reset, on the wire, so the pins
see 0x0310), `MR1` 0x0001, `MR2` 0, `MR3` 0, `MR4` 0, `MR5` 0x0400
(data mask on), `MR6` 0x0400 (tCCD_L 5, tDLLK 597). DBI is not supported:
the init MRS masks MR5 bits 12:11 and the DFI plane's DBI enables are tied to 0
whatever is written, and `MR_DECODE.rd_dbi_en` and `wr_dbi_en` read 0
(BUG-028). The resets are a simulation design point, not a board value. The
`.rdl` file header (`:56-58`) still says the images reset to 0; that
comment is stale and is outside this book to fix.

The init sequence starts out of reset. A host that changes `INIT_*` or `MRx`
writes them and then pulses `CTRL.init_force_restart` (write 1, then 0).

## Live and inert fields

The scheduler block's live and inert fields on a BANK_PICK build are in the
shared chapter. The fields below are specific to this map.

| Field | State |
|---|---|
| `SCHED_POLICY.dual_issue` | stored and read back, **no effect**: `mc_dfi_4p0_plane` has no row lane (MC-066) |
| `DFI_PHASE.rd_phase`, `wr_phase`, `bl` | stored, passed to the core (the top clamps the phases to `DFI_RATE` - 1); **no effect** on DDR4: the plane takes the values and does not use them (`mc_dfi_4p0_plane.sv:417-418`; MC-066) |
| `DFI_PHASE.gear_ratio` | read-only, the build's `log2(DFI_RATE)` |
| `PHY_TIMING.odt_static` | live: 1 (reset) drives DFI ODT high on every rank from init done, through the static ODT window in `mc_dfi_4p0_plane.sv:389-415`; 0 holds it low. A static window, not a per-command policy (BUG-031, closed) |
| `INIT_TIMING1.t_rfc_wait` | stored, **no effect**: it reaches only the DDR2 init that `andesite_scheduler_plane` does not build (diorite makes it a hole; open item) |
| `PHY_TIMING.memtype` | 0 is DDR4, 1 is LPDDR4; LPDDR4 raises `STATUS.init_error` and init does not complete |
| `PHY_TIMING.refresh_burst` | live |
| `MR_DECODE.rd_dbi_en`, `wr_dbi_en` | always 0 (DBI unsupported) |
| `REF_CTRL.perbank_supported` | read-only; per-bank refresh is enabled only on a memory type andesite never reaches |
| `MR5` bits 12:11 | ignored: sent as 0 |
| `WRLVL_CFG`, `RDLVL_*`, `CATRN_*`, status registers | live registers of the training plane; no training flow has been run through them in the integrated core |

: Table 8.4: Inert, read-only and masked fields

## Knob resets

The scheduler registers reset to andesite's settings file
(`andesite_sched_cfg.svh`), so a reset-value controller runs the settings:
`SCHED_POLICY` 0x01006000 (dir_mode 1, fast_rd_release 1, fast_rearm_span 1,
dual_issue 0), `SCHED_KNOBS` 0x00070FBD, `SCHED_FR_DIR` 0x20800200,
`SCHED_DIR_RP` 0x00800200, `SCHED_FAIR_CFG` 0x00002001 (streak on, cap 32),
`SCHED_DIR_ADAPT` 0x20040001, `SCHED_DIR_STARVE` 0x00000080,
`TIMINGS_RP_AP` 0x00000303. The test
`dv/tests/top/test_andesite_top_csr.py` checks every field of the block:
reset against the map, a write arriving at the core's port, no neighbour
moved, and the knob latch taking the value at a quiescent point.

## Every field

Table 8.5 lists every field except the reserved ones, in offset order, with
bits, access (r read-only, rw read-write, wo write-only) and reset.

| Register | Offset | Field | Bits | Access | Reset |
|---|---|---|---|---|---|
| `CTRL` | `0x000` | `init_force_restart` | 1 | rw | 0x0 |
| `STATUS` | `0x004` | `init_done` | 0 | r | 0x0 |
| `STATUS` | `0x004` | `init_error` | 1 | r | 0x0 |
| `TIMINGS_RC_RCD_RP_RAS` | `0x010` | `tRC` | 7:0 | rw | 0x0A |
| `TIMINGS_RC_RCD_RP_RAS` | `0x010` | `tRCD` | 15:8 | rw | 0x03 |
| `TIMINGS_RC_RCD_RP_RAS` | `0x010` | `tRP` | 23:16 | rw | 0x03 |
| `TIMINGS_RC_RCD_RP_RAS` | `0x010` | `tRAS` | 31:24 | rw | 0x07 |
| `TIMINGS_RFC_REFI` | `0x014` | `tRFC` | 15:0 | rw | 0x0034 |
| `TIMINGS_RFC_REFI` | `0x014` | `tREFI` | 31:16 | rw | 0x0618 |
| `TIMINGS_RRD_FAW_WTR_CCD` | `0x018` | `tRRD` | 7:0 | rw | 0x01 |
| `TIMINGS_RRD_FAW_WTR_CCD` | `0x018` | `tFAW` | 15:8 | rw | 0x06 |
| `TIMINGS_RRD_FAW_WTR_CCD` | `0x018` | `tWTR` | 23:16 | rw | 0x01 |
| `TIMINGS_RRD_FAW_WTR_CCD` | `0x018` | `tCCD` | 31:24 | rw | 0x01 |
| `TIMINGS_CL_CWL_WR` | `0x01C` | `tWR` | 23:16 | rw | 0x03 |
| `MR0` | `0x020` | `VAL` | 15:0 | rw | 0x0210 |
| `MR1` | `0x024` | `VAL` | 15:0 | rw | 0x0001 |
| `MR2` | `0x028` | `VAL` | 15:0 | rw | 0x0000 |
| `MR3` | `0x02C` | `VAL` | 15:0 | rw | 0x0000 |
| `REFRESH_TUNING` | `0x048` | `page_policy_or` | 3:2 | rw | 0x0 |
| `ADDR_MAP` | `0x04C` | `bank_lsb` | 4:0 | rw | 0x0A |
| `ADDR_MAP` | `0x04C` | `hash_en` | 8 | rw | 0x0 |
| `ADDR_MAP` | `0x04C` | `hash_seed` | 23:16 | rw | 0x00 |
| `TIMINGS_RTP_RTW` | `0x054` | `tRTP` | 7:0 | rw | 0x02 |
| `TIMINGS_RTP_RTW` | `0x054` | `tRTW` | 15:8 | rw | 0x08 |
| `INIT_TIMING0` | `0x058` | `t_init_wait` | 15:0 | rw | 0xC350 |
| `INIT_TIMING0` | `0x058` | `t_dll_wait` | 31:16 | rw | 0x0096 |
| `INIT_TIMING1` | `0x05C` | `t_mrd_wait` | 7:0 | rw | 0x04 |
| `INIT_TIMING1` | `0x05C` | `t_rfc_wait` | 23:16 | rw | 0x10 |
| `DFI_PHASE` | `0x060` | `rd_phase` | 2:0 | rw | 0x0 |
| `DFI_PHASE` | `0x060` | `wr_phase` | 6:4 | rw | 0x0 |
| `DFI_PHASE` | `0x060` | `gear_ratio` | 8:7 | r | 0x0 |
| `DFI_PHASE` | `0x060` | `bl` | 12:9 | rw | 0x8 |
| `PHY_TIMING` | `0x064` | `t_phy_wrlat` | 7:0 | rw | 0x00 |
| `PHY_TIMING` | `0x064` | `t_rddata_en` | 15:8 | rw | 0x00 |
| `PHY_TIMING` | `0x064` | `memtype` | 16 | rw | 0x0 |
| `PHY_TIMING` | `0x064` | `refresh_burst` | 23:20 | rw | 0x1 |
| `PHY_TIMING` | `0x064` | `odt_static` | 28 | rw | 0x1 |
| `SCHED_POLICY` | `0x068` | `order_mode` | 1:0 | rw | 0x0 |
| `SCHED_POLICY` | `0x068` | `prio_sub` | 3:2 | rw | 0x0 |
| `SCHED_POLICY` | `0x068` | `row_sel` | 5:4 | rw | 0x0 |
| `SCHED_POLICY` | `0x068` | `col_sel` | 7:6 | rw | 0x0 |
| `SCHED_POLICY` | `0x068` | `access_pref` | 9:8 | rw | 0x0 |
| `SCHED_POLICY` | `0x068` | `qos_en` | 11 | rw | 0x0 |
| `SCHED_POLICY` | `0x068` | `dual_issue` | 12 | rw | 0x0 |
| `SCHED_POLICY` | `0x068` | `fast_rd_release` | 13 | rw | 0x1 |
| `SCHED_POLICY` | `0x068` | `fast_rearm_span` | 14 | rw | 0x1 |
| `SCHED_POLICY` | `0x068` | `age_thresh` | 23:16 | rw | 0x00 |
| `SCHED_POLICY` | `0x068` | `dir_mode` | 24 | rw | 0x1 |
| `SCHED_WR_WM` | `0x06C` | `wr_high_wm` | 7:0 | rw | 0x02 |
| `SCHED_WR_WM` | `0x06C` | `wr_low_wm` | 15:8 | rw | 0x01 |
| `SCHED_WR_WM` | `0x06C` | `wr_batch_max` | 23:16 | rw | 0x10 |
| `PAGE_POLICY_CFG` | `0x070` | `policy_mode` | 2:0 | rw | 0x3 |
| `PAGE_TIMEOUT_CFG` | `0x074` | `tr_init` | 7:0 | rw | 0x00 |
| `TIMINGS_RP_AP` | `0x078` | `tRP_AP_RD` | 7:0 | rw | 0x03 |
| `TIMINGS_RP_AP` | `0x078` | `tRP_AP_WR` | 15:8 | rw | 0x03 |
| `OBS_ROW_HIT[8]` | `0x080` | `VAL` | 31:0 | r | 0x00000000 |
| `INIT_TIMING2` | `0x0C0` | `t_zqinit_wait` | 31:16 | rw | 0x0100 |
| `ZQ_CFG` | `0x0C4` | `zq_enable` | 0 | rw | 0x0 |
| `ZQ_CFG` | `0x0C4` | `placement` | 2:1 | rw | 0x0 |
| `ZQ_CFG` | `0x0C4` | `overdue_max` | 15:3 | rw | 0x0000 |
| `ZQ_CFG` | `0x0C4` | `t_zqcs` | 31:16 | rw | 0x0020 |
| `ZQ_INTERVAL` | `0x0C8` | `zq_interval` | 31:0 | rw | 0x00000000 |
| `ZQ_STATUS` | `0x0CC` | `zqcs_total` | 15:0 | r | 0x0000 |
| `ZQ_STATUS` | `0x0CC` | `zq_busy` | 16 | r | 0x0 |
| `ZQ_STATUS` | `0x0CC` | `zq_overdue` | 17 | r | 0x0 |
| `WRLVL_CFG` | `0x0D0` | `wrlvl_strobe` | 0 | wo | 0x0 |
| `WRLVL_CFG` | `0x0D0` | `wrlvl_cs_sel` | 7:4 | rw | 0x0 |
| `WRLVL_TIMING0` | `0x0D4` | `t_wldqsen` | 15:0 | rw | 0x0007 |
| `WRLVL_TIMING0` | `0x0D4` | `t_wlmrd` | 31:16 | rw | 0x000B |
| `WRLVL_TIMING1` | `0x0D8` | `t_wlmrd_max` | 15:0 | rw | 0x1000 |
| `WRLVL_TIMING1` | `0x0D8` | `t_wlo` | 31:16 | rw | 0x0002 |
| `WRLVL_TIMING2` | `0x0DC` | `t_wloe` | 15:0 | rw | 0x0001 |
| `WRLVL_STATUS0` | `0x0F4` | `wrlvl_attempts` | 15:0 | r | 0x0000 |
| `WRLVL_STATUS0` | `0x0F4` | `wrlvl_flips` | 31:16 | r | 0x0000 |
| `WRLVL_STATUS1` | `0x0F8` | `wrlvl_result` | 0 | r | 0x0 |
| `WRLVL_STATUS1` | `0x0F8` | `wrlvl_result_valid` | 1 | r | 0x0 |
| `WRLVL_STATUS1` | `0x0F8` | `wrlvl_timeout` | 2 | r | 0x0 |
| `WRLVL_STATUS1` | `0x0F8` | `wrlvl_ever_done` | 3 | r | 0x0 |
| `WRLVL_STATUS1` | `0x0F8` | `wrlvl_state` | 6:4 | r | 0x0 |
| `WRLVL_STATUS1` | `0x0F8` | `wrlvl_en` | 16 | r | 0x0 |
| `ZQ_OBS_INTERVAL` | `0x0FC` | `zq_interval_cnt` | 31:0 | r | 0x00000000 |
| `OBS_ROW_HIT_HI[8]` | `0x100` | `VAL` | 31:0 | r | 0x00000000 |
| `REF_CTRL` | `0x140` | `mode` | 1:0 | rw | 0x0 |
| `REF_CTRL` | `0x140` | `postpone_limit` | 7:4 | rw | 0x0 |
| `REF_CTRL` | `0x140` | `pullin_limit` | 11:8 | rw | 0x0 |
| `REF_CTRL` | `0x140` | `perbank_supported` | 12 | r | 0x0 |
| `REF_CTRL` | `0x140` | `elastic_en` | 13 | rw | 0x0 |
| `REF_CTRL` | `0x140` | `tcr_en` | 14 | rw | 0x0 |
| `REF_CTRL` | `0x140` | `trefi_derate` | 16:15 | rw | 0x0 |
| `REF_CTRL` | `0x140` | `pullin_idle_streak` | 24:17 | rw | 0x10 |
| `REF_CTRL` | `0x140` | `postpone_demand_streak` | 31:25 | rw | 0x01 |
| `REF_TIMING_PB` | `0x144` | `trefi_pb` | 15:0 | rw | 0x0000 |
| `REF_TIMING_PB` | `0x144` | `trfc_pb` | 23:16 | rw | 0x00 |
| `PAGE_STATS_HIT` | `0x148` | `VAL` | 31:0 | r | 0x00000000 |
| `PAGE_STATS_MISS` | `0x14C` | `VAL` | 31:0 | r | 0x00000000 |
| `PAGE_STATS_EMPTY` | `0x150` | `VAL` | 31:0 | r | 0x00000000 |
| `SCHED_STATS_ACT` | `0x154` | `VAL` | 31:0 | r | 0x00000000 |
| `SCHED_STATS_PRE` | `0x158` | `VAL` | 31:0 | r | 0x00000000 |
| `REF_STATS_REF` | `0x15C` | `VAL` | 31:0 | r | 0x00000000 |
| `STALL_BP` | `0x160` | `VAL` | 31:0 | r | 0x00000000 |
| `STALL_REFRESH` | `0x164` | `VAL` | 31:0 | r | 0x00000000 |
| `STALL_TURNAROUND` | `0x168` | `VAL` | 31:0 | r | 0x00000000 |
| `STALL_TCCD` | `0x16C` | `VAL` | 31:0 | r | 0x00000000 |
| `STALL_ACTLIMIT` | `0x170` | `VAL` | 31:0 | r | 0x00000000 |
| `STALL_BANKTIMER` | `0x174` | `VAL` | 31:0 | r | 0x00000000 |
| `STALL_NOREQ` | `0x178` | `VAL` | 31:0 | r | 0x00000000 |
| `REF_STATS_REF_BUSY` | `0x17C` | `VAL` | 31:0 | r | 0x00000000 |
| `SCHED_DIR_RP` | `0x194` | `wr_starve` | 11:0 | rw | 0x200 |
| `SCHED_DIR_RP` | `0x194` | `wr_burst` | 23:16 | rw | 0x80 |
| `SCHED_KNOBS` | `0x1A0` | `close_on_drain` | 0 | rw | 0x1 |
| `SCHED_KNOBS` | `0x1A0` | `fr_prepick_ap_last` | 1 | rw | 0x0 |
| `SCHED_KNOBS` | `0x1A0` | `fr_ap_next_row_early` | 2 | rw | 0x1 |
| `SCHED_KNOBS` | `0x1A0` | `fr_ap_guard_same_row` | 3 | rw | 0x1 |
| `SCHED_KNOBS` | `0x1A0` | `fr_pre_early` | 4 | rw | 0x1 |
| `SCHED_KNOBS` | `0x1A0` | `fr_ap_on_conflict` | 5 | rw | 0x1 |
| `SCHED_KNOBS` | `0x1A0` | `fr_ap_drain_open` | 6 | rw | 0x0 |
| `SCHED_KNOBS` | `0x1A0` | `fr_anre_lane` | 7 | rw | 0x1 |
| `SCHED_KNOBS` | `0x1A0` | `fr_ref_early` | 8 | rw | 0x1 |
| `SCHED_KNOBS` | `0x1A0` | `fr_pre_hold_hit` | 9 | rw | 0x1 |
| `SCHED_KNOBS` | `0x1A0` | `fr_rd_prio` | 10 | rw | 0x1 |
| `SCHED_KNOBS` | `0x1A0` | `pp_open_drain_arm` | 11 | rw | 0x1 |
| `SCHED_KNOBS` | `0x1A0` | `bank_ap_drain_armed` | 16 | rw | 0x1 |
| `SCHED_KNOBS` | `0x1A0` | `bank_ap_sibling_hold` | 17 | rw | 0x1 |
| `SCHED_KNOBS` | `0x1A0` | `bank_row_fire_stale` | 18 | rw | 0x1 |
| `SCHED_KNOBS` | `0x1A0` | `bank_dir_owns_rows` | 19 | rw | 0x0 |
| `SCHED_KNOBS` | `0x1A0` | `bank_dir_hold_idle` | 31:24 | rw | 0x00 |
| `SCHED_FR_DIR` | `0x1A4` | `wr_starve` | 11:0 | rw | 0x200 |
| `SCHED_FR_DIR` | `0x1A4` | `wr_burst` | 23:16 | rw | 0x80 |
| `SCHED_FR_DIR` | `0x1A4` | `dir_idle` | 31:24 | rw | 0x20 |
| `SCHED_FAIR_CFG` | `0x1AC` | `streak_en` | 0 | rw | 0x1 |
| `SCHED_FAIR_CFG` | `0x1AC` | `streak_cap` | 15:8 | rw | 0x20 |
| `SCHED_DIR_ADAPT` | `0x1D0` | `en` | 0 | rw | 0x1 |
| `SCHED_DIR_ADAPT` | `0x1D0` | `close_excl` | 1 | rw | 0x0 |
| `SCHED_DIR_ADAPT` | `0x1D0` | `close` | 7:4 | rw | 0x0 |
| `SCHED_DIR_ADAPT` | `0x1D0` | `wr_hi` | 13:8 | rw | 0x00 |
| `SCHED_DIR_ADAPT` | `0x1D0` | `wr_lo` | 21:16 | rw | 0x04 |
| `SCHED_DIR_ADAPT` | `0x1D0` | `idle` | 31:24 | rw | 0x20 |
| `SCHED_DIR_STARVE` | `0x1D4` | `starve` | 11:0 | rw | 0x080 |
| `REF_STATS_POSTPONE` | `0x1D8` | `VAL` | 31:0 | r | 0x00000000 |
| `REF_STATS_PULLIN` | `0x1DC` | `VAL` | 31:0 | r | 0x00000000 |
| `STALL_ZQ` | `0x1E0` | `VAL` | 31:0 | r | 0x00000000 |
| `MR4` | `0x240` | `VAL` | 15:0 | rw | 0x0000 |
| `MR5` | `0x244` | `VAL` | 15:0 | rw | 0x0400 |
| `MR6` | `0x248` | `VAL` | 15:0 | rw | 0x0400 |
| `TIMINGS_BG_LS` | `0x24C` | `tCCD_L` | 7:0 | rw | 0x02 |
| `TIMINGS_BG_LS` | `0x24C` | `tCCD_S` | 15:8 | rw | 0x01 |
| `TIMINGS_BG_LS` | `0x24C` | `tRRD_L` | 23:16 | rw | 0x02 |
| `TIMINGS_BG_LS` | `0x24C` | `tRRD_S` | 31:24 | rw | 0x01 |
| `REF_FGR_CFG` | `0x250` | `fgr_factor` | 1:0 | rw | 0x0 |
| `TIMINGS_RFC_FGR` | `0x254` | `tRFC_2x` | 15:0 | rw | 0x0020 |
| `TIMINGS_RFC_FGR` | `0x254` | `tRFC_4x` | 31:16 | rw | 0x0016 |
| `INIT_TIMING3` | `0x258` | `t_cke_wait` | 15:0 | rw | 0x0036 |
| `INIT_TIMING3` | `0x258` | `t_mod_wait` | 31:16 | rw | 0x0006 |
| `ZQ_LP4_CFG` | `0x25C` | `t_zq` | 15:0 | rw | 0x0010 |
| `ZQ_LP4_CFG` | `0x25C` | `zq_mpc_opcode` | 21:16 | rw | 0x00 |
| `RDLVL_CFG` | `0x260` | `rdlvl_en` | 0 | rw | 0x0 |
| `RDLVL_CFG` | `0x260` | `rdlvl_cs_sel` | 7:4 | rw | 0x0 |
| `RDLVL_MR3` | `0x264` | `mr3_mpr_enter` | 15:0 | rw | 0x0004 |
| `RDLVL_MR3` | `0x264` | `mr3_mpr_exit` | 31:16 | rw | 0x0000 |
| `RDLVL_TIMING0` | `0x268` | `t_mpr_enter` | 15:0 | rw | 0x0018 |
| `RDLVL_TIMING0` | `0x268` | `t_mpr_exit` | 31:16 | rw | 0x0018 |
| `RDLVL_TIMING1` | `0x26C` | `t_mpr_readout` | 15:0 | rw | 0x0010 |
| `RDLVL_TIMING1` | `0x26C` | `tmod` | 31:16 | rw | 0x0006 |
| `RDLVL_TIMING2` | `0x270` | `t_rdlvl_timeout` | 15:0 | rw | 0x1000 |
| `RDLVL_STATUS0` | `0x274` | `rdlvl_attempts` | 15:0 | r | 0x0000 |
| `RDLVL_STATUS0` | `0x274` | `rdlvl_results` | 31:16 | r | 0x0000 |
| `RDLVL_STATUS1` | `0x278` | `rdlvl_result_valid` | 0 | r | 0x0 |
| `RDLVL_STATUS1` | `0x278` | `rdlvl_result` | 7:4 | r | 0x0 |
| `RDLVL_STATUS1` | `0x278` | `rdlvl_status` | 9:8 | r | 0x0 |
| `RDLVL_STATUS1` | `0x278` | `rdlvl_state` | 14:12 | r | 0x0 |
| `RDLVL_STATUS1` | `0x278` | `rdlvl_timeouts` | 31:16 | r | 0x0000 |
| `CATRN_CFG` | `0x280` | `ca_train_en` | 0 | rw | 0x0 |
| `CATRN_CFG` | `0x280` | `wdq_cal_en` | 1 | rw | 0x0 |
| `CATRN_CFG` | `0x280` | `chan_sel` | 2 | rw | 0x0 |
| `CATRN_MPC_CA` | `0x284` | `mpc_ca_enter` | 15:0 | rw | 0x0000 |
| `CATRN_MPC_CA` | `0x284` | `mpc_ca_exit` | 31:16 | rw | 0x0000 |
| `CATRN_MPC_WDQ` | `0x288` | `mpc_wdq_enter` | 15:0 | rw | 0x0000 |
| `CATRN_MPC_WDQ` | `0x288` | `mpc_wdq_exit` | 31:16 | rw | 0x0000 |
| `CATRN_TIMING0` | `0x28C` | `t_ca_train` | 15:0 | rw | 0x0010 |
| `CATRN_TIMING0` | `0x28C` | `t_wdq_cal` | 31:16 | rw | 0x0010 |
| `CATRN_TIMING1` | `0x290` | `t_ca_timeout` | 15:0 | rw | 0x1000 |
| `CATRN_STATUS0` | `0x294` | `ca_train_attempts` | 15:0 | r | 0x0000 |
| `CATRN_STATUS0` | `0x294` | `ca_train_results` | 31:16 | r | 0x0000 |
| `CATRN_STATUS1` | `0x298` | `ca_train_result_valid` | 0 | r | 0x0 |
| `CATRN_STATUS1` | `0x298` | `ca_train_result` | 5:4 | r | 0x0 |
| `CATRN_STATUS1` | `0x298` | `ca_train_status` | 9:8 | r | 0x0 |
| `CATRN_STATUS1` | `0x298` | `ca_train_state` | 14:12 | r | 0x0 |
| `CATRN_STATUS1` | `0x298` | `ca_train_timeouts` | 31:16 | r | 0x0000 |
| `MR_DECODE` | `0x2A0` | `rtt_nom` | 2:0 | r | 0x0 |
| `MR_DECODE` | `0x2A0` | `rtt_wr` | 6:4 | r | 0x0 |
| `MR_DECODE` | `0x2A0` | `rtt_park` | 10:8 | r | 0x0 |
| `MR_DECODE` | `0x2A0` | `rd_dbi_en` | 12 | r | 0x0 |
| `MR_DECODE` | `0x2A0` | `wr_dbi_en` | 13 | r | 0x0 |
| `MR_DECODE` | `0x2A0` | `parity_enable` | 14 | r | 0x0 |
| `ID` | `0xFF0` | `version` | 7:0 | r | 0x01 |
| `ID` | `0xFF0` | `memtype` | 15:8 | r | 0x00 |
| `ID` | `0xFF0` | `n_phases` | 23:16 | r | 0x02 |
| `ID` | `0xFF0` | `module_id` | 31:24 | r | 0xD5 |
| `BUILD` | `0xFF4` | `VAL` | 31:0 | r | 0x00000000 |

: Table 8.5: Every field of andesite_csr

## Open questions

- The register block's reset values for the timing fields are a DDR4-1600
  simulation point; there is no board value (the last chapter).
- `INIT_TIMING1.t_rfc_wait` has no effect on andesite (see Table 8.4); the
  open-questions chapter lists it.
- The `.rdl` header's sentence on the mode-register resets is stale (above).
