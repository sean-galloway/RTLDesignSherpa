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

# The diorite_csr Register Block

## Block diagram

### Figure 21.1: diorite CSR block: host bus in, register groups, configuration out and status back

![diorite CSR block](../assets/graphviz/85_diorite_csr.png)

**Source:** [85_diorite_csr.dot](../assets/graphviz/85_diorite_csr.dot)

Read the centre column top to bottom: the host register bus (PeakRDL cpuif),
the register block `u_csr`, the top-level glue of Chapter 4, and the core's
configuration ports at the bar. The return climbs the right in green: status
from the core is mapped by name into `hwif_in`, and the block returns stored
fields and status on a read.

This chapter is the register reference for diorite: every register with its
offset, every field with its bits, access and reset value, taken from the
generated register map. Which core port each field drives is Chapter 4,
Tables 4.8 and 4.9; the tables here give the registers and fields, not the
trace of every field to a port.

## Source files and citation keys

| Citation key | Path |
|---|---|
| `diorite_csr.rdl` | `perf-efficient-ip/diorite-ddr4-lpddr4/regs/diorite_csr.rdl` |
| `mc_sched_csr.rdl` | `common-ip/regs/mc_sched_csr.rdl` (the scheduler register block: register types shared by every controller's map) |
| `diorite_csr.md` | `perf-efficient-ip/diorite-ddr4-lpddr4/regs/generated/docs/diorite_csr.md` (PeakRDL output, the offset authority) |
| `diorite_csr_regmap.py` | `perf-efficient-ip/diorite-ddr4-lpddr4/regs/generated/diorite_csr_regmap.py` (by-name map for host and test code; the source of the field tables below) |
| `diorite_csr.sv` | `perf-efficient-ip/diorite-ddr4-lpddr4/regs/generated/rtl/diorite_csr.sv` (PeakRDL output) |
| `diorite_top_geared.sv` | `perf-efficient-ip/diorite-ddr4-lpddr4/rtl/top/diorite_top_geared.sv` |

: Table 21.1: Source files and citation keys

## How the map is built

The map is a 4 KB address space (12-bit address, `diorite_csr.md` size 0xFF8
with `BUILD` at 0xFF4), 32-bit registers, little-endian. It has **99 registers**; the RDL source, the generated register reference and the generated register map agree on all of their names and offsets (checked by script against `diorite_csr_regmap.py` and `diorite_csr.md`).

### The addressing rule

The Micro Architect's rule of 2026-12-28 (memory-controllers MC-063): an offset
means the same register in every controller's map. A register diorite shares
with another controller sits at that controller's offset, and an offset another
map uses for a register diorite does not build stays empty, a hole
(`diorite_csr.rdl:12-25`). The holes in diorite's map are 0x050 (INIT_TUNING of
the research maps), 0x0A0 to 0x0F0 where the DDR2 maps carry the LPDDR2
calibration block (diorite's ZQ and write-leveling registers sit at 0x0C0 to
0x0FC), 0x144 to 0x17C and 0x1E0 (andesite's `REF_TIMING_PB`, `PAGE_STATS_*`,
`SCHED_STATS_*` and `STALL_*` block, which `diorite_core` does not export),
0x180 to 0x188 (`LP_MR1..3_OP`) and 0x260 to 0x298 (andesite's read leveling
and CA training registers: built in `diorite_core` and held off, MC-066). The
scheduler registers are the shared types of `mc_sched_csr.rdl`. Hosts read the
map by name through the generated regmap, never by offset.

### Out-of-reset behaviour of the init registers

Init starts by itself out of reset: the DDR4 sequencer does not wait for
`dfi_init_complete`. Every init-time register (`INIT_TIMING0..3`, `MR0..MR6`)
is therefore read at its reset value at the first init. To run init on other
values, program them and restart init with `CTRL.init_force_restart` (a single
pulse); the restart drops RESET_n at once with no quiesce (MC-066). The
reset values are a simulation design point at 200 MHz and DDR4-1600, not a
board point; no board exists.

## Register summary

| Offset | Register | Description |
|---|---|---|
| 0x000 | `CTRL` | Control Register |
| 0x004 | `STATUS` | Status Register |
| 0x010 | `TIMINGS_RC_RCD_RP_RAS` | Timings: tRC / tRCD / tRP / tRAS |
| 0x014 | `TIMINGS_RFC_REFI` | Timings: tRFC / tREFI |
| 0x018 | `TIMINGS_RRD_FAW_WTR_CCD` | Timings: tRRD / tFAW / tWTR / tCCD |
| 0x01C | `TIMINGS_CL_CWL_WR` | Timings: tWR |
| 0x020 | `MR0` | Mode Register 0 |
| 0x024 | `MR1` | Mode Register 1 |
| 0x028 | `MR2` | Mode Register 2 |
| 0x02C | `MR3` | Mode Register 3 |
| 0x048 | `REFRESH_TUNING` | Refresh Tuning |
| 0x04C | `ADDR_MAP` | Address Map |
| 0x054 | `TIMINGS_RTP_RTW` | Timings: tRTP / tRTW |
| 0x058 | `INIT_TIMING0` | Init Timing 0: tINIT / tDLLK |
| 0x05C | `INIT_TIMING1` | Init Timing 1: tMRD |
| 0x060 | `DFI_PHASE` | DFI Command Phase Placement |
| 0x064 | `PHY_TIMING` | PHY / DFI data timing + memory config |
| 0x068 | `SCHED_POLICY` | Scheduler Policy |
| 0x06C | `SCHED_WR_WM` | Scheduler Write Watermarks |
| 0x070 | `PAGE_POLICY_CFG` | Page Policy Config |
| 0x074 | `PAGE_TIMEOUT_CFG` | Page Timeout Config |
| 0x078 | `TIMINGS_RP_AP` | Timings: auto-precharge tRP per column path |
| 0x0C0 | `INIT_TIMING2` | Init Timings 2 |
| 0x0C4 | `ZQ_CFG` | ZQ Calibration Config |
| 0x0C8 | `ZQ_INTERVAL` | ZQ Calibration Interval |
| 0x0CC | `ZQ_STATUS` | ZQ Calibration Status |
| 0x0D0 | `WRLVL_CFG` | Write Leveling Config |
| 0x0D4 | `WRLVL_TIMING0` | Write Leveling Timings 0 |
| 0x0D8 | `WRLVL_TIMING1` | Write Leveling Timings 1 |
| 0x0DC | `WRLVL_TIMING2` | Write Leveling Timings 2 |
| 0x0F4 | `WRLVL_STATUS0` | Write Leveling Status |
| 0x0F8 | `WRLVL_STATUS1` | Write Leveling Status 1 |
| 0x0FC | `ZQ_OBS_INTERVAL` | ZQ Calibration Interval Observation |
| 0x140 | `REF_CTRL` | Refresh Mode Control |
| 0x15C | `REF_STATS_REF` | Refresh Stats: Refreshes |
| 0x18C | `STORE_STATS_MERGE` | Store Stats: Write Merges |
| 0x190 | `STORE_STATS_RD_MERGE` | Store Stats: Read Merges |
| 0x194 | `SCHED_DIR_RP` | Scheduler Read-Priority Direction Register |
| 0x198 | `REF_STATUS` | Refresh Status |
| 0x1D8 | `REF_STATS_POSTPONE` | Refresh Stats: Postpone Events |
| 0x1DC | `REF_STATS_PULLIN` | Refresh Stats: Pull-In Events |
| 0x200 | `MON_CTRL` | Ocelus: Control |
| 0x204 | `MON_LATENCY_THRESH` | Ocelus: Latency Threshold |
| 0x208 | `MON_ROUTE` | Ocelus: Packet Routing |
| 0x20C | `MON_CORE_EV` | Ocelus: Internal Events |
| 0x210 | `MON_BASE_ADDR` | Ocelus: Trace Window Base |
| 0x214 | `MON_LIMIT_ADDR` | Ocelus: Trace Window Limit |
| 0x218 | `MON_ERR_BASE_ADDR` | Ocelus: Error Window Base |
| 0x21C | `MON_ERR_LIMIT_ADDR` | Ocelus: Error Window Limit |
| 0x220 | `MON_WATERMARK` | Ocelus: Flush Watermarks |
| 0x224 | `MON_ERR_STATUS` | Ocelus: Error Records |
| 0x228 | `MON_RD_STATS` | Ocelus: Read Monitor Stats |
| 0x22C | `MON_WR_STATS` | Ocelus: Write Monitor Stats |
| 0x230 | `MON_CORE_STATS` | Ocelus: Internal Event Stats |
| 0x240 | `MR4` | Mode Register 4 |
| 0x244 | `MR5` | Mode Register 5 |
| 0x248 | `MR6` | Mode Register 6 |
| 0x24C | `TIMINGS_BG_LS` | Timings: DDR4 bank-group L / S |
| 0x250 | `REF_FGR_CFG` | Fine-Granularity Refresh Config |
| 0x254 | `TIMINGS_RFC_FGR` | Timings: tRFC 2x / 4x |
| 0x258 | `INIT_TIMING3` | Init Timing 3: DDR4 CKE / tMOD |
| 0x25C | `ZQ_LP4_CFG` | ZQ Calibration: LPDDR4 MPC |
| 0x2A0 | `MR_DECODE` | Mode-Register Policy Decode |
| 0x300 | `PERF_CTRL` | Performance Counter Control |
| 0x304 | `PERF_INFO` | Performance Counter Build |
| 0x308 | `PERF_CYCLES_LO` | PERF_CYCLES_LO |
| 0x30C | `PERF_CYCLES_HI` | PERF_CYCLES_HI |
| 0x310 | `PERF_CMD_RD` | PERF_CMD_RD |
| 0x314 | `PERF_CMD_RDA` | PERF_CMD_RDA |
| 0x318 | `PERF_CMD_WR` | PERF_CMD_WR |
| 0x31C | `PERF_CMD_WRA` | PERF_CMD_WRA |
| 0x320 | `PERF_CMD_ACT` | PERF_CMD_ACT |
| 0x324 | `PERF_CMD_PRE` | PERF_CMD_PRE |
| 0x328 | `PERF_ROW_HIT` | PERF_ROW_HIT |
| 0x32C | `PERF_ROW_EMPTY` | PERF_ROW_EMPTY |
| 0x330 | `PERF_ROW_CONFLICT` | PERF_ROW_CONFLICT |
| 0x334 | `PERF_AR_STALL` | PERF_AR_STALL |
| 0x338 | `PERF_RDQ_OCC_SUM_LO` | PERF_RDQ_OCC_SUM_LO |
| 0x33C | `PERF_RDQ_OCC_SUM_HI` | PERF_RDQ_OCC_SUM_HI |
| 0x340 | `PERF_RDQ_OCC_MAX` | PERF_RDQ_OCC_MAX |
| 0x344 | `PERF_RD_LAT_SUM_LO` | PERF_RD_LAT_SUM_LO |
| 0x348 | `PERF_RD_LAT_SUM_HI` | PERF_RD_LAT_SUM_HI |
| 0x34C | `PERF_RD_LAT_CNT` | PERF_RD_LAT_CNT |
| 0x350 | `PERF_AGE_RET` | PERF_AGE_RET |
| 0x354 | `PERF_AGE_RET_OOO` | PERF_AGE_RET_OOO |
| 0x358 | `PERF_AGE_RET_TIE` | PERF_AGE_RET_TIE |
| 0x35C | `PERF_AGE_CYC_ANY0` | PERF_AGE_CYC_ANY0 |
| 0x360 | `PERF_AGE_CYC_MULTI0` | PERF_AGE_CYC_MULTI0 |
| 0x364 | `PERF_AGE_HEADS0_MAX` | PERF_AGE_HEADS0_MAX |
| 0x368 | `PERF_AGE_RET_NONE0` | PERF_AGE_RET_NONE0 |
| 0x36C | `PERF_AGE_RET_H2_0` | PERF_AGE_RET_H2_0 |
| 0x370 | `PERF_AGE_CYC_H2_0` | PERF_AGE_CYC_H2_0 |
| 0x374 | `PERF_QDEPTH_CFG` | PERF_QDEPTH_CFG |
| 0x378 | `PERF_QDEPTH_WR_MAX` | PERF_QDEPTH_WR_MAX |
| 0x37C | `PERF_QDEPTH_RD_MAX` | PERF_QDEPTH_RD_MAX |
| 0x380 | `PERF_QDEPTH_WR_OVER` | PERF_QDEPTH_WR_OVER |
| 0x384 | `PERF_QDEPTH_RD_OVER` | PERF_QDEPTH_RD_OVER |
| 0xFF0 | `ID` | Module ID |
| 0xFF4 | `BUILD` | Build Hash |

: Table 21.2: diorite_csr register summary, 99 registers (offsets from `diorite_csr.md`, the generated reference)


## Field tables

Fields are listed from the most significant bit down; reserved fields are
omitted. SW is the software access from the generated map: `rw` read-write,
`r` read-only, `w` write (a pulse), and the reset is the value the register
holds out of reset (a pulse field reads 0). The tables are generated from
`diorite_csr_regmap.py`; a field that is a constant in hardware and one that
is a live status look alike in the map (the regmap does not carry the hardware
access), so `ID` and `BUILD` are the constants (the CSR map test checks them, Chapter 22).


### Identity, control and status

| Register | Offset | Field | Bits | SW | Reset |
|---|---|---|---|---|---|
| `CTRL` | 0x000 | `init_force_restart` | 1 | rw | 0x0 |
| `STATUS` | 0x004 | `init_error` | 1 | r | 0x0 |
|  |  | `init_done` | 0 | r | 0x0 |
| `ID` | 0xFF0 | `module_id` | 31:24 | r | 0xD6 |
|  |  | `n_phases` | 23:16 | r | 0x04 |
|  |  | `memtype` | 15:8 | r | 0x00 |
|  |  | `version` | 7:0 | r | 0x01 |
| `BUILD` | 0xFF4 | `VAL` | 31:0 | r | 0x00000000 |

: Table 21.3: Identity, control and status: registers, fields and reset values (`diorite_csr_regmap.py`)

### Address map

| Register | Offset | Field | Bits | SW | Reset |
|---|---|---|---|---|---|
| `ADDR_MAP` | 0x04C | `hash_seed` | 23:16 | rw | 0x00 |
|  |  | `hash_en` | 8 | rw | 0x0 |
|  |  | `bank_lsb` | 4:0 | rw | 0x0A |

: Table 21.4: Address map: registers, fields and reset values (`diorite_csr_regmap.py`)

### Scheduler policy and page policy

| Register | Offset | Field | Bits | SW | Reset |
|---|---|---|---|---|---|
| `REFRESH_TUNING` | 0x048 | `page_policy_or` | 3:2 | rw | 0x0 |
| `SCHED_POLICY` | 0x068 | `dir_mode` | 24 | rw | 0x0 |
|  |  | `age_thresh` | 23:16 | rw | 0x04 |
|  |  | `fast_rearm_span` | 14 | rw | 0x1 |
|  |  | `fast_rd_release` | 13 | rw | 0x1 |
|  |  | `dual_issue` | 12 | rw | 0x0 |
|  |  | `qos_en` | 11 | rw | 0x0 |
|  |  | `access_pref` | 9:8 | rw | 0x0 |
|  |  | `col_sel` | 7:6 | rw | 0x0 |
|  |  | `row_sel` | 5:4 | rw | 0x0 |
|  |  | `prio_sub` | 3:2 | rw | 0x0 |
|  |  | `order_mode` | 1:0 | rw | 0x0 |
| `SCHED_WR_WM` | 0x06C | `wr_batch_max` | 23:16 | r | 0xFF |
|  |  | `wr_low_wm` | 15:8 | rw | 0x01 |
|  |  | `wr_high_wm` | 7:0 | rw | 0x02 |
| `PAGE_POLICY_CFG` | 0x070 | `policy_mode` | 2:0 | rw | 0x4 |
| `PAGE_TIMEOUT_CFG` | 0x074 | `tr_init` | 7:0 | rw | 0x02 |
| `SCHED_DIR_RP` | 0x194 | `wr_burst` | 23:16 | rw | 0x80 |
|  |  | `wr_starve` | 11:0 | rw | 0x200 |

: Table 21.5: Scheduler policy and page policy: registers, fields and reset values (`diorite_csr_regmap.py`)

### JEDEC timings

| Register | Offset | Field | Bits | SW | Reset |
|---|---|---|---|---|---|
| `TIMINGS_RC_RCD_RP_RAS` | 0x010 | `tRAS` | 31:24 | rw | 0x07 |
|  |  | `tRP` | 23:16 | rw | 0x03 |
|  |  | `tRCD` | 15:8 | rw | 0x03 |
|  |  | `tRC` | 7:0 | rw | 0x0A |
| `TIMINGS_RFC_REFI` | 0x014 | `tREFI` | 31:16 | rw | 0x0618 |
|  |  | `tRFC` | 15:0 | rw | 0x0034 |
| `TIMINGS_RRD_FAW_WTR_CCD` | 0x018 | `tCCD` | 31:24 | rw | 0x01 |
|  |  | `tWTR` | 23:16 | rw | 0x05 |
|  |  | `tFAW` | 15:8 | rw | 0x05 |
|  |  | `tRRD` | 7:0 | rw | 0x01 |
| `TIMINGS_CL_CWL_WR` | 0x01C | `tWR` | 23:16 | rw | 0x07 |
| `TIMINGS_RTP_RTW` | 0x054 | `tRTW` | 15:8 | rw | 0x02 |
|  |  | `tRTP` | 7:0 | rw | 0x02 |
| `TIMINGS_RP_AP` | 0x078 | `tRP_AP_WR` | 15:8 | rw | 0x03 |
|  |  | `tRP_AP_RD` | 7:0 | rw | 0x03 |
| `TIMINGS_BG_LS` | 0x24C | `tRRD_S` | 31:24 | rw | 0x01 |
|  |  | `tRRD_L` | 23:16 | rw | 0x02 |
|  |  | `tCCD_S` | 15:8 | rw | 0x01 |
|  |  | `tCCD_L` | 7:0 | rw | 0x02 |
| `TIMINGS_RFC_FGR` | 0x254 | `tRFC_4x` | 31:16 | rw | 0x0016 |
|  |  | `tRFC_2x` | 15:0 | rw | 0x0020 |

: Table 21.6: JEDEC timings: registers, fields and reset values (`diorite_csr_regmap.py`)

### Refresh

| Register | Offset | Field | Bits | SW | Reset |
|---|---|---|---|---|---|
| `REF_CTRL` | 0x140 | `postpone_demand_streak` | 31:25 | rw | 0x01 |
|  |  | `pullin_idle_streak` | 24:17 | rw | 0x10 |
|  |  | `trefi_derate` | 16:15 | rw | 0x0 |
|  |  | `tcr_en` | 14 | rw | 0x0 |
|  |  | `elastic_en` | 13 | rw | 0x0 |
|  |  | `pullin_limit` | 11:8 | rw | 0x0 |
|  |  | `postpone_limit` | 7:4 | rw | 0x0 |
| `REF_STATS_REF` | 0x15C | `VAL` | 31:0 | r | 0x00000000 |
| `REF_STATUS` | 0x198 | `refi_cnt` | 31:16 | r | 0x0000 |
|  |  | `pullin_credit` | 11:8 | r | 0x0 |
|  |  | `drain_remaining` | 7:4 | r | 0x0 |
|  |  | `ref_pending` | 3:0 | r | 0x0 |
| `REF_STATS_POSTPONE` | 0x1D8 | `VAL` | 31:0 | r | 0x00000000 |
| `REF_STATS_PULLIN` | 0x1DC | `VAL` | 31:0 | r | 0x00000000 |
| `REF_FGR_CFG` | 0x250 | `fgr_factor` | 1:0 | rw | 0x0 |

: Table 21.7: Refresh: registers, fields and reset values (`diorite_csr_regmap.py`)

### Initialization

| Register | Offset | Field | Bits | SW | Reset |
|---|---|---|---|---|---|
| `INIT_TIMING0` | 0x058 | `t_dll_wait` | 31:16 | rw | 0x0096 |
|  |  | `t_init_wait` | 15:0 | rw | 0xC350 |
| `INIT_TIMING1` | 0x05C | `t_mrd_wait` | 7:0 | rw | 0x02 |
| `INIT_TIMING2` | 0x0C0 | `t_zqinit_wait` | 31:16 | rw | 0x0100 |
| `INIT_TIMING3` | 0x258 | `t_mod_wait` | 31:16 | rw | 0x0006 |
|  |  | `t_cke_wait` | 15:0 | rw | 0x0036 |

: Table 21.8: Initialization: registers, fields and reset values (`diorite_csr_regmap.py`)

### Mode registers

| Register | Offset | Field | Bits | SW | Reset |
|---|---|---|---|---|---|
| `MR0` | 0x020 | `VAL` | 15:0 | rw | 0x0210 |
| `MR1` | 0x024 | `VAL` | 15:0 | rw | 0x0001 |
| `MR2` | 0x028 | `VAL` | 15:0 | rw | 0x0000 |
| `MR3` | 0x02C | `VAL` | 15:0 | rw | 0x0000 |
| `MR4` | 0x240 | `VAL` | 15:0 | rw | 0x0000 |
| `MR5` | 0x244 | `VAL` | 15:0 | rw | 0x0400 |
| `MR6` | 0x248 | `VAL` | 15:0 | rw | 0x0400 |
| `MR_DECODE` | 0x2A0 | `parity_enable` | 14 | r | 0x0 |
|  |  | `wr_dbi_en` | 13 | r | 0x0 |
|  |  | `rd_dbi_en` | 12 | r | 0x0 |
|  |  | `rtt_park` | 10:8 | r | 0x0 |
|  |  | `rtt_wr` | 6:4 | r | 0x0 |
|  |  | `rtt_nom` | 2:0 | r | 0x0 |

: Table 21.9: Mode registers: registers, fields and reset values (`diorite_csr_regmap.py`)

### DFI phase and PHY timing

| Register | Offset | Field | Bits | SW | Reset |
|---|---|---|---|---|---|
| `DFI_PHASE` | 0x060 | `bl` | 12:9 | rw | 0x8 |
|  |  | `gear_ratio` | 8:7 | r | 0x0 |
|  |  | `wr_phase` | 6:4 | rw | 0x0 |
|  |  | `rd_phase` | 2:0 | rw | 0x0 |
| `PHY_TIMING` | 0x064 | `odt_static` | 28 | rw | 0x1 |
|  |  | `t_phy_wrdata` | 25:24 | rw | 0x0 |
|  |  | `refresh_burst` | 23:20 | rw | 0x1 |
|  |  | `memtype` | 16 | rw | 0x0 |
|  |  | `t_rddata_en` | 15:8 | rw | 0x00 |
|  |  | `t_phy_wrlat` | 7:0 | rw | 0x00 |

: Table 21.10: DFI phase and PHY timing: registers, fields and reset values (`diorite_csr_regmap.py`)

### ZQ calibration and write leveling

| Register | Offset | Field | Bits | SW | Reset |
|---|---|---|---|---|---|
| `ZQ_CFG` | 0x0C4 | `t_zqcs` | 31:16 | rw | 0x0020 |
|  |  | `overdue_max` | 15:3 | rw | 0x0000 |
|  |  | `placement` | 2:1 | rw | 0x0 |
|  |  | `zq_enable` | 0 | rw | 0x0 |
| `ZQ_INTERVAL` | 0x0C8 | `zq_interval` | 31:0 | rw | 0x00000000 |
| `ZQ_STATUS` | 0x0CC | `zq_overdue` | 17 | r | 0x0 |
|  |  | `zq_busy` | 16 | r | 0x0 |
|  |  | `zqcs_total` | 15:0 | r | 0x0000 |
| `WRLVL_CFG` | 0x0D0 | `wrlvl_cs_sel` | 7:4 | rw | 0x0 |
|  |  | `wrlvl_strobe` | 0 | wo | 0x0 |
| `WRLVL_TIMING0` | 0x0D4 | `t_wlmrd` | 31:16 | rw | 0x000B |
|  |  | `t_wldqsen` | 15:0 | rw | 0x0007 |
| `WRLVL_TIMING1` | 0x0D8 | `t_wlo` | 31:16 | rw | 0x0002 |
|  |  | `t_wlmrd_max` | 15:0 | rw | 0x1000 |
| `WRLVL_TIMING2` | 0x0DC | `t_wloe` | 15:0 | rw | 0x0001 |
| `WRLVL_STATUS0` | 0x0F4 | `wrlvl_flips` | 31:16 | r | 0x0000 |
|  |  | `wrlvl_attempts` | 15:0 | r | 0x0000 |
| `WRLVL_STATUS1` | 0x0F8 | `wrlvl_en` | 16 | r | 0x0 |
|  |  | `wrlvl_state` | 6:4 | r | 0x0 |
|  |  | `wrlvl_ever_done` | 3 | r | 0x0 |
|  |  | `wrlvl_timeout` | 2 | r | 0x0 |
|  |  | `wrlvl_result_valid` | 1 | r | 0x0 |
|  |  | `wrlvl_result` | 0 | r | 0x0 |
| `ZQ_OBS_INTERVAL` | 0x0FC | `zq_interval_cnt` | 31:0 | r | 0x00000000 |
| `ZQ_LP4_CFG` | 0x25C | `zq_mpc_opcode` | 21:16 | rw | 0x00 |
|  |  | `t_zq` | 15:0 | rw | 0x0010 |

: Table 21.11: ZQ calibration and write leveling: registers, fields and reset values (`diorite_csr_regmap.py`)

### Store statistics

| Register | Offset | Field | Bits | SW | Reset |
|---|---|---|---|---|---|
| `STORE_STATS_MERGE` | 0x18C | `VAL` | 31:0 | r | 0x00000000 |
| `STORE_STATS_RD_MERGE` | 0x190 | `VAL` | 31:0 | r | 0x00000000 |

: Table 21.12: Store statistics: registers, fields and reset values (`diorite_csr_regmap.py`)

### Ocelus monitor (MON_*)

| Register | Offset | Field | Bits | SW | Reset |
|---|---|---|---|---|---|
| `MON_CTRL` | 0x200 | `TIMEOUT_US` | 31:16 | rw | 0x03E8 |
|  |  | `FREQ_SEL` | 11:8 | rw | 0x0 |
|  |  | `THRESH_EN` | 6 | rw | 0x0 |
|  |  | `TIMEOUT_EN` | 5 | rw | 0x1 |
|  |  | `COMPL_EN` | 4 | rw | 0x0 |
|  |  | `ERROR_EN` | 3 | rw | 0x1 |
|  |  | `CORE_EN` | 2 | rw | 0x0 |
|  |  | `WR_EN` | 1 | rw | 0x0 |
|  |  | `RD_EN` | 0 | rw | 0x0 |
| `MON_LATENCY_THRESH` | 0x204 | `VAL` | 31:0 | rw | 0x00001000 |
| `MON_ROUTE` | 0x208 | `ERR_SELECT` | 31:16 | rw | 0x0009 |
|  |  | `PKT_MASK` | 15:0 | rw | 0x0000 |
| `MON_CORE_EV` | 0x20C | `ACTIVE_THRESH` | 31:16 | rw | 0x0008 |
|  |  | `EV_EN` | 15:0 | rw | 0x007F |
| `MON_BASE_ADDR` | 0x210 | `VAL` | 31:0 | rw | 0x00000000 |
| `MON_LIMIT_ADDR` | 0x214 | `VAL` | 31:0 | rw | 0x00000000 |
| `MON_ERR_BASE_ADDR` | 0x218 | `VAL` | 31:0 | rw | 0x00000000 |
| `MON_ERR_LIMIT_ADDR` | 0x21C | `VAL` | 31:0 | rw | 0x00000000 |
| `MON_WATERMARK` | 0x220 | `ERR_FLUSH` | 31:16 | rw | 0x0003 |
|  |  | `FLUSH` | 15:0 | rw | 0x0008 |
| `MON_ERR_STATUS` | 0x224 | `DROPPED` | 31:16 | r | 0x0000 |
|  |  | `REC_COUNT` | 15:0 | r | 0x0000 |
| `MON_RD_STATS` | 0x228 | `COMPLETIONS` | 31:16 | r | 0x0000 |
|  |  | `ERRORS` | 15:0 | r | 0x0000 |
| `MON_WR_STATS` | 0x22C | `COMPLETIONS` | 31:16 | r | 0x0000 |
|  |  | `ERRORS` | 15:0 | r | 0x0000 |
| `MON_CORE_STATS` | 0x230 | `ERRORS` | 15:0 | r | 0x0000 |

: Table 21.13: Ocelus monitor (MON_*): registers, fields and reset values (`diorite_csr_regmap.py`)

### Performance counters (PERF_*)

| Register | Offset | Field | Bits | SW | Reset |
|---|---|---|---|---|---|
| `PERF_CTRL` | 0x300 | `snap` | 0 | wo | 0x0 |
| `PERF_INFO` | 0x304 | `built` | 0 | r | 0x0 |
| `PERF_CYCLES_LO` | 0x308 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_CYCLES_HI` | 0x30C | `VAL` | 15:0 | r | 0x0000 |
| `PERF_CMD_RD` | 0x310 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_CMD_RDA` | 0x314 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_CMD_WR` | 0x318 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_CMD_WRA` | 0x31C | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_CMD_ACT` | 0x320 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_CMD_PRE` | 0x324 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_ROW_HIT` | 0x328 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_ROW_EMPTY` | 0x32C | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_ROW_CONFLICT` | 0x330 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_AR_STALL` | 0x334 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_RDQ_OCC_SUM_LO` | 0x338 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_RDQ_OCC_SUM_HI` | 0x33C | `VAL` | 15:0 | r | 0x0000 |
| `PERF_RDQ_OCC_MAX` | 0x340 | `VAL` | 15:0 | r | 0x0000 |
| `PERF_RD_LAT_SUM_LO` | 0x344 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_RD_LAT_SUM_HI` | 0x348 | `VAL` | 15:0 | r | 0x0000 |
| `PERF_RD_LAT_CNT` | 0x34C | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_AGE_RET` | 0x350 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_AGE_RET_OOO` | 0x354 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_AGE_RET_TIE` | 0x358 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_AGE_CYC_ANY0` | 0x35C | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_AGE_CYC_MULTI0` | 0x360 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_AGE_HEADS0_MAX` | 0x364 | `VAL` | 7:0 | r | 0x00 |
| `PERF_AGE_RET_NONE0` | 0x368 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_AGE_RET_H2_0` | 0x36C | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_AGE_CYC_H2_0` | 0x370 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_QDEPTH_CFG` | 0x374 | `rd_thresh` | 15:8 | rw | 0x08 |
|  |  | `wr_thresh` | 7:0 | rw | 0x08 |
| `PERF_QDEPTH_WR_MAX` | 0x378 | `VAL` | 7:0 | r | 0x00 |
| `PERF_QDEPTH_RD_MAX` | 0x37C | `VAL` | 7:0 | r | 0x00 |
| `PERF_QDEPTH_WR_OVER` | 0x380 | `VAL` | 31:0 | r | 0x00000000 |
| `PERF_QDEPTH_RD_OVER` | 0x384 | `VAL` | 31:0 | r | 0x00000000 |

: Table 21.14: Performance counters (PERF_*): registers, fields and reset values (`diorite_csr_regmap.py`)

## How diorite's map differs from gabbro's and andesite's

diorite's map is gabbro's with the DDR4 treatment of the shared registers, plus
andesite's DDR4 registers at andesite's offsets and layouts
(`diorite_csr.rdl:5-9`). The registers and fields below were compared by script
between the three generated register maps.

### Registers

diorite has 99 registers, gabbro 90 and andesite 99. Offsets are identical to gabbro's and to andesite's wherever a register exists in both.

| Comparison | Registers |
|---|---|
| In diorite, not in gabbro (9, the DDR4 additions) | `MR4` (0x240), `MR5` (0x244), `MR6` (0x248), `TIMINGS_BG_LS` (0x24C), `REF_FGR_CFG` (0x250), `TIMINGS_RFC_FGR` (0x254), `INIT_TIMING3` (0x258), `ZQ_LP4_CFG` (0x25C), `MR_DECODE` (0x2A0) |
| In gabbro, not in diorite | none |
| In diorite, not in andesite (50) | `STORE_STATS_MERGE`, `STORE_STATS_RD_MERGE`, `REF_STATUS`, `MON_CTRL`, `MON_LATENCY_THRESH`, `MON_ROUTE`, `MON_CORE_EV`, `MON_BASE_ADDR`, `MON_LIMIT_ADDR`, `MON_ERR_BASE_ADDR`, `MON_ERR_LIMIT_ADDR`, `MON_WATERMARK`, `MON_ERR_STATUS`, `MON_RD_STATS`, `MON_WR_STATS`, `MON_CORE_STATS`, `PERF_CTRL`, `PERF_INFO`, `PERF_CYCLES_LO`, `PERF_CYCLES_HI`, `PERF_CMD_RD`, `PERF_CMD_RDA`, `PERF_CMD_WR`, `PERF_CMD_WRA`, `PERF_CMD_ACT`, `PERF_CMD_PRE`, `PERF_ROW_HIT`, `PERF_ROW_EMPTY`, `PERF_ROW_CONFLICT`, `PERF_AR_STALL`, `PERF_RDQ_OCC_SUM_LO`, `PERF_RDQ_OCC_SUM_HI`, `PERF_RDQ_OCC_MAX`, `PERF_RD_LAT_SUM_LO`, `PERF_RD_LAT_SUM_HI`, `PERF_RD_LAT_CNT`, `PERF_AGE_RET`, `PERF_AGE_RET_OOO`, `PERF_AGE_RET_TIE`, `PERF_AGE_CYC_ANY0`, `PERF_AGE_CYC_MULTI0`, `PERF_AGE_HEADS0_MAX`, `PERF_AGE_RET_NONE0`, `PERF_AGE_RET_H2_0`, `PERF_AGE_CYC_H2_0`, `PERF_QDEPTH_CFG`, `PERF_QDEPTH_WR_MAX`, `PERF_QDEPTH_RD_MAX`, `PERF_QDEPTH_WR_OVER`, `PERF_QDEPTH_RD_OVER` |
| In andesite, not in diorite (50, holes at their offsets) | `CATRN_*` (7), `RDLVL_*` (7), `OBS_ROW_HIT*` (16), `PAGE_STATS_*` (3), `SCHED_STATS_*` (2), `STALL_*` (8), `REF_STATS_REF_BUSY`, `REF_TIMING_PB`, `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`, `SCHED_FAIR_CFG`, `SCHED_FR_DIR`, `SCHED_KNOBS` |

: Table 21.15: Registers that differ between the three maps

### Fields and reset values that differ from gabbro

| Register.field | diorite reset | gabbro reset |
|---|---|---|
| `STATUS.init_error` | 0x0 | hole in gabbro |
| `TIMINGS_RC_RCD_RP_RAS.tRAS` | 0x07 | 0x05 |
| `TIMINGS_RC_RCD_RP_RAS.tRC` | 0x0A | 0x06 |
| `TIMINGS_RFC_REFI.tREFI` | 0x0618 | 0x0270 |
| `TIMINGS_RFC_REFI.tRFC` | 0x0034 | 0x001B |
| `TIMINGS_RRD_FAW_WTR_CCD.tFAW` | 0x05 | 0x06 |
| `TIMINGS_RRD_FAW_WTR_CCD.tRRD` | 0x01 | 0x02 |
| `TIMINGS_RRD_FAW_WTR_CCD.tWTR` | 0x05 | 0x04 |
| `TIMINGS_CL_CWL_WR.CL` | hole in diorite | 0x00 |
| `TIMINGS_CL_CWL_WR.CWL` | hole in diorite | 0x00 |
| `TIMINGS_CL_CWL_WR.bl_dec` | hole in diorite | 0x0 |
| `TIMINGS_CL_CWL_WR.tWR` | 0x07 | 0x05 |
| `MR0.VAL` | 0x0210 | 0x0420 |
| `MR1.VAL` | 0x0001 | 0x0006 |
| `MR2.VAL` | 0x0000 | 0x0200 |
| `TIMINGS_RTP_RTW.tRTW` | 0x02 | 0x08 |
| `INIT_TIMING0.t_dll_wait` | 0x0096 | 0x0080 |
| `INIT_TIMING1.t_mrd_wait` | 0x02 | 0x04 |
| `DFI_PHASE.row_phase` | hole in diorite | 0x0 |
| `PHY_TIMING.t_phy_wrlat` | 0x00 | 0x01 |
| `PHY_TIMING.t_rddata_en` | 0x00 | 0x06 |
| `SCHED_POLICY.dual_issue` | 0x0 | 0x1 |
| `INIT_TIMING2.t_xpr_wait` | hole in diorite | 0x001C |
| `INIT_TIMING2.t_zqinit_wait` | 0x0100 | 0x0080 |
| `ZQ_CFG.t_zqcs` | 0x0020 | 0x0010 |
| `WRLVL_STATUS1.mr_wr` | hole in diorite | 0x00 |
| `ID.module_id` | 0xD6 | 0xD3 |

: Table 21.16: Field resets and holes of diorite against gabbro (registers present in both)

`ID.module_id` identifies the controller (0xD6 diorite, 0xD3 gabbro, 0xD5
andesite). The timing resets differ because they are the DDR4-1600 values at
200 MHz against gabbro's DDR3-800 at 100 MHz. `SCHED_POLICY.dual_issue` resets
0 because there is no row lane, and the register keeps its offset and layout
but has no effect (MC-066). `STATUS.init_error` is new on diorite
(andesite's). `PHY_TIMING.memtype` is read-write: 0 DDR4, 1 LPDDR4, and
LPDDR4 ends in `STATUS.init_error`.

### Fields and reset values that differ from andesite

| Register.field | diorite reset | andesite reset |
|---|---|---|
| `TIMINGS_RRD_FAW_WTR_CCD.tFAW` | 0x05 | 0x06 |
| `TIMINGS_RRD_FAW_WTR_CCD.tWTR` | 0x05 | 0x01 |
| `TIMINGS_CL_CWL_WR.tWR` | 0x07 | 0x03 |
| `TIMINGS_RTP_RTW.tRTW` | 0x02 | 0x08 |
| `INIT_TIMING1.t_mrd_wait` | 0x02 | 0x04 |
| `INIT_TIMING1.t_rfc_wait` | hole in diorite | 0x10 |
| `INIT_TIMING1.t_rp_wait` | hole in diorite | 0x08 |
| `PHY_TIMING.t_phy_wrdata` | 0x0 | hole in andesite |
| `SCHED_POLICY.age_thresh` | 0x04 | 0x00 |
| `SCHED_POLICY.dir_mode` | 0x0 | 0x1 |
| `SCHED_WR_WM.wr_batch_max` | 0xFF | 0x10 |
| `PAGE_POLICY_CFG.policy_mode` | 0x4 | 0x3 |
| `PAGE_TIMEOUT_CFG.tr_init` | 0x02 | 0x00 |
| `REF_CTRL.mode` | hole in diorite | 0x0 |
| `REF_CTRL.perbank_supported` | hole in diorite | 0x0 |
| `ID.module_id` | 0xD6 | 0xD5 |
| `ID.n_phases` | 0x04 | 0x02 |

: Table 21.17: Field resets and holes of diorite against andesite (registers present in both)

`ID.n_phases` is 4 on diorite (a 1:4 DFI) against 2 on andesite.
`PHY_TIMING` gains `t_phy_wrdata` [25:24] on diorite, because `diorite_core`
builds the write-data offset (Chapter 13); `odt_static` [28] is live on both
(reset 0x1), the static ODT window being in the shared `mc_dfi_4p0_plane`
since 2026-12-30. `SCHED_POLICY.dir_mode` resets 0 on diorite (read priority off)
and 1 on andesite, and `SCHED_WR_WM.wr_batch_max` reads 0xFF (the package
value `DIR_BATCH_MAX`, read-only) against andesite's writable 0x10.

## Open questions and stale comments

- `SCHED_POLICY.dual_issue` (resets 0), `DFI_PHASE.rd_phase`, `wr_phase` and
  `bl` have no effect on DDR4 yet (MC-066).
- `PHY_TIMING.t_rddata_en` and `t_phy_wrlat` reset to 0: there is no PHY whose
  values they would carry. The tRTW floor (Chapter 4) is computed from them.
- `ZQ_CFG.zq_enable` and `ZQ_INTERVAL` reset 0: ZQ is off out of reset.
- `INIT_TIMING2.t_xpr_wait` is a hole; the DDR4 CKE wait is
  `INIT_TIMING3.t_cke_wait`.
- The generated reference (`diorite_csr.md`) describes the same map; the RDL
  header comment (`diorite_csr.rdl:5-47`) is the author's account of the
  differences used above and agrees with the script's comparison.
