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

# Configuration: Parameters, Scheduler Settings and Reset Values

## Purpose

This chapter lists what configures diorite at build time: the design-point
package, the parameters of `diorite_top_geared` and `diorite_core`, and the
scheduler settings file. It then gives the table that ties the CSR reset values
to the core's parameters, and the verification that exists for them. Run-time
configuration is the register block (Chapter 21).

All paths are under `perf-efficient-ip/diorite-ddr4-lpddr4/rtl/`.

## The design-point package

`includes/diorite_pkg.sv` holds the numbers that are not configurable
(`diorite_pkg.sv:87`, "Not configurable"): a change is a new design point and a
new package, because several blocks size from them.

| Constant | Value | Line | Meaning |
|---|---|---|---|
| `DIORITE_NUM_RANKS` | 1 | 39 | one rank |
| `DIORITE_NUM_BANKS` | 16 | 40 | 4 bank groups x 4 banks, treated as 16 flat banks |
| `DIORITE_NUM_BG` | 4 | 41 | bank groups (the core's `HAS_BG` is 0, Chapter 5) |
| `DIORITE_ROW_WIDTH` | 15 | 42 | 32K rows, A0 to A14 |
| `DIORITE_COL_WIDTH` | 10 | 43 | 1K columns |
| `DIORITE_ADDR_WIDTH` | 18 | 44 | DDR4 A0 to A17 on the DFI address |
| `DIORITE_DFI_RATE` | 4 | 45 | the PHY's `nphases`; must match it |
| `DIORITE_DRAM_BEAT_WIDTH` | 64 | 48 | one DRAM beat |
| `DIORITE_DRAM_DEVICE_WIDTH` | 32 | 49 | the device-side word |
| `DIORITE_DRAM_BL` | 8 | 50 | JEDEC burst length 8 |
| `DIORITE_ACLK_MHZ` | 200 | 57 | controller clock |
| `DIORITE_DFI_MHZ` | 800 | 58 | DRAM CK, 1600 MT/s |
| `DIORITE_SEAM_N` | 16 | 67 | seam entries per direction |
| `DIORITE_WR_DATA_BUF_WORDS` | 16 | 71 | write-data buffer |
| `DIORITE_DIR_BATCH_MAX` | 255 | 74 | `SCHED_WR_WM.wr_batch_max` reads this |
| `DIORITE_RD_RET_BYPASS`, `DIORITE_RD_RET_FALLTHRU` | 1, 1 | 80, 81 | return-ring options |
| `DIORITE_STORE_HEAD_BYPASS`, `DIORITE_STORE_AR_DIRECT`, `DIORITE_STORE_POP_REG` | 1, 1, 0 | 82 to 84 | store options |

: Table 22.1: Design-point constants of `diorite_pkg`

## Parameters of `diorite_top_geared`

### Table 22.2: Parameters of diorite_top_geared (`diorite_top_geared.sv:52-127`)

| Parameter | Default | Line |
|---|---|---|
| `HOST_AXI_DATA_WIDTH` | `128` | 52 |
| `AXI_USER_WIDTH` | `8` | 53 |
| `AXI_ID_WIDTH` | `8` | 56 |
| `AXI_ADDR_WIDTH` | `32` | 57 |
| `NUM_RANKS` | `DIORITE_NUM_RANKS` | 58 |
| `NUM_CS` | `NUM_RANKS` | 59 |
| `NUM_BANKS` | `DIORITE_NUM_BANKS` | 60 |
| `ROW_WIDTH` | `DIORITE_ROW_WIDTH` | 61 |
| `COL_WIDTH` | `DIORITE_COL_WIDTH` | 62 |
| `NUM_BG` | `DIORITE_NUM_BG` | 63 |
| `ADDR_WIDTH` | `DIORITE_ADDR_WIDTH` | 64 |
| `DFI_RATE` | `DIORITE_DFI_RATE` | 65 |
| `DRAM_BEAT_WIDTH` | `DIORITE_DRAM_BEAT_WIDTH` | 66 |
| `DRAM_DEVICE_WIDTH` | `DIORITE_DRAM_DEVICE_WIDTH` | 67 |
| `DRAM_BL` | `DIORITE_DRAM_BL` | 68 |
| `NUM_ENTRIES` | `CFG_NUM_ENTRIES` | 69 |
| `RD_RET_DEPTH` | `32` | 70 |
| `CMD_DELAY` | `0` | 71 |
| `AGE_WIDTH` | `16` | 72 |
| `STORE_BACKEND` | `1` | 74 |
| `BANK_FIFO_DEPTH` | `8` | 75 |
| `HEAD2_EN` | `1'b1` | 76 |
| `DFI_CDC_EN` | `1'b1` | 77 |
| `AXI_SKID_DEPTH` | `2` | 79 |
| `HAS_PAGE_POLICY` | `CFG_HAS_PAGE_POLICY` | 80 |
| `BANK_CAP_MIXED` | `6` | 81 |
| `HAS_AGE` | `1'b1` | 84 |
| `PP_TIMEOUT_CLOSE` | `CFG_PP_TIMEOUT_CLOSE` | 85 |
| `BANK_TW` | `CFG_BANK_TW` | 86 |
| `BANK_EVT_REG` | `CFG_BANK_EVT_REG` | 87 |
| `NARROW_EN` | `1'b0` | 88 |
| `DIORITE_PERF_CNT` | `1'b0` | 90 |
| `HAS_MON` | `1'b0` | 92 |
| `MON_ACLK_MHZ` | `DIORITE_ACLK_MHZ` | 93 |
| `MON_UNIT_ID` | `8'h20` | 94 |
| `MON_AGENT_RD` | `16'h0010` | 95 |
| `MON_AGENT_WR` | `16'h0011` | 96 |
| `MON_AGENT_CORE` | `16'h0012` | 97 |
| `DFI_CMD_FIFO_DEPTH` | `8` | 98 |
| `DFI_WD_FIFO_DEPTH` | `16` | 99 |
| `DFI_RD_FIFO_DEPTH` | `4` | 100 |
| `DIR_BATCH_MAX` | `DIORITE_DIR_BATCH_MAX` | 101 |
| `FIXED_TIMINGS` | `1'b0` | 102 |
| `T_RCD` | `3` | 104 |
| `T_RP` | `3` | 104 |
| `T_RAS` | `7` | 104 |
| `T_RC` | `10` | 105 |
| `T_WR` | `7` | 105 |
| `T_RTP` | `2` | 105 |
| `T_FAW` | `5` | 106 |
| `T_RRD` | `1` | 106 |
| `T_WTR` | `5` | 106 |
| `T_RTW` | `2` | 107 |
| `T_CCD` | `1` | 107 |
| `T_RRD_L` | `2` | 108 |
| `T_CCD_L` | `2` | 108 |
| `T_RFC` | `52` | 109 |
| `T_RFC_2X` | `32` | 109 |
| `T_RFC_4X` | `22` | 109 |
| `T_RP_AP_RD` | `3` | 110 |
| `T_RP_AP_WR` | `3` | 110 |

Parameters from `DW` on are derived widths and are not overridden. The
width-gearing parameter is `HOST_AXI_DATA_WIDTH`; the top builds a converter
pair when it differs from the 256-bit core width (Chapter 4). A width other
than 64, 128, 256 or 512 trips the guard `g_bad_width` (`:234-237`).
`FIXED_TIMINGS` 1 replaces the `TIMINGS_*` registers by the `T_*` constants, which the registers then read back. tREFI is a register in every build: the interval halves above 85 C, so it is not a constant of the part. diorite has no board, so the constants are the simulation design point.

## Parameters of `diorite_core`

### Table 22.3: Parameters of diorite_core (`diorite_core.sv:77-183`)

| Parameter | Default | Line |
|---|---|---|
| `AXI_ID_WIDTH` | `8` | 83 |
| `AXI_ADDR_WIDTH` | `32` | 84 |
| `NUM_RANKS` | `DIORITE_NUM_RANKS` | 85 |
| `NUM_CS` | `NUM_RANKS` | 86 |
| `NUM_BANKS` | `DIORITE_NUM_BANKS` | 87 |
| `NUM_BG` | `DIORITE_NUM_BG` | 88 |
| `ROW_WIDTH` | `DIORITE_ROW_WIDTH` | 89 |
| `COL_WIDTH` | `DIORITE_COL_WIDTH` | 90 |
| `ADDR_WIDTH` | `DIORITE_ADDR_WIDTH` | 91 |
| `DFI_RATE` | `DIORITE_DFI_RATE` | 92 |
| `DRAM_BEAT_WIDTH` | `DIORITE_DRAM_BEAT_WIDTH` | 93 |
| `DRAM_DEVICE_WIDTH` | `DIORITE_DRAM_DEVICE_WIDTH` | 94 |
| `DRAM_BL` | `DIORITE_DRAM_BL` | 95 |
| `NUM_ENTRIES` | `CFG_NUM_ENTRIES` | 96 |
| `RD_RET_DEPTH` | `32` | 97 |
| `CMD_DELAY` | `0` | 98 |
| `AGE_WIDTH` | `16` | 99 |
| `FAST_REARM_SPAN` | `CFG_FAST_REARM_SPAN` | 101 |
| `STORE_BACKEND` | `1` | 104 |
| `STORE_QUEUES` | `0` | 107 |
| `BANK_FIFO_DEPTH` | `8` | 110 |
| `HEAD2_EN` | `1'b1` | 111 |
| `DFI_CDC_EN` | `1'b1` | 113 |
| `AXI_SKID_DEPTH` | `2` | 115 |
| `NARROW_EN` | `1'b0` | 116 |
| `HAS_PAGE_POLICY` | `CFG_HAS_PAGE_POLICY` | 118 |
| `BANK_CAP_MIXED` | `6` | 119 |
| `HAS_AGE` | `1'b1` | 122 |
| `PP_TIMEOUT_CLOSE` | `CFG_PP_TIMEOUT_CLOSE` | 123 |
| `BANK_TW` | `CFG_BANK_TW` | 126 |
| `BANK_EVT_REG` | `CFG_BANK_EVT_REG` | 127 |
| `DIORITE_PERF_CNT` | `1'b0` | 129 |
| `HAS_MON` | `1'b0` | 131 |
| `MON_ACLK_MHZ` | `DIORITE_ACLK_MHZ` | 132 |
| `MON_UNIT_ID` | `8'h20` | 133 |
| `MON_AGENT_RD` | `16'h0010` | 134 |
| `MON_AGENT_WR` | `16'h0011` | 135 |
| `MON_AGENT_CORE` | `16'h0012` | 136 |
| `DFI_CMD_FIFO_DEPTH` | `8` | 138 |
| `DFI_WD_FIFO_DEPTH` | `16` | 140 |
| `DFI_RD_FIFO_DEPTH` | `4` | 142 |
| `FIXED_TIMINGS` | `1'b0` | 154 |
| `T_RCD` | `3` | 155 |
| `T_RP` | `3` | 155 |
| `T_RAS` | `7` | 155 |
| `T_RC` | `10` | 156 |
| `T_WR` | `7` | 156 |
| `T_RTP` | `2` | 156 |
| `T_FAW` | `5` | 157 |
| `T_RRD` | `1` | 157 |
| `T_WTR` | `5` | 157 |
| `T_RTW` | `2` | 158 |
| `T_CCD` | `1` | 158 |
| `T_RRD_L` | `2` | 159 |
| `T_CCD_L` | `2` | 159 |
| `T_RFC` | `52` | 160 |
| `T_RFC_2X` | `32` | 160 |
| `T_RFC_4X` | `22` | 160 |
| `T_RP_AP_RD` | `3` | 161 |
| `T_RP_AP_WR` | `3` | 161 |

The core's `NUM_ENTRIES` default is `CFG_NUM_ENTRIES`; the store is the
per-bank FIFO store (`STORE_BACKEND` 1), 8 deep per bank (`BANK_FIFO_DEPTH`),
with the second head record on (`HEAD2_EN`). The `T_*` defaults are the
DDR4-1600 values in `aclk` cycles at 200 MHz, each nanosecond minimum rounded
up (`diorite_csr.rdl:41-49`). The guard `g_bad_geo` (`diorite_core.sv:400`)
rejects a geometry the 16-flat-bank structure cannot hold (BUG-026).
`DIORITE_PERF_CNT` and `HAS_MON` default to 0 (Chapter 18).

## Scheduler settings: `diorite_sched_cfg.svh`

`includes/diorite_sched_cfg.svh` carries one line per scheduler setting, the
same names in the same order in every controller's file, so drift is one diff
away (`diorite_sched_cfg.svh:3-7`). Every `CFG_X` is bound by the controller's
`mc_scheduler_plane` instance as `.X(CFG_X)` (MC-063), and the common-ip test
`test_mc_sched_cfg_alignment` holds the binding. The reference controller is
granite; a value that differs carries a DRIFT comment. diorite has 57
settings, granite's values except for two, both forced by the DDR4 stack.

### Table 22.4: Scheduler settings of diorite (`diorite_sched_cfg.svh`, DRIFT lines against granite)

| Setting | Value | Line | Differs from granite |
|---|---|---|---|
| `CFG_NUM_ENTRIES` | `16` | 18 | DRIFT (granite 8): DDR4 revisits a bank no faster than DDR3 in controller cycles, so diorite starts from gabbro's pool of 16 and, once it has a core, gabbro's 8-deep queues (BANK_FIFO_DEPTH); a 16-bank device may need 32; not measured, to be priced in the model first |
| `CFG_SCHED_CORE` | `1` | 19 | no |
| `CFG_HEAD_EXACT` | `1'b0` | 20 | no |
| `CFG_CAM_LOOKUP` | `0` | 21 | no |
| `CFG_REC_LOCK` | `1'b0` | 22 | no |
| `CFG_GATED_ROW` | `1'b0` | 23 | no |
| `CFG_DUAL_ISSUE` | `1'b0` | 25 | DRIFT (granite 1'b1): mc_dfi_4p0_plane has no row-lane port and takes one command per DFI cycle, so a second command per cycle has nowhere to go (MC-066) |
| `CFG_FAST_RD_RELEASE` | `1'b1` | 26 | no |
| `CFG_FAST_REARM_SPAN` | `1'b1` | 27 | no |
| `CFG_CLOSE_ON_DRAIN` | `1'b1` | 29 | no |
| `CFG_BANK_AP_DRAIN_ARMED` | `1'b0` | 30 | no |
| `CFG_BANK_DRAIN_CLOSE_ARMED` | `1'b0` | 31 | no |
| `CFG_BANK_AP_SIBLING_HOLD` | `1'b1` | 32 | no |
| `CFG_BANK_ROW_FIRE_STALE` | `1'b0` | 33 | no |
| `CFG_LANE_AGED` | `1'b0` | 34 | no |
| `CFG_PRE_COURTESY_AGED` | `1'b0` | 35 | no |
| `CFG_RESTART_QUIESCE` | `1'b0` | 36 | no |
| `CFG_HAS_RD_PRIO` | `1'b1` | 38 | no |
| `CFG_RD_PRIO_EN` | `1'b0` | 39 | no |
| `CFG_WR_STARVE` | `512` | 40 | no |
| `CFG_WR_BURST` | `128` | 41 | no |
| `CFG_DIR_OWNS_ROWS` | `1'b1` | 42 | no |
| `CFG_DIR_HOLD_IDLE` | `8` | 43 | no |
| `CFG_DIR_ADAPT` | `1'b0` | 44 | no |
| `CFG_DIR_WR_HI` | `0` | 45 | no |
| `CFG_DIR_WR_LO` | `0` | 46 | no |
| `CFG_DIR_IDLE` | `0` | 47 | no |
| `CFG_DIR_STARVE` | `0` | 48 | no |
| `CFG_HAS_STREAK_CAP` | `1'b0` | 50 | no |
| `CFG_STREAK_COL_N` | `2048` | 51 | no |
| `CFG_REC_FAIR_AGE` | `0` | 52 | no |
| `CFG_FAIR_CAP` | `0` | 53 | no |
| `CFG_HAS_PAGE_POLICY` | `1'b1` | 55 | no |
| `CFG_PP_TIMEOUT_CLOSE` | `1'b1` | 56 | no |
| `CFG_PP_TELEMETRY` | `1'b0` | 57 | no |
| `CFG_PP_OPEN_DRAIN_ARM` | `1'b0` | 58 | no |
| `CFG_DEMAND_PIPE` | `1'b0` | 59 | no |
| `CFG_BANK_TW` | `5` | 61 | no |
| `CFG_BANK_EVT_REG` | `1'b1` | 62 | no |
| `CFG_HAS_STALL_STATS` | `1'b0` | 63 | no |
| `CFG_RUNTIME_POLICY_KNOBS` | `1'b0` | 65 | no |
| `CFG_RUNTIME_PICK_MODES` | `1'b1` | 67 | no |
| `CFG_PREPICK_AP_LAST` | `1'b1` | 68 | no |
| `CFG_AP_NEXT_ROW_EARLY` | `1'b0` | 69 | no |
| `CFG_AP_GUARD_SAME_ROW` | `1'b0` | 70 | no |
| `CFG_PRE_EARLY` | `1'b0` | 71 | no |
| `CFG_AP_ON_CONFLICT` | `1'b0` | 72 | no |
| `CFG_FR_AP_DRAIN_OPEN` | `1'b0` | 73 | no |
| `CFG_FR_ANRE_LANE` | `1'b0` | 74 | no |
| `CFG_FR_REF_EARLY` | `1'b0` | 75 | no |
| `CFG_FR_PRE_HOLD_HIT` | `1'b0` | 76 | no |
| `CFG_FR_FAST_CLASSIFY` | `1'b0` | 77 | no |
| `CFG_FR_RD_PRIO` | `1'b0` | 78 | no |
| `CFG_FR_WR_STARVE` | `512` | 79 | no |
| `CFG_FR_WR_BURST` | `128` | 80 | no |
| `CFG_FR_DIR_IDLE` | `32` | 81 | no |
| `CFG_ROW_HIT_HELD` | `1'b0` | 82 | no |

The two DRIFT lines: `CFG_NUM_ENTRIES` is 16 (granite 8) because a 16-bank
device may need the larger pool and the value is not yet measured (MC-065);
`CFG_DUAL_ISSUE` is 0 (granite 1) because `mc_dfi_4p0_plane` has no row-lane
port (MC-066). `CFG_RUNTIME_PICK_MODES` is 1 and `CFG_RUNTIME_POLICY_KNOBS` is 0 (lines 65 and 67 of the settings file): the policy knobs of andesite's `SCHED_KNOBS` are not built, consistent with `SCHED_KNOBS` being a hole in the map.

## CSR reset equals core parameter

The CSR reset values are the design point, and the register-reset values of the
timings must equal the core's `T_*` defaults, so that a build with
`FIXED_TIMINGS` 0 and one with 1 behave alike out of reset. The testbench class
holds this table (`dv/tbclasses/diorite_top_tb.py:52-72`, `RESET_EQ_CORE_T`) and
`test_diorite_top_geared.py:148` asserts every row at run time. The values here
are the reset values from the generated map against the core parameter
defaults; every row matches.

### Table 22.5: CSR reset values against the core `T_*` defaults

| Register.field | Offset | Reset | Core parameter | Core default |
|---|---|---|---|---|
| `TIMINGS_RC_RCD_RP_RAS.tRC` | 0x010 | 10 (0xA) | `T_RC` | 10 |
| `TIMINGS_RC_RCD_RP_RAS.tRCD` | 0x010 | 3 (0x3) | `T_RCD` | 3 |
| `TIMINGS_RC_RCD_RP_RAS.tRP` | 0x010 | 3 (0x3) | `T_RP` | 3 |
| `TIMINGS_RC_RCD_RP_RAS.tRAS` | 0x010 | 7 (0x7) | `T_RAS` | 7 |
| `TIMINGS_RFC_REFI.tRFC` | 0x014 | 52 (0x34) | `T_RFC` | 52 |
| `TIMINGS_RFC_FGR.tRFC_2x` | 0x254 | 32 (0x20) | `T_RFC_2X` | 32 |
| `TIMINGS_RFC_FGR.tRFC_4x` | 0x254 | 22 (0x16) | `T_RFC_4X` | 22 |
| `TIMINGS_RFC_REFI.tREFI` | 0x014 | 1560 (0x618) | none (always the register) | |
| `TIMINGS_RRD_FAW_WTR_CCD.tRRD` | 0x018 | 1 (0x1) | `T_RRD` | 1 |
| `TIMINGS_RRD_FAW_WTR_CCD.tFAW` | 0x018 | 5 (0x5) | `T_FAW` | 5 |
| `TIMINGS_RRD_FAW_WTR_CCD.tWTR` | 0x018 | 5 (0x5) | `T_WTR` | 5 |
| `TIMINGS_RRD_FAW_WTR_CCD.tCCD` | 0x018 | 1 (0x1) | `T_CCD` | 1 |
| `TIMINGS_CL_CWL_WR.tWR` | 0x01C | 7 (0x7) | `T_WR` | 7 |
| `TIMINGS_RTP_RTW.tRTP` | 0x054 | 2 (0x2) | `T_RTP` | 2 |
| `TIMINGS_RTP_RTW.tRTW` | 0x054 | 2 (0x2) | `T_RTW` | 2 |
| `TIMINGS_RP_AP.tRP_AP_RD` | 0x078 | 3 (0x3) | `T_RP_AP_RD` | 3 |
| `TIMINGS_RP_AP.tRP_AP_WR` | 0x078 | 3 (0x3) | `T_RP_AP_WR` | 3 |
| `TIMINGS_BG_LS.tCCD_L` | 0x24C | 2 (0x2) | `T_CCD_L` | 2 |
| `TIMINGS_BG_LS.tCCD_S` | 0x24C | 1 (0x1) | `T_CCD` | 1 |
| `TIMINGS_BG_LS.tRRD_L` | 0x24C | 2 (0x2) | `T_RRD_L` | 2 |
| `TIMINGS_BG_LS.tRRD_S` | 0x24C | 1 (0x1) | `T_RRD` | 1 |

`TIMINGS_RTP_RTW.tRTW` was missing from this table until BUG-030: the register
reset 8 while the core's `T_RTW` is 2. The top also floors the effective tRTW
from the PHY delays (Chapter 4, `diorite_top_geared.sv:631-642`).

## Verification that exists

| Suite | What it covers | Level run |
|---|---|---|
| `dv/tests/macro/test_diorite_csr_map.py` | `test_diorite_csr_map`: the generated map's names, offsets, resets, reserved fields; `test_diorite_mr_resets_are_a_valid_ddr4_1600_set`: the MR0..MR6 reset images | func |
| `dv/tests/macro/test_diorite_sched_binding.py` | every policy parameter is bound from `diorite_sched_cfg.svh` | func |
| `dv/tests/macro/test_diorite_store_sched_planes.py` | the shared store and scheduler macro bench at diorite's binding | func |
| `dv/tests/top/test_diorite_core.py` | `diorite_core` cells init, data, data_1clk, refresh, zq, ddr4_encoding, bank_groups (func); init and data (gate) | func |
| `dv/tests/top/test_diorite_top_geared.py` | `diorite_top_geared` cells init, data (128-bit host, clock crossing on), data_h256 (256-bit host, one clock), zq (ZQ on, interval 150); func, gate is init and data | func |

: Table 22.6: Diorite verification suites

Results of 2026-12-29 at the func level: macro 5 and top 11 passed; Verilator
lint reports no error on `diorite_core` and `diorite_top_geared`. The tests
named above are the ones that exist; **not run**: the FULL level, formal
proofs, synthesis, timing, any board. diorite has no formal harness and no
board rig.

## Open questions and stale comments

- `perf-efficient-ip/diorite-ddr4-lpddr4/README.md` and
  `config/product_config.md` are pointer files since 2026-12-30; the
  controller has RTL and passing func-level suites.
- ISSUE-037: andesite's fub suite has 15 standing failures; diorite's own
  suites do not run those blocks.
- The reset values are a simulation point, not a board point; a board point
  needs its own register program (no board yet).
