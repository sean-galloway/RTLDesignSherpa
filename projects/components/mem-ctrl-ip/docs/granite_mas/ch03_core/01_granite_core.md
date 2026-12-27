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

# The Core, `granite_core`

## Purpose

`granite_core` is the granite controller with no CSR block and no width
gearing: a fixed-width AXI4 slave on one side, the DFI 2.1 pin bus on the
other, and every configuration value as a plain input port
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:176-314`).
It is a composition of common-ip planes. granite owns no RTL block below
this file other than the package `granite_pkg`
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/filelists/top/granite.f:1-32`).
The CSR block that drives the configuration ports is in the top
([Chapter 4](../ch02_top/01_granite_top_geared.md)).

In this chapter a bare line number such as `:493` is a line of
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv` in commit acdf31cdd with the memory-controllers MC-058 change set applied (the documented tree, [Document information](../ch00_front_matter/00_document_info.md)). "Board" values are the Nexys A7 1:2 build at 75 MHz, traced in
[Chapter 15](../ch09_configuration/01_builds.md).

## Composition

### Instance list

Table 5.1 lists every instance in `granite_core`, in source order. Module
files are under `projects/components/mem-ctrl-ip/common-ip/rtl/`. Exactly
one store row (instances 2, 3 or 4 and 5) is built in any configuration.

| # | Instance | Module | File | Built when | Role | Covered in |
|---|---|---|---|---|---|---|
| 1 | `u_axi_plane` | `mc_axi4_plane` | `macro/mc_axi4_plane.sv` | always (`:493-625`) | Host AXI4 slave: AW/W/AR intakes, address mapping, write-done to B, read-return ring | [4.1](../ch04_host_and_store/01_axi4_plane.md) |
| 2 | `g_dir_store.u_dir_store` | `mc_dir_fifo_store` | `fub/mc_dir_fifo_store.sv` | `STORE_BACKEND == 2` (`:634-749`) | One in-order queue per direction with a bank-prepare register (the aplite store) | [4.2](../ch04_host_and_store/02_store.md) |
| 3 | `g_fifo_store.u_fifo_store` | `mc_bank_fifo_store` | `fub/mc_bank_fifo_store.sv` | `STORE_BACKEND` not 0 and not 2 (`:750-866`) | The per-bank FIFO store: per-(direction, bank) queues, head and head2 records, write-beat RAM | [4.2](../ch04_host_and_store/02_store.md) |
| 4 | `g_entry_store.u_entry_store` | `mc_xddr2_entry_store` | `fub/mc_xddr2_entry_store.sv` | `STORE_BACKEND == 0` (`:867-965`) | Flat in-order entry pool with the N x N age matrix | [4.2](../ch04_host_and_store/02_store.md) |
| 5 | `g_entry_store.u_wr_heads`, `g_entry_store.u_rd_heads` | `mc_bank_head_records` | `fub/mc_bank_head_records.sv` | `STORE_BACKEND == 0` (`:968-1010`) | Per-bank head records derived from the entry store's vectors, one per direction | [4.2](../ch04_host_and_store/02_store.md) |
| 6 | `u_init_plane` | `mc_init_plane` | `macro/mc_init_plane.sv` | always (`:1016-1049`) | JEDEC init sequence, mode-register shadow and CL/CWL/BL decode, DFI init handshake | [6.1](../ch06_init_training_dfi/01_init_plane.md) |
| 7 | `u_sched_plane` | `mc_scheduler_plane` | `macro/mc_scheduler_plane.sv` | always (`:1054-1265`) | BANK_PICK pick core, bank and global timers, refresh, page policy, maintenance slot, command release | [5.1](../ch05_scheduler/01_scheduler_plane.md) |
| 8 | `u_train_plane` | `mc_training_plane` | `macro/mc_training_plane.sv` | always (`:1270-1313`); its LPDDR2 clients only at `HAS_LPDDR2` 1 | LPDDR2 ZQ calibration and DQ calibration clients on the maintenance slot | [6.2](../ch06_init_training_dfi/02_training_plane.md) |
| 9 | `u_dfi_plane` | `mc_dfi_2p1_plane` | `macro/mc_dfi_2p1_plane.sv` | always (`:1347-1418`) | Command formatter, write serializer, read aligner, the optional `aclk`/`dfi_clk` crossing | [6.3](../ch06_init_training_dfi/03_dfi_2p1_plane.md) |
| 10 | `g_perf.u_perf` | `mc_perf_counters` | `fub/mc_perf_counters.sv` | `GRANITE_PERF_CNT == 1` (`:1435-1497`) | Command, row-outcome, read-queue and read-latency counters with a snapshot | [7.1](../ch07_observability/01_perf_counters.md) |
| 10a | `g_perf.u_age_perf` | `mc_age_perf_counters` | `fub/mc_age_perf_counters.sv` | `GRANITE_PERF_CNT == 1` (`:1483-1491`) | Pool-age counters on the same snap: retirements out of age order, queue heads at age 0 (MC-058, 2026-12-26) | [7.1](../ch07_observability/01_perf_counters.md) |
| 11 | `u_ocelus_plane` | `mc_ocelus_plane` | `macro/mc_ocelus_plane.sv` | always (`:1503-1595`); its contents only at `HAS_MON` 1 | AXI port monitors, internal-event monitor, AXI4-Lite packet writer | [7.2](../ch07_observability/02_ocelus_plane.md) |

: Table 5.1: `granite_core` instances

`mc_ocelus_plane` is instantiated unconditionally and gates its own contents
with an internal `generate if (HAS_MON)`; at `HAS_MON` 0 its outputs are tied
to 0 and the AXI4-Lite master idles
(`common-ip/rtl/macro/mc_ocelus_plane.sv:36,165`). No `mc_storage_plane` and
no `mc_ras_plane` is instantiated; the RAS plane is absent by omission, not
by a parameter (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv:135-139`).

The board build (`STORE_BACKEND` 1, `GRANITE_PERF_CNT` 0, `HAS_MON` 0,
`HAS_LPDDR2` 0) therefore elaborates instances 1, 3, 6, 7, 8 (shell only), 9
and 11 (empty shell).

### How the planes connect

The nets between the planes, by interface
(`:366-488`):

| Interface | From | To | Nets |
|---|---|---|---|
| AW push, W data, write done | `u_axi_plane` | store | `aw_push_*`, `wd_*`, `wr_done_*` (`:465-472`) |
| AR push, return-ring ticket, read issue | `u_axi_plane` | store | `ar_push_*`, `rt_alloc_*`, `rd_iss_*`, `rd_cam_ins_ready` (`:481-488`) |
| Snarf probe | `u_axi_plane` | store | `snarf_*` (`:474-480`); idle at `HAS_SNARF` 0 |
| Head records | store | `u_sched_plane` | `w_wr_head`, `w_wr_head2`, `w_rd_head`, `w_rd_head2` (`:378`) |
| Per-entry vectors (FR-FCFS form) | store | `u_sched_plane` | `w_{wr,rd}_sch_*` (`:367-377`); driven 0 by the FIFO and direction stores |
| Commit / issue | `u_sched_plane` | store | `w_wr_commit_*`, `w_rd_issue_*`, `w_wr_cmt_cand`, `w_rd_iss_cand`, `w_cand_bank`, `w_cand_second` (`:381-388`) |
| Bank image | `u_sched_plane` | store, perf | `w_bank_row_active`, `w_bank_open_row` (`:379-380`); rank 0 is used |
| Commit write data | store | `u_dfi_plane` | `w_cm_*` (`:391-393`) |
| Read return | `u_dfi_plane` | `u_axi_plane` | `w_ret_*`, `w_rd_ret_busy` (`:396-399`) |
| Command stream | `u_sched_plane` | `u_dfi_plane` | `w_cmd_*`, `w_cmd2_*`, packed into `w_cmd_data` (`:402-424`) |
| Init commands | `u_init_plane` | `u_sched_plane` | `w_init_cmd_*` (`:459-462`) |
| Init handshake | `u_init_plane` | `u_dfi_plane` | `w_init_start`, `w_init_complete` (`:447`) |
| Maintenance slot | `u_train_plane` | `u_sched_plane` | `w_trn_*`, `w_cal_busy` (`:434-439`) |
| Calibration sideband | `u_dfi_plane` | `u_train_plane` | `w_cal_expect`, `w_cal_data`, `w_cal_valid` (`:442-444`) |
| Pick event | `u_sched_plane` | `u_perf` | `w_pick_evt` (`:417`) |
| Internal events | several | `u_ocelus_plane` | `w_ev_*` (`:449-456`) |

: Table 5.2: Inter-plane interfaces

## Parameters

Every parameter of `granite_core`, grouped. "Default" is the core's own
default; "Board" is the value the 1:2 board build elaborates.

### Geometry and AXI widths

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `AXI_ID_WIDTH` | 8 | 8 | AXI ID width (`:29`) |
| `AXI_ADDR_WIDTH` | 32 | 32 | AXI address width (`:30`) |
| `NUM_RANKS` | 1 | 1 | Ranks; the store and bank image use rank 0 only (`:31`, `:716`, `:830`) |
| `NUM_BANKS` | 8 | 8 | Banks per rank (`:32`) |
| `ROW_WIDTH` | 14 | 13 | Row address bits (`:33`) |
| `COL_WIDTH` | 10 | 10 | Column address bits (`:34`) |
| `DFI_RATE` | 2 | 2 | DFI phases per controller clock (`:35`) |
| `DRAM_BEAT_WIDTH` | 64 | 32 | Data bits per DFI phase (`:36`) |
| `DRAM_DEVICE_WIDTH` | `DRAM_BEAT_WIDTH` | 16 | DRAM DQ width; the beat-to-device ratio sets `BL_SHIFT` (`:37`) |
| `DRAM_BL` | 8 | 4 | JEDEC burst length (`:38`) |

: Table 5.3: Geometry parameters

### Store

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `NUM_ENTRIES` | `GRANITE_SEAM_N` (16) | 16 | Slots per direction in the store; also the AXI plane's `NUM_ENTRIES` and `N_SRAM_SLOTS` (`:39`, `:505-506`) |
| `STORE_BACKEND` | 1 | 1 | Store selection, section 5.4.1 (`:50-61`) |
| `PREP_WIN` | 4 | 4 (inert) | `STORE_BACKEND` 2 only: bank-prepare window behind the head (`:62-65`, `:645`) |
| `PREP_WIN_MAX` | 4 | 4 (inert) | `STORE_BACKEND` 2 only: build ceiling of `PREP_WIN` (`:66`) |
| `RD_RET_FIFO` | `STORE_BACKEND == 2` | 0 | Read return through a plain FIFO instead of the reorder ring; forces the ring's bypass, fall-through and merge mark off (`:67-73`, `:514-517`) |
| `BANK_FIFO_DEPTH` | 0 | 0 | FIFO store queue depth per (direction, bank); 0 = `NUM_ENTRIES` (`:81`) |
| `HEAD2_EN` | 1 | 1 | FIFO and direction stores: expose a second record per bank (`:82`) |
| `BANK_CAP_MIXED` | 6 | 6 | FIFO store: per-bank cap while the other direction holds entries; 0 = off (`:96`) |
| `HAS_AGE` | 1 | 1 | FIFO store pool age: oldest first across the 16 bank queues, the pick's tie-break (CSR `SCHED_POLICY.age_thresh`, reset 4); 0 compiles the ages out (`:97`; memory-controllers MC-058, the Micro Architect 2026-12-25) |
| `LANE_AGED` | 0 | 0 | The row lane's tie-break reads the store's aged set; 0 = it ignores the age (`:98-102`; MC-058) |
| `PRE_COURTESY_AGED` | 0 | 0 | An aged candidate lifts the precharge courtesy; 0 = the courtesy ignores the age (`:103-107`; MC-058) |
| `STORE_MERGE_EN` | 0 | 0 | FIFO store write combining and read shadowing; 0 = every access its own entry (`:111`) |

: Table 5.4: Store parameters

### Scheduler

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `SCHED_CORE` | `MC_SCHED_BANK_PICK` | BANK_PICK | Pick core of `mc_scheduler_plane` (`:43-48`, `:1083`) |
| `FAST_REARM_SPAN` | `GRANITE_FAST_REARM_SPAN` (1) | 1 | Fast read release re-arm rule: 1 = span rule, 0 = idle-run rule (memory-controllers BUG-009) (`:49`, `:1070`) |
| `DUAL_ISSUE` | 1 | 1 | Row lane: a demand ACT / PRE in the same DFI word as a column (memory-controllers MC-014); widens the command word (`:74-80`, `:318`) |
| `HAS_PAGE_POLICY` | 1 | 1 | Runtime page-policy engine (`:95`) |
| `PP_TIMEOUT_CLOSE` | 1 | 1 | Page-policy idle-timeout close timers (`:108`) |
| `BANK_TW` | 5 | 5 | Per-bank timer width (`:109`) |
| `BANK_EVT_REG` | 1 | 1 | Bank timer counters load one register after the fire strobe (`:110`) |
| `CMD_DELAY` | 0 | 0 | Command release lead over write data; 0 selects `CMD_DELAY_EFF = 5 + 2 * BURST_WORDS` (`:41`, `:323`) |
| `AGE_WIDTH` | 16 | 16 | Age counter width in the AXI and scheduler planes (`:42`) |

: Table 5.5: Scheduler parameters

### AXI plane

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `RD_RET_DEPTH` | 32 | 64 | Reads in flight: return-ring tickets; also the DFI plane's `RD_MAX_OUTSTANDING` (`:40`, `:507`, `:1361`) |
| `HAS_SNARF` | 0 | 0 | Snarf probe, staged admit and source arbiter in the read intake (`:90`) |
| `NARROW_EN` | 0 | 0 | Narrow-transfer pack behind the host edge (`:112`) |
| `INTAKE_FIFO_DEPTH` | 0 | 0 | Read-data and write-data FIFOs in the intakes; 0 = none (`:91`, `:518-519`) |
| `AXI_SKID_DEPTH` | 2 | 2 | R and W skid depth in the AXI slave shells, 2..8 (`:92`, `:520-521`) |
| `SHARED_ADDR_MAP` | 0 | 0 | One address mapper shared by both intakes (`:93`) |

: Table 5.6: AXI plane parameters

### DFI and training

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `HAS_LPDDR2` | 1 | 0 | Builds the LPDDR2 ZQ and DQ calibration clients and the DFI calibration capture (`:83-87`, `:1276-1277`, `:1360`) |
| `DFI_CDC_EN` | 1 | 0 | 1 = asynchronous `aclk` / `dfi_clk` crossing in the DFI plane; 0 = one clock, synchronous FIFOs (`:88`) |
| `DFI_CMD_FIFO_DEPTH` | 4 | 4 | DFI command FIFO; raised to 32 on a crossing build (`:126`, `:1344-1345`) |
| `DFI_WD_FIFO_DEPTH` | 16 | 16 | DFI write-data FIFO; raised on a crossing build (`:127`, `:1333-1335`) |
| `DFI_RD_FIFO_DEPTH` | 4 | 4 | DFI read-return FIFO, same-clock builds only (`:128-131`, `:1323-1324`) |

: Table 5.7: DFI and training parameters

### Timings

`FIXED_TIMINGS` (default 0, board 0) selects compile-time JEDEC timings: at
1 the scheduler sees the `T_*` constants and the TIMINGS CSR inputs are
ignored (`:132-141`, `:331-345`). The defaults are the Nexys A7 DDR2 part at
75 MHz with the board read-path alignment (`:137-140`).

| Parameter | Default (mc_clk cycles) | Replaces input |
|---|---|---|
| `T_RCD` | 2 | `t_rcd_i` |
| `T_RP` | 2 | `t_rp_i`, `t_rp_ap_rd_i`, `t_rp_ap_wr_i` |
| `T_RAS` | 4 | `t_ras_i` |
| `T_RC` | 5 | `t_rc_i` |
| `T_WR` | 4 | `t_wr_i` |
| `T_RTP` | 2 | `t_rtp_i` |
| `T_FAW` | 4 | `t_faw_i` |
| `T_RRD` | 2 | `t_rrd_i` |
| `T_WTR` | 4 | `t_wtr_i` |
| `T_RTW` | 20 | `t_rtw_i` |
| `T_CCD` | 1 | `t_ccd_i` (then floored to `BURST_WORDS`) |
| `T_REFI` | 585 | `t_refi_i` |
| `T_RFC` | 11 | `t_rfc_i` |

: Table 5.8: Compile-time timing constants (`:142-146`)

### Observability

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `GRANITE_PERF_CNT` | 0 | 0 | Builds `mc_perf_counters` and `mc_age_perf_counters`; 0 = `perf_stat_o` and `perf_age_stat_o` are 0 (`:113-116`) |
| `HAS_MON` | 0 | 0 | Builds the contents of `mc_ocelus_plane` (`:117-120`) |
| `MON_ACLK_MHZ` | 100 | 75 | Monitors' microsecond tick (`:121`) |
| `MON_UNIT_ID` | `8'h20` | `8'h20` | Ocelus unit ID (`:122`) |
| `MON_AGENT_RD` | `16'h0010` | `16'h0010` | Agent ID, read monitor (`:123`) |
| `MON_AGENT_WR` | `16'h0011` | `16'h0011` | Agent ID, write monitor (`:124`) |
| `MON_AGENT_CORE` | `16'h0012` | `16'h0012` | Agent ID, internal-event monitor (`:125`) |

: Table 5.9: Observability parameters

### Derived parameters and localparams

These are declared as parameters (overridable, but never overridden by the
top) or localparams. Board values for the 1:2 build and the 1:4 build
(`DFI_RATE` 4, `DRAM_BL` 8) are both given.

| Name | Expression | Board 1:2 | Board 1:4 | Line |
|---|---|---|---|---|
| `BYTE_OFFSET_WIDTH` | `$clog2(DRAM_DEVICE_WIDTH / 8)` | 1 | 1 | `:149` |
| `BL_SHIFT` | `$clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH)` if beat > device, else 0 | 1 | 1 | `:150-151` |
| `BL_PUMICE` | `DRAM_BL >> BL_SHIFT`: DFI phases per burst | 2 | 4 | `:152` |
| `BURST_WORDS` | `BL_PUMICE / DFI_RATE`, at least 1: controller words per burst | 1 | 1 | `:154` |
| `N_SUBCMD` | `DFI_RATE / BL_PUMICE` when larger, else 1 | 1 | 1 | `:155` |
| `SUB_COL_STRIDE` | `DRAM_BL` | 4 | 8 | `:156` |
| `SUB_PHASE_STRIDE` | `DFI_RATE / N_SUBCMD` when `N_SUBCMD` > 1, else 1 | 1 | 1 | `:157` |
| `DFI_DATA_WIDTH`, `DW` | `DRAM_BEAT_WIDTH * DFI_RATE` | 64 | 128 | `:159-160` |
| `SW`, `DFI_STRB_WIDTH` | `DW / 8` | 8 | 16 | `:161`, `:169` |
| `IW`, `AW` | `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH` | 8, 32 | 8, 32 | `:162-163` |
| `UW` | 1 (the top passes `AXI_USER_WIDTH`) | 8 | 8 | `:164` |
| `RKW` | `$clog2(NUM_RANKS)`, 1 at one rank | 1 | 1 | `:165` |
| `BKW` | `$clog2(NUM_BANKS)` | 3 | 3 | `:166` |
| `PHW` | `$clog2(DFI_RATE)`, 1 at `DFI_RATE` 1 | 1 | 2 | `:167` |
| `N_LU` | `NUM_BANKS` | 8 | 8 | `:168` |
| `DFI_EN_WIDTH`, `DFI_VALID_WIDTH` | `DFI_RATE` | 2 | 4 | `:170-171` |
| `DFI_ADDR_BUS_W` | `ROW_WIDTH * DFI_RATE` | 26 | 52 | `:172` |
| `DFI_BANK_BUS_W` | `BKW * DFI_RATE` | 6 | 12 | `:173` |
| `DFI_CTRL_BUS_W` | `DFI_RATE` | 2 | 4 | `:174` |
| `DFI_CS_BUS_W` | `NUM_RANKS * DFI_RATE` | 2 | 4 | `:175` |
| `PTRW` | `$clog2(NUM_ENTRIES)`: slot index width | 4 | 4 | `:316` |
| `CMD_DW` | `$bits(dram_op_e)` (5) + `RKW + BKW + ROW_WIDTH + COL_WIDTH + 2`, plus `2 + BKW + ROW_WIDTH` at `DUAL_ISSUE` | 52 | 52 | `:317-318` |
| `WD_DW` | `1 + DFI_STRB_WIDTH + DFI_DATA_WIDTH` | 73 | 145 | `:319` (declared, not used) |
| `RD_DW` | `1 + 2 + DFI_DATA_WIDTH` | 67 | 131 | `:320` (declared, not used) |
| `SUBW_MAX` | `$clog2(N_SUBCMD + 1)` | 1 | 1 | `:322` |
| `CMD_DELAY_EFF` | `5 + 2 * BURST_WORDS` at `CMD_DELAY` 0, else `CMD_DELAY` | 7 | 7 | `:323` |
| `DFI_RD_FIFO_EFF` | `DFI_RD_FIFO_DEPTH` if > 0 and no crossing, else `RD_RET_DEPTH * BURST_WORDS` | 4 | 4 | `:1323-1324` |
| `DFI_WD_FIFO_NEED` | `CMD_DELAY_EFF + 1 + BURST_WORDS` | 9 | 9 | `:1333` |
| `DFI_WD_FIFO_EFF` | `DFI_WD_FIFO_DEPTH` if no crossing or already >= need, else next power of two of need | 16 | 16 | `:1334-1335` |
| `DFI_CMD_FIFO_EFF` | `DFI_CMD_FIFO_DEPTH` if no crossing or >= 32, else 32 | 4 | 4 | `:1344-1345` |

: Table 5.10: Derived parameters and localparams

The width of `dram_op_e` is 5 bits
(`common-ip/rtl/includes/mc_common_pkg.sv:59-78`). `BL_PUMICE` keeps the
pumice name; it counts DFI phases per DRAM burst, since one DFI phase
carries `DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH` device beats.

### Fixed settings granite gives each plane

Besides its own parameters, `granite_core` hard-codes or package-sources a
setting on every plane. Table 5.11 lists all of them; the chapter of each
plane explains what each setting does.

| Instance | Parameter = value | Line |
|---|---|---|
| `u_axi_plane` | `AXI_DATA_WIDTH` = `DRAM_BEAT_WIDTH` = `DW`; `AXI_USER_WIDTH` = `UW`; `AXI_BEATS_PER_BURST` = `BURST_WORDS`; `N_SRAM_SLOTS` = `NUM_ENTRIES`; `N_SCHED_LU` = `N_LU`; `RD_AR_STAGE_REG` = `GRANITE_RD_AR_STAGE_REG` (1); `RD_MERGE_MARK_REG`, `RD_RET_BYPASS`, `RD_RET_FALLTHRU` = package value (1) unless `RD_RET_FIFO`, then 0; `RD_RET_FIFO`; `RD_FIFO_DEPTH` = `WDATA_FIFO_DEPTH` = `INTAKE_FIFO_DEPTH`; `SKID_DEPTH_R` = `SKID_DEPTH_W` = `AXI_SKID_DEPTH` | `:493-522` |
| `u_fifo_store` | `MERGE_EN` = `STORE_MERGE_EN`; `AXI_BEATS_PER_BURST` = `BURST_WORDS`; `WR_DATA_BUF_WORDS` = `GRANITE_WR_DATA_BUF_WORDS` (16, unused by the store); `HEAD_BYPASS` = 1; `AR_DIRECT` = 1; `POP_REG` = 0 (package) | `:754-772` |
| `u_dir_store` | `HEAD2_EN`, `PREP_WIN_MAX`, `prep_win_i` = `PREP_WIN` | `:644-657` |
| `u_entry_store` | `WR_DATA_BUF_WORDS` = 16 | `:878-888` |
| `u_wr_heads`, `u_rd_heads` | `NUM_ENTRIES`, `NUM_BANKS`, `ROW_WIDTH`; `u_rd_heads.sch_pend_i` = 0 | `:968-1010` |
| `u_init_plane` | `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH` | `:1016-1019` |
| `u_sched_plane` | `PP_TELEMETRY` = 0; `HAS_STALL_STATS` = 0; `CMD_DELAY` = `CMD_DELAY_EFF`; `FAST_RD_RELEASE` = 1; `FAST_REARM_SPAN`; `DIR_OWNS_ROWS` = 1; `DIR_HOLD_IDLE` = 8; `HAS_RD_PRIO` = 1; `HAS_ZQ` = 0; `HAS_INIT_SEQUENCER` = 0; `HAS_MODE_REGISTER` = 0; `MAINT_EXTRA_WIDTH` = 1; `CLOSE_ON_DRAIN` = 1; `BANK_AP_SIBLING_HOLD` = 1; `DUAL_ISSUE`; `SCHED_CORE`; `HAS_CMD_HISTORY` = 0; `REF_HAS_POSTPONE` = `REF_HAS_PULLIN` = `REF_HAS_REFPB` = `REF_HAS_DRAIN_BURST` = 0; `GATED_ROW` = (`STORE_BACKEND == 2`); `LANE_AGED`, `PRE_COURTESY_AGED` | `:1054-1091` |
| `u_train_plane` | `NUM_SLOTS` = 2; `EXTRA_WIDTH` = 1; `CAL_DATA_WIDTH` = `DW`; `HAS_LP_ZQ` = `HAS_LP_DQ_CAL` = `HAS_LPDDR2` | `:1270-1277` |
| `u_dfi_plane` | `DFI_BEATS_PER_BURST` = `BL_PUMICE`; `N_SUBCMD`, `SUB_COL_STRIDE`, `SUB_PHASE_STRIDE`, `SUBW_MAX`, `BURST_WORDS`; `HAS_CAL_CAPTURE` = `HAS_LPDDR2`; `RD_MAX_OUTSTANDING` = `RD_RET_DEPTH`; FIFO depths = the `*_EFF` values; `DFI_CDC_EN`; `CMD_FALLTHRU` = `GRANITE_DFI_CMD_FALLTHRU` (1); `CMD_HISTORY_EN` = 0; `HIST_T_RFC` = `HIST_T_RTW` = `HIST_T_WTR` = 0; `DUAL_ISSUE` | `:1347-1371` |
| `u_perf` | `NUM_BANKS`, `ROW_WIDTH`, `NUM_ENTRIES`, `AXI_ID_WIDTH`; `HEAD_LAG` = 1; `R_PER_ID` = 0 (R in AR order) | `:1436-1442` |
| `u_ocelus_plane` | `HAS_MON`; `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH`; `MON_ADDR_WIDTH` = 32; `ACLK_MHZ` = `MON_ACLK_MHZ`; `UNIT_ID`, `AGENT_RD/WR/CORE` | `:1503-1512` |

: Table 5.11: Settings `granite_core` gives each plane

The `GRANITE_*` package constants are listed with their meaning in
[Chapter 15](../ch09_configuration/01_builds.md). The internals behind each
setting are in the common MAS:
[`mc_axi4_plane`](../../../common-ip/docs/common_mas/ch02_axi4_plane/01_mc_axi4_plane.md),
[storage plane and stores](../../../common-ip/docs/common_mas/ch03_storage_plane/01_mc_storage_plane.md)
(sections "`mc_bank_fifo_store`", "`mc_xddr2_entry_store`",
"`mc_bank_head_records`"),
[`mc_scheduler_plane`](../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md)
(section 5.8.3 "BANK_PICK on the CAM stores"),
[`mc_training_plane`](../../../common-ip/docs/common_mas/ch05_training_plane/01_mc_training_plane.md),
[`mc_dfi_2p1_plane`](../../../common-ip/docs/common_mas/ch07_dfi_2p1_plane/01_mc_dfi_2p1_plane.md),
[`mc_init_plane`](../../../common-ip/docs/common_mas/ch10_init_plane/01_mc_init_plane.md),
[`mc_ocelus_plane` and `mc_perf_counters`](../../../common-ip/docs/common_mas/ch11_ocelus_plane/01_mc_ocelus_plane.md).

## Build-time options and elaboration checks

### `STORE_BACKEND`

| Value | Generate block | Store | Scheduler requirement | Notes |
|---|---|---|---|---|
| 1 (default, the product) | `g_fifo_store` | `mc_bank_fifo_store` | `SCHED_CORE` must be BANK_PICK, else `$error` (`:751-753`) | Drives the FR-FCFS vectors to 0 (`:854-866`) |
| 0 (alternative build) | `g_entry_store` | `mc_xddr2_entry_store` + two `mc_bank_head_records` | none: BANK_PICK reads the head records, FR-FCFS reads the vectors | No combiner: `rt_alloc_merge`, `rt_alloc_src`, both merge counters tied 0 (`:869-874`) |
| 2 (alternative build, aplite store) | `g_dir_store` | `mc_dir_fifo_store` | `SCHED_CORE` must be BANK_PICK, else `$error` (`:638-640`) | `STORE_MERGE_EN` must be 0, else `$error` (`:641-643`); scheduler `GATED_ROW` = 1 (`:1089`); `RD_RET_FIFO` defaults to 1 (`:73`); FR-FCFS vectors 0 (`:737-749`) |

: Table 5.12: Storage backends

Any `STORE_BACKEND` value other than 0 and 2 builds the FIFO store, because
the selection is `== 2`, then `!= 0`, then else (`:634`, `:750`, `:867`).

These three `$error` branches are the only elaboration checks in
`granite_core`. The top adds one more, the host-to-`DW` width ratio
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:201-205`).

### Other generate-time options

| Option | Effect at elaboration | Lines |
|---|---|---|
| `SCHED_CORE` | Selects the pick core inside `mc_scheduler_plane`; BANK_PICK (default) reads head records, FR-FCFS reads the per-entry vectors and is legal only with `STORE_BACKEND` 0 | `:48`, `:1083` |
| `DUAL_ISSUE` | `g_cmd2_word` vs `g_cmd1_word` (command word layout, 3.5.4); row lane in the scheduler and DFI planes; `cmd2_*` counted by the perf block | `:418-424`, `:1082`, `:1371`, `:1450-1451` |
| `HAS_LPDDR2` | Training plane builds `mc_lpddr2_zq_ctrl` and `mc_lpddr2_dq_cal`; DFI plane builds the calibration capture | `:1276-1277`, `:1360` |
| `DFI_CDC_EN` | DFI plane crossing on or off; at 1 the DFI FIFO depths are raised (3.3.8) | `:1323-1345`, `:1365` |
| `FIXED_TIMINGS` | Constant timing comparators; the CSR ports remain but are ignored | `:331-345` |
| `GRANITE_PERF_CNT` | `g_perf` (both counter blocks) vs `g_no_perf` (`perf_stat_o` and `perf_age_stat_o` = 0) | `:1435-1497` |
| `HAS_MON` | Contents of `mc_ocelus_plane` | `:1504` |
| `STORE_MERGE_EN`, `HAS_AGE`, `HEAD2_EN`, `BANK_FIFO_DEPTH`, `BANK_CAP_MIXED` | Inside the FIFO store | `:754-760` |
| `HAS_SNARF`, `NARROW_EN`, `INTAKE_FIFO_DEPTH`, `AXI_SKID_DEPTH`, `SHARED_ADDR_MAP`, `RD_RET_FIFO` | Inside the AXI plane | `:510-522` |
| `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE`, `BANK_TW`, `BANK_EVT_REG` | Inside the scheduler plane | `:1055-1059` |

: Table 5.13: Generate-time options

## Glue logic in `granite_core`

Everything in `granite_core` that is not an instance.

### Timing selection

Each JEDEC timing the scheduler sees is `FIXED_TIMINGS ? T_x : t_x_i`
(`:328-345`). Under `FIXED_TIMINGS` both auto-precharge tRP inputs take
`T_RP` (`:333-334`). The CSR ports stay connected either way, so the top's
wiring does not change (`:325-327`).

### tCCD floor

`w_t_ccd_eff = max(w_t_ccd_raw, BURST_WORDS)` (`:347-348`). A column cannot
issue sooner than one burst's worth of controller words.

### Runtime burst geometry

A combinational block derives the DFI plane's sub-command controls from the
CSR burst length `bl_i` and the gear `gear_i` (`:350-364`):

- `w_bl_pumice = bl_i >> BL_SHIFT`;
- `w_active_rate = 1 << gear_i`;
- `w_n_subcmd = w_active_rate / w_bl_pumice` when `w_bl_pumice` is non-zero
  and smaller than the rate, else 1;
- `w_sub_col_stride = bl_i`; `w_sub_phase_stride = w_bl_pumice`.

On the 1:2 board build, with `DFI_PHASE.bl` = 4 and `gear_i` = 1,
`w_n_subcmd` is 1. These drive `n_subcmd_i`, `sub_col_stride_i` and
`sub_phase_stride_i` on the DFI plane (`:1397-1399`).

### Command word packing

The scheduler's command fields are packed into one vector `w_cmd_data` of
`CMD_DW` bits for the DFI plane's command FIFO (`:418-424`). Fields from
most to least significant:

| Build | Layout (MSB to LSB) |
|---|---|
| `DUAL_ISSUE` = 1 (`g_cmd2_word`) | `cmd2_act`, `cmd2_pre`, `cmd2_bank` (BKW), `cmd2_row` (ROW_WIDTH), `mrr`, `ap`, `col` (COL_WIDTH), `row` (ROW_WIDTH), `bank` (BKW), `rank` (RKW), `op` (5) |
| `DUAL_ISSUE` = 0 (`g_cmd1_word`) | `mrr`, `ap`, `col`, `row`, `bank`, `rank`, `op` |

: Table 5.14: Command word layout

`mrr` is the scheduler's `cmd_extra_o` (`:1235`). In the single-issue form
the row-lane nets, `row_phase_i` and `dual_issue_en_i` are collected into an
unused-signal wire (`:423`).

### Row-lane enable

`w_dual_en = DUAL_ISSUE && dual_issue_en_i && memtype_i == DDR2 &&
row_phase_i != rd_phase_i && row_phase_i != wr_phase_i && w_n_subcmd == 1`
(`:428-431`). It drives the scheduler's `dual_issue_en_i` (`:1097`). The row
lane therefore never runs on LPDDR2, never shares a phase with a column, and
never runs when one column needs more than one sub-command.

### Store-side tie-offs

- FIFO and direction stores: all twelve FR-FCFS vectors (`w_{wr,rd}_sch_v`,
  `_bank`, `_older`, `_agex`, `_qos`, `_hrel`, and `w_wr_sch_pend`) are
  driven 0 (`:737-749`, `:854-866`). The stores drive `w_{wr,rd}_sch_row`
  and `_col` (`:722-725`, `:836-839`).
- Entry store: no combiner, so `rt_alloc_merge`, `rt_alloc_src`,
  `stat_wr_merge_o` and `stat_rd_merge_o` are 0 (`:871-874`).
- The read head-record builder takes `sch_pend_i` = 0 (`:1000`).
- Every store and plane `busy_o` output is left open (`:622`, `:731`,
  `:845`, `:964`, `:1251`), as is the init plane's `init_busy_o` (`:1043`).

### Scheduler tie-offs

The scheduler plane's unused inputs are tied at the instance
(`:1092-1264`):

| Input(s) | Tie | Reason |
|---|---|---|
| `fast_rd_en_i`, `fast_rearm_span_i` | 1 | Fast release and span re-arm always selected when built (`:1098-1099`) |
| `t_ccd_l_i`, `t_ccd_s_i`, `t_rrd_l_i`, `t_rrd_s_i` | 0 | No bank groups on DDR2 (`:1132-1135`) |
| `ref_postpone_i`, `ref_pullin_i`, `ref_mode_i` | 0 | Reduced refresh option set (`:1140-1142`) |
| `dfi_init_complete_i` | 0 | External-init mode: init is `u_init_plane`'s (`:1156`) |
| `refresh_req_i`, `refresh_drain_i`, `refresh_kind_i`, `refresh_bank_i` | 0 | No external refresh source (`:1167-1170`) |
| `ap_mode_en_i`, `ap_close_i`, `timeout_pre_req_i`, `timeout_pre_bank_i` | 0 | No external auto-precharge or timeout-precharge source (`:1171-1174`) |
| `rd_sch_pend_i` | 0 | (`:1181`) |
| `maint_col_i` | 0 | Training commands carry no column (`:1245`) |
| `zq_req_i`, `t_zqcs_i` | 0 | `HAS_ZQ` = 0: ZQ runs through the training plane's maintenance slot (`:1262-1264`) |

: Table 5.15: Scheduler input tie-offs

`maint_busy_i` is the training plane's `w_cal_busy` and `maint_hold_i` is
`zq_busy_o` (`:1247-1248`). The scheduler's statistics, stall, streak-block,
init, mode-register and `rd_opening_o` outputs are open (`:1093`,
`:1103-1118`, `:1155-1161`, `:1201-1206`, `:1261`, `:1263`).

### Training-plane demand

The training plane's `demand_i` is `(|w_wr_sch_v) || (|w_rd_sch_v)`
(`:1283`). On the FIFO and direction stores both vectors are 0, so
`demand_i` is constant 0 on those builds; see section 5.6.

### DFI data packing

The DFI plane's write-data input is `{w_cm_last, w_cm_strb, w_cm_data}` and
its read output is unpacked as `{w_ret_last, w_ret_resp, w_ret_data}`
(`:1380`, `:1383`).

### Observability taps

- Performance counters count commands at the DFI plane's accept
  (`w_cmd_v && w_cmd_rdy`) and the row lane's `cmd2_act` / `cmd2_pre`
  gated by `DUAL_ISSUE`; row outcome is taken at the pick from `w_pick_evt`
  (`:1423-1434`, `:1447-1452`). Without the counters, `perf_snap_i` and
  `w_pick_evt` are collected into an unused-signal wire (`:1492-1491`).
- Ocelus store-pressure events are formed in the core:
  `ev_store_wr_full = aw_push_valid && !aw_push_ready`,
  `ev_store_rd_full = ar_push_valid && !ar_push_ready`,
  `ev_ring_full = !rt_alloc_ready` (`:1553-1555`). The port monitors tap the
  core's own `s_axi_*` pins (`:1516-1537`).

## Open items found in this file

- `demand_i` on the training plane is constant 0 on the FIFO and direction
  stores (3.5.8). It matters only when `HAS_LPDDR2` = 1 and
  `CAL_CTRL.zq_defer_en` = 1, where `mc_lpddr2_zq_ctrl` defers ZQ while
  demand is high (`common-ip/rtl/fub/mc_lpddr2_zq_ctrl.sv:113,134,151`).
  The board build has `HAS_LPDDR2` = 0. Whether ZQ deferral is meant to work
  on the FIFO store is not stated in the source.
- `WD_DW` and `RD_DW` are declared and not used (`:319-320`).
- `u_axi_plane` receives `DRAM_BEAT_WIDTH` = `DW`, the full controller word,
  not the core's `DRAM_BEAT_WIDTH` (`:498`). This is intended: inside the
  plane the parameter is an AXI quantity that only sizes `DRAM_BURST_BYTES =
  AXI_BEATS_PER_BURST * DW / 8`, the host-burst split boundary
  (`common-ip/rtl/macro/mc_axi4_plane.sv:29-35,93`). On the 1:2 board build
  that is 8 bytes. The name misleads, as the plane's own comment says.
