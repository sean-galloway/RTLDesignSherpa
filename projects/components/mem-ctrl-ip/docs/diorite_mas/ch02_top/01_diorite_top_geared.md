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

# The Top, `diorite_top_geared`

## Block diagram

### Figure 4.1: diorite_top_geared at its default build: the host AXI port and the width converters, the reset synchronizers, the CSR block and its config and status glue, the core, and the DFI 4.0 pins

![diorite_top_geared at its default build](../assets/graphviz/21_diorite_top_geared.png)

**Source:** [21_diorite_top_geared.dot](../assets/graphviz/21_diorite_top_geared.dot)

Read the centre column top to bottom: the host AXI port, the two data-width
converters (the host is 128 bits, the core 256), the core, and the DFI 4.0 pins
at the bar. The CSR block sits on the left: the PeakRDL cpuif in, the
configuration out to the core through a small decode, and the core's status
back into `hwif_in`. The reset edge feeds the two synchronized resets to every
block.

## Purpose

`diorite_top_geared` is the board-facing wrapper of `diorite_core`
(`diorite_top_geared.sv`). It adds what the core does not have: a host AXI4
port whose data width may differ from the core's 256-bit DFI word, two reset
synchronizers (one per clock), the PeakRDL CSR block with its glue, and the
Ocelus AXI4-Lite master pass-through. It holds no scheduling logic. Everything
the core is told at run time comes through the CSR block; everything the core
reports comes back into `hwif_in`.

## Hierarchy

| Instance | Module | Condition | Line |
|---|---|---|---|
| `u_reset_sync_aclk` | `reset_sync` (N 3, `KEEP_ATTRS` 1, `ASYNC_ASSERT` 1, `REPLICATED_OUT` 1) | always | `diorite_top_geared.sv:332` |
| `u_reset_sync_dfi_clk` | `reset_sync`, same settings, on `dfi_clk` | always | `:345` |
| `g_direct` | wires | `HOST_AXI_DATA_WIDTH == DW` | `:355` |
| `g_conv.u_wr_conv` | `axi4_dwidth_converter_wr` | `HOST_AXI_DATA_WIDTH != DW` (the default: 128 against 256) | `:382` |
| `g_conv.u_rd_conv` | `axi4_dwidth_converter_rd` | same | `:441` |
| `u_csr` | `diorite_csr` (`CSR_ADDR_W` 12; reset `~w_aresetn`) | always | `:594` |
| `u_core` | `diorite_core` | always | `:714` |

: Table 4.1: Instances in `diorite_top_geared`

## Parameters

The top has the core's parameters, forwarded unchanged, plus the host width,
the user width and the CSR address width. The defaults below are the defaults
of the file (`diorite_top_geared.sv:52-127`); no board build overrides them.
The core's own parameter table is in Chapter 5 and is not repeated here.

| Parameter | Default | Meaning |
|---|---|---|
| `HOST_AXI_DATA_WIDTH` | 128 | host AXI data width; must relate to `DW` by a power-of-two ratio |
| `AXI_USER_WIDTH` | 8 | host AXI user width (the core carries `UW` 1) |
| `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH` | 8, 32 | forwarded |
| `NUM_RANKS`, `NUM_CS` | 1, `NUM_RANKS` | forwarded |
| `NUM_BANKS`, `NUM_BG`, `ROW_WIDTH`, `COL_WIDTH`, `ADDR_WIDTH` | 16, 4, 15, 10, 18 | forwarded, `diorite_pkg` values |
| `DFI_RATE`, `DRAM_BEAT_WIDTH`, `DRAM_DEVICE_WIDTH`, `DRAM_BL` | 4, 64, 32, 8 | forwarded |
| `NUM_ENTRIES` | `CFG_NUM_ENTRIES` (16) | pool entries per direction |
| `BANK_FIFO_DEPTH`, `HEAD2_EN`, `STORE_BACKEND` | 8, 1, 1 | forwarded |
| `DFI_CDC_EN` | 1 | build the crossing FIFOs even when `aclk` and `dfi_clk` are one clock |
| `NARROW_EN` | 0 | no narrow-burst support in the plane |
| `DIORITE_PERF_CNT`, `HAS_MON` | 0, 0 | observers not built |
| `DIR_BATCH_MAX` | `DIORITE_DIR_BATCH_MAX` (255) | the value `SCHED_WR_WM.wr_batch_max` reports (read-only) |
| `FIXED_TIMINGS`, `T_*` | 0, the core's | forwarded |
| `CSR_ADDR_W` | 12 | CSR address width: a 4 KB map |
| `GEAR_RATIO` | `$clog2(DFI_RATE)` (2) | carried to the core as `gear_i` (read-only) |

: Table 4.2: `diorite_top_geared` parameters and defaults

| Localparam | Value | Source |
|---|---|---|
| `DW` | `DRAM_BEAT_WIDTH * DFI_RATE` = 256 | `:112` |
| `CSW`, `HSW` | `DW/8` = 32, `HOST_AXI_DATA_WIDTH/8` = 16 | `:113-114` |
| `RD_EN_CYC_TOP` | `(BL_PHASES_TOP + DFI_RATE - 1) / DFI_RATE` = 1 (`BL_SHIFT_TOP` 1, `BL_PHASES_TOP` 4) | `:247-250` |
| `W_OK` | the elaboration check of the width ratio: `W_LO >= 8`, `W_HI % W_LO == 0`, ratio a power of two; `g_bad_width` raises `$error` | `:234-237` |

: Table 4.3: Derived localparams of the top

## Ports

### Clocks, reset and status

| Port | Direction | Description |
|---|---|---|
| `aclk`, `aresetn` | in | controller clock and active-low reset (asynchronous assert, synchronized inside) |
| `dfi_clk`, `dfi_rstn` | in | DFI clock and reset |
| `init_done_o`, `init_err_o` | out | init sequence done; init sequencer error (a memory type it does not build, or a residency timeout) |
| `refi_reload_i` | in | reload the refresh interval counter (forwarded to the core) |

: Table 4.4: Clock, reset and status ports

### Register interface (PeakRDL cpuif)

`s_cpuif_req`, `s_cpuif_req_is_wr`, `s_cpuif_addr` (`CSR_ADDR_W` 12 bits),
`s_cpuif_wr_data` (32), `s_cpuif_wr_biten` (32) in; `s_cpuif_req_stall_wr`,
`s_cpuif_req_stall_rd`, `s_cpuif_rd_ack`, `s_cpuif_rd_err`, `s_cpuif_rd_data`
(32), `s_cpuif_wr_ack`, `s_cpuif_wr_err` out (`diorite_top_geared.sv:134-146`).

### Ocelus packet writer (AXI4-Lite master)

`mon_irq_o`, and the write-only AXI4-Lite master `m_axil_mon_aw*`,
`m_axil_mon_w*` (64-bit data, 8-bit strobe), `m_axil_mon_b*`, forwarded from
the core (`:154-165`). With `HAS_MON` 0 the core drives them idle.

### Host AXI4 slave

`s_axi_*`: the full AXI4 slave, `HOST_AXI_DATA_WIDTH` bits of data, `IW` bit
ids, `AW` bit addresses, `AXI_USER_WIDTH` bit user (`:168-192`).

### DFI 4.0 pin bus

| Port | Width | Notes |
|---|---|---|
| `dfi_address_o` | `ADDR_WIDTH` 18 | row, column or MRS operand, by command |
| `dfi_bank_o` | `BKW` 4 | flat {BG, BA}; BA is bits 1:0 |
| `dfi_bg_o` | 2 | bank group |
| `dfi_act_n_o`, `dfi_ras_n_o`, `dfi_cas_n_o`, `dfi_we_n_o` | 1 each | DDR4 command pins; on an ACT, `ras_n`, `cas_n`, `we_n` carry row bits A16, A15, A14 |
| `dfi_cs_o` | `NUM_RANKS` | active low (CS_n) |
| `dfi_cke_o`, `dfi_odt_o`, `dfi_reset_n_o`, `dfi_parity_in_o` | | `dfi_reset_n_o` is the DDR4 RESET_n |
| `dfi_wrdata_o`, `dfi_wrdata_en_o`, `dfi_wrdata_mask_o`, `dfi_wrdata_cs_o` | 256, 4, 32, `NUM_RANKS` | write data path |
| `dfi_rddata_en_o`, `dfi_rddata_i`, `dfi_rddata_valid_i`, `dfi_rddata_dbi_i`, `dfi_rddata_cs_o` | 4, 256, 4, 32, `NUM_RANKS` | read data path; `dfi_rddata_dbi_i` is accepted and not used (DBI unsupported) |
| `dfi_init_start_o`, `dfi_init_complete_i` | 1 | PHY init handshake; `dfi_init_complete_i` is unused inside the plane (MC-066) |
| `dfi_phylvl_req_cs_n_o`, `dfi_phylvl_ack_cs_n_i`, `dfi_phy_wrlvl_cs_n_o`, `dfi_wrlvl_strobe_o`, `dfi_prime_dq_i` | `NUM_CS` / 1 | leveling handshake; `dfi_prime_dq_i` is in the `dfi_clk` domain |

: Table 4.5: DFI 4.0 pin-bus ports (`diorite_top_geared.sv:195-223`)

## Reset synchronization

### Figure 4.2: diorite_top_geared reset synchronizers: one reset_sync per clock

![diorite_top_geared reset synchronizers](../assets/graphviz/22_diorite_top_reset_sync.png)

**Source:** [22_diorite_top_reset_sync.dot](../assets/graphviz/22_diorite_top_reset_sync.dot)

Each clock has its own `reset_sync` (`:332-352`). The external reset asserts
asynchronously (`ASYNC_ASSERT` 1) and releases synchronously after `N` 3
flops (`:332-352`); `REPLICATED_OUT` 1 and `KEEP_ATTRS` 1 keep the
synchronizer flops from being merged. `w_aresetn` resets the core, the CSR
block (as `~w_aresetn`, `:594`) and everything on `aclk`; `w_dfi_rstn` is
passed to the core as `dfi_rstn`.

| Setting | Value | Meaning |
|---|---|---|
| `N` | 3 | synchronizer flops |
| `KEEP_ATTRS` | 1 | keep attributes on the flops |
| `IN_ACTIVE_LOW`, `OUT_ACTIVE_LOW` | 1, 1 | both polarities active low |
| `ASYNC_ASSERT` | 1 | the reset asserts without waiting for the clock |
| `REPLICATED_OUT` | 1 | the output is replicated per consumer |

: Table 4.6: `reset_sync` settings (`diorite_top_geared.sv:332-352`)

## AXI data-width gearing

### Figure 4.3: diorite_top_geared AXI width gearing: the converters are built at the default 128-bit host

![diorite_top_geared AXI width gearing](../assets/graphviz/23_diorite_top_width_gearing.png)

**Source:** [23_diorite_top_width_gearing.dot](../assets/graphviz/23_diorite_top_width_gearing.dot)

The core's AXI port is `DW` bits wide, one DFI word (256). The host port is
`HOST_AXI_DATA_WIDTH` bits. The two must relate by a power-of-two ratio
(`W_OK`, `:234-237`); a violation is an elaboration error (`g_bad_width`).

| `HOST_AXI_DATA_WIDTH` | Generate branch | What is built |
|---|---|---|
| equal to `DW` (256) | `g_direct` (`:355`) | the host nets are wired straight to the core nets |
| any other legal width, including the default 128 | `g_conv` (`:375`) | `u_wr_conv` (`axi4_dwidth_converter_wr`, `:382`) and `u_rd_conv` (`axi4_dwidth_converter_rd`, `:441`) |

: Table 4.7: Converter generate selection

The converters take `S_AXI_DATA_WIDTH` = the host width and `M_AXI_DATA_WIDTH`
= `DW`, the ids, the addresses and the user width as parameters. Their output
stages are skids, which is why the host-side boxes of Figure 3.1 are drawn
flopped.

## The CSR block

`diorite_csr u_csr` (`:594`) is the PeakRDL block of `regs/diorite_csr.rdl`
(Chapter 21). Its reset is `~w_aresetn`, its address is 12 bits, and the host
register bus is the PeakRDL cpuif listed above. The block has
99 registers; the top reads the configuration out of `hwif_out` and drives
status into `hwif_in` in one `always_comb` (`:514-592`). The status assigned
there is: `STATUS.init_done` and `STATUS.init_error`; the mode-register decode
`MR_DECODE` (`rtt_nom`, `rtt_wr`, `rtt_park`, `rd_dbi_en`, `wr_dbi_en`,
`parity_enable`); the ZQ status (`zqcs_total`, `zq_busy`, `zq_overdue`,
`zq_interval_cnt`); the write-leveling status; the refresh status and
statistics; the store merge statistics (`STORE_STATS_MERGE`, always 0 because
diorite does not combine); the performance-counter shadows (zero when not
built) and the Ocelus status.

Most configuration fields reach a core port by name with no logic in between;
the four that pass through glue are listed below and drawn in Figure 4.4.

### Figure 4.4: diorite_top_geared configuration decode: page-policy override, tRTW floor, memory type, DFI phase clamp

![diorite_top_geared configuration decode](../assets/graphviz/24_diorite_top_cfg_glue.png)

**Source:** [24_diorite_top_cfg_glue.dot](../assets/graphviz/24_diorite_top_cfg_glue.dot)

| Glue | Rule | Lines |
|---|---|---|
| Page-policy override | `REFRESH_TUNING.page_policy_or`: 1 selects open, 2 selects close, any other value selects the build default (open, `PAGE_POLICY_BUILD_DEFAULT`) | `:615-621` |
| tRTW floor | `t_rtw_i` = max(`TIMINGS_RTP_RTW.tRTW`, `t_rddata_en + RD_EN_CYC_TOP - t_phy_wrlat`), the floor computed 9 bits wide and clamped to 0..255 at both ends; at reset the floor is 0 + 1 - 0 = 1 and `tRTW` 2 wins | `:631-642` |
| Memory type | `PHY_TIMING.memtype` 0 gives `MEMTYPE_DDR4`, 1 gives `MEMTYPE_LPDDR4` (andesite's mapping) | `:645` |
| DFI phase clamp | `DFI_PHASE.rd_phase` and `wr_phase` are 3 bits; a value above `DFI_RATE - 1` (3) is clamped to 3, never wrapped | `:655-662` |

: Table 4.8: Configuration decode in the top

### CSR fields forwarded without glue

| Core port group | Register fields | Note |
|---|---|---|
| Scheduler | `SCHED_POLICY.order_mode`, `row_sel`, `col_sel`, `access_pref`, `prio_sub`, `qos_en`, `age_thresh`, `dir_mode` (as `sched_rd_prio_en_i`), `fast_rd_release`, `fast_rearm_span`; `SCHED_WR_WM.wr_high_wm`, `wr_low_wm`; `SCHED_DIR_RP.wr_starve`, `wr_burst`; `PAGE_POLICY_CFG.policy_mode`; `PAGE_TIMEOUT_CFG.tr_init` | `SCHED_POLICY.dual_issue` is not forwarded: there is no row lane to enable. `sched_wr_batch_max_i` is the parameter `DIR_BATCH_MAX`, not a register |
| Address map | `ADDR_MAP.bank_lsb`, `hash_en`, `hash_seed` | |
| Timings | `TIMINGS_RC_RCD_RP_RAS`, `TIMINGS_RFC_REFI`, `TIMINGS_RRD_FAW_WTR_CCD`, `TIMINGS_CL_CWL_WR.tWR`, `TIMINGS_RTP_RTW.tRTP`, `TIMINGS_RP_AP`, `TIMINGS_BG_LS`, `TIMINGS_RFC_FGR` | `tRTW` goes through the floor above; `t_ccd_i` is the register's `tCCD` |
| Refresh | `REF_CTRL.*`, `REF_FGR_CFG.fgr_factor`, `PHY_TIMING.refresh_burst` | |
| Init and mode registers | `INIT_TIMING0..3`, `MR0..MR6`, `CTRL.init_force_restart` | `INIT_TIMING2.t_xpr_wait` does not exist on diorite |
| PHY framing | `PHY_TIMING.t_phy_wrlat`, `t_rddata_en`, `t_phy_wrdata`, `odt_static`; `gear_i` from `GEAR_RATIO` | `DFI_PHASE.bl` is not forwarded |
| ZQ | `ZQ_CFG.zq_enable`, `t_zqcs`, `placement`, `overdue_max`; `ZQ_INTERVAL.zq_interval`; `ZQ_LP4_CFG.t_zq`, `zq_mpc_opcode` | `zq_enable` resets to 0: ZQ is off out of reset |
| Write leveling | `WRLVL_CFG.wrlvl_strobe`, `wrlvl_cs_sel`; `WRLVL_TIMING0..2` | |
| Observers | `PERF_CTRL.snap`, `PERF_QDEPTH_CFG`, the `MON_*` fields as `mon_cfg_i` | |

: Table 4.9: CSR fields to core ports (`diorite_top_geared.sv:720-872`)

## Open questions and stale comments

- `SCHED_POLICY.dual_issue` and `DFI_PHASE.bl` are CSR fields that no
  diorite block reads. They keep the offsets and fields common to the other
  controllers' maps (Chapter 21). Tracked under MC-066.
- The tRTW floor is computed from `PHY_TIMING.t_rddata_en` and
  `t_phy_wrlat`, both 0 out of reset, because no PHY exists to give them real
  values. A board build must set them.
