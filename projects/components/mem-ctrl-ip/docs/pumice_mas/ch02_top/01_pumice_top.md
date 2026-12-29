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

# The Tops: `pumice_top_geared` and `pumice_top`

pumice has two tops, one inside the other. `pumice_top_geared` is the one
the board builds; it adapts the host AXI4 data width and instantiates
`pumice_top`, which holds the CSR block and the controller core.

## Block diagram

### Figure 4.1: pumice_top_geared on the Nexys A7 board SKU

![pumice_top_geared on the Nexys A7 board SKU](../assets/graphviz/21_pumice_top_geared.png)

**Source:** [21_pumice_top_geared.dot](../assets/graphviz/21_pumice_top_geared.dot)

Read each column top to bottom. The two host AXI4 columns pass through the
width converters, which are dashed because the board does not build them:
the host width (64) equals the core width (64), so the generate wires the
host port to `pumice_top` directly. The register port and the Ocelus port
connect port to port, with no logic in this wrapper.

The note on the right is the only logic `pumice_top_geared` owns besides the
generate: an elaboration-time check of the width ratio. It has no wires.
The clocks, the resets and `init_done_o` connect port to port (the dashed
lane beside it). Everything else is
inside `pumice_top` (Figure 4.2).

## Which top the board builds

The board builds `pumice_top_geared` as `u_ctrl` in `ddr2_char_macro`
(`ddr2_char_macro.sv:544-676`; parameters `:544-582`). `pumice_top_geared` instantiates
`pumice_top` as `u_core` (`pumice_top_geared.sv:397-536`), and `pumice_top`
instantiates `pumice_core`, also as `u_core` (`pumice_top.sv:436-715`). The
full path of the core on the board is
`u_harness.u_dut.u_ctrl.u_core.u_core`.

| | `pumice_top_geared` | `pumice_top` |
|---|---|---|
| File | `rtl/top/pumice_top_geared.sv` (538 lines) | `rtl/top/pumice_top.sv` (691 lines) |
| Host AXI4 data width | `HOST_AXI_DATA_WIDTH` (any power-of-two ratio to DW) | DW = `DRAM_BEAT_WIDTH x DFI_RATE` only |
| Owns | width check, two width converters (generate) | `pumice_csr`, config decode, status assembly, `pumice_core` |
| Register port | passed through | terminated at `u_csr` |
| Filelist | `rtl/filelists/top/pumice_top_geared.f` | `rtl/filelists/top/pumice_top.f` |

: Table 4.1: The two tops

granite places its CSR block in its geared wrapper; pumice places it one
level down, in `pumice_top`. A user who needs no width change can
instantiate `pumice_top` directly and gets the same CSR block and core.

## Parameters

Both tops carry the same parameter list; `pumice_top_geared` adds
`HOST_AXI_DATA_WIDTH` and passes every other one except `CSR_ADDR_W` to
`pumice_top` unchanged (`pumice_top_geared.sv:397-445`), casting `CAM_LOOKUP` from `int` to the
`MC_LU_N`-bit mask. `pumice_top` passes them to `pumice_core`
(`pumice_top.sv:437-483`). The board column is the value after the chain
`ddr2_char_top` -> `ddr2_char_harness` -> `ddr2_char_macro`.

| Parameter | Top default | Board | Meaning and where it goes |
|---|---|---|---|
| `HOST_AXI_DATA_WIDTH` | 128 | 64 (`ddr2_char_top.sv:239`) | Host AXI4 data width; selects `g_direct` or `g_conv`. Geared top only (`pumice_top_geared.sv:102`) |
| `AXI_ID_WIDTH` | 8 | 8 | AXI4 id width, to the core |
| `AXI_ADDR_WIDTH` | 32 | 32 | AXI4 address width |
| `NUM_RANKS` | 1 | 1 | Ranks |
| `NUM_BANKS` | 8 | 8 | Banks per rank |
| `ROW_WIDTH` | 14 | 13 (`ddr2_char_top.sv:37`) | Row address bits |
| `COL_WIDTH` | 10 | 10 | Column address bits |
| `DFI_RATE` | 2 | 2 (`ddr2_char_top.sv:245`) | DFI phases per controller cycle |
| `DRAM_BEAT_WIDTH` | 64 | 32 (`ddr2_char_top.sv:240`) | Bits per DFI phase |
| `DRAM_DEVICE_WIDTH` | = beat | 16 (`ddr2_char_top.sv:244`) | Physical device word (x16) |
| `DRAM_BL` | 8 | 4 (`ddr2_char_top.sv:257-261`) | DRAM burst length the build is sized for |
| `NUM_ENTRIES` | 16 (`CFG_NUM_ENTRIES`) | 16 (harness `WR_CAM_DEPTH`) | Records per direction |
| `REC_MAX_BURSTS` | 255 | 255 (not passed by the macro) | Most DRAM bursts one record may span |
| `N_SRAM_SLOTS` | = `NUM_ENTRIES` | 16 | Write data pool slots |
| `RD_RET_DEPTH` | 32 | 64 (`ddr2_char_top.sv:320-324`) | Read bursts in flight, issue to R |
| `AGG_DEPTH` | 0 | 0 | Aggregation entries per direction; 0 = not built |
| `RD_ISS_PIPE` | 0 | 0 | Registered read head-record lookup |
| `CMD_DELAY` | 0 | 0 (not passed) | Command release delay; 0 = automatic (chapter 5) |
| `DUAL_ISSUE` | 1 (`CFG_DUAL_ISSUE`) | 1 | Build the scheduler's row lane |
| `CLOSE_ON_DRAIN` | 1 (`CFG_CLOSE_ON_DRAIN`) | 1 | Last same-row column carries auto-precharge |
| `FAST_RD_RELEASE` | 1 (`CFG_FAST_RD_RELEASE`) | 1 (not passed) | Build the fast read release |
| `FAST_REARM_SPAN` | 1 (`CFG_FAST_REARM_SPAN`) | 1 (not passed) | Build the span re-arm |
| `RESTART_QUIESCE` | 0 (`CFG_RESTART_QUIESCE`) | 0 (not passed) | Build the quiescing runtime restart |
| `HAS_LPDDR2` | 1 | 0 (`ddr2_char_top.sv:348-352`) | Build the LPDDR2 training clients |
| `DFI_CDC_EN` | 1 | 0 (macro default) | Build the DFI clock crossing |
| `PUMICE_PERF_CNT` | 0 | 0 (not passed) | Build `mc_perf_counters` |
| `HAS_MON`, `MON_ACLK_MHZ`, `MON_UNIT_ID`, `MON_AGENT_RD / WR / CORE` | 0, 100, 8'h20, 16'h0010 / 11 / 12 | defaults (not passed) | Ocelus plane build and identity |
| `CMD_HISTORY_EN`, `HIST_T_RFC_CORE`, `HIST_T_RTW_CORE`, `HIST_T_WTR_CORE` | 0 | 0 | Verification only: nonzero builds both command-history checkers (the scheduler-side scoreboard and the DFI-wire checker) and sets their windows |
| `CSR_ADDR_W` | 12 | 12 (`ddr2_char_macro.sv:93`, `:581`) | Register address width. The geared top does not forward it, so `pumice_top` always builds with its own default 12 |
| `SCHED_CORE` | 1 | 1 (`ddr2_char_top.sv:365`) | Retired selector: must be 1 (BANK_PICK) |
| `HEAD_REC_STORE` | `SCHED_CORE == 1` | 1 | Retired selector: must be 1 |
| `CAM_LOOKUP` | 1, row-hit lane (`CFG_CAM_LOOKUP`) | 1 | Head-record lookup lanes mask |
| `BANK_CAM_DEPTH` | 0 | 0 | Retired selector: must be 0 |
| `WR_MERGE_EN`, `RD_MERGE_EN`, `HAS_SNARF`, `NARROW_EN` | 0 | 0 | Retired: must be 0 |
| `RD_PER_ID` | `!HAS_SNARF` = 1 | 1 | Retired: must be 1 |
| `RD_RET_BYPASS`, `RD_RET_FALLTHRU` | 0 | 0 | Retired: must be 0 |
| `RUNTIME_PICK_MODES` | 0 (`CFG_RUNTIME_PICK_MODES`) | 0 | Feeds only the retired per-entry core |

: Table 4.2: Parameters of the tops, the top default and the board value

The eight defaults marked `CFG_*` are scheduler settings in the test form:
the parameter's default is the setting and the parameter is passed down
unchanged to `pumice_core`, which binds it to the scheduler plane.
`CAM_LOOKUP` and `RUNTIME_PICK_MODES` joined the six earlier ones with the
scheduler convergence (memory-controllers MC-063); their values, 1 and 0,
did not change (`pumice_top.sv:55`, `:74`; `pumice_top_geared.sv:75`,
`:91`). The other 49 settings have no top parameter. Both tops include
`research-ip/pumice-ddr2-lpddr2/rtl/includes/pumice_sched_cfg.svh` at the
head of their parameter list (`pumice_top.sv:23`,
`pumice_top_geared.sv:65`), as `pumice_core` does, and read these defaults
from it; the values are the same as before the file existed (2026-12-28).
The file has 57 settings; all of them are in Table 8.2c of the common-ip
MAS (the shared scheduler chapter). Tables 8.2d and 8.2e there are the
binding tables: the policy parameters a core exposes under the plane's own
name, and where each controller takes the plane's run-time policy inputs
from.
pumice's file is the research class reference. The files of the other
controllers and the declared drift are in the shared scheduler chapter,
[Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what).

Parameter lines: `pumice_top_geared.sv:72-128`, `pumice_top.sv:24-85`. The
retired selectors are checked in `pumice_core` and stop elaboration with
`$error` on any other value (chapter 5).

Both tops also declare derived widths as parameters (not meant to be
overridden): `DW`, `SW` or `CSW` / `HSW`, `IW`, `AW`, `PHW`, and the DFI bus
widths (`pumice_top_geared.sv:131-143`, `pumice_top.sv:86-98`). Board
values: DW 64, core strobe 8, host strobe 8, `DFI_ADDR_BUS_W` 26,
`DFI_BANK_BUS_W` 6, `DFI_CTRL_BUS_W` 2, `DFI_CS_BUS_W` 2, `DFI_EN_WIDTH` 2.

## Ports

| Group | Signals | Direction | Notes |
|---|---|---|---|
| Clocks and resets | `aclk`, `aresetn`, `dfi_clk`, `dfi_rstn` | in | One net each pair on the board; no synchronizer inside (`pumice_top_geared.sv:146`). The board harness synchronizes the reset (`ddr2_char_harness.sv:202-215`, `:706-707`, `:785`) |
| Status | `init_done_o` | out | `STATUS.init_done` source; left open by the board macro |
| Register port | `s_cpuif_req`, `_req_is_wr`, `_addr[CSR_ADDR_W-1:0]`, `_wr_data[31:0]`, `_wr_biten[31:0]` | in | PeakRDL passthrough cpuif (`:149-153`) |
| | `s_cpuif_req_stall_wr`, `_req_stall_rd`, `_rd_ack`, `_rd_err`, `_rd_data[31:0]`, `_wr_ack`, `_wr_err` | out | `:154-160` |
| Ocelus writer | `mon_irq_o`; `m_axil_mon_aw*`, `_w*`, `_b*` (address 32, data 64) | out / in | Write channels only; idle at `HAS_MON` 0 (`:165-176`). The macro ties ready high and `bvalid` low |
| Host AXI4 write | `s_axi_aw{id, addr, len, size, burst, lock, cache, prot, qos, region, user, valid, ready}`, `s_axi_w{data, strb, last, user, valid, ready}`, `s_axi_b{id, resp, user, valid, ready}` | slave | Data at `HOST_AXI_DATA_WIDTH`; user is 1 bit (`:178-191`) |
| Host AXI4 read | `s_axi_ar{...}`, `s_axi_r{id, data, resp, last, user, valid, ready}` | slave | `:192-202` |
| DFI 2.1 | `dfi_address_o`, `dfi_bank_o`, `dfi_cas_n_o`, `dfi_ras_n_o`, `dfi_we_n_o`, `dfi_cs_n_o`, `dfi_odt_o`, `dfi_wrdata_o`, `dfi_wrdata_en_o`, `dfi_wrdata_mask_o`, `dfi_rddata_en_o`, `dfi_init_start_o` | out | All phases concatenated (`:205-215`) |
| | `dfi_rddata_i`, `dfi_rddata_valid_i`, `dfi_init_complete_i` | in | `:213-216` |

: Table 4.3: Port groups of pumice_top_geared

`pumice_top` has the same ports with the host AXI4 at DW
(`pumice_top.sv:101-170`). Neither top has `dfi_cke`, `dfi_reset_n`,
`dfi_dram_clk_disable`, `dfi_ctrlupd_*` or `dfi_phyupd_*` ports; the board
macro drives the ones its PHY needs. Neither top has a refresh-interval
reload port: `pumice_top` ties the core's `refi_reload_i` to 0
(`pumice_top.sv:557`).

## AXI width gearing

The core's AXI4 port is fixed at DW = `DRAM_BEAT_WIDTH x DFI_RATE`.
`pumice_top_geared` is the only place the width changes.

**The width rule.** `HOST_AXI_DATA_WIDTH` and DW must relate by a power of
two, in either direction. The wrapper computes the larger, the smaller and
their quotient (`W_HI`, `W_LO`, `W_RAT`, `pumice_top_geared.sv:228-230`)
and an `initial` assertion calls `$fatal` if the pairing is not an exact
power-of-two ratio (`:231-235`).

**The generate.** `if (HOST_AXI_DATA_WIDTH == DW)` selects `g_direct`: plain
assigns from every `s_axi_*` to the internal `c_*` nets and back
(`:259-277`), no register and no latency. Otherwise `g_conv` builds two
converters (`:278-393`):

| | Write converter | Read converter |
|---|---|---|
| Instance | `g_conv.u_wr_conv` (`:286`) | `g_conv.u_rd_conv` (`:347`) |
| Module | `axi4_dwidth_converter_wr` | `axi4_dwidth_converter_rd` |
| `S_AXI_DATA_WIDTH` / `M_AXI_DATA_WIDTH` | `HOST_AXI_DATA_WIDTH` / DW | `HOST_AXI_DATA_WIDTH` / DW |
| `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH`, `AXI_USER_WIDTH` | IW, AW, 1 | IW, AW, 1 |
| Left at the module default | `SKID_DEPTH_AW` 2, `SKID_DEPTH_W` 4, `SKID_DEPTH_B` 2 | `SKID_DEPTH_AR` 4, `SKID_DEPTH_R` 4, `RASM_DEPTH` 272, `RASM_MAX_OUTSTANDING` 16, `R_INTERLEAVE` 1 |

: Table 4.4: The width converters as pumice_top_geared would build them

Converter defaults: `projects/components/utility-ip/converters/rtl/axi4_dwidth_converter_wr.sv:42-51`
and `axi4_dwidth_converter_rd.sv:58-75`. Both converters run on `aclk` /
`aresetn`.

**On the board** the host is 64 bits and DW is 32 x 2 = 64, so `g_direct` is
taken and neither converter exists. At the top defaults (128 and 64 x 2 =
128) `g_direct` is taken as well. The converters are built only when a user
sets the two widths apart.

The axi4-plane (`mc_axi4_plane`) takes any legal INCR AxLEN at DW and ignores AxSIZE (the
wrapper's header comment, `pumice_top_geared.sv:25-31`); a narrow transfer
is not supported (`NARROW_EN` must be 0).

## The CSR block and its glue

### Figure 4.2: pumice_top, the CSR block and the glue around pumice_core

![pumice_top, the CSR block and the glue around pumice_core](../assets/graphviz/22_pumice_top_csr_glue.png)

**Source:** [22_pumice_top_csr_glue.dot](../assets/graphviz/22_pumice_top_csr_glue.dot)

The CSR block is the wide box at the top; every edge below it carries field
values (`hwif_out`). Most fields go straight to a `pumice_core` config port
(the second column). Three small combinational blocks sit between a field
and its port: the two enum decodes, the tRTW floor, and the monitor config
pack. The green edges on the left are status coming back: `pumice_core`
outputs assembled into `hwif_in`.

Host AXI4 and the DFI pins are not drawn: in `pumice_top` they connect port
to port between the top and `u_core` (`pumice_top.sv:656-714`).

### The CSR instance

`pumice_csr u_csr` (`pumice_top.sv:348-365`) is the PeakRDL-generated
block. Source: `rtl/macro/pumice_csr.rdl` (1,411 lines). Generated RTL:
`regs/generated/rtl/pumice_csr_pkg.sv` and `pumice_csr.sv`. It is clocked
by `aclk` and reset by `~aresetn` (the generated block takes an active-high
`rst`). The register port connects to it unchanged. On the board the cpuif
is driven by `apb4_to_peakrdl u_csr_shim` in the macro
(`ddr2_char_macro.sv:507`).

The hwif structs are `hwif_in` and `hwif_out` (`pumice_top.sv:178-179`).
Chapter 16 documents every register and field.

### Fields wired straight to the core

`pumice_top.sv:489-643`. One line per group; the field names are the
register and field in `pumice_csr.rdl`.

| Group | CSR fields | Core ports (lines) |
|---|---|---|
| Page policy mode | `PAGE_POLICY_CFG.policy_mode`, `PAGE_TIMEOUT_CFG.tr_init` | `page_mode_i`, `page_tr_init_i` |
| Scheduler policy | `SCHED_POLICY.{order_mode, row_sel, col_sel, access_pref, prio_sub, qos_en, age_thresh, dual_issue, fast_rd_release, fast_rearm_span}` | the `sched_*` ports, `dual_issue_en_i`, fast-release enables |
| Pick knobs (new in MC-063) | `SCHED_KNOBS` (17 fields), `SCHED_FR_DIR.{wr_starve, wr_burst, dir_idle}` | the 20 knob ports `close_on_drain_i`, `fr_*_i`, `pp_open_drain_arm_i`, `bank_*_i` (`:588-607`). `close_on_drain_i` is `CLOSE_ON_DRAIN && SCHED_KNOBS.close_on_drain`, so the build parameter still gates its knob (`:588`) |
| Read priority (new in MC-063) | `SCHED_POLICY.dir_mode`, `SCHED_DIR_RP.{wr_starve, wr_burst}` | `sched_rd_prio_en_i`, `sched_wr_starve_i`, `sched_wr_burst_i` (`:608-610`) |
| Write watermarks | `SCHED_WR_WM.{wr_high_wm, wr_batch_max, wr_low_wm}` | watermark ports |
| Aggregation | `AGG.{enable, age, bypass_thresh, idle}` | `agg_*` (`:520-523`) |
| Streak cap | `SCHED_FAIR_CFG.{streak_en, streak_cap}` | `fair_en_i`, `fair_cap_i` (`:529-530`) |
| Direction switch | `SCHED_DIR_ADAPT.{en, wr_hi, wr_lo, idle, close, close_excl}`, `SCHED_DIR_STARVE.starve` | `dir_*` (`:531-537`) |
| Address map | `ADDR_MAP.{bank_lsb, hash_en, hash_seed}` | `:538-540` |
| JEDEC timings | `TIMINGS_RC_RCD_RP_RAS.{tRCD, tRP, tRAS, tRC}`, `TIMINGS_RP_AP.{tRP_AP_RD, tRP_AP_WR}`, `TIMINGS_CL_CWL_WR.tWR`, `TIMINGS_RTP_RTW.tRTP`, `TIMINGS_RRD_FAW_WTR_CCD.{tFAW, tRRD, tWTR, tCCD}`, `TIMINGS_RFC_REFI.{tREFI, tRFC}` | `t_*_i` (`:541-558`) |
| Refresh | `PHY_TIMING.refresh_burst`, `REF_CTRL.{postpone_limit, pullin_limit, mode}`, `REF_TIMING_PB.{trefi_pb, trfc_pb}` | `:559-564` |
| Init | `INIT_TIMING0.{t_init_wait, t_dll_wait}`, `INIT_TIMING1.{t_mrd_wait, t_rp_wait, t_rfc_wait}`, `MR0..MR3.VAL`, `LP_MR1/2/3_OP.VAL`, `CTRL.init_force_restart`, `CTRL.restart_quiesce_en` | `:565-578` |
| DFI | `DFI_PHASE.{rd_phase, wr_phase, row_phase}` (low `PHW` bits), `PHY_TIMING.{t_phy_wrlat, t_rddata_en}`, `DFI_PHASE.bl` | `:579-581`, `:611-612`, `:616` |
| Calibration | `CAL_CTRL.{zq_en, zq_defer_en, zq_overdue_max, cal_start, cal_abort}`, `CAL_ZQ_INTERVAL.VAL`, `CAL_ZQ_TIMING.{t_zqcs, t_zqcl}`, `CAL_TRAIN_TIMING.{t_mrr, t_readout}` | `:621-633` |
| Counters | `PERF_CTRL.snap` | `:524` |

: Table 4.5: CSR fields wired straight to pumice_core ports

The pick knobs and the read priority reach the scheduler plane through its
knob latch, which takes a new value only at a quiet point of 512 idle
cycles (chapter 16, "Scheduler policy").

Two core inputs have no CSR: `gear_i` is the constant `2'(GEAR_RATIO)`
(`pumice_top.sv:615`) and `refi_reload_i` is 0 (`:557`). Three core outputs,
`cl_o`, `cwl_o` and `bl_o`, are left open (`:617-619`).

### Memory type and page policy decodes

`w_memtype` is `MEMTYPE_DDR2` when `PHY_TIMING.memtype` is 0 and
`MEMTYPE_LPDDR2` otherwise (`pumice_top.sv:373-374`; encodings
`mc_common_pkg.sv:42`, `:45`).

`w_page_policy` decodes the legacy override `REFRESH_TUNING.page_policy_or`:
1 selects OPEN, 2 selects CLOSE, 0 and 3 select the build default, which is
`PAGE_POLICY_OPEN` (`pumice_top.sv:380-389`). This is the legacy knob. The
page policy engine itself is driven by `PAGE_POLICY_CFG.policy_mode`
(`page_mode_i`), which goes straight through.

### The tRTW floor

The read-to-write gap the scheduler enforces is the larger of the
programmed `TIMINGS_RTP_RTW.tRTW` and a floor derived from the PHY
latencies, so a write's data enable cannot overlap the preceding read's
(`pumice_top.sv:392-434`):

- `RD_EN_CYC_TOP = (DRAM_BL + DFI_RATE - 1) / DFI_RATE` (`:418`): 2 on the
  board (BL 4, rate 2), 4 at the top defaults (BL 8, rate 2).
- floor = `t_rddata_en + RD_EN_CYC_TOP - t_phy_wrlat`. The sum
  `t_rddata_en + RD_EN_CYC_TOP` is formed in 9 bits (`w_t_rtw_floor_raw`,
  `:421`, `:424`) and the result is clamped to the range 0 to 255
  (`:423-431`): the floor is 0 when `t_phy_wrlat` is at or above the sum,
  255 when the difference is above 255, and the difference otherwise. With
  the CSR resets (`t_rddata_en` 6, `t_phy_wrlat` 1,
  `pumice_csr.rdl:297-298`) the floor is 7 on the board.
- `w_t_rtw_eff = max(tRTW, floor)` (`:419-421`), wired to `t_rtw_i`.

### The monitor config pack

`w_mon_cfg` (`mc_mon_cfg_t`, `mc_common_pkg.sv:361`) is packed from the
`MON_CTRL`, `MON_CORE_EV`, `MON_LATENCY_THRESH`, `MON_ROUTE`,
`MON_BASE_ADDR`, `MON_LIMIT_ADDR`, `MON_WATERMARK`, `MON_ERR_BASE_ADDR` and
`MON_ERR_LIMIT_ADDR` fields (`pumice_top.sv:206-227`). It matters only at
`HAS_MON` 1.

### Status back into the CSR block

`hwif_in` is assembled in one `always_comb` that first clears the whole
struct (`pumice_top.sv:233-346`).

| Status | Source | Lines |
|---|---|---|
| `STATUS.init_done` | core `init_done_o` | `:341` |
| `DFI_PHASE.gear_ratio` | build constant `GEAR_RATIO = clog2(DFI_RATE)` (1 on the board) | `:175`, `:248` |
| `REF_CTRL.perbank_supported` | `w_memtype == MEMTYPE_LPDDR2` | `:344-345` |
| `STALL_BP`, `_REFRESH`, `_TURNAROUND`, `_TCCD`, `_ACTLIMIT`, `_BANKTIMER`, `_NOREQ` | scheduler stall counters | `:235-241` |
| `PAGE_STATS_HIT`, `_MISS`, `_EMPTY`; `SCHED_STATS_ACT`, `_PRE`; `REF_STATS_REF`, `_REF_BUSY` | scheduler and page policy counters | `:242`, `:319-324` |
| `OBS_ROW_HIT[bank]` | per-bank row-hit counters | `:317-318` |
| `SCHED_BANK_CNT_RD0..3`, `_WR0..3` (`b0..b3`) | per-bank record counts, 8 bits each | `:270-301` |
| `STORE_STATS_MERGE`, `_RD_MERGE` | aggregation merge counts (0 on the board) | `:243-244` |
| `PERF_INFO.built` | the parameter `PUMICE_PERF_CNT` | `:246` |
| `PERF_CYCLES_LO/HI`, `PERF_CMD_*`, `PERF_ROW_*`, `PERF_AR_STALL`, `PERF_RDQ_OCC_*`, `PERF_RD_LAT_*` | `perf_stat_o` (0 on the board) | `:249-266` |
| `CAL_STATUS.*`, `CAL_MRR32_DATA[b]`, `CAL_MRR40_DATA[b]` | training plane | `:326-335` |
| `MON_ERR_STATUS.*`, `MON_RD_STATS.*`, `MON_WR_STATS.*`, `MON_CORE_STATS.ERRORS` | Ocelus plane (0 on the board) | `:302-308` |

: Table 4.6: Status assembled into hwif_in

The helper `f_bcnt` (`pumice_top.sv:199-201`) reads one bank's count for
the `SCHED_BANK_CNT_*` registers.

## Open questions and stale comments

**Suspected defects and loose ends**

- **Seven read-only fields are never driven** and read 0 because of the
  struct clear at `pumice_top.sv:234`: `STATUS.init_error`,
  `STATUS.power_state`, `STATUS.pasr_active`, `STATUS.init_step_dbg`,
  `STATUS.version_match`, `STATUS_HISTORY.history`,
  `TEMP_DERATE_RANK0.temp_class`. The list is the generated
  `pumice_csr_pkg.sv` `hwif_in` struct less every `hwif_in` reference in
  `pumice_top.sv`. Software that polls `STATUS.init_error` never sees an
  init failure.
- **Thirteen writable fields are never read** by `pumice_top`:
  `CTRL.init_start`, `CTRL.pwr_req_low_power`, `CTRL.pwr_req_dpd`,
  `CTRL.pwr_req_active`, `CTRL.pwr_req_self_refresh`, `CTRL.soft_reset`,
  `TIMINGS_CL_CWL_WR.CL`, `.CWL`, `.tRFCpb`,
  `PASR_BANK_MASK_RANK0.pasr_banks`, `PASR_SEG_MASK_RANK0.pasr_segs`,
  `INIT_TUNING.zq_retries`, `INIT_TUNING.init_timeout_ms`. A write
  to any of them is stored and has no effect. The `.rdl` says so for
  `CTRL.init_start` (`pumice_csr.rdl:37`); chapter 16 documents the
  others.
- **No reset synchronizer** in either top; `aresetn` and `dfi_rstn` are
  used as given. The board harness supplies one synchronized reset to both
  (`ddr2_char_harness.sv:202-215`, `:785`). With `DFI_CDC_EN` 1 and two real
  clocks the system must supply a reset synchronous to each.
- **`CSR_ADDR_W` is not forwarded by the geared top.** `pumice_top_geared`
  sizes `s_cpuif_addr` with its own `CSR_ADDR_W` and instantiates
  `pumice_top` without it (`pumice_top_geared.sv:397-445`), so any value
  other than 12 on the geared top gives a port width mismatch at
  `u_core.s_cpuif_addr`. The board passes 12.
- **`init_done_o` is unconnected on the board**
  (`ddr2_char_macro.sv:600`); the host reads `STATUS.init_done` instead.
- **`MON_ACLK_MHZ` is 100 by default and the board does not pass it**, while
  the board clock is 75 MHz. It has no effect at `HAS_MON` 0, and would be
  wrong the day the monitors are enabled without it.
- **Host AXI user is 1 bit** in both tops; the board harness carries 8 and
  connects bit 0.

**Stale comments**

- `pumice_top_geared.sv:73` "`SCHED_CORE` ... 0 = FRFCFS", `:125-127` (`RD_PER_ID`,
  `RD_RET_BYPASS`, `RD_RET_FALLTHRU` described as options of the return
  ring), `:122` "reads in flight (return ring)" and `:85-91` (research
  configuration through `PUMICE_RESEARCH_CFG`): all describe paths the
  record store retired. `pumice_top.sv:44-55`, `:70`, `:74` carry the
  current wording for the same parameters.
- A comment in the board top (`ddr2_char_top.sv:235-237`) says the gear
  ratio CSR must be programmed; `DFI_PHASE.gear_ratio` is a read-only build
  constant (`pumice_top.sv:175`, `:248`).
- `pumice_csr.rdl:249-255`: the comment and the field description of
  `DFI_PHASE.gear_ratio` say the Nexys A7 PHY has four phases, "so this
  reads 2". The board builds `DFI_RATE` 2 (`ddr2_char_top.sv:245`) and the
  field reads 1.

**Not built in any pumice configuration in the repository**

- The two width converters. Table 4.4 is read from their parameter lists;
  the board and the top defaults both take `g_direct`.
