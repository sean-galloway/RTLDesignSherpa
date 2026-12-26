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

# Configuration and Builds

## Sources

This chapter states what each granite build contains and where every value
comes from. All files are read at commit acdf31cdd with the memory-controllers MC-058 change set applied (the documented tree, [Document information](../ch00_front_matter/00_document_info.md)). Table 15.1 gives the
short names used in this chapter's tables; prose citations give full paths.
Paths beginning `perf-efficient-ip/` are relative to
`projects/components/mem-ctrl-ip/`; paths beginning `projects/` are
repo-relative.

| Short name | File |
|---|---|
| `pkg` | `perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv` |
| `core` | `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv` |
| `geared` | `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv` |
| `cfg` | `perf-efficient-ip/granite-ddr2-lpddr2/config/product_config.md` |
| `char_top` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv` |
| `harness` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_harness.sv` |
| `macro` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_macro.sv` |
| `tcl` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/fpga/tcl/create_project.tcl` |

: Table 15.1: Source files for this chapter

## `granite_pkg`

`granite_pkg` is the single place the SKU's structural choices live
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv:7-12`).
It declares only `parameter` constants; it has no types and no functions.
`granite_core` and `granite_top_geared` import it
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:27`;
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:27`).
The gabbro package also reads `GRANITE_SEAM_N` and `GRANITE_DIR_BATCH_MAX`
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:57,67`), so
a change to either moves gabbro too.

| Constant | Value | Meaning | Read by |
|---|---|---|---|
| `GRANITE_SEAM_N` | 16 | Store slots per direction: default of `NUM_ENTRIES` (8 until 2026-11-16, memory-controllers MC-015 / MC-017) (`pkg:27-33`) | `core:39`, `geared:45` |
| `GRANITE_ENTRY_STORE_DEPTH` | 8 | Recorded depth of the entry store (`pkg:34`) | nothing |
| `GRANITE_WR_DATA_BUF_WORDS` | 16 | Write-data staging words (`pkg:36-41`) | `core:767`, `core:886`; a port-compatibility parameter the stores do not use (`common-ip/rtl/fub/mc_bank_fifo_store.sv:157`) |
| `GRANITE_DIR_BATCH_MAX` | 255 | Column fires in one direction before the pick hands the bus over while the other waits; the field maximum (`pkg:43-60`) | `geared:77`, then the core port `sched_wr_batch_max_i` |
| `GRANITE_FAST_RD_RELEASE` | 1 | Scheduler fast read release: skip the `CMD_DELAY` write-data lead while no write is in the line (`pkg:62-69`) | `core:1067` |
| `GRANITE_FAST_REARM_SPAN` | 1 | Fast release re-arms when every spacing an earlier delayed command started has expired (memory-controllers BUG-009) (`pkg:70-74`) | `core:49` |
| `GRANITE_RD_RET_BYPASS` | 1 | Return-ring head bypass: next in-order beat skips the RAM round trip (`pkg:76-79`) | `core:513` |
| `GRANITE_RD_RET_FALLTHRU` | 1 | Return-ring fall-through: a bypass beat that finds the output skid empty goes out in its own cycle (`pkg:81-87`) | `core:514` |
| `GRANITE_STORE_HEAD_BYPASS` | 1 | FIFO store: a read entering an empty bank queue is that bank's head a cycle sooner (`pkg:83-88`) | `core:768` |
| `GRANITE_DFI_CMD_FALLTHRU` | 1 | DFI command FIFO fall-through when empty, same-clock form (`pkg:89-92`) | `core:1364` |
| `GRANITE_STORE_AR_DIRECT` | 1 | FIFO store: an AR that finds the AR hold empty enters its bank queue in the push cycle (`pkg:93-95`) | `core:769` |
| `GRANITE_RD_AR_STAGE_REG` | 1 | Read intake registers the address decode before the store and ring see it; one cycle of AR latency (`pkg:96-101`) | `core:511` |
| `GRANITE_RD_MERGE_MARK_REG` | 1 | Return-ring shadow marking from a register; inert at `STORE_MERGE_EN` 0 (`pkg:102-105`) | `core:512` |
| `GRANITE_STORE_POP_REG` | 0 | FIFO store registered pop, timing only; off (`pkg:106-109`; 1 re-measured with the pool age on, MC-058: the same results, worse at 100 MHz) | `core:770` |
| `GRANITE_SCHED_DIR_OWNS_ROWS` | 1 | Bank pick: the direction holding the bus may close the other direction's row (`pkg:110-118`) | `core:1069`, then `common-ip/rtl/macro/mc_scheduler_plane.sv:1527` |
| `GRANITE_SCHED_DIR_HOLD_IDLE` | 8 | Bank pick: keep the bus on a queued head for up to 8 idle cycles (`pkg:110-119`) | `core:1070`, then `common-ip/rtl/macro/mc_scheduler_plane.sv:1528` |
| `GRANITE_SCHED_RD_PRIO` | 1 | Build the read-priority direction register; selected at run time by `SCHED_POLICY.dir_mode` (memory-controllers MC-024) (`pkg:120-125`) | `core:1071` |
| `GRANITE_AP_SIBLING_HOLD` | 1 | Close-page auto-precharge withheld while head2 is the same row, or the other direction's head hits it (`pkg:126-133`) | `core:1079` |
| `GRANITE_ACLK_MHZ` | 75 | Recorded system clock plan (`pkg:141-147`) | nothing |
| `GRANITE_DFI_MHZ` | 300 | Recorded DRAM data rate, MT/s (`pkg:148`) | nothing |

: Table 15.2: `granite_pkg` constants

The package comment at `pkg:115-117` says nothing reads the two
`GRANITE_SCHED_DIR_*` constants. The RTL contradicts it: `granite_core`
passes both to the scheduler plane, which passes them to `mc_cmd_arb_bank`
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:1069-1070`;
`common-ip/rtl/macro/mc_scheduler_plane.sv:1511-1528`). The RTL is
authoritative: both are live.

## What `product_config.md` chose

`product_config.md` records the reasoning behind the package values; the
plane selection itself is the filelist `granite.f`
(`perf-efficient-ip/granite-ddr2-lpddr2/config/product_config.md:3-8`). Its
choices, as of its 2026-12-20 status line (`cfg:10-18`):

- **Store.** The per-bank FIFO store (`STORE_BACKEND` 1), 16 slots per
  direction, pool-deep bank queues, `BANK_CAP_MIXED` 6, no age (since
  changed: memory-controllers MC-058 sets `HAS_AGE` 1, and `product_config.md`
  is not yet updated), head2 on,
  head bypass and AR direct on, registered pop off, no combining on the FPGA
  SKU. Only each bank's head and head2 records issue; the Micro Architect's
  "option A" rules out a record store or CAM for granite (`cfg:25`). The
  entry store (`STORE_BACKEND` 0) is kept for A/B (`cfg:26`, `cfg:30`). The
  record store ran on granite from 2026-12-15 to 2026-12-18 and was
  reverted (`cfg:14-17`, `cfg:30`).
- **Scheduler.** BANK_PICK with direction ownership, read-priority register,
  close-page sibling hold, close-on-drain, fast read release with span
  re-arm, and the row lane; no record lock, streak cap or adaptive
  read / write switch; external-init mode; no command history (`cfg:28`).
- **Refresh.** Reduced option set: postpone, pull-in, per-bank refresh and
  drain burst all 0 (`cfg:44-55`).
- **Absent planes.** `mc_storage_plane` and `mc_ras_plane` (`cfg:30-31`).
- **AXI plane.** AR-order return ring, no snarf, no narrow pack on the FPGA
  SKU, the four read-latency knobs on (`cfg:24`).
- **CSR.** `granite_csr.rdl` keeps pumice's addresses; absent features are
  reserved, not deleted; `wr_batch_max` and `gear_ratio` are read-only at
  build values (`cfg:97-109`).
- **Board results.** 75 MHz build: 7,982 LUT / 5,715 FF for the routed
  controller; 100 MHz: 8,275 LUT / 5,716 FF at WNS +0.023 ns, which the file
  calls marginal, not closure (`cfg:111-118`). Depth 8 against 16 is
  measured at `cfg:59-67`.
- **Open.** ODT behavior (`cfg:95`). The end-of-updates formal pass has not
  been run (`cfg:17`).

## The FPGA SKU and the research configuration

### Rule

The RTL defaults are the FPGA SKU (the Micro Architect, 2026-11-08: "the
FPGA SKU is the configuration"). The two parameters that differ between the
SKU and the research configuration are `STORE_MERGE_EN` and `NARROW_EN`,
both 0 by default
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:111-112`;
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:60-61`).

| Define | Set by | Effect |
|---|---|---|
| `GRANITE_RESEARCH_CFG` | env `GRANITE_RESEARCH_CFG` not empty and not 0 (`tcl:169-172`) | `char_top` passes `STORE_MERGE_EN` = 1 and `NARROW_EN` = 1 to the harness, overriding `GRANITE_STORE_MERGE_EN` (`char_top:591-596`) |
| `GRANITE_FPGA_SKU` | env `GRANITE_FPGA_SKU` | Nothing: the tcl prints a note and adds no define (`tcl:173-175`); no RTL file tests it |

: Table 15.3: SKU-selection defines

### Build hierarchy on the board

The board top is `granite_char_top` (`TOP` in
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/Makefile:13`).
It instantiates `granite_char_harness` as `u_harness`
(`char_top:528-636`), which instantiates `granite_char_macro` as `u_dut`
(`harness:688-731`), which instantiates `granite_top_geared` as `u_ctrl`
(`macro:708-748`). The macro feeds `dfi_clk` and `dfi_rstn` from the
controller clock and reset, so the board has no DFI crossing
(`macro:749-752`), and converts APB to the PeakRDL cpuif with
`apb4_to_peakrdl` (`macro:641-664`).

`create_project.tcl` sets the Vivado top property to `ddr2_char_top`
(`tcl:285-287`), a module name that is not in the granite filelist; the
Makefile's `TOP` is `granite_char_top`. The tcl does not say how the
mismatch resolves, and this chapter does not rely on it. The constraints file
is `fpga/constraints/ddr2_char_top.xdc` (`tcl:293-295`).

### Values the board build elaborates

Table 15.4 traces every controller parameter the board stack sets. A
parameter not listed takes the `granite_top_geared` default (Table 4.1).

| Parameter at `granite_top_geared` | Board value | Set at |
|---|---|---|
| `HOST_AXI_DATA_WIDTH` | 64 (128 at DFI 1:4) | `char_top:209-218`, through `harness` and `macro:709` |
| `DRAM_BEAT_WIDTH`, `DRAM_DEVICE_WIDTH` | 32, 16 | `char_top:219-220` |
| `DFI_RATE` | 2 (4 at DFI 1:4) | `char_top:221-228` |
| `DRAM_BL` | 4 (8 at DFI 1:4) | `char_top:231-235` |
| `ROW_WIDTH` | 13 | `char_top:29` |
| `COL_WIDTH`, `NUM_BANKS`, `NUM_RANKS` | 10, 8, 1 | `macro:44-47` |
| `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH` | 8, 32 | `harness:26-28`, `macro:710-711` |
| `NUM_ENTRIES` | 16 | `harness:84`, as `WR_CAM_DEPTH` (`harness:699`, `macro:720`) |
| `RD_RET_DEPTH` | 64 | `char_top:612-616` |
| `CSR_ADDR_W` | 12 | `macro:38`, `macro:722` |
| `HAS_LPDDR2` | 0 | `char_top:536` |
| `DFI_CDC_EN` | 0 | `harness:61`, `macro:52` |
| `MON_ACLK_MHZ` | `FPGA_CLK_HZ / 1e6`: 75, or 100 at `GRANITE_SYS_100` | `harness:720`, `char_top:629-635` |
| `STORE_BACKEND`, `DUAL_ISSUE`, `DIR_BATCH_MAX`, `BANK_FIFO_DEPTH`, `HEAD2_EN`, `FIXED_TIMINGS` | 1, 1, 255, 0, 1, 0 | `harness:85-90` |
| `HAS_SNARF`, `INTAKE_FIFO_DEPTH`, `AXI_SKID_DEPTH`, `SHARED_ADDR_MAP` | 0, 0, 2, 0 | `harness:63-66` |
| `HAS_PAGE_POLICY`, `BANK_CAP_MIXED`, `HAS_AGE`, `STORE_MERGE_EN`, `NARROW_EN`, `PP_TIMEOUT_CLOSE`, `HAS_MON`, `BANK_TW` | 1, 6, 1, 0, 0, 1, 0, 5 | `harness:68-76` |
| `DFI_CMD_FIFO_DEPTH`, `DFI_WD_FIFO_DEPTH`, `DFI_RD_FIFO_DEPTH` | 4, 16, 4 | `harness:77-79` |
| `GRANITE_PERF_CNT`, `BANK_EVT_REG`, `CMD_DELAY`, `AGE_WIDTH`, `MON_UNIT_ID`, `MON_AGENT_*`, `T_*` | top defaults (0, 1, 0, 16, `8'h20`, `16'h0010..12`, Table 4.1) | not passed by `macro:708-748` |

: Table 15.4: Board build parameter trace

The DFI 1:4 builds keep the host port at the core width so that the
converters stay bypassed (`char_top:209-215`).

## Board build knobs

### Controller knobs from the environment

`create_project.tcl` turns each of these environment variables, when set and
not empty, into a Verilog define `NAME=value` (`tcl:176-181`).
`granite_char_top` passes the define to the harness parameter of the same
role (`char_top:537-627`). Unset means the RTL default, which is the SKU.

| Environment variable / define | Harness parameter | `char_top` lines |
|---|---|---|
| `GRANITE_FIXED_TIMINGS` (presence only: passes 1) | `FIXED_TIMINGS` | `:537-539` |
| `GRANITE_NUM_ENTRIES` | `NUM_ENTRIES` | `:540-542` |
| `GRANITE_DIR_BATCH_MAX` | `DIR_BATCH_MAX` | `:543-545` |
| `GRANITE_STORE_BACKEND` | `STORE_BACKEND` | `:546-548` |
| `GRANITE_BANK_FIFO_DEPTH` | `BANK_FIFO_DEPTH` | `:549-551` |
| `GRANITE_HEAD2_EN` | `HEAD2_EN` | `:552-554` |
| `GRANITE_DFI_CDC_EN` | `DFI_CDC_EN` | `:555-557` |
| `GRANITE_HAS_SNARF` | `HAS_SNARF` | `:558-560` |
| `GRANITE_INTAKE_FIFO_DEPTH` | `INTAKE_FIFO_DEPTH` | `:561-563` |
| `GRANITE_AXI_SKID_DEPTH` | `AXI_SKID_DEPTH` | `:564-566` |
| `GRANITE_SHARED_ADDR_MAP` | `SHARED_ADDR_MAP` | `:567-569` |
| `GRANITE_HAS_PAGE_POLICY` | `HAS_PAGE_POLICY` | `:570-572` |
| `GRANITE_BANK_TW` | `BANK_TW` | `:573-575` |
| `GRANITE_BANK_CAP_MIXED` | `BANK_CAP_MIXED` | `:576-578` |
| `GRANITE_HAS_AGE` | `HAS_AGE` | `:579-581` |
| `GRANITE_STORE_MERGE_EN` (ignored under `GRANITE_RESEARCH_CFG`) | `STORE_MERGE_EN` | `:590-595` |
| `GRANITE_HAS_MON` | `HAS_MON` | `:596-598` |
| `GRANITE_PP_TIMEOUT_CLOSE` | `PP_TIMEOUT_CLOSE` | `:599-601` |
| `GRANITE_DFI_CMD_FIFO_DEPTH` | `DFI_CMD_FIFO_DEPTH` | `:602-604` |
| `GRANITE_DFI_WD_FIFO_DEPTH` | `DFI_WD_FIFO_DEPTH` | `:605-607` |
| `GRANITE_DFI_RD_FIFO_DEPTH` | `DFI_RD_FIFO_DEPTH` | `:608-610` |
| `GRANITE_DUAL_ISSUE` (own block, `tcl:227-233`) | `DUAL_ISSUE` | `:624-626` |

: Table 15.5: Controller build knobs

Two defines that `char_top` reads have no environment path in the tcl:
`GRANITE_RD_RET_DEPTH` (default 64, `char_top:612-616`) and
`GRANITE_RD_DBG_FIFO` (default 0, `char_top:617-621`). The tcl exports
`PUMICE_RD_RET_DEPTH` and `PUMICE_RD_DBG_FIFO` instead (`tcl:257-282`),
which no granite board file reads. Neither can be set from the granite
`make` flow without editing a file. `GRANITE_PERF_CNT` is a parameter of the
char harness and macro since 2026-12-26 (default 0, `harness:71`,
`macro:62`), so the perf proxy in simulation can set it to 1. The board top
and the tcl have no knob for it, so the board always builds 0.

### Other build defines

| Define | Set by | Effect |
|---|---|---|
| `USE_ASYNC_RESET` | always (`tcl:154`) | Async-reset variant of the reset macros |
| `DDR2_CHAR_SYNTH` | always (`tcl:157`) | Real MMCM, BUFG and IDELAYCTRL in `char_top`; without it every clock aliases `CLK100MHZ` (`char_top:96-193`) |
| `PUMICE_SYS_75` | default on; env `PUMICE_SYS_75=0` turns it off (`tcl:200-209`) | No granite effect: `char_top` does not test it. With it off the tcl still prints "66.67 MHz", but `char_top` builds its default 75 MHz plan |
| `GRANITE_SYS_100` | env `GRANITE_SYS_100` (`tcl:214-218`) | 100 MHz clock plan and `FPGA_CLK_HZ` 100 MHz |
| `GRANITE_DFI4`, `GRANITE_DFI4_100` | env of the same name (`tcl:107-118`, `tcl:234-242`) | DFI 1:4 clock plan, four-phase `a7ddrphy` netlist, `DFI_RATE` 4, `DRAM_BL` 8, 128-bit host |
| `GRANITE_SYS_66` | no tcl path; a define only | 66.67 MHz plan and `FPGA_CLK_HZ` (`char_top:99-106`, `char_top:629-630`) |
| `GRANITE_EXT_CLIENT` | no tcl path; the client rig's filelist | Inserts `granite_ext_client` between the engines and the controller (`char_top:263-272`, `char_top:368-477`) |
| `PUMICE_ENHANCED`, `PUMICE_BANK_SCHED` | env of the same name (`tcl:261-274`) | No granite effect: `PUMICE_ENHANCED` is tested only inside `mc_cmd_arb_frfcfs` (`common-ip/rtl/fub/mc_cmd_arb_frfcfs.sv:1501`), which the BANK_PICK build does not elaborate |

: Table 15.6: Other build defines

### Clock points

The MMCM runs from the 100 MHz board clock; the `a7ddrphy` serializers take
`sys` as CLKDIV and `sys2x` (1:2) or `sys4x` (1:4) as CLK, so the fast clock
must be an exact multiple of `sys` (`char_top:125-130`).

| Profile | Selecting define | `aclk` (sys) | Fast clock | DDR2 rate | `DFI_RATE` / `DRAM_BL` | `FPGA_CLK_HZ` | `char_top` lines |
|---|---|---|---|---|---|---|---|
| Default, the characterization design point | none | 75 MHz | sys2x 150 MHz | DDR2-300 | 2 / 4 | 75 MHz | `:137-145`, `:632-633` |
| 100 MHz | `GRANITE_SYS_100` | 100 MHz | sys2x 200 MHz | DDR2-400 | 2 / 4 | 100 MHz | `:125-136`, `:630-631` |
| 1:4 at 75 MHz | `GRANITE_DFI4` | 75 MHz | sys4x 300 MHz | DDR2-600 | 4 / 8 | 75 MHz | `:116-124` |
| 1:4 at 100 MHz | `GRANITE_DFI4_100` | 100 MHz | sys4x 400 MHz | DDR2-800 | 4 / 8 | 75 MHz unless `GRANITE_SYS_100` is also set | `:107-115`, `:628-634` |
| 66.67 MHz fallback | `GRANITE_SYS_66` | 66.67 MHz | sys2x 133.3 MHz | DDR2-266 | 2 / 4 | 66.67 MHz | `:99-106`, `:628-629` |

: Table 15.7: Board clock points

The MMCM selection order is `GRANITE_SYS_66`, then `GRANITE_DFI4_100`, then
`GRANITE_DFI4`, then `GRANITE_SYS_100`, then the default (`char_top:99-145`).
`IDELAYCTRL` always gets 200 MHz (`char_top:105,114,123,135,143`). The
`aclk` reset is released only when the reset synchronizer, the MMCM lock and
the `IDELAYCTRL` ready are all high (`char_top:196`).

Every timer CSR is a count of `aclk` cycles, so a clock change invalidates
the whole timing CSR set; the host programs it from the build clock
(`perf-efficient-ip/granite-ddr2-lpddr2/config/product_config.md:90-93`).
The `T_*` defaults are the 75 MHz values
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:137-140`).

## Runtime CSRs against build parameters

A knob is either a build parameter (fixed in the bitstream) or a CSR field
(changed by software). Some features need both: the parameter builds the
logic and the CSR selects it. Field-level detail is in
[Chapter 14](../ch08_registers/01_csr_map.md).

| Feature | Build parameter | Runtime CSR |
|---|---|---|
| Store depth, backend, head2, caps, age, combining | `NUM_ENTRIES`, `STORE_BACKEND`, `HEAD2_EN`, `BANK_FIFO_DEPTH`, `BANK_CAP_MIXED`, `HAS_AGE`, `STORE_MERGE_EN` | `SCHED_POLICY.age_thresh` (reset 4; acts with `HAS_AGE` 1, the default) |
| Pick core | `SCHED_CORE` | `SCHED_POLICY.{order_mode, row_sel, col_sel, access_pref, prio_sub, qos_en}` |
| Direction register | `GRANITE_SCHED_RD_PRIO` (builds read priority), `DIR_BATCH_MAX` (batch cap) | `SCHED_POLICY.dir_mode`, `SCHED_DIR_RP.{wr_starve, wr_burst}`, `SCHED_WR_WM.{wr_high_wm, wr_low_wm}`; `SCHED_WR_WM.wr_batch_max` is read-only at 255 |
| Row lane | `DUAL_ISSUE` | `SCHED_POLICY.dual_issue`, `DFI_PHASE.row_phase` (core gate, `core:426-429`) |
| Page policy | `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE` | `PAGE_POLICY_CFG.policy_mode`, `PAGE_TIMEOUT_CFG.tr_init`, `REFRESH_TUNING.page_policy_or` |
| Address map | `SHARED_ADDR_MAP` | `ADDR_MAP.{bank_lsb, hash_en, hash_seed}` |
| JEDEC timings | `FIXED_TIMINGS`, `T_*` (constants at 1) | `TIMINGS_*` (ignored at `FIXED_TIMINGS` 1) |
| Refresh | `REF_HAS_*` all 0 (`core:1083-1086`) | `TIMINGS_RFC_REFI`, `PHY_TIMING.refresh_burst` |
| Init | none | `INIT_TIMING0/1`, `MR0`..`MR3`, `LP_MR1_OP`..`LP_MR3_OP`, `CTRL.init_force_restart` |
| DFI gear and burst | `DFI_RATE`, `DRAM_BL` | `DFI_PHASE.{rd_phase, wr_phase, row_phase, bl}`, `PHY_TIMING.{t_phy_wrlat, t_rddata_en, memtype}`; `DFI_PHASE.gear_ratio` is read-only at `$clog2(DFI_RATE)` |
| DFI crossing, FIFO depths | `DFI_CDC_EN`, `DFI_*_FIFO_DEPTH` | none |
| LPDDR2 training | `HAS_LPDDR2` | `CAL_CTRL`, `CAL_ZQ_INTERVAL`, `CAL_ZQ_TIMING`, `CAL_TRAIN_TIMING` |
| AXI plane | `HAS_SNARF`, `NARROW_EN`, `INTAKE_FIFO_DEPTH`, `AXI_SKID_DEPTH`, `RD_RET_DEPTH` | none |
| Fast release, return-ring latency knobs | `GRANITE_FAST_RD_RELEASE`, `GRANITE_RD_*`, `GRANITE_STORE_*`, `GRANITE_DFI_CMD_FALLTHRU` | none (`fast_rd_en_i` tied 1, `core:1096`) |
| Performance counters | `GRANITE_PERF_CNT` | `PERF_CTRL.snap`; `PERF_INFO.built` reads the parameter |
| Ocelus | `HAS_MON`, `MON_*` | `MON_*` registers |

: Table 15.8: Build parameters and runtime CSRs

On the board the characterization host programs each cell's best runtime
setting from `cell_tuning.py`; `TEST_CELL_TUNE=0` runs every cell at the
power-on value (`cfg:83-89`). The reset values are the most generic setting
(`cfg:83-85`).

## Filelists

### `granite.f`

`granite.f` is the plane selection: per the common HAS a product is a
configuration of the common stack, and this filelist is that configuration
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/filelists/top/granite.f:1-15`).
In order it includes:

| Entry | Pulls in | Line |
|---|---|---|
| `includes/granite_pkg.f` | `reset_defs.svh`, `mc_common_pkg` (by its own filelist) and `granite_pkg.sv`, with the common-ip and AMBA include directories (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/filelists/includes/granite_pkg.f:1-6`) | `:17` |
| `common-ip/.../macro/mc_axi4_plane.f` | AXI4 plane closure | `:18` |
| `common-ip/.../fub/mc_xddr2_entry_store.f` | entry store (`STORE_BACKEND` 0) | `:19` |
| `common-ip/.../fub/mc_bank_fifo_store.f` | per-bank FIFO store (`STORE_BACKEND` 1) | `:20` |
| `common-ip/.../fub/mc_dir_fifo_store.f` | direction store (`STORE_BACKEND` 2) | `:21` |
| `common-ip/.../fub/mc_bank_head_records.f` | head-record builder (`STORE_BACKEND` 0) | `:22` |
| `common-ip/.../macro/mc_init_plane.f` | init plane | `:23` |
| `common-ip/.../macro/mc_scheduler_plane.f` | scheduler plane | `:24` |
| `common-ip/.../macro/mc_training_plane.f` | training plane | `:25` |
| `common-ip/.../macro/mc_dfi_2p1_plane.f` | DFI 2.1 plane | `:26` |
| `common-ip/.../macro/mc_ocelus_plane.f` | Ocelus plane | `:27` |
| `common-ip/.../fub/mc_perf_counters.f` | performance counters, listed unconditionally although generate-gated | `:28-29` |
| `common-ip/.../fub/mc_age_perf_counters.f` | pool-age counters (MC-058), listed unconditionally although generate-gated | `:30` |
| `granite_core.sv` | the core | `:31-32` |

: Table 15.9: `granite.f` contents

All three store backends are compiled into every build; elaboration keeps
one. `granite.f` does not include the CSR block or the top.

### `granite_top_geared.f`

Includes `granite.f`, then `granite_csr.f` (the generated
`granite_csr_pkg.sv` and `granite_csr.sv`), then the converter primitives
`axi_data_upsize.f` and `axi_data_dnsize.f` and the two
`axi4_dwidth_converter_{wr,rd}.f`, then `granite_top_geared.sv`
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/filelists/top/granite_top_geared.f:7-20`;
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/filelists/top/granite_csr.f:2-3`).
The converters are compiled even when the build bypasses them.

### `granite_all.f`

The lint closure for the area: the AMBA include directory, `granite_pkg.f`,
`granite_csr.f`, the six common-ip plane filelists, the four store
filelists, then `granite.f` and `granite_top_geared.f`
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/filelists/granite_all.f:10-34`).
Every block reaches it more than once (once directly, once through
`granite.f`); the duplicates are the same files. `mc_perf_counters` reaches
it only through `granite.f`.

### Board filelist

The board build expands
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/filelists/granite_char_harness.f`
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/Makefile:14`),
which includes the macro's filelist and, through it, the controller
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/filelists/granite_char_harness.f:15-16`).
The tcl drops the Verilator stubs and the `a7ddrphy` simulation stub, and
adds the generated `a7ddrphy` netlist for the selected phase count
(`tcl:92-125`).
