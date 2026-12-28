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

## Block diagram

### Figure 17.1: gabbro board build on the Genesys2 at 100 MHz, build inputs down to the controller core

![gabbro board build on the Genesys2 at 100 MHz, build inputs down to the controller core](../assets/graphviz/91_gabbro_build_assembly.png)

**Source:** [91_gabbro_build_assembly.dot](../assets/graphviz/91_gabbro_build_assembly.dot)

Read the centre column top to bottom. The two make variables become generics
of the board top in the project script; the board top, the harness and the
macro each pass their parameters down and add their own defaults;
`gabbro_top_geared` hands every parameter it has to `gabbro_core`. Below the
core the DFI leaves through the harness's alignment stages to the PHY in the
board top and the DDR3 pads; read data climbs the same way in green. The host
on the right programs the controller's registers at run time. Table 17.7
traces each parameter value in the figure to its line.

## Sources

This chapter states what each gabbro build contains and where every value
comes from. All files are read at the documented tree, commit ae51a748f with the
fixes of 2026-12-27 applied and the scheduler settings file of 2026-12-28 added
([Document information](../ch00_front_matter/00_document_info.md)).
Table 17.1 gives the short names used in this chapter's tables; prose
citations give full paths. Paths beginning `perf-efficient-ip/` or
`common-ip/` are relative to `projects/components/mem-ctrl-ip/`; paths
beginning `projects/` are repo-relative. `BOARD` stands for
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro`.

| Short name | File |
|---|---|
| `pkg` | `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv` |
| `sched_cfg` | `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_sched_cfg.svh` |
| `core` | `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv` |
| `geared` | `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv` |
| `cfg` | `perf-efficient-ip/gabbro-ddr3-lpddr3/config/product_config.md` |
| `rdl` | `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl` |
| `char_top` | `BOARD/build-gabbro/rtl/gabbro_char_top.sv` |
| `harness` | `BOARD/rtl/gabbro_char_harness.sv` |
| `macro` | `BOARD/rtl/gabbro_char_macro.sv` |
| `mk` | `BOARD/build-gabbro/Makefile` |
| `tcl` | `BOARD/build-gabbro/fpga/tcl/create_project.tcl` |
| `xdc` | `BOARD/build-gabbro/fpga/constraints/timing.xdc` |
| `readme` | `BOARD/README.md` |

: Table 17.1: Source files for this chapter

## `gabbro_pkg`

`gabbro_pkg` is where the SKU's structural choices live
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:8-13`);
since 2026-12-28 the scheduler settings are in a file of their own (section
"The scheduler settings file" below). It
declares only `parameter` constants; it has no types and no functions.
`gabbro_core` and `gabbro_top_geared` import it
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:57`;
`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv:45`), and so
do both DV wrappers and the three board modules (`harness:66`; the macro and
the board simulation top read the geometry constants as parameter defaults).

The package states that the scheduler, store and AXI knobs are carried from
granite: their values, and the measurements quoted beside them in granite's
package, were taken on the DDR2 SKU and have not been re-measured on DDR3
(`pkg:15-17`). This chapter repeats none of those measurements.

| Constant | Value | Meaning | Read by |
|---|---|---|---|
| `GABBRO_NUM_RANKS` | 1 | Ranks (`pkg:31`) | `core:63`, `geared:56`, board and DV defaults |
| `GABBRO_NUM_BANKS` | 8 | Banks per rank (`pkg:32`) | `core:67`, `geared:58` |
| `GABBRO_ROW_WIDTH` | 15 | Row address bits, 32K rows (`pkg:33`) | `core:68`, `geared:59` |
| `GABBRO_COL_WIDTH` | 10 | Column address bits, 1K columns (`pkg:34`) | `core:69`, `geared:60` |
| `GABBRO_DFI_RATE` | 4 | DFI phases per controller clock; must equal the PHY's phase count (`pkg:35`) | `core:70`, `geared:61` |
| `GABBRO_DRAM_BEAT_WIDTH` | 64 | DFI data bits per phase: twice the DQ width on DDR3, because one phase carries two transfers (`pkg:36-39`) | `core:71`, `geared:62` |
| `GABBRO_DRAM_DEVICE_WIDTH` | 32 | The DQ bus (`pkg:40`) | `core:72`, `geared:63` |
| `GABBRO_DRAM_BL` | 8 | DRAM burst length, MR0 BL8; one per controller instance (`pkg:41`) | `core:73`, `geared:64` |
| `GABBRO_ACLK_MHZ` | 100 | Controller clock of the board plan (`pkg:44-52`) | `core:132`, `geared:94`: the default of `MON_ACLK_MHZ` only |
| `GABBRO_DFI_MHZ` | 400 | DRAM CK of the board plan; 800 MT/s on DQ (`pkg:53`) | no RTL; the `gear_ratio` field description cites it (`rdl:220`) |
| `GABBRO_SEAM_N` | 16 | Store slots per direction (`pkg:55-59`) | nothing since 2026-12-28: the default of `NUM_ENTRIES` is `CFG_NUM_ENTRIES`, also 16 (`core:74`, `geared:65`, `sched_cfg:13`) |
| `GABBRO_ENTRY_STORE_DEPTH` | 8 | Recorded depth of the entry store, which is archived (`pkg:60`) | nothing |
| `GABBRO_WR_DATA_BUF_WORDS` | 16 | Write-data staging words (`pkg:62-65`) | `core:725`, passed to `mc_store_bank_fifo` and on to the core store; a port-compatibility parameter that `mc_bank_fifo_store` does not use (`common-ip/rtl/fub/mc_bank_fifo_store.sv:163`) |
| `GABBRO_DIR_BATCH_MAX` | 255 | Column fires in one direction before the pick hands the bus over while the other waits (`pkg:67-68`) | `geared:102`, then the core port `sched_wr_batch_max_i` (`geared:721`) |
| `GABBRO_RD_RET_BYPASS` | 1 | Return-ring head bypass (`pkg:84`) | `core:598` |
| `GABBRO_RD_RET_FALLTHRU` | 1 | Return-ring fall-through (`pkg:85`) | `core:599` |
| `GABBRO_STORE_HEAD_BYPASS` | 1 | FIFO store head bypass (`pkg:86`) | `core:726` |
| `GABBRO_DFI_CMD_FALLTHRU` | 1 | DFI command FIFO fall-through; same-clock builds only, inert with the crossing on (`pkg:87-88`) | `core:1290` |
| `GABBRO_STORE_AR_DIRECT` | 1 | FIFO store: AR enters its bank queue directly (`pkg:89`) | `core:727` |
| `GABBRO_RD_AR_STAGE_REG` | 1 | Was the per-burst read intake's address-decode register (`pkg:90`) | nothing: the single axi4-plane has no such parameter and `gabbro_core` no longer passes it |
| `GABBRO_RD_MERGE_MARK_REG` | 1 | Was the return ring's shadow marking register, for combining (`pkg:91-92`) | nothing: no combining is built and `gabbro_core` no longer passes it |
| `GABBRO_STORE_POP_REG` | 0 | FIFO store registered pop (`pkg:93`) | `core:728` |

: Table 17.2: `gabbro_pkg` constants

Five constants left the package on 2026-12-28: `GABBRO_FAST_RD_RELEASE`,
`GABBRO_FAST_REARM_SPAN`, `GABBRO_SCHED_DIR_OWNS_ROWS`,
`GABBRO_SCHED_DIR_HOLD_IDLE` and `GABBRO_SCHED_RD_PRIO`. Their comments
remain, each with a line naming the settings file (`pkg:74-83`,
`pkg:94-96`).

Four structural choices are stated in the package as comments because they
are not package values (`pkg:98-112`):

- **memtype.** DDR3 only. `gabbro_core` has no memtype port and gives every
  block the constant `MEMTYPE_DDR3` (`core:396`).
- **`DUAL_ISSUE`.** A parameter of `gabbro_core` and `gabbro_top_geared`
  (default 1, `core:88`, `geared:73`), not a package value.
- **RAS plane.** Absent, expressed as omission.
- **LPDDR2 maintenance and DQ calibration.** Absent; the scheduler's
  `maint_*` port is tied off (`core:1175-1183`).

## The scheduler settings file

gabbro's scheduler settings are in
`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_sched_cfg.svh`
(`sched_cfg`). The file declares 29 `CFG_*` localparams, the same names in
the same order in every controller's file, and is included at the head of
the parameter lists of `gabbro_core` (`core:59-60`) and `gabbro_top_geared`
(`geared:47-48`); `gabbro.f` adds the include directory (Table 17.16).
gabbro's class is perf-efficient and its reference is granite. A value that
differs from granite's must carry a `DRIFT` comment; the test
`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` holds that rule,
the same-names rule, and that the register resets named in Table 17.20
equal the file. The comparison across controllers is in the common MAS,
[Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what) (Tables SP.2a, SP.2b and SP.2), and is not repeated here.

| Setting | Value | Meaning | Read at |
|---|---|---|---|
| `CFG_NUM_ENTRIES` | 16 | Seam entries per direction (`sched_cfg:13`) | default of `NUM_ENTRIES`, `core:74`, `geared:65` |
| `CFG_DUAL_ISSUE` | 1 | Build the row lane (`sched_cfg:14`) | default of `DUAL_ISSUE`, `core:88`, `geared:73` |
| `CFG_FAST_RD_RELEASE` | 1 | Build the fast read release (`sched_cfg:15`) | `core:992` |
| `CFG_FAST_REARM_SPAN` | 1 | Fast release re-arms when every spacing an earlier delayed command started has expired at the DFI (memory-controllers BUG-009); 0 = the idle-run rule (`sched_cfg:16`) | default of `FAST_REARM_SPAN`, `core:80` |
| `CFG_CLOSE_ON_DRAIN` | 1 | The last same-row column carries auto-precharge (`sched_cfg:17`) | `core:1003` |
| `CFG_BANK_AP_DRAIN_ARMED` | 0 | Bank pick `AP_DRAIN_ARMED` (`sched_cfg:18`) | `core:1004` |
| `CFG_BANK_DRAIN_CLOSE_ARMED` | 0 | Bank pick `DRAIN_CLOSE_ARMED` (`sched_cfg:19`) | `core:1005` |
| `CFG_BANK_AP_SIBLING_HOLD` | 1 | Bank pick `AP_SIBLING_HOLD`: hold the close-page AP for a same-row sibling (`sched_cfg:20`). 0 up to the build of 2026-12-27 | `core:1010` |
| `CFG_BANK_ROW_FIRE_STALE` | 0 | Bank pick `ROW_FIRE_STALE` (`sched_cfg:21`) | `core:1006` |
| `CFG_PP_OPEN_DRAIN_ARM` | 0 | Page policy: the drain-close predictor arms in page mode 0 (`sched_cfg:22`) | `core:1007` |
| `CFG_HAS_RD_PRIO` | 1 | Build the read-priority direction register; selected at run time by `SCHED_POLICY.dir_mode` (memory-controllers MC-024) (`sched_cfg:23`) | `core:996` |
| `CFG_RD_PRIO_EN` | 0 | Read priority out of reset (`sched_cfg:24`) | no RTL: the reset of `SCHED_POLICY.dir_mode` (`rdl:514`) |
| `CFG_WR_STARVE` | 512 | Read priority: write starvation bound, cycles (`sched_cfg:25`) | no RTL: the reset of `SCHED_DIR_RP.wr_starve` (`rdl:617`) |
| `CFG_WR_BURST` | 128 | Read priority: write hold cap, columns (`sched_cfg:26`) | no RTL: the reset of `SCHED_DIR_RP.wr_burst` (`rdl:619`) |
| `CFG_DIR_OWNS_ROWS` | 1 | The direction holding the bus may close the other direction's row (`sched_cfg:27`) | `core:994`, then `common-ip/rtl/macro/mc_scheduler_plane.sv:1527` |
| `CFG_DIR_HOLD_IDLE` | 8 | Hold the direction on a queued head for up to 8 idle cycles (`sched_cfg:28`) | `core:995` |
| `CFG_DIR_ADAPT` | 0 | Build the adaptive read / write switch (`sched_cfg:29`) | `core:1008`, `core:1023` |
| `CFG_DIR_WR_HI`, `CFG_DIR_WR_LO`, `CFG_DIR_IDLE`, `CFG_DIR_STARVE` | 0, 0, 0, 0 | Adaptive switch thresholds; unread while `CFG_DIR_ADAPT` is 0 (`sched_cfg:30-33`) | `core:1024-1027` |
| `CFG_DEMAND_PIPE` | 0 | Plane `DEMAND_PIPE`: the open-row demand vector one register later (`sched_cfg:34`) | `core:1009` |
| `CFG_RESTART_QUIESCE` | 1 | Close every bank and hold demand across a restart. The one declared drift: granite has 0; a DDR3 restart drops RESET#, so the banks must be closed first (`sched_cfg:35`) | `core:859` (init sequencer), `core:997` (scheduler plane) |
| `CFG_REC_FAIR_AGE`, `CFG_FAIR_CAP` | 0, 0 | Record lock age and streak cap out of reset (`sched_cfg:36-37`) | nothing in gabbro: the plane's `fair_*` inputs are left at their defaults |
| `CFG_LANE_AGED`, `CFG_PRE_COURTESY_AGED` | 0, 0 | The row lane reads the aged set; an aged candidate lifts the precharge courtesy (memory-controllers MC-058) (`sched_cfg:38-39`) | defaults of `LANE_AGED`, `PRE_COURTESY_AGED`, `core:117-118` |
| `CFG_BANK_TW` | 5 | Per-bank timer width, bits (`sched_cfg:40`) | default of `BANK_TW`, `core:122`, `geared:86` |
| `CFG_BANK_EVT_REG` | 1 | Bank timers load one register after the fire strobe (`sched_cfg:41`) | default of `BANK_EVT_REG`, `core:123`, `geared:87` |

: Table 17.20: `gabbro_sched_cfg.svh` settings

Up to the build of 2026-12-27 gabbro had no setting for the close-page
sibling hold: `gabbro_core` passed no `BANK_AP_SIBLING_HOLD` and the plane's
default 0 applied. Since 2026-12-28 the file sets it to 1, granite's value,
and `gabbro_core` passes it (`core:1010`). Chapter 9 describes what the hold
does and Chapter 18 has the board pass that measured the change. The
configuration note records the hold as built
(`perf-efficient-ip/gabbro-ddr3-lpddr3/config/product_config.md:32-35`).

## Parameters that are not in the package

The pool age and the counters are `gabbro_core` parameters with literal
defaults, not package constants. Table 17.3 lists every non-derived
parameter whose default is not a package constant (a `CFG_*` default is a
settings-file value, Table 17.20), and whether
`gabbro_top_geared` lets an integrator set it. Chapter 5 has the complete
parameter table of the core and Chapter 4 that of the top.

| Parameter | Default | In `gabbro_core` | In `gabbro_top_geared` |
|---|---|---|---|
| `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH` | 8, 32 | `core:61-62` | `geared:54-55` |
| `HOST_AXI_DATA_WIDTH`, `AXI_USER_WIDTH` | 128, 8 | not a core parameter (the core's AXI is the DFI word; `UW` 1, `core:187`) | `geared:50-51`; `UW` is passed as `AXI_USER_WIDTH` (`geared:661`) |
| `RD_RET_DEPTH`, `CMD_DELAY`, `AGE_WIDTH` | 32, 0, 16 | `core:75-77` | `geared:66-68` |
| `SCHED_CORE` | `MC_SCHED_BANK_PICK` | `core:79` | not exposed: always the core default |
| `FAST_REARM_SPAN` | `CFG_FAST_REARM_SPAN` (1) | `core:80` | not exposed |
| `DUAL_ISSUE` | `CFG_DUAL_ISSUE` (1) | `core:88` | `geared:73` |
| `STORE_BACKEND`, `BANK_FIFO_DEPTH`, `HEAD2_EN` | 1, 0, 1 | `core:92-98` | `geared:69`, `geared:74-75` |
| `DFI_CDC_EN` | 1 | `core:100` | `geared:76` |
| `HAS_SNARF`, `INTAKE_FIFO_DEPTH`, `AXI_SKID_DEPTH`, `SHARED_ADDR_MAP` | 0, 0, 2, 0. `HAS_SNARF` and `SHARED_ADDR_MAP` must stay 0 (`$error` at 1, `core:580-582`); `INTAKE_FIFO_DEPTH` is read by nothing | `core:102-105` | `geared:78-81` |
| `HAS_PAGE_POLICY`, `BANK_CAP_MIXED` | 1, 6 | `core:107-108` | `geared:82-83` |
| `HAS_AGE` | 1 | `core:109-112` | `geared:84` |
| `LANE_AGED`, `PRE_COURTESY_AGED` | `CFG_LANE_AGED`, `CFG_PRE_COURTESY_AGED` (0, 0) | `core:113-118` | not exposed |
| `PP_TIMEOUT_CLOSE`, `BANK_TW`, `BANK_EVT_REG` | 1, `CFG_BANK_TW` (5), `CFG_BANK_EVT_REG` (1) | `core:119-123` | `geared:85-87` |
| `STORE_MERGE_EN`, `NARROW_EN` | 0, 0. `STORE_MERGE_EN` must stay 0 (`$error` at 1, `core:580-582`) | `core:124-125` | `geared:88-89` |
| `GABBRO_PERF_CNT` | 0 | `core:126-129` | `geared:90-91` |
| `HAS_MON`, `MON_ACLK_MHZ`, `MON_UNIT_ID`, `MON_AGENT_RD/WR/CORE` | 0, 100, `8'h20`, `16'h0010..12` | `core:130-136` | `geared:92-98` |
| `DFI_CMD_FIFO_DEPTH`, `DFI_WD_FIFO_DEPTH`, `DFI_RD_FIFO_DEPTH` | 4, 16, 4 | `core:137-141` | `geared:99-101` |
| `DIR_BATCH_MAX` | `GABBRO_DIR_BATCH_MAX` (255) | not a core parameter (a core input port) | `geared:102` |
| `FIXED_TIMINGS`, `T_*` | 0; Table 17.4 | `core:155-160` | `geared:103-108` |
| `CSR_ADDR_W` | 12 | not a core parameter | `geared:124` |

: Table 17.3: Parameters with defaults outside the package

`gabbro_top_geared` passes every parameter it has to the core
(`geared:658-705`). Four core parameters cannot be reached through the top:
`SCHED_CORE`, `FAST_REARM_SPAN`, `LANE_AGED` and `PRE_COURTESY_AGED`. A build
through `gabbro_top_geared` always takes their core defaults.

### Compile-time timings

With `FIXED_TIMINGS` 1 the scheduler compares against the `T_*` constants and
the `TIMINGS_*` registers are ignored; with 0, the default, it uses the CSR
inputs (`core:408-428`). The `T_*` defaults are derived for the Genesys2 part
(MT41J256M16, DDR3-1600 bin run at DDR3-800) at the 100 MHz board clock, and
each is also safe on the 80 MHz build; `T_REFI`, a maximum, is the 80 MHz
count (`core:142-154`). The core's comment states they are not
board-validated and that `FIXED_TIMINGS` stays 0 until the board point
derives and measures them (`core:153-154`).

| Constant | Value (controller cycles) | Constant | Value |
|---|---|---|---|
| `T_RCD` | 3 | `T_RRD` | 2 |
| `T_RP` | 3 | `T_WTR` | 4 |
| `T_RAS` | 5 | `T_RTW` | 8 |
| `T_RC` | 6 | `T_CCD` | 1 |
| `T_WR` | 5 | `T_REFI` | 624 |
| `T_RTP` | 2 | `T_RFC` | 27 |
| `T_FAW` | 6 | | |

: Table 17.4: `T_*` defaults (`core:156-160`, `geared:104-108`)

Under `FIXED_TIMINGS` both auto-precharge tRP paths take `T_RP`
(`core:416-417`).

## What `product_config.md` chose

`product_config.md` records the reasoning behind the SKU; the plane selection
itself is the filelist `gabbro.f`. Its choices, as of its 2026-12-20 status
line (`cfg:7-9`):

- **axi4-plane.** `mc_axi4_plane` with the AR-order return ring, as granite.
  The Micro Architect ruled on 2026-12-20 that gabbro stays on the ring and
  the per-bank FIFO store; the move to the record store (memory-controllers
  MC-046) was not taken (`cfg:15`). Since the Micro Architect's rulings of
  2026-12-27 the plane is the single `mc_axi4_plane` every controller
  builds, here with `RD_RETURN_RING` 1 (`core:597`); `cfg:15` says the
  same.
- **Store.** `mc_storage_plane` is absent. `gabbro_core` builds a storage
  backend in its place, chosen by `STORE_BACKEND`: 1, the default, is
  the storage-plane `mc_store_bank_fifo` (record expanders in front of the
  core `mc_bank_fifo_store`, `core:709`); 0, the entry store, is archived
  (2026-12-27) and stops elaboration (`cfg:16` records both, and names
  `mc_store_bank_fifo` for 1).
- **Scheduler.** BANK_PICK, external init and refresh, `HAS_ZQ` 1. DDR3 init
  is `mc_xddr3_init_sequencer` with `mc_xddr3_mode_register`; the elastic
  DDR3 refresh `mc_xddr3_refresh_ctrl` sits outside the plane (`cfg:17`).
- **Training.** `mc_xddr3_training_plane`: ZQCS scheduling and write
  leveling (`cfg:18`).
- **RAS.** Absent today; ECC remains a candidate (`cfg:19`).
- **DFI.** `mc_dfi_3p1_plane`, full (`cfg:20`).
- **Ocelus.** Built behind `HAS_MON`, default 0 (`cfg:22-25`).
- **Knobs.** The note keeps the clock plan, the seam depth and the store
  and release knobs in `gabbro_pkg.sv`, and says the scheduler settings
  live in `gabbro_sched_cfg.svh` since 2026-12-28 and equal granite's, the
  close-page sibling hold included (`sched_cfg:20`); the one declared
  difference is the restart quiesce (`sched_cfg:35`; `cfg:29-37`).
- **CSR.** `gabbro_csr.rdl` is granite's map narrowed to `gabbro_core`'s
  ports plus the DDR3 registers; resets are the Genesys2 point, each also
  safe at the 80 MHz build (`cfg:39-48`).
- **Board.** Genesys2, 100 MHz controller and 400 MHz CK since 2026-12-03,
  with the 80 MHz build kept selectable (`cfg:50-54`).

`product_config.md` does not mention the pool age, `HAS_AGE`, or the
performance counters.

## Options that no longer build

Three parameters of `gabbro_core` and `gabbro_top_geared` name features the
single axi4-plane does not carry (`common-ip/rtl/macro/mc_axi4_plane.sv:50`):

| Parameter | Feature it used to build | Now |
|---|---|---|
| `STORE_MERGE_EN` | Write combining and read shadowing in the FIFO store | Not built. 1 stops elaboration (`core:580-582`); the merge statistics read 0 (`core:788-789`) |
| `HAS_SNARF` | The snarf probe in the read intake | Not built. 1 stops elaboration (`core:580-582`) |
| `SHARED_ADDR_MAP` | One address mapper shared by both intakes | Not built. 1 stops elaboration (`core:580-582`) |

: Table 17.5: Parameters that stop elaboration when set

All three default to 0 and the board build leaves them at 0, so the Genesys2
build and both component testbenches elaborate as before.
`INTAKE_FIFO_DEPTH` is still accepted and
has no effect (`core:103`; nothing in the core reads it).

## Build hierarchy on the board

The board is the Digilent Genesys 2: a Kintex-7 xc7k325tffg900-2 (`tcl:12`)
with two MT41J256M16 devices side by side, a 32-bit DDR3 bus of 1 GiB,
behind the LiteDRAM `k7ddrphy` with four phases (`readme:3-4`). The area
Makefile forwards every target to `build-gabbro`
(`BOARD/Makefile:8-23`).

| Level | Module | Instance | Where |
|---|---|---|---|
| Board top | `gabbro_char_top` | (top; `TOP` in `mk:23`, `tcl:13`) | `char_top:58` |
| Harness | `gabbro_char_harness` | `u_harness` | `char_top:476-491` |
| Macro | `gabbro_char_macro` | `u_macro` | `harness:521-540` |
| Controller | `gabbro_top_geared` | `u_ctrl` | `macro:668-688` |
| CSR adapter | `apb4_to_peakrdl` | `u_csr_shim` | `macro:623` |

: Table 17.6: Board build hierarchy

What each level owns:

- **`gabbro_char_top`** owns clocking, the `IDELAYCTRL`, the flat-to-phase
  DFI adapter, the generated `k7ddrphy` and the pads (`char_top:5-9`). One
  MMCM takes the 200 MHz differential board clock to an 800 MHz VCO and
  produces sys4x (DRAM CK, 4 x `CLK_HZ`), sys (the controller clock,
  `CLK_HZ`) and the 200 MHz `IDELAYCTRL` reference (`char_top:112-153`).
  Resets are held until the MMCM locks and the `IDELAYCTRL` reports ready
  (`char_top:166-186`).
- **`gabbro_char_harness`** owns the host UART path, the configuration
  bridge, `harness_csr`, the macro and the board-side DFI alignment stages
  `dfi_cmd_delay` and `dfi_rddata_delay` (`harness:5-10`). The simulation
  gate wraps this same module, so the gate and the bitstream run one harness
  (`harness:8-10`). It ties `dfi_init_complete` high, because the `k7ddrphy`
  has no init handshake (`harness:594`).
- **`gabbro_char_macro`** owns the characterization engines, the APB to
  PeakRDL adapter and the controller. It feeds `dfi_clk` and `dfi_rstn` from
  the controller clock and reset, so the board has no DFI crossing, and sets
  `DFI_CDC_EN` 0 (`macro:681`, `macro:689-692`). The Ocelus AXI4-Lite writer
  is answered locally (`macro:708-718`).

On the board the controller's DFI 3.1 write-leveling handshake has no PHY
partner: the request, mode and strobe outputs are left open, the
acknowledge is tied idle (high) and `dfi_prime_dq_i` is tied 0. Write
leveling is done by the host through the PHY's own CSRs, reached through
`harness_csr` (`macro:784-792`). Chapter 12 describes the leveling logic the
controller builds regardless.

### Values the board build elaborates

Table 17.7 traces every controller parameter the board stack sets. A
parameter not listed takes the `gabbro_top_geared` default (Table 17.3).

| Parameter at `gabbro_top_geared` | Board value | Set at |
|---|---|---|
| `HOST_AXI_DATA_WIDTH` | 256, the DFI word, so the width converters are bypassed | `char_top:70`, `char_top:486`, `harness:85`, `macro:669` |
| `AXI_USER_WIDTH`, `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH` | 8, 8, 32 | `harness:79`, `harness:93-94`, `macro:670-672` |
| `NUM_RANKS` | 1 | `char_top:478` |
| `NUM_BANKS`, `ROW_WIDTH`, `COL_WIDTH` | 8, 15, 10 | `char_top:63-65`, `macro:673-676` |
| `DFI_RATE`, `DRAM_BL` | 4, 8 | `char_top:66-67` |
| `DRAM_BEAT_WIDTH`, `DRAM_DEVICE_WIDTH` | 64, 32 | `char_top:68-69` |
| `DFI_CDC_EN` | 0 | `macro:681` |
| `HAS_MON` | 0 | `macro:89` (macro default; the harness does not pass it), `macro:682` |
| `FIXED_TIMINGS` | 0 | `harness:99`, `macro:683` |
| `NARROW_EN` | 1 | `char_top:71`, `harness:90`, `macro:684` |
| `GABBRO_PERF_CNT` | 1 in the `make` flow (the top's own default is 0) | `mk:45-49`, `tcl:75-77`, `char_top:72`, `macro:685` |
| `DUAL_ISSUE` | 1 | `harness:92` (the board top does not pass it), `macro:686` |
| `CSR_ADDR_W` | 12 | `macro:75`, `macro:687` |
| `HAS_AGE`, `STORE_BACKEND`, `NUM_ENTRIES`, `RD_RET_DEPTH`, `BANK_FIFO_DEPTH`, `HEAD2_EN`, `STORE_MERGE_EN`, `BANK_CAP_MIXED`, `BANK_TW`, every FIFO depth, `MON_*`, `T_*` | top defaults (1, 1, 16, 32, 0, 1, 0, 6, 5, ...) | not passed by `macro:668-687` |

: Table 17.7: Board build parameter trace

Two board values differ from the RTL defaults: `NARROW_EN` is 1 (the board
carries `mc_axi4_narrow_pack` so the half-burst profiles can move 16-byte
halves of the 32-byte burst as narrow beats, `harness:86-90`,
`readme:15-17`), and `GABBRO_PERF_CNT` is 1. `HAS_AGE` has no board
parameter anywhere in the stack, so the board build takes the top default,
1, and cannot build the age out without an RTL edit.

## Board build knobs

### Make variables

`build-gabbro/Makefile` holds variables only; the flow logic is the shared
`make/fpga_flow.mk` (`mk:1-4`, `mk:56`).

| Variable | Default | Effect |
|---|---|---|
| `SYS_CLK_HZ` | 100000000 | The controller clock. Exported, and passed to Vivado as the `CLK_HZ` generic of `gabbro_char_top`, so the MMCM dividers, the UART divisor and the harness's build-clock word follow it (`mk:35-43`, `tcl:67-74`). 80000000 builds the first-silicon point |
| `GABBRO_PERF_CNT` | 1 | The controller's performance counters, as the `GABBRO_PERF_CNT` generic (`mk:45-49`, `tcl:75-77`). 0 builds the counter-free core |
| `BOARD` | `genesys2` | Board name for the shared flow (`mk:25`) |
| `LITEX_VENV` | `/mnt/data/tools/litex-venv` | Python environment that runs the PHY generator (`mk:82`) |
| `LITEX_PYTHONPATH` | empty | Directory that supplies `litex_boards` to the generator (`mk:83`) |
| `BUILD` | `gabbro` | Area dispatcher: which `build-*` directory to forward to; one exists (`BOARD/Makefile:9-11`) |

: Table 17.8: Board make variables

Fixed in the Makefile: `FLOW` `gabbro_ddr3`, `TOP` `gabbro_char_top`,
`FILELIST` `rtl/filelists/gabbro_char_board.f` (`mk:22-24`); the lint targets
swap in `gabbro_char_board_lint.f` (`mk:33`) and lint with the same two
generics (`mk:59`). `PREBUILD` checks the generated configuration bridge
against its `.toml` and never regenerates it (`mk:51-54`).

The Vivado project sets one generic list from the environment: `CLK_HZ` and
`GABBRO_PERF_CNT` (`tcl:71-81`). It has no define-per-knob mechanism: the
store, scheduler and DFI parameters of the controller have no board build
knob. Changing one means editing `gabbro_char_macro.sv`.

### Targets

| Target | What it does |
|---|---|
| `make sim` | The board gate: the host program against the harness in cocotb. Must pass before a board is programmed (`mk:6-7`, `mk:28-30`) |
| `make lint` | Verilator lint of the top against the PHY's blackbox stub (`mk:8`, `mk:33`) |
| `make phy` | Generate the `k7ddrphy` for `SYS_CLK_HZ` if absent, then check it (`mk:85-88`) |
| `make bitstream` | Vivado synthesis, implementation and bitstream; needs the PHY (`mk:9`, `mk:103`) |
| `make program` | Program the board (`mk:10`) |

: Table 17.9: Board make targets

### The generated PHY

The PHY is generated per clock into
`build-gabbro/rtl/generated/k7ddrphy_<MHz>mhz/`, which is build output and
not tracked (`mk:61-73`, `BOARD/build-gabbro/.gitignore:11-12`). The
filelists name it through `$GABBRO_PHY_DIR` (`mk:70`;
`BOARD/build-gabbro/rtl/filelists/gabbro_char_board.f:24-25`). `phy-check`
refuses a PHY whose CSR map records another clock, and `bitstream`, `synth`,
`project` and `lint` all depend on it (`mk:96-103`). The generator, the
blackbox generator, the DDR3 pin constraints and the flat-to-phase DFI
adapter are read by reference from the neighbouring Genesys2 DDR3 board
area, which owns them (`mk:74`, `mk:94`, `tcl:85-88`,
`BOARD/build-gabbro/rtl/filelists/gabbro_char_board.f:21-22`). Both PHY
directories, 100 MHz and 80 MHz, are present in the working tree.

### Clock points

| Point | `SYS_CLK_HZ` | Controller clock | DRAM CK | DDR3 rate | CL / CWL | UART divisor |
|---|---|---|---|---|---|---|
| Board point (default) | 100000000 | 100 MHz | 400 MHz (tCK 2.5 ns) | DDR3-800 | 6 / 5 | 868 |
| First silicon | 80000000 | 80 MHz | 320 MHz (tCK 3.125 ns) | 640 MT/s | 6 / 5 | 695 |

: Table 17.10: Board clock points (`char_top:15-22`, `char_top:41-49`, `mk:35-42`, `harness:32-33`)

Any `CLK_HZ` must divide the 800 MHz VCO with sys4x on the MMCM's 0.125
divider grid; the top raises an elaboration error otherwise
(`char_top:112-121`). Every timer CSR is a count of controller clock cycles,
so a clock change invalidates the whole timing CSR set
(`pkg:46-50`). The CSR resets are the 100 MHz values and each is also safe at
80 MHz; the tREFI reset is the 80 MHz count, 624, so that it is safe at both,
and a host that derives the timings from the build clock writes 780 at
100 MHz (`readme:80-84`).

### Constraints

| File | Content |
|---|---|
| `fpga/constraints/board_pins.xdc` | The 200 MHz LVDS clock (5 ns `create_clock`), reset button, UART and LED pins |
| DDR3 pin file (generated, read by reference) | The 71 DDR3 pins (`tcl:85-88`) |
| `fpga/constraints/timing.xdc` | Asynchronous board I/O false paths (`xdc:14-18`); configuration CSRs as false paths (`xdc:20-38`); the harness's static words (`xdc:40-46`); 0.200 ns setup uncertainty on the controller clock (`xdc:48-53`) |
| `fpga/constraints/idelay_group.xdc` | One `IODELAY_GROUP` for the `IDELAYCTRL` and every `IDELAYE2` / `ODELAYE2`; read after synthesis (`tcl:95-96`) |

: Table 17.11: Board constraint files

The MMCM output clocks are not re-declared; Vivado derives them
(`xdc:3-12`). The 0.2 ns uncertainty is the Micro Architect's timing budget
(2026-11-08): a report is closed only when WNS is not negative under it
(`xdc:48-53`).

The configuration false-path list names registers of `gabbro_csr` by their
field-storage name: every `TIMINGS_*`, `DFI_PHASE`, `PHY_TIMING`,
`REFRESH_TUNING`, `ADDR_MAP`, `INIT_TIMING0..2`, `MR0..3`, `ZQ_CFG`,
`ZQ_INTERVAL`, `WRLVL_TIMING0..2`, `SCHED_POLICY`, `SCHED_WR_WM`,
`SCHED_DIR_RP`, `PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG`, `REF_CTRL`,
`PERF_QDEPTH_CFG` and seven `MON_*` registers (`xdc:37-38`). `CTRL`, `WRLVL_CFG`, `MON_CTRL`,
`MON_WATERMARK` and every status register are deliberately left timed
(`xdc:30-35`). `SCHED_POLICY` is in the list, so `age_thresh` is a false
path.

### Host program and its knobs

The host runs over the board UART and, unchanged, over a simulated UART in
the gate.

| Program | Purpose |
|---|---|
| `host/gabbro_device.py` | The controller by register name, and the `k7ddrphy` alignment derivation from the build clock |
| `host/gabbro_char.py` | The characterization driver and `smoke()` |
| `host/gabbro_leveling.py`, `host/host_level.py` | PHY leveling; writes `results/k7_leveling.json` |
| `host/host_smoke.py` | Board smoke test |
| `host/gabbro_bw.py` | First sequential bandwidth |
| `host/gabbro_char_profiles.py` | The shared characterization profiles on gabbro |
| `host/gabbro_perf.py` | Reads the `PERF_*` counters by name, the `PERF_AGE_*` and `PERF_QDEPTH_*` counters included; a no-op against a bitstream without them |

: Table 17.12: Host programs (`readme:40`; `BOARD/host/gabbro_perf.py:3-18`, `:47-60`)

| Knob | Default | Effect |
|---|---|---|
| `--port`, `--baud` | required, 115200 | The UART |
| `--level-json` | `results/k7_leveling.json` | The leveled PHY point to load |
| `--profile`, `--txn-scale`, `--tag`, `--csv` (`gabbro_char_profiles.py`) | none, 4000, none, none | Which profiles, the run size, the output tag and CSV path (`BOARD/host/gabbro_char_profiles.py:316-333`) |
| `--no-init-timings` | off | Skip the JEDEC timing programming |
| `CHAR_CONFIGS`, `CHAR_FAMILIES`, `CHAR_THREADS`, `CHAR_SC_OVER` | unset | Narrow the configurations, families, thread sweep, or override scenario fields (`BOARD/host/gabbro_char_profiles.py:152-160`) |
| `TEST_ROW_PHASE` | unset: the SKU row phase | `DFI_PHASE.row_phase` for the run (`BOARD/host/gabbro_char.py:386-391`) |
| `JEDEC_PHASE_EXACT` | 1 | Phase-exact timing derivation (`BOARD/host/gabbro_char.py:438`) |
| `JEDEC_OVERRIDE` | unset | `name=value` overrides of derived timings (`BOARD/host/gabbro_char.py:439-443`) |

: Table 17.13: Host knobs

The host refuses the DDR2 PHY tuning variables and `TEST_FAST_RD=0`: gabbro
derives its alignment from the build clock and has no fast-release register
field (`BOARD/host/gabbro_char.py:360-367`).

The board point the host programs is two fields away from reset
(`readme:69-78`):

| Field | Value | Reset |
|---|---|---|
| `DFI_PHASE.rd_phase` / `wr_phase` | 2 / 3 | see Chapter 16 |
| `PHY_TIMING.t_rddata_en` | 0 | see Chapter 16 |
| `PHY_TIMING.t_phy_wrlat` | 0 | see Chapter 16 |
| `PHY_TIMING.t_phy_wrdata` | 1 | 0 (`rdl:260`) |
| `PHY_TIMING.odt_static` | 1 | 1 (`rdl:262`) |
| harness `DFI_TUNING` cmd_delay / rddata_delay | 0 / 0 | |

: Table 17.14: Board alignment point

The same values hold at 80 and 100 MHz (`readme:80`). The host reads the
`PERF_AGE_*` and `PERF_QDEPTH_*` counters in every counter window and
records them, with the two `PERF_QDEPTH_CFG` thresholds, in the `_perf` CSV
of the run (`BOARD/host/gabbro_perf.py:51-60`, `:82-86`). No host file writes
`SCHED_POLICY.age_thresh` or `PERF_QDEPTH_CFG`: a search of `BOARD/host/`
and `BOARD/dv/tests/` finds no write of either. On the board the pool age
therefore runs at the reset threshold, 4, and the depth counters at the
reset thresholds, 8 and 8.

## Runtime CSRs against build parameters

A knob is either a build parameter (fixed in the bitstream) or a CSR field
(changed by software). Some features need both: the parameter builds the
logic and the CSR selects it. Field-level detail is in
[Chapter 16](../ch08_registers/01_csr_map.md).

| Feature | Build parameter | Runtime CSR |
|---|---|---|
| Store depth, backend, head2, caps | `NUM_ENTRIES`, `STORE_BACKEND`, `HEAD2_EN`, `BANK_FIFO_DEPTH`, `BANK_CAP_MIXED` | none |
| Combining, snarf, shared address mapper | `STORE_MERGE_EN`, `HAS_SNARF`, `SHARED_ADDR_MAP`: not built; each must be 0 (`$error` at 1, `core:580-582`) | none; `STORE_STATS_MERGE` and `STORE_STATS_RD_MERGE` read 0 |
| Pool age | `HAS_AGE` (1); `LANE_AGED`, `PRE_COURTESY_AGED` (0, core only) | `SCHED_POLICY.age_thresh`, reset 4; 0 disables the promotion (`common-ip/rtl/fub/mc_bank_fifo_store.sv:1519`) |
| Pick core | `SCHED_CORE` (core only) | `SCHED_POLICY.{order_mode, row_sel, col_sel, access_pref, prio_sub, qos_en}` |
| Direction register | `CFG_HAS_RD_PRIO`, `DIR_BATCH_MAX` | `SCHED_POLICY.dir_mode`, `SCHED_DIR_RP.{wr_starve, wr_burst}`, `SCHED_WR_WM.{wr_high_wm, wr_low_wm}`; `SCHED_WR_WM.wr_batch_max` is read-only at 255 (`rdl:527`) |
| Row lane | `DUAL_ISSUE` | `SCHED_POLICY.dual_issue`, `DFI_PHASE.row_phase`; the core gate also needs the row phase off both column phases and one column per DFI word (`core:517-520`) |
| Page policy | `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE` | `PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG`, `REFRESH_TUNING` |
| Address map | none | `ADDR_MAP.{bank_lsb, hash_en, hash_seed}` |
| JEDEC timings | `FIXED_TIMINGS`, `T_*` | `TIMINGS_*` (ignored at `FIXED_TIMINGS` 1) |
| Refresh | none (the elastic controller is always built, `core:935`) | `TIMINGS_RFC_REFI`, `REF_CTRL`, `REFRESH_TUNING` |
| Init | none | `INIT_TIMING0..2`, `MR0..MR3`, `CTRL.init_force_restart` |
| DFI gear and burst | `DFI_RATE`, `DRAM_BL` | `DFI_PHASE.{rd_phase, wr_phase, row_phase}`, `PHY_TIMING.{t_phy_wrlat, t_rddata_en, t_phy_wrdata, odt_static}`; `DFI_PHASE.gear_ratio` is read-only at 2 (`rdl:220`) |
| DFI crossing, FIFO depths | `DFI_CDC_EN`, `DFI_*_FIFO_DEPTH` | none |
| ZQ calibration | none (`HAS_ZQ` 1 is fixed, `core:998`) | `ZQ_CFG`, `ZQ_INTERVAL` |
| Write leveling | none | `WRLVL_CFG`, `WRLVL_TIMING0..2` |
| axi4-plane | `NARROW_EN`, `AXI_SKID_DEPTH`, `RD_RET_DEPTH` (`INTAKE_FIFO_DEPTH` is declared and read by nothing) | none |
| Fast release, return-ring latency knobs | `CFG_FAST_RD_RELEASE`, `FAST_REARM_SPAN`, `GABBRO_RD_*`, `GABBRO_STORE_*`, `GABBRO_DFI_CMD_FALLTHRU` | none (`fast_rd_en_i` and `fast_rearm_span_i` tied to `CFG_FAST_RD_RELEASE` and `CFG_FAST_REARM_SPAN`, both 1, `core:1029-1030`) |
| Performance counters | `GABBRO_PERF_CNT` | `PERF_CTRL.snap`, `PERF_QDEPTH_CFG.{wr_thresh, rd_thresh}`; `PERF_INFO.built` reads the parameter (`geared:545`) |
| Ocelus | `HAS_MON`, `MON_*` | `MON_*` registers |

: Table 17.15: Build parameters and runtime CSRs

## Filelists

### `gabbro.f`

`gabbro.f` is the plane selection: a product is a configuration of the
common stack, and this filelist is that configuration
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/filelists/top/gabbro.f:1-5`). In
order it includes:

| Entry | Pulls in | Line |
|---|---|---|
| `+incdir+` `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes` | the controller's own include directory, so that `gabbro_core` and `gabbro_top_geared` find the scheduler settings file `gabbro_sched_cfg.svh` | `:19-20` |
| `includes/gabbro_pkg.f` | `reset_defs.svh`, `mc_common_pkg` (by its own filelist) and `gabbro_pkg.sv`, with the common-ip and AMBA include directories (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/filelists/includes/gabbro_pkg.f:1-6`) | `:21` |
| `common-ip/.../macro/mc_axi4_plane.f` | the axi4-plane's closure: `mc_rec_pkg`, the narrow pack, the two aggregation CAMs, the record intakes, the write padder, the read return ring and the return FIFO (`common-ip/rtl/filelists/macro/mc_axi4_plane.f`) | `:22` |
| `common-ip/.../macro/mc_store_bank_fifo.f` | the storage-plane `mc_store_bank_fifo`, which includes `fub/mc_bank_fifo_store.f` for the core store (`common-ip/rtl/filelists/macro/mc_store_bank_fifo.f`) | `:23` |
| `common-ip/.../fub/mc_bank_head_records.f` | head-record builder (not instantiated by `gabbro_core`) | `:24` |
| `common-ip/.../fub/mc_xddr3_init_sequencer.f` | DDR3 init sequencer | `:25` |
| `common-ip/.../fub/mc_xddr3_mode_register.f` | mode-register shadow | `:26` |
| `common-ip/.../fub/mc_xddr3_refresh_ctrl.f` | elastic DDR3 refresh | `:27` |
| `common-ip/.../macro/mc_scheduler_plane.f` | scheduler plane | `:28` |
| `common-ip/.../macro/mc_xddr3_training_plane.f` | ZQCS scheduling and write leveling | `:29` |
| `common-ip/.../macro/mc_dfi_3p1_plane.f` | DFI 3.1 plane | `:30` |
| `common-ip/.../macro/mc_ocelus_plane.f` | Ocelus plane | `:31` |
| `common-ip/.../fub/mc_perf_counters.f` | performance counters, listed unconditionally although generate-gated | `:32-33` |
| `common-ip/.../fub/mc_age_perf_counters.f` | pool-age and queue-depth counters, listed unconditionally although generate-gated | `:34` |
| `gabbro_core.sv` | the core | `:35-36` |

: Table 17.16: `gabbro.f` contents

One storage-plane is compiled, `mc_store_bank_fifo`; the archived entry
store is no longer in the filelist. The axi4-plane's filelist compiles the
blocks of both read returns and the aggregation CAMs; gabbro elaborates the
ring branch and no aggregation CAM (`RD_RETURN_RING` 1, `AGG_DEPTH` 0,
`core:597`, `core:600`). `gabbro.f` does not include the CSR block or the
top.

### `gabbro_top_geared.f`

Includes `gabbro.f`, then `gabbro_csr.f` (the generated `gabbro_csr_pkg.sv`
and `gabbro_csr.sv`), then `reset_sync.f` for the boundary reset
synchronizers, then the converter primitives `axi_data_upsize.f` and
`axi_data_dnsize.f` and the two `axi4_dwidth_converter_{wr,rd}.f`, then
`gabbro_top_geared.sv`
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/filelists/top/gabbro_top_geared.f:8-24`;
`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/filelists/top/gabbro_csr.f:3-4`).
It composes `gabbro.f` rather than re-listing its closure
(`gabbro_top_geared.f:5-6`). The converters are compiled even when the build
bypasses them.

### `gabbro_all.f`

The lint closure for the area: the AMBA include directory, `gabbro_pkg.f`,
`gabbro_csr.f`, then `gabbro.f` and `gabbro_top_geared.f`
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/filelists/gabbro_all.f:10-20`).
The package, the CSR block and the whole `gabbro.f` closure reach it twice,
once directly and once through `gabbro_top_geared.f`; the duplicates are the
same files.

### Board filelists

| Filelist | Content |
|---|---|
| `BOARD/build-gabbro/rtl/filelists/gabbro_char_board.f` | Synthesis: the harness filelist, the flat-to-phase DFI adapter, the generated `k7ddrphy.v` through `$GABBRO_PHY_DIR`, the board top (`:15-28`) |
| `BOARD/build-gabbro/rtl/filelists/gabbro_char_board_lint.f` | Lint: the same with the PHY's blackbox stub and the Xilinx primitive stubs (`:3-14`) |
| `BOARD/rtl/filelists/gabbro_char_harness.f` | The macro filelist, the shared harness instruments, the UART to AXI4-Lite bridge, gabbro's generated 1x4 configuration bridge, the harness (`:9-31`) |
| `BOARD/rtl/filelists/gabbro_char_macro.f` | `gabbro_top_geared.f`, the shared characterization engine block, the APB to PeakRDL adapter, the macro (`:11-24`) |
| `BOARD/dv/filelists/gabbro_char_uart_tb_top.f` | The simulation gate's wrapper over the harness filelist |

: Table 17.17: Board filelists

The Vivado script drops the Verilator primitive stubs and the PHY blackbox
before adding sources, so neither reaches synthesis (`tcl:43-55`).

## Simulation builds

### Component testbenches

Two cocotb wrappers live in
`perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tb/`. Both alias the DFI bus onto
`phy_dfi_*` nets for the framework's DFI slave and tie off the Ocelus port
(`gabbro_core_tb.sv:5-28`, `gabbro_top_geared_tb.sv:5-17`). Each takes its
DUT closure from the product's own filelist
(`perf-efficient-ip/gabbro-ddr3-lpddr3/dv/filelists/gabbro_core_tb.f:5`;
`gabbro_top_geared_tb.f:5`).

| Wrapper | DUT | Parameters it can set | Not settable (DUT default) |
|---|---|---|---|
| `gabbro_core_tb` | `gabbro_core` | geometry, `DFI_CDC_EN` (1), `DUAL_ISSUE` (1), `FAST_REARM_SPAN` (`gabbro_core_tb.sv:36-50`, `:309-316`) | `HAS_AGE`, `GABBRO_PERF_CNT` (0: the age-counter ports are declared and tied, thresholds 8) and every store / scheduler knob |
| `gabbro_top_geared_tb` | `gabbro_top_geared` | `HOST_AXI_DATA_WIDTH` (128), geometry, `DFI_CDC_EN` (1), `DUAL_ISSUE` (1), `GABBRO_PERF_CNT` (0), `CSR_ADDR_W` (`gabbro_top_geared_tb.sv:25-41`, `:189-206`) | `HAS_AGE` and every store / scheduler knob |

: Table 17.18: Component DV wrappers

`gabbro_core_tb`'s port declarations come from
`dv/bin/gen_core_tb_decls.py`; the wrapper instantiates the core with `.*`,
so a new core port with no matching net fails elaboration
(`gabbro_core_tb.sv:20-24`).

The core bench drives the configuration ports directly and sets every
scheduler policy input to 0, `sched_age_thresh_i` included
(`perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tbclasses/gabbro_core_tb.py:326-337`).
A threshold of 0 disables the pool-age promotion
(`common-ip/rtl/fub/mc_bank_fifo_store.sv:1519`), so the `gabbro_core` cells
build the age but never promote on it. The top bench programs registers by
name through the CSR block, so its cells run at the `age_thresh` reset, 4,
unless a cell writes the field.

### Component tests

The tests are in `perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tests/top/`. The
Makefile is the four-line form over `make/tests.mk` with `AREA` `gabbro-top`
(`dv/tests/top/Makefile:1-4`); a run is `make clean-all` followed by a
`run-all-{gate,func,full}` target. The handbook note
`vault/handbook/dv/running-regressions.md` is the method.

| Test | DUT wrapper | Cells at gate | Cells added at func and full |
|---|---|---|---|
| `test_gabbro_core.py` | `gabbro_core_tb` | `init`, `data`, `lane` | `refresh`, `zq`, `data_1clk`, `lane_board`, `lane_clash`, `timing_ceiling` (`:286-291`) |
| `test_gabbro_core_fast_rearm.py` | `gabbro_core_tb` | `default`, `idle` (`FAST_REARM_SPAN` 0) (`:117-135`) | same |
| `test_gabbro_top_geared.py` | `gabbro_top_geared_tb` | `init`, `data` | `lane`, `data_h64`, `data_h256`, `rtw_floor`, `zq`, `restart`, `restart_1clk` (`:529-534`) |
| `test_gabbro_top_unaligned.py` | `gabbro_top_geared_tb` | nine geometry cells, each at every level of the level grid (`:67-77`, `:246-248`) | case counts grow with the level (`:34-35`) |
| `test_gabbro_top_perf.py` | `gabbro_top_geared_tb` with `GABBRO_PERF_CNT` 1, host 256, `DFI_CDC_EN` 0 | `perf` (`:260`, `:280-286`) | same |

: Table 17.19: Component tests

`test_gabbro_top_perf.py` checks the `PERF_*` counters against a testbench
probe. It also checks the `PERF_AGE_*` and `PERF_QDEPTH_*` registers against
a store-side probe: all read 0 at reset, each window equals the probe's
shadow of the same snap, retirements equal RD plus WR columns, a snap clears
them, and at most one bank queue pops per cycle.

### Board gate

`make sim` in the board area runs three test files (`mk:28-30`):
`BOARD/dv/tests/test_gabbro_char_uart.py` (gate cell `smoke`; func adds
`rows` and four alignment mutants, `:301-304`),
`BOARD/dv/tests/test_gabbro_char_profiles.py`, and
`BOARD/host/test_gabbro_char_host.py`. The wrapper
`BOARD/dv/tb/gabbro_char_uart_tb_top.sv` instantiates the full harness with
a simulation UART divisor of 4 and `GABBRO_PERF_CNT` 1
(`gabbro_char_uart_tb_top.sv:26-31`, `:90-103`). The simulation has no PHY:
IDELAY taps, read bitslip and write leveling are not gated and must be done
on the board (`readme:107-109`).

## Open questions and stale comments

1. **`README.md` of the component is stale.**
   `perf-efficient-ip/gabbro-ddr3-lpddr3/README.md:35` says "Scaffold
   (2026-10-11), not built"; `:34` gives the board target as a planned
   Kintex-7 board, "TBD"; `:39-40` says "Full storage plane"; `:41` says the
   RAS plane is present per SKU need; `:42-44` calls the elastic refresh an
   open common-ip item. The RTL builds no storage plane and no RAS plane
   (`core:27`), the board is the Genesys2 and has run since 2026-12-03
   (`cfg:7-9`). `product_config.md` is the current record.
2. **No board knob for `HAS_AGE`.** Neither `gabbro_char_macro`,
   `gabbro_char_harness`, `gabbro_char_top`, the tcl nor the Makefile passes
   it (`macro:668-687`, `tcl:71-81`). An age-off board build for an A/B needs
   an RTL edit or a new generic.
3. **`gabbro_core` tests run with the age promotion off.** The core bench
   drives `sched_age_thresh_i` 0
   (`perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tbclasses/gabbro_core_tb.py:333-337`).
   It also drives `sched_wr_batch_max_i` 0, where the top drives 255
   (`geared:721`). Whether the core cells should run the SKU values is open.
4. **`DIR_BATCH_MAX` can disagree with the register that reports it.**
   `SCHED_WR_WM.wr_batch_max` is a read-only constant `8'hFF` in the RDL
   (`rdl:527`), while `DIR_BATCH_MAX` is an overridable parameter of the top
   (`geared:102`, `geared:721`). A build that overrides the parameter still
   reads 255. The same holds for `DFI_PHASE.gear_ratio`, a constant 2
   (`rdl:220`), against `GEAR_RATIO` derived from `DFI_RATE` (`geared:128`);
   the top's own comment notes it (`geared:639`).
5. **Unused package constants.** `GABBRO_ENTRY_STORE_DEPTH` (`pkg:60`) and
   `GABBRO_DFI_MHZ` (`pkg:53`) are read by no RTL.
   `GABBRO_SEAM_N` (`pkg:59`) is read by no RTL since 2026-12-28, when the
   default of `NUM_ENTRIES` became `CFG_NUM_ENTRIES`.
   `GABBRO_RD_AR_STAGE_REG` and `GABBRO_RD_MERGE_MARK_REG` (`pkg:90-92`)
   were knobs of the per-burst plane and are passed to nothing now.
   `GABBRO_WR_DATA_BUF_WORDS` is passed to the store but
   `mc_bank_fifo_store` declares it for port compatibility only
   (`common-ip/rtl/fub/mc_bank_fifo_store.sv:163`); the package comment
   "never zero" and "re-derive at gabbro board bring-up" (`pkg:62-64`) reads
   as if the value sized something.
6. **Four core parameters are unreachable through the top**: `SCHED_CORE`,
   `FAST_REARM_SPAN`, `LANE_AGED`, `PRE_COURTESY_AGED` (`core:79-80`,
   `core:117-118`; absent from `geared:46-129`). `gabbro_core_tb` reaches
   `FAST_REARM_SPAN`; nothing reaches the other three without instantiating
   the core directly.
7. **Board README status line is stale.** `readme:25-27` says the 100 MHz
   256-bit bitstream is "not yet run on the board";
   `BOARD/results/char_gabbro_sku100w256_2026-12-03.log` and the later
   results in `BOARD/results/csv/` are board runs of it and its successors
   (Chapter 18).
8. **Harness header describes a bridge it no longer builds.**
   `harness:12-18` describes the shared 1x3 configuration bridge, then
   `harness:18-22` says gabbro has had its own 1x4 bridge since 2026-12-05.
   The filelist builds the 1x4 bridge
   (`BOARD/rtl/filelists/gabbro_char_harness.f:26-29`).
9. **`gabbro_top_geared`'s default host width is not the board's.** The
   default is 128, described as "half the Genesys2 DFI word"
   (`geared:25-26`, `geared:50`); the board sets 256 (`char_top:70`). Not a
   defect, but a build that takes the default gets the width converters.
