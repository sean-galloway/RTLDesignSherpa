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

This chapter states what each gabbro build contains and where every value
comes from. All files are read at commit 2d1b29b3e with the uncommitted
working-tree changes applied (the pool-age port of 2026-12-26; the documented
tree, [Document information](../ch00_front_matter/00_document_info.md)).
Table 16.1 gives the short names used in this chapter's tables; prose
citations give full paths. Paths beginning `perf-efficient-ip/` or
`common-ip/` are relative to `projects/components/mem-ctrl-ip/`; paths
beginning `projects/` are repo-relative. `BOARD` stands for
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro`.

| Short name | File |
|---|---|
| `pkg` | `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv` |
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

: Table 16.1: Source files for this chapter

## `gabbro_pkg`

`gabbro_pkg` is the single place the SKU's structural choices live
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:8-13`). It
declares only `parameter` constants; it has no types and no functions.
`gabbro_core` and `gabbro_top_geared` import it
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:55`;
`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv:45`), and so
do both DV wrappers and the three board modules (`harness:66`; the macro and
the board simulation top read the geometry constants as parameter defaults).

The package states that the scheduler, store and AXI knobs are carried from
granite: their values, and the measurements quoted beside them in granite's
package, were taken on the DDR2 SKU and have not been re-measured on DDR3
(`pkg:15-17`). This chapter repeats none of those measurements.

| Constant | Value | Meaning | Read by |
|---|---|---|---|
| `GABBRO_NUM_RANKS` | 1 | Ranks (`pkg:31`) | `core:59`, `geared:54`, board and DV defaults |
| `GABBRO_NUM_BANKS` | 8 | Banks per rank (`pkg:32`) | `core:63`, `geared:56` |
| `GABBRO_ROW_WIDTH` | 15 | Row address bits, 32K rows (`pkg:33`) | `core:64`, `geared:57` |
| `GABBRO_COL_WIDTH` | 10 | Column address bits, 1K columns (`pkg:34`) | `core:65`, `geared:58` |
| `GABBRO_DFI_RATE` | 4 | DFI phases per controller clock; must equal the PHY's phase count (`pkg:35`) | `core:66`, `geared:59` |
| `GABBRO_DRAM_BEAT_WIDTH` | 64 | DFI data bits per phase: twice the DQ width on DDR3, because one phase carries two transfers (`pkg:36-39`) | `core:67`, `geared:60` |
| `GABBRO_DRAM_DEVICE_WIDTH` | 32 | The DQ bus (`pkg:40`) | `core:68`, `geared:61` |
| `GABBRO_DRAM_BL` | 8 | DRAM burst length, MR0 BL8; one per controller instance (`pkg:41`) | `core:69`, `geared:62` |
| `GABBRO_ACLK_MHZ` | 100 | Controller clock of the board plan (`pkg:44-52`) | `core:125`, `geared:92`: the default of `MON_ACLK_MHZ` only |
| `GABBRO_DFI_MHZ` | 400 | DRAM CK of the board plan; 800 MT/s on DQ (`pkg:53`) | no RTL; the `gear_ratio` field description cites it (`rdl:220`) |
| `GABBRO_SEAM_N` | 16 | Store slots per direction: default of `NUM_ENTRIES` (`pkg:55-59`) | `core:70`, `geared:63` |
| `GABBRO_ENTRY_STORE_DEPTH` | 8 | Recorded depth of the entry store (`pkg:60`) | nothing |
| `GABBRO_WR_DATA_BUF_WORDS` | 16 | Write-data staging words (`pkg:62-65`) | `core:736`, `core:855`; a port-compatibility parameter that `mc_bank_fifo_store` does not use (`common-ip/rtl/fub/mc_bank_fifo_store.sv:157`) |
| `GABBRO_DIR_BATCH_MAX` | 255 | Column fires in one direction before the pick hands the bus over while the other waits (`pkg:67-68`) | `geared:100`, then the core port `sched_wr_batch_max_i` (`geared:719`) |
| `GABBRO_FAST_RD_RELEASE` | 1 | Scheduler fast read release (`pkg:74-77`) | `core:1160` |
| `GABBRO_FAST_REARM_SPAN` | 1 | Fast release re-arms when every spacing an earlier delayed command started has expired at the DFI (memory-controllers BUG-009); 0 = the idle-run rule (`pkg:78-83`) | `core:76`, the default of the core parameter `FAST_REARM_SPAN` |
| `GABBRO_RD_RET_BYPASS` | 1 | Return-ring head bypass (`pkg:84`) | `core:600` |
| `GABBRO_RD_RET_FALLTHRU` | 1 | Return-ring fall-through (`pkg:85`) | `core:601` |
| `GABBRO_STORE_HEAD_BYPASS` | 1 | FIFO store head bypass (`pkg:86`) | `core:737` |
| `GABBRO_DFI_CMD_FALLTHRU` | 1 | DFI command FIFO fall-through; same-clock builds only, inert with the crossing on (`pkg:87-88`) | `core:1445` |
| `GABBRO_STORE_AR_DIRECT` | 1 | FIFO store: AR enters its bank queue directly (`pkg:89`) | `core:738` |
| `GABBRO_RD_AR_STAGE_REG` | 1 | Read intake registers the address decode (`pkg:90`) | `core:598` |
| `GABBRO_RD_MERGE_MARK_REG` | 1 | Return-ring shadow marking from a register; inert at `STORE_MERGE_EN` 0 (`pkg:91-92`) | `core:599` |
| `GABBRO_STORE_POP_REG` | 0 | FIFO store registered pop (`pkg:93`) | `core:739` |
| `GABBRO_SCHED_DIR_OWNS_ROWS` | 1 | Bank pick: the direction holding the bus may close the other direction's row (`pkg:94`) | `core:1162`, then `common-ip/rtl/macro/mc_scheduler_plane.sv:1527` |
| `GABBRO_SCHED_DIR_HOLD_IDLE` | 8 | Bank pick: hold the direction on a queued head for up to 8 idle cycles (`pkg:95`) | `core:1163` |
| `GABBRO_SCHED_RD_PRIO` | 1 | Build the read-priority direction register; selected at run time by `SCHED_POLICY.dir_mode` (memory-controllers MC-024) (`pkg:96`) | `core:1164` |

: Table 16.2: `gabbro_pkg` constants

Four structural choices are stated in the package as comments because they
are not package values (`pkg:98-112`):

- **memtype.** DDR3 only. `gabbro_core` has no memtype port and gives every
  block the constant `MEMTYPE_DDR3` (`core:389`).
- **`DUAL_ISSUE`.** A parameter of `gabbro_core` and `gabbro_top_geared`
  (default 1, `core:84`, `geared:71`), not a package value.
- **RAS plane.** Absent, expressed as omission.
- **LPDDR2 maintenance and DQ calibration.** Absent; the scheduler's
  `maint_*` port is tied off (`core:1330-1338`).

The package has no constant for the close-page sibling hold. granite's
package has one; gabbro does not build that option
(`perf-efficient-ip/gabbro-ddr3-lpddr3/config/product_config.md:31-33`), and
`gabbro_core` passes no such parameter to the scheduler plane
(`core:1145-1176`).

## Parameters that are not in the package

The pool age and the counters are `gabbro_core` parameters with literal
defaults, not package constants. Table 16.3 lists every non-derived
parameter whose default is not a package constant, and whether
`gabbro_top_geared` lets an integrator set it. Chapter 5 has the complete
parameter table of the core and Chapter 4 that of the top.

| Parameter | Default | In `gabbro_core` | In `gabbro_top_geared` |
|---|---|---|---|
| `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH` | 8, 32 | `core:57-58` | `geared:52-53` |
| `HOST_AXI_DATA_WIDTH`, `AXI_USER_WIDTH` | 128, 8 | not a core parameter (the core's AXI is the DFI word; `UW` 1, `core:180`) | `geared:48-49`; `UW` is passed as `AXI_USER_WIDTH` (`geared:659`) |
| `RD_RET_DEPTH`, `CMD_DELAY`, `AGE_WIDTH` | 32, 0, 16 | `core:71-73` | `geared:64-66` |
| `SCHED_CORE` | `MC_SCHED_BANK_PICK` | `core:75` | not exposed: always the core default |
| `FAST_REARM_SPAN` | `GABBRO_FAST_REARM_SPAN` (1) | `core:76` | not exposed |
| `DUAL_ISSUE` | 1 | `core:84` | `geared:71` |
| `STORE_BACKEND`, `BANK_FIFO_DEPTH`, `HEAD2_EN` | 1, 0, 1 | `core:88-91` | `geared:67`, `geared:72-73` |
| `DFI_CDC_EN` | 1 | `core:93` | `geared:74` |
| `HAS_SNARF`, `INTAKE_FIFO_DEPTH`, `AXI_SKID_DEPTH`, `SHARED_ADDR_MAP` | 0, 0, 2, 0 | `core:95-98` | `geared:76-79` |
| `HAS_PAGE_POLICY`, `BANK_CAP_MIXED` | 1, 6 | `core:100-101` | `geared:80-81` |
| `HAS_AGE` | 1 | `core:102-105` | `geared:82` |
| `LANE_AGED`, `PRE_COURTESY_AGED` | 0, 0 | `core:106-111` | not exposed |
| `PP_TIMEOUT_CLOSE`, `BANK_TW`, `BANK_EVT_REG` | 1, 5, 1 | `core:112-116` | `geared:83-85` |
| `STORE_MERGE_EN`, `NARROW_EN` | 0, 0 | `core:117-118` | `geared:86-87` |
| `GABBRO_PERF_CNT` | 0 | `core:119-122` | `geared:88-89` |
| `HAS_MON`, `MON_ACLK_MHZ`, `MON_UNIT_ID`, `MON_AGENT_RD/WR/CORE` | 0, 100, `8'h20`, `16'h0010..12` | `core:123-129` | `geared:90-96` |
| `DFI_CMD_FIFO_DEPTH`, `DFI_WD_FIFO_DEPTH`, `DFI_RD_FIFO_DEPTH` | 4, 16, 4 | `core:130-134` | `geared:97-99` |
| `DIR_BATCH_MAX` | `GABBRO_DIR_BATCH_MAX` (255) | not a core parameter (a core input port) | `geared:100` |
| `FIXED_TIMINGS`, `T_*` | 0; Table 16.4 | `core:148-153` | `geared:101-106` |
| `CSR_ADDR_W` | 12 | not a core parameter | `geared:122` |

: Table 16.3: Parameters with defaults outside the package

`gabbro_top_geared` passes every parameter it has to the core
(`geared:656-703`). Four core parameters cannot be reached through the top:
`SCHED_CORE`, `FAST_REARM_SPAN`, `LANE_AGED` and `PRE_COURTESY_AGED`. A build
through `gabbro_top_geared` always takes their core defaults.

### Compile-time timings

With `FIXED_TIMINGS` 1 the scheduler compares against the `T_*` constants and
the `TIMINGS_*` registers are ignored; with 0, the default, it uses the CSR
inputs (`core:401-421`). The `T_*` defaults are derived for the Genesys2 part
(MT41J256M16, DDR3-1600 bin run at DDR3-800) at the 100 MHz board clock, and
each is also safe on the 80 MHz build; `T_REFI`, a maximum, is the 80 MHz
count (`core:135-147`). The core's comment states they are not
board-validated and that `FIXED_TIMINGS` stays 0 until the board point
derives and measures them (`core:146-147`).

| Constant | Value (controller cycles) | Constant | Value |
|---|---|---|---|
| `T_RCD` | 3 | `T_RRD` | 2 |
| `T_RP` | 3 | `T_WTR` | 4 |
| `T_RAS` | 5 | `T_RTW` | 8 |
| `T_RC` | 6 | `T_CCD` | 1 |
| `T_WR` | 5 | `T_REFI` | 624 |
| `T_RTP` | 2 | `T_RFC` | 27 |
| `T_FAW` | 6 | | |

: Table 16.4: `T_*` defaults (`core:149-153`, `geared:102-106`)

Under `FIXED_TIMINGS` both auto-precharge tRP paths take `T_RP`
(`core:409-410`).

## What `product_config.md` chose

`product_config.md` records the reasoning behind the SKU; the plane selection
itself is the filelist `gabbro.f`. Its choices, as of its 2026-12-20 status
line (`cfg:7-9`):

- **AXI plane.** `mc_axi4_plane` with the AR-order return ring, as granite.
  The Micro Architect ruled on 2026-12-20 that gabbro stays on this plane and
  the per-bank FIFO store; the move to the record store (memory-controllers
  MC-046) was not taken (`cfg:15`).
- **Store.** `mc_storage_plane` is absent. `gabbro_core` builds a storage
  backend in its place, chosen by `STORE_BACKEND`: 1, the default, is
  `mc_bank_fifo_store`; 0 is `mc_xddr2_entry_store` with
  `mc_bank_head_records` (`cfg:16`).
- **Scheduler.** BANK_PICK, external init and refresh, `HAS_ZQ` 1. DDR3 init
  is `mc_xddr3_init_sequencer` with `mc_xddr3_mode_register`; the elastic
  DDR3 refresh `mc_xddr3_refresh_ctrl` sits outside the plane (`cfg:17`).
- **Training.** `mc_xddr3_training_plane`: ZQCS scheduling and write
  leveling (`cfg:18`).
- **RAS.** Absent today; ECC remains a candidate (`cfg:19`).
- **DFI.** `mc_dfi_3p1_plane`, full (`cfg:20`).
- **Ocelus.** Built behind `HAS_MON`, default 0 (`cfg:22-25`).
- **Knobs.** The store, release and scheduler knobs are set as granite's,
  except the close-page sibling hold, which gabbro does not build
  (`cfg:29-33`).
- **CSR.** `gabbro_csr.rdl` is granite's map narrowed to `gabbro_core`'s
  ports plus the DDR3 registers; resets are the Genesys2 point, each also
  safe at the 80 MHz build (`cfg:37-44`).
- **Board.** Genesys2, 100 MHz controller and 400 MHz CK since 2026-12-03,
  with the 80 MHz build kept selectable (`cfg:46-50`).

`product_config.md` does not mention the pool age, `HAS_AGE`, or the
performance counters; it predates the 2026-12-26 port.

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

: Table 16.5: Board build hierarchy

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
`harness_csr` (`macro:784-792`). Chapter 11 describes the leveling logic the
controller builds regardless.

### Values the board build elaborates

Table 16.6 traces every controller parameter the board stack sets. A
parameter not listed takes the `gabbro_top_geared` default (Table 16.3).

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

: Table 16.6: Board build parameter trace

Two board values differ from the RTL defaults: `NARROW_EN` is 1 (the board
carries `mc_axi4_narrow_pack` so the half-burst profiles can move 16-byte
halves of the 32-byte burst as narrow beats, `harness:86-90`,
`readme:15-17`), and `GABBRO_PERF_CNT` is 1. `HAS_AGE` has no board
parameter anywhere in the stack, so the next board build takes the top
default, 1, and cannot build the age out without an RTL edit.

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

: Table 16.7: Board make variables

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

: Table 16.8: Board make targets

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

: Table 16.9: Board clock points (`char_top:15-22`, `char_top:41-49`, `mk:35-42`, `harness:32-33`)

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

: Table 16.10: Board constraint files

The MMCM output clocks are not re-declared; Vivado derives them
(`xdc:3-12`). The 0.2 ns uncertainty is the Micro Architect's timing budget
(2026-11-08): a report is closed only when WNS is not negative under it
(`xdc:48-53`).

The configuration false-path list names registers of `gabbro_csr` by their
field-storage name: every `TIMINGS_*`, `DFI_PHASE`, `PHY_TIMING`,
`REFRESH_TUNING`, `ADDR_MAP`, `INIT_TIMING0..2`, `MR0..3`, `ZQ_CFG`,
`ZQ_INTERVAL`, `WRLVL_TIMING0..2`, `SCHED_POLICY`, `SCHED_WR_WM`,
`SCHED_DIR_RP`, `PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG`, `REF_CTRL` and seven
`MON_*` registers (`xdc:37-38`). `CTRL`, `WRLVL_CFG`, `MON_CTRL`,
`MON_WATERMARK` and every status register are deliberately left timed
(`xdc:30-35`). `SCHED_POLICY` is in the list, so `age_thresh` is a false
path. `PERF_QDEPTH_CFG` is not in the list (see the open questions).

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
| `host/gabbro_perf.py` | Reads the `PERF_*` counters by name; a no-op against a bitstream without them |

: Table 16.11: Host programs (`readme:40`; `BOARD/host/gabbro_perf.py:3-18`)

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

: Table 16.12: Host knobs

The host refuses the DDR2 PHY tuning variables and `TEST_FAST_RD=0`: gabbro
derives its alignment from the build clock and has no fast-release register
field (`BOARD/host/gabbro_char.py:360-367`).

The board point the host programs is two fields away from reset
(`readme:69-78`):

| Field | Value | Reset |
|---|---|---|
| `DFI_PHASE.rd_phase` / `wr_phase` | 2 / 3 | see Chapter 15 |
| `PHY_TIMING.t_rddata_en` | 0 | see Chapter 15 |
| `PHY_TIMING.t_phy_wrlat` | 0 | see Chapter 15 |
| `PHY_TIMING.t_phy_wrdata` | 1 | 0 (`rdl:260`) |
| `PHY_TIMING.odt_static` | 1 | 1 (`rdl:262`) |
| harness `DFI_TUNING` cmd_delay / rddata_delay | 0 / 0 | |

: Table 16.13: Board alignment point

The same values hold at 80 and 100 MHz (`readme:80`). No host file reads the
`PERF_AGE_*` or `PERF_QDEPTH_*` registers or writes `SCHED_POLICY.age_thresh`
or `PERF_QDEPTH_CFG`: a search of `BOARD/host/` and `BOARD/dv/tests/` for
those names finds none, and `gabbro_perf.py`'s register table stops at the
read-latency counters (`BOARD/host/gabbro_perf.py:25-40`). On the board the
pool age therefore runs at the reset threshold, 4, and the new counters are
built but unread.

## Runtime CSRs against build parameters

A knob is either a build parameter (fixed in the bitstream) or a CSR field
(changed by software). Some features need both: the parameter builds the
logic and the CSR selects it. Field-level detail is in
[Chapter 15](../ch08_registers/01_csr_map.md).

| Feature | Build parameter | Runtime CSR |
|---|---|---|
| Store depth, backend, head2, caps, combining | `NUM_ENTRIES`, `STORE_BACKEND`, `HEAD2_EN`, `BANK_FIFO_DEPTH`, `BANK_CAP_MIXED`, `STORE_MERGE_EN` | none |
| Pool age | `HAS_AGE` (1); `LANE_AGED`, `PRE_COURTESY_AGED` (0, core only) | `SCHED_POLICY.age_thresh`, reset 4; 0 disables the promotion (`common-ip/rtl/fub/mc_bank_fifo_store.sv:1335`) |
| Pick core | `SCHED_CORE` (core only) | `SCHED_POLICY.{order_mode, row_sel, col_sel, access_pref, prio_sub, qos_en}` |
| Direction register | `GABBRO_SCHED_RD_PRIO`, `DIR_BATCH_MAX` | `SCHED_POLICY.dir_mode`, `SCHED_DIR_RP.{wr_starve, wr_burst}`, `SCHED_WR_WM.{wr_high_wm, wr_low_wm}`; `SCHED_WR_WM.wr_batch_max` is read-only at 255 (`rdl:527`) |
| Row lane | `DUAL_ISSUE` | `SCHED_POLICY.dual_issue`, `DFI_PHASE.row_phase`; the core gate also needs the row phase off both column phases and one column per DFI word (`core:510-513`) |
| Page policy | `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE` | `PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG`, `REFRESH_TUNING` |
| Address map | `SHARED_ADDR_MAP` | `ADDR_MAP.{bank_lsb, hash_en, hash_seed}` |
| JEDEC timings | `FIXED_TIMINGS`, `T_*` | `TIMINGS_*` (ignored at `FIXED_TIMINGS` 1) |
| Refresh | none (the elastic controller is always built, `core:1103`) | `TIMINGS_RFC_REFI`, `REF_CTRL`, `REFRESH_TUNING` |
| Init | none | `INIT_TIMING0..2`, `MR0..MR3`, `CTRL.init_force_restart` |
| DFI gear and burst | `DFI_RATE`, `DRAM_BL` | `DFI_PHASE.{rd_phase, wr_phase, row_phase}`, `PHY_TIMING.{t_phy_wrlat, t_rddata_en, t_phy_wrdata, odt_static}`; `DFI_PHASE.gear_ratio` is read-only at 2 (`rdl:220`) |
| DFI crossing, FIFO depths | `DFI_CDC_EN`, `DFI_*_FIFO_DEPTH` | none |
| ZQ calibration | none (`HAS_ZQ` 1 is fixed, `core:1166`) | `ZQ_CFG`, `ZQ_INTERVAL` |
| Write leveling | none | `WRLVL_CFG`, `WRLVL_TIMING0..2` |
| AXI plane | `HAS_SNARF`, `NARROW_EN`, `INTAKE_FIFO_DEPTH`, `AXI_SKID_DEPTH`, `RD_RET_DEPTH` | none |
| Fast release, return-ring latency knobs | `GABBRO_FAST_RD_RELEASE`, `FAST_REARM_SPAN`, `GABBRO_RD_*`, `GABBRO_STORE_*`, `GABBRO_DFI_CMD_FALLTHRU` | none (`fast_rd_en_i` and `fast_rearm_span_i` tied 1, `core:1184-1185`) |
| Performance counters | `GABBRO_PERF_CNT` | `PERF_CTRL.snap`, `PERF_QDEPTH_CFG.{wr_thresh, rd_thresh}`; `PERF_INFO.built` reads the parameter (`geared:543`) |
| Ocelus | `HAS_MON`, `MON_*` | `MON_*` registers |

: Table 16.14: Build parameters and runtime CSRs

## Filelists

### `gabbro.f`

`gabbro.f` is the plane selection: a product is a configuration of the
common stack, and this filelist is that configuration
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/filelists/top/gabbro.f:1-5`). In
order it includes:

| Entry | Pulls in | Line |
|---|---|---|
| `includes/gabbro_pkg.f` | `reset_defs.svh`, `mc_common_pkg` (by its own filelist) and `gabbro_pkg.sv`, with the common-ip and AMBA include directories (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/filelists/includes/gabbro_pkg.f:1-6`) | `:20` |
| `common-ip/.../macro/mc_axi4_plane.f` | AXI4 plane closure | `:21` |
| `common-ip/.../fub/mc_xddr2_entry_store.f` | entry store (`STORE_BACKEND` 0) | `:22` |
| `common-ip/.../fub/mc_bank_fifo_store.f` | per-bank FIFO store (`STORE_BACKEND` 1) | `:23` |
| `common-ip/.../fub/mc_bank_head_records.f` | head-record builder (`STORE_BACKEND` 0) | `:24` |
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

: Table 16.15: `gabbro.f` contents

Both store backends are compiled into every build; elaboration keeps one.
`gabbro.f` does not include the CSR block or the top.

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

: Table 16.16: Board filelists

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
| `gabbro_core_tb` | `gabbro_core` | geometry, `DFI_CDC_EN` (1), `DUAL_ISSUE` (1), `FAST_REARM_SPAN` (`gabbro_core_tb.sv:36-49`, `:308-315`) | `HAS_AGE`, `GABBRO_PERF_CNT` (0: the age-counter ports are declared and tied, thresholds 8) and every store / scheduler knob |
| `gabbro_top_geared_tb` | `gabbro_top_geared` | `HOST_AXI_DATA_WIDTH` (128), geometry, `DFI_CDC_EN` (1), `DUAL_ISSUE` (1), `GABBRO_PERF_CNT` (0), `CSR_ADDR_W` (`gabbro_top_geared_tb.sv:25-41`, `:189-206`) | `HAS_AGE` and every store / scheduler knob |

: Table 16.17: Component DV wrappers

`gabbro_core_tb`'s port declarations come from
`dv/bin/gen_core_tb_decls.py`; the wrapper instantiates the core with `.*`,
so a new core port with no matching net fails elaboration
(`gabbro_core_tb.sv:20-24`).

The core bench drives the configuration ports directly and sets every
scheduler policy input to 0, `sched_age_thresh_i` included
(`perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tbclasses/gabbro_core_tb.py:326-337`).
A threshold of 0 disables the pool-age promotion
(`common-ip/rtl/fub/mc_bank_fifo_store.sv:1335`), so the `gabbro_core` cells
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

: Table 16.18: Component tests

`test_gabbro_top_perf.py` checks the `PERF_*` counters against a testbench
probe. In the working tree it also checks the `PERF_AGE_*` and
`PERF_QDEPTH_*` registers against a store-side probe: all read 0 at reset,
each window equals the probe's shadow of the same snap, retirements equal
RD plus WR columns, a snap clears them, and at most one bank queue pops per
cycle. This part of the test is uncommitted with the port.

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
   (`core:25`), the board is the Genesys2 and has run since 2026-12-03
   (`cfg:7-9`). `product_config.md` is the current record.
2. **`PERF_QDEPTH_CFG` and the configuration false-path list (closed).**
   `xdc:33-35` states that a new `gabbro_csr` configuration register goes
   into the list in the change that adds it. `PERF_QDEPTH_CFG` (`rdl:911-916`,
   two software-written threshold fields) was added to the list at `xdc:38`
   on 2026-12-26 with the port, under the standing rule that configuration
   CSRs are false paths. The board build defaults `GABBRO_PERF_CNT` to 1
   (`mk:48`), so the thresholds reach the depth compare; software writes
   them while the controller is idle.
3. **No board knob for `HAS_AGE`.** Neither `gabbro_char_macro`,
   `gabbro_char_harness`, `gabbro_char_top`, the tcl nor the Makefile passes
   it (`macro:668-687`, `tcl:71-81`). An age-off board build for an A/B needs
   an RTL edit or a new generic.
4. **The host does not read the new counters.** `BOARD/host/gabbro_perf.py`
   reads none of `PERF_AGE_*` / `PERF_QDEPTH_*` and nothing writes
   `PERF_QDEPTH_CFG`. A board run cannot report bank-queue depth until the
   host is extended.
5. **`gabbro_core` tests run with the age promotion off.** The core bench
   drives `sched_age_thresh_i` 0
   (`perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tbclasses/gabbro_core_tb.py:333-337`).
   It also drives `sched_wr_batch_max_i` 0, where the top drives 255
   (`geared:719`). Whether the core cells should run the SKU values is open.
6. **`DIR_BATCH_MAX` can disagree with the register that reports it.**
   `SCHED_WR_WM.wr_batch_max` is a read-only constant `8'hFF` in the RDL
   (`rdl:527`), while `DIR_BATCH_MAX` is an overridable parameter of the top
   (`geared:100`, `geared:719`). A build that overrides the parameter still
   reads 255. The same holds for `DFI_PHASE.gear_ratio`, a constant 2
   (`rdl:220`), against `GEAR_RATIO` derived from `DFI_RATE` (`geared:126`);
   the top's own comment notes it (`geared:637`).
7. **Unused package constants.** `GABBRO_ENTRY_STORE_DEPTH` (`pkg:60`) and
   `GABBRO_DFI_MHZ` (`pkg:53`) are read by no RTL.
   `GABBRO_WR_DATA_BUF_WORDS` is passed to both stores but
   `mc_bank_fifo_store` declares it for port compatibility only
   (`common-ip/rtl/fub/mc_bank_fifo_store.sv:157`); the package comment
   "never zero" and "re-derive at gabbro board bring-up" (`pkg:62-64`) reads
   as if the value sized something.
8. **Four core parameters are unreachable through the top**: `SCHED_CORE`,
   `FAST_REARM_SPAN`, `LANE_AGED`, `PRE_COURTESY_AGED` (`core:75-76`,
   `core:110-111`; absent from `geared:46-127`). `gabbro_core_tb` reaches
   `FAST_REARM_SPAN`; nothing reaches the other three without instantiating
   the core directly.
9. **Board README status line is stale.** `readme:25-27` says the 100 MHz
   256-bit bitstream is "not yet run on the board";
   `BOARD/results/char_gabbro_sku100w256_2026-12-03.log` and the later
   results in `BOARD/results/csv/` are board runs of it and its successors
   (Chapter 17).
10. **Harness header describes a bridge it no longer builds.**
    `harness:12-18` describes the shared 1x3 configuration bridge, then
    `harness:18-22` says gabbro has had its own 1x4 bridge since 2026-12-05.
    The filelist builds the 1x4 bridge
    (`BOARD/rtl/filelists/gabbro_char_harness.f:26-29`).
11. **`gabbro_top_geared`'s default host width is not the board's.** The
    default is 128, described as "half the Genesys2 DFI word"
    (`geared:25-26`, `geared:48`); the board sets 256 (`char_top:70`). Not a
    defect, but a build that takes the default gets the width converters.
