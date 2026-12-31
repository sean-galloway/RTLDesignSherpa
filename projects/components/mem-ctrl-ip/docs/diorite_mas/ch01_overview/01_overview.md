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

# Overview

## What diorite is

diorite is the DDR4 memory controller of the perf-efficient line: high
performance at modest area. It takes AXI4 bursts from a host, holds them in
per-bank queues, one queue entry per DRAM burst, schedules DRAM commands one
per DFI cycle, and drives a DFI 4.0 PHY. It is gabbro's composition, the DDR3
controller of the same line (itself granite's, the DDR2 controller), moved onto
the DDR4 blocks (`diorite_pkg.sv:7-17`): the axi4-plane (`mc_axi4_plane`, the
one AXI4 front end every controller builds), the per-bank FIFO storage-plane
(`mc_store_bank_fifo`), the BANK_PICK scheduler and the Ocelus plane are the
same common-ip RTL gabbro builds, with the same knob values except where this
book says otherwise; the init sequencer, the mode-register shadow, the refresh
controller, the ZQ controller, the training plane and the DFI plane are the
DDR4 blocks (`mc_xddr4_*`, `mc_dfi_4p0_plane`) that andesite, the DDR4
research controller, first proved.

diorite has no RTL tree of its own beyond its composition core, top, package,
scheduler settings file and register block
(`perf-efficient-ip/diorite-ddr4-lpddr4/rtl/top/diorite_core.sv`,
`rtl/top/diorite_top_geared.sv`, `rtl/includes/diorite_pkg.sv`,
`rtl/includes/diorite_sched_cfg.svh`, `regs/diorite_csr.rdl`). Every functional
block is common-ip RTL, configured by diorite's parameters; the filelist
`rtl/filelists/diorite_all.f` is the plane selection. On 2026-12-30 the DDR4
technology blocks (`mc_xddr4_dfi_cmd_formatter`, `mc_xddr4_init_sequencer`,
`mc_xddr4_mode_register`, `mc_xddr4_refresh_ctrl`, `mc_xddr4_zq_ctrl`,
`mc_xddr4_zq_mpc_lpddr4`, `mc_xddr4_wrlvl_ifc`, `mc_xddr4_rdlvl_ifc`,
`mc_xddr4_ca_train_ifc` and the macro `mc_xddr4_training_plane`) moved from
andesite's tree into `common-ip/rtl/fub` and `common-ip/rtl/macro`, so that
andesite and diorite build the same files.

## The design point

diorite has no board. Its geometry and clock plan are a simulation design
point, chosen to be one a board could have (`diorite_pkg.sv:28-58`):

- A 32-bit DDR4 bus of four x8 4 Gb devices (JESD79-4): 4 bank groups of 4
  banks, 32K rows (15 row bits), 1K columns (10 column bits), one rank.
- DDR4-1600 (800 MHz DRAM clock), BL8, and a 1:4 DFI (`DFI_RATE` 4): 64 bits
  of DFI data per phase, so one 256-bit DFI word is one BL8 burst
  (`BURST_WORDS` 1).
- A 200 MHz controller clock. `aclk` and `dfi_clk` are one clock at this
  point; the core still builds the crossing FIFOs (`DFI_CDC_EN` 1).
- The 16 banks are a flat bank index {BG[1:0], BA[1:0]}; the bank groups are
  folded into the bank (Chapter 5, "The bank-group fold"). There is no
  bank-group-aware scheduling: every command pair is spaced at the larger of
  the plain and the `_L` value (Chapter 9).

## Major parts

### Figure 3.1: diorite at the simulation design point: the major parts and the three flows

![diorite at the simulation design point: the major parts and the three flows](../assets/graphviz/01_diorite_top.png)

**Source:** [01_diorite_top.dot](../assets/graphviz/01_diorite_top.dot)

Read the centre column top to bottom: the host requests enter the axi4-plane
as 256-bit bursts (the 128-bit host port is widened by converters in the top),
become one record per DRAM burst in the bank queues, reach the scheduler as
head and head2 records, and leave as one DDR command word per cycle into the
DFI 4.0 plane. The left column carries write data, from the axi4-plane into the
write-data buffer of the store and on to the DFI plane at commit. The right
column is the read return, in green: DFI read words come back through the
plane's read aligner and the crossing FIFO, then the return ring in the
axi4-plane. The maintenance blocks (init sequencer and mode register, refresh,
ZQ, training plane) feed the scheduler from the side. The register block is the
sideband, and the observers are dashed because they are not built by default.

## Every block diorite builds

The block list is read from `diorite_core.sv`. "Built" means built with the
default parameters.

| Block | Module | Instance | Built | Chapter | Diorite-specific figure |
|---|---|---|---|---|---|
| Reset synchronizers (two) | `reset_sync` | `u_reset_sync_aclk`, `u_reset_sync_dfi_clk` (`diorite_top_geared.sv:332`, `:345`) | yes | 4 | Figure 4.2 |
| AXI width converters | `axi4_dwidth_converter_wr`, `_rd` | `u_wr_conv`, `u_rd_conv` (`:382`, `:441`) | yes (host 128, core 256) | 4 | Figure 4.3 |
| CSR block | `diorite_csr` | `u_csr` (`:594`) | yes | 4, 21 | Figure 21.1 |
| axi4-plane | `mc_axi4_plane` | `u_axi_plane` (`diorite_core.sv:553`) | yes | 6, 7 | Figure 6.1 |
| Storage-plane | `mc_store_bank_fifo` | `u_fifo_store` (`:678`) | yes | 6, 8 | Figure 6.2 |
| Scheduler plane | `mc_scheduler_plane` | `u_sched_plane` (`:978`) | yes, BANK_PICK, no row lane | 9 | Figure 9.1 |
| Init sequencer | `mc_xddr4_init_sequencer` | `u_init` (`:804`) | yes | 10, 14 | Figure 10.1 |
| Mode-register shadow | `mc_xddr4_mode_register` | `u_mode_reg` (`:867`) | yes | 10, 14 | Figure 10.2 |
| Refresh controller | `mc_xddr4_refresh_ctrl` | `u_refresh` (`:906`) | yes | 11, 15 | Figure 11.1 |
| ZQ controller | `mc_xddr4_zq_ctrl` | `u_zq` (`:952`) | yes | 11, 15 | Figure 11.2 |
| Training plane | `mc_xddr4_training_plane` | `u_train_plane` (`:1255`) | yes, write leveling live | 12, 17 | Figures 12.1, 12.2 |
| DFI 4.0 plane | `mc_dfi_4p0_plane` | `u_dfi_plane` (`:1346`) | yes | 13, 16 | Figure 13.1 |
| Static ODT window | `cdc_synchronizer`, inside `mc_dfi_4p0_plane` | `u_dfi_plane.u_odt_sync` (`mc_dfi_4p0_plane.sv:401`) | yes | 13 | Figure 13.2 |
| Write-data offset | delay line | `r_wrdata_dly` (`:1432-1451`) | yes | 13 | Figure 13.3 |
| Performance counters | `mc_perf_counters`, `mc_age_perf_counters` | `u_perf`, `u_age_perf` (`:1457`, `:1502`) | no (`DIORITE_PERF_CNT` 0) | 18, 19 | Figure 18.1 |
| Ocelus plane | `mc_ocelus_plane` | `u_ocelus_plane` (`:1521`) | no (`HAS_MON` 0) | 18, 20 | Figure 18.2 |

: Table 3.1: Every block `diorite_core` and `diorite_top_geared` instantiate

The core's own glue (timing select, init-image fixes, init acknowledge,
demand, command word) is Figure 5.2 in Chapter 5; the top's glue (page-policy
override, tRTW floor, memory type, phase clamp) is Figure 4.4 in Chapter 4.

## How diorite differs

| Against | What differs |
|---|---|
| gabbro (DDR3) | DDR4 blocks (`mc_xddr4_*`, `mc_dfi_4p0_plane`) in place of the DDR3 ones; 16 banks in place of 8; no row lane (`CFG_DUAL_ISSUE` 0); one command per DFI cycle; read leveling and CA training built and held off; write leveling live; DBI unsupported; a CSR map of 99 registers against 90 (9 added) |
| granite (DDR2) | everything above, and a pool of 16 entries per direction against 8 (`CFG_NUM_ENTRIES`) |
| andesite (DDR4 research) | the same DDR4 blocks; diorite adds the axi4-plane, the per-bank FIFO store, the BANK_PICK scheduler, the Ocelus plane and the performance counters on top, and drops the research controller's observation registers (`OBS_ROW_HIT*`, `STALL_*`, `PAGE_STATS_*`, `SCHED_STATS_*`, `RDLVL_*`, `CATRN_*`) |

: Table 3.2: diorite against the controllers it descends from

## What is not built, not run, not verified

This list is the honest boundary of the book. Each item is read from the RTL or
the tracker, and Chapter 24 gives the tracker ids.

- **No row lane.** `mc_dfi_4p0_plane` has no row-lane port and takes one
  command per DFI cycle; `CFG_DUAL_ISSUE` is 0 and `SCHED_POLICY.dual_issue`
  resets to 0 and has no effect (MC-066).
- **LPDDR4 does not initialise.** The memory type value is carried to every
  block; the init sequencer latches `init_err` on any memory type but DDR4
  (`mc_xddr4_init_sequencer.sv`; `STATUS.init_error`).
- **Read leveling and CA training are built and held off.** `u_train_plane`
  contains them; `diorite_core` ties their enables to 0 (`diorite_core.sv:1255-1330`).
  Write leveling is live, entered through MR1 bit 7 and an init restart.
- **DBI is not supported** (BUG-028): the DBI bits of MR5 are masked on the way
  to the mode register (`MR5_DBI_BITS` 0x1800) and the DBI enables of the DFI
  plane are tied to 0.
- **Bank groups are folded** into a flat 16-bank index; the `_L` spacing
  (`tCCD_L`, `tRRD_L`) is applied to every command pair as the maximum of the
  plain and the `_L` value.
- **DFI_PHASE `rd_phase`, `wr_phase` and `bl`, and `SCHED_POLICY.dual_issue`
  have no effect on DDR4 yet** (MC-066).
- **The DFI plane discards** the PHY `dfi_init_complete`, the lost-beat event
  and the read-busy indication (MC-066): `dfi_init_complete_i` is unused
  inside the plane.
- **The mode-register reset images are a simulation design point** at 200 MHz
  and DDR4-1600, not a measured or board-validated set (Chapter 10).
- **Not run:** the FULL test level, formal verification, synthesis, timing, any
  board. What was run is listed in Chapter 22 (simulation, lint).

## Verification status at a glance

| Item | Status |
|---|---|
| Simulation, macro suite (`dv/tests/macro`) | 5 tests pass, func level |
| Simulation, top suite (`dv/tests/top`) | 11 tests pass, func level |
| Lint | 0 errors on `diorite_core` and `diorite_top_geared` |
| FULL level, formal, synthesis, timing, board | not run |

: Table 3.3: Verification status of the documented tree

## Open questions and stale comments

- `perf-efficient-ip/diorite-ddr4-lpddr4/README.md` and
  `config/product_config.md` are short pointer files (rewritten 2026-12-30;
  they no longer say "Scaffold, not built"). This book follows the RTL.
- The file headers of several `common-ip` `mc_xddr4_*` modules still point to
  andesite MAS paths for their documentation. The shared chapters
  (`ch_xddr4_init_refresh`, `ch_xddr4_training_plane`) are the documentation
  of the moved blocks.
