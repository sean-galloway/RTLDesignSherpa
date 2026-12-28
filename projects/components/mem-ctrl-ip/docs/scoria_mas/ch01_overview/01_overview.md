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


# Overview

scoria is a DDR3 memory controller. A host drives one AXI4 slave port; the
controller drives a DFI 3.1 pin bus to a PHY. Between the two it stores each
host burst as records in a CAM store, picks one DRAM command per controller
clock from the head records the store presents, and runs DDR3
initialization, refresh, ZQ calibration and write leveling itself.

### Figure 3.1: scoria: the CSR block and scoria_core, the four planes on the request path with DDR3 init, refresh and training

![scoria: the CSR block and scoria_core, the four planes on the request path with DDR3 init, refresh and training](../assets/graphviz/01_scoria_top.png)

**Source:** [01_scoria_top.dot](../assets/graphviz/01_scoria_top.dot)

Figure 3.1 reads top to bottom, the direction a request travels. The host's
AXI4 port enters the axi4-plane. The axi4-plane splits each burst at DRAM
page boundaries into records and hands the records, with the write beats
padded to whole DRAM bursts, to the storage-plane. The storage-plane holds
one CAM entry per record and presents exact head records, one write head and
one read head per bank, to the scheduler plane. The scheduler plane picks a
command, and its command stream goes to the DFI 3.1 plane, which formats it
onto the DFI pins. Write data leaves the store when the scheduler commits a
write. Read data returns from the DFI plane straight to the axi4-plane's
return FIFO (the green edge), in the order the reads were issued.

Three blocks sit beside the request path and ask the scheduler plane for
commands: the init sequencer with its mode register (until `init_done`), the
refresh control, and the training plane (ZQCS and write leveling). The CSR
block is in `scoria_top`, one level above the core; its fields reach every
plane as sideband and are not drawn as edges. The Ocelus plane is built only
when `HAS_MON` is 1.

## Every block scoria builds

| Block | Module and instance | Where instantiated | Chapter |
|---|---|---|---|
| Host-width wrapper | `scoria_top_geared` | the top of a build (`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_top_geared.sv`) | "The Tops" |
| CSR wrapper | `scoria_top` (`u_core` in the geared top) | `scoria_top_geared.sv:416-464` | "The Tops" |
| Register block | `scoria_csr` - `u_csr` | `scoria_top.sv:401-418` | "The CSR map" |
| Reset synchronizers | `reset_sync` - `u_reset_sync_aclk`, `u_reset_sync_dfi_clk` | `scoria_top.sv:243-267` | "The Tops" |
| The core | `scoria_core` - `u_core` | `scoria_top.sv:467-755` | "The Core" |
| axi4-plane | `mc_axi4_plane` - `u_axi_plane` | `scoria_core.sv:706-791` | "`mc_axi4_plane` as scoria builds it" and the shared chapter |
| Storage-plane | `mc_store_cam` - `u_store` | `scoria_core.sv:793-895` | "`mc_store_cam` as scoria builds it" and the shared chapter |
| Restart-quiesce counters | `g_rq` (logic in the core) | `scoria_core.sv:950-978` | "The Core" |
| Init sequencer | `mc_xddr3_init_sequencer` - `u_init` | `scoria_core.sv:985-1022` | "The init sequencer and the mode register" |
| Mode register | `mc_xddr3_mode_register` - `u_mode_reg` | `scoria_core.sv:1024-1047` | same |
| Refresh control | `mc_xddr3_refresh_ctrl` - `u_refresh` | `scoria_core.sv:1063-1096` | "Refresh control" |
| Scheduler plane | `mc_scheduler_plane` - `u_sched_plane` | `scoria_core.sv:1107-1376` | "The scheduler plane as scoria builds it" |
| Training plane | `mc_xddr3_training_plane` - `u_train_plane` | `scoria_core.sv:1381-1420` | "The training plane" |
| DFI 3.1 plane | `mc_dfi_3p1_plane` - `u_dfi_plane` | `scoria_core.sv:1449-1527` | "The DFI 3.1 plane" |
| Static ODT and write-data offset stages | logic in the core | `scoria_core.sv:1533-1579` | "The DFI 3.1 plane" |
| Ocelus plane (`HAS_MON` = 1) | `mc_ocelus_plane` - `u_ocelus_plane` | `scoria_core.sv:1585-1677` | "The Ocelus plane as scoria connects it" and the shared chapter |

: Table 3.1: Every block scoria builds

scoria builds no performance-counter block. The counters a host reads
(page hits, stall causes, refresh counts, per-bank record counts) are the
status fields of the CSR block, driven from the scheduler plane, the store
and the refresh control.

## What this build fixes at elaboration

`scoria_core` stops elaboration with `$error` for any parameter setting the
single-plane build cannot honor (`scoria_core.sv:487-506`).

| Guard | Condition that stops elaboration | Line |
|---|---|---|
| `g_bad_core` | `SCHED_CORE` is not `BANK_PICK` | `:488-490` |
| `g_bad_store` | `HEAD_REC_STORE` is 0, or `BANK_CAM_DEPTH` or `BANK_CAM_WR_POOL` is not 0, or `HEAD_HIT_FIRST` is 1 | `:491-493` |
| `g_bad_merge` | `WR_MERGE_EN` or `RD_MERGE_EN` is 1 | `:494-496` |
| `g_bad_snarf` | `HAS_SNARF` is 1 | `:497-499` |
| `g_bad_narrow` | `NARROW_EN` is 1 | `:500-502` |
| `g_bad_cap` | `HAS_STREAK_CAP` is 0 | `:503-505` |

: Table 3.2: Elaboration guards in scoria_core

Five consequences follow, and the rest of the book assumes them.

- **The FR-FCFS core cannot be built.** Only `mc_cmd_arb_bank` (BANK_PICK)
  is instantiated. The `fr_*` fields of the CSR block are still latched by
  the scheduler plane, but nothing reads them. The CSR chapter lists them as
  inert.
- **There is no merge.** The two merge statistics outputs are tied to 0
  (`scoria_core.sv:606-607`), so `STORE_STATS_MERGE` and
  `STORE_STATS_RD_MERGE` read 0.
- **There is no narrow-transfer support.** Every AXI beat must be a full
  DW-bit beat. The guard's message gives the reason: the narrow pack replays
  R in AR order, and the return FIFO interleaves ids. The board harness
  builds `NARROW_EN` 0.
- **R data interleaves across AXI ids.** Read beats return in issue order.
  Within one id, the store's same-id gate keeps the bursts in AR order, so
  each id sees its own reads in order; two different ids may see their R
  beats interleaved. A host that requires R in global AR order must use one
  id.
- **The streak cap is always built.** `SCHED_FAIR_CFG.streak_en` turns it
  on and off at run time.
