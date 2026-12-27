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

## What gabbro is

gabbro is the DDR3 memory controller of the perf-efficient line: high
performance at modest area. It takes AXI4 bursts from a host, holds them in
per-bank queues, schedules DRAM commands one per DFI word (plus a second row
command on the row lane), and drives a DFI 3.1 PHY. It is granite's
composition, the DDR2 controller of the same line, moved onto the DDR3
blocks (`gabbro_pkg.sv:8-13`, `gabbro_core.sv:8-29`): the AXI4 plane, the
per-bank FIFO store, the BANK_PICK scheduler and the Ocelus plane are the
same common-ip RTL granite builds, with the same knob values except where
this book says otherwise; the init sequencer, the mode-register shadow, the
refresh controller, the training plane and the DFI plane are the DDR3
blocks (`mc_xddr3_*`, `mc_dfi_3p1_plane`).

gabbro has no RTL tree of its own beyond its composition core, top, package
and register block
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv`,
`rtl/top/gabbro_top_geared.sv`, `rtl/includes/gabbro_pkg.sv`,
`regs/gabbro_csr.rdl`). Every functional block is common-ip RTL, configured
by gabbro's parameters; the filelist `rtl/filelists/top/gabbro.f` is the
plane selection (`gabbro.f:1-18`).

The board is the Genesys2 (Kintex-7) with two MT41J256M16 devices side by
side, a 32-bit DDR3 bus: 8 banks, 15 row bits, 10 column bits, a 1:4 PHY
(`DFI_RATE` 4), 64 bits of DFI data per phase, so one 256-bit DFI word is
one BL8 burst (`gabbro_pkg.sv:26-41`). The frequency plan is a 100 MHz
controller clock and a 400 MHz DRAM clock (DDR3-800), with an 80 MHz build
that runs on the same register resets (`gabbro_pkg.sv:43-53`).

The store's pool age (oldest-first across the bank queues as the pick's
tie-break) and its counters were ported from granite on 2026-12-26
(`gabbro_core.sv:102-111`). That port is in the documented tree but has not
been measured on gabbro: every gabbro board and simulation result in the
repository predates it (Chapter 17).

## Block diagram

### Figure 3.1: gabbro as gabbro_top_geared builds it

![gabbro as gabbro_top_geared builds it](../assets/graphviz/01_gabbro_top.png)

**Source:** [01_gabbro_top.dot](../assets/graphviz/01_gabbro_top.dot)

A request enters on the host AXI4 port. The AXI4 plane splits each burst
into DRAM-burst-sized commands, maps the address to bank, row and column,
and pushes each command into the per-bank FIFO store, write beats with it
(`gabbro_core.sv:578-710`). The store keeps one read queue and one write
queue per bank and shows the scheduler the front two entries of each (head
and head2). Each bank FIFO holds an age beside every entry, so each head
shows, straight out of its FIFO, whether it is among the oldest of all 16
queues (`gabbro_core.sv:721-818`; Chapter 7). The scheduler picks one
command per DFI word among the 16 queues and honors every JEDEC timing
through its bank and global timers (`gabbro_core.sv:1145-1356`; Chapter 8).
A column command pops its queue: a read is issued, a write commits and its
beats are sent with the command. The DFI 3.1 plane carries commands and
write data to the PHY and aligns the read data coming back, which returns
through the AXI4 plane's read return ring to R
(`gabbro_core.sv:1425-1504`; Chapter 12).

Three DDR3 blocks sit beside the scheduler and reach the DRAM only through
it. The init sequencer owns RESET# and CKE and injects the power-up
commands through the scheduler plane's external-init port until the DRAM is
initialized (`gabbro_core.sv:1024-1060`; Chapter 9). The refresh controller
keeps the refresh interval and backlog outside the scheduler plane and asks
it for each refresh (`gabbro_core.sv:1103-1140`; Chapter 10). The training
plane asks for ZQCS commands on its interval and runs write leveling
through the DFI 3.1 leveling handshake (`gabbro_core.sv:1361-1400`;
Chapter 11). The CSR block sets policy, timings and mode registers
(Chapter 15).

## Every block gabbro builds

The table lists every module instance under `gabbro_top_geared`, with the
chapter that describes it. Instance names are those of
`gabbro_top_geared.sv` and `gabbro_core.sv`; on the Genesys2 board the top
is instance `u_ctrl` of the board macro
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv:668-688`).
Synthesized area is in Chapter 17, which reports only what has been
measured on gabbro.

| Block | Instance | Module | Built by default | Chapter |
|---|---|---|---|---|
| Controller top | `u_ctrl` (board) | `gabbro_top_geared` | yes | 4 |
| Reset synchronizers | `u_reset_sync_aclk`, `u_reset_sync_dfi_clk` | `reset_sync` | yes | 4 |
| AXI width gearing | `u_wr_conv`, `u_rd_conv` | `axi4_dwidth_converter_wr`, `axi4_dwidth_converter_rd` | only when the host width differs from the DFI word | 4 |
| CSR block | `u_csr` | `gabbro_csr` | yes | 4, 15 |
| Core | `u_core` | `gabbro_core` | yes | 5 |
| AXI4 plane | `u_axi_plane` | `mc_axi4_plane` | yes | 6 |
| Store | `g_fifo_store.u_fifo_store` | `mc_bank_fifo_store` | yes (`STORE_BACKEND` 1) | 7 |
| Alternative store | `g_entry_store.u_entry_store`, `u_wr_heads`, `u_rd_heads` | `mc_xddr2_entry_store`, `mc_bank_head_records` | no (`STORE_BACKEND` 0) | 7 |
| Scheduler plane | `u_sched_plane` | `mc_scheduler_plane` | yes | 8 |
| Init sequencer | `u_init` | `mc_xddr3_init_sequencer` | yes | 9 |
| Mode-register shadow | `u_mode_reg` | `mc_xddr3_mode_register` | yes | 9 |
| Refresh controller | `u_refresh` | `mc_xddr3_refresh_ctrl` | yes | 10 |
| Training plane | `u_train_plane` | `mc_xddr3_training_plane` | yes | 11 |
| DFI 3.1 plane | `u_dfi_plane` | `mc_dfi_3p1_plane` | yes | 12 |
| Static ODT and write-data offset stages | in `gabbro_core` (`gabbro_core.sv:1506-1562`) | core logic | yes | 5, 12 |
| Perf counters | `g_perf.u_perf` | `mc_perf_counters` | core default no (`GABBRO_PERF_CNT` 0); the Genesys2 build sets 1 | 13 |
| Pool-age and queue-depth counters | `g_perf.u_age_perf` | `mc_age_perf_counters` | core default no (`GABBRO_PERF_CNT` 0); the Genesys2 build sets 1 | 13 |
| Ocelus plane | `u_ocelus_plane` | `mc_ocelus_plane` | no (`HAS_MON` 0) | 14 |

: Table 3.1: Blocks gabbro builds

## How gabbro differs from granite

| Area | granite | gabbro | Where |
|---|---|---|---|
| DRAM | DDR2, LPDDR2 by `memtype_i` | DDR3 only, a constant | `gabbro_core.sv:388-389` |
| Init | `mc_init_plane` | `mc_xddr3_init_sequencer` + `mc_xddr3_mode_register` in the core; RESET# and CKE are the sequencer's | `gabbro_core.sv:1024-1085` |
| Refresh | inside the scheduler plane | `mc_xddr3_refresh_ctrl` outside the plane (`HAS_REFRESH_CTRL` 0), elastic postpone and pull-in | `gabbro_core.sv:1103-1140`, `:1169` |
| Training | LPDDR2 ZQ and DQ calibration, build-dependent | ZQCS scheduling and write leveling, always built; the scheduler's `maint_*` port is tied off | `gabbro_core.sv:1361-1400`, `:1330-1338` |
| DFI | DFI 2.1 plane | DFI 3.1 plane, plus a static ODT stage and a `tphy_wrdata` write-data delay line in the core | `gabbro_core.sv:1425-1562` |
| Runtime init restart | an `init_restart_i` input; `RESTART_QUIESCE` is not set in `granite_core.sv` | `CTRL.init_force_restart` re-runs the JEDEC sequence after the core's quiesce condition | `gabbro_core.sv:980-1017` |
| Geometry | the DDR2 board part | 8 banks, 15 row bits, 10 column bits, 256-bit DFI word | `gabbro_pkg.sv:31-41` |

: Table 3.2: gabbro against granite, block by block

The granite column is stated only to orient a reader who knows granite;
granite's own MAS is the authority for it.

## What gabbro leaves out

- **No storage plane CAMs.** The bank queues hold the requests, each bank
  shows head and head2, and only those two issue (`gabbro_core.sv:25`,
  `config/product_config.md`, "Plane selection").
- **No RAS plane.** No ECC transform, no scrub (`gabbro_core.sv:25`,
  `gabbro_pkg.sv:108`).
- **No LPDDR3.** `gabbro_core` has no memtype port
  (`gabbro_pkg.sv:100-101`), although the directory is named
  `gabbro-ddr3-lpddr3`.
- **No LPDDR maintenance or DQ calibration path.** DDR3 training is ZQCS
  through the scheduler's ZQ port plus write leveling
  (`gabbro_pkg.sv:109-111`).
- **No page-policy or stall statistics.** `PP_TELEMETRY` and
  `HAS_STALL_STATS` are 0 and the scheduler plane's `stat_*` and `stall_*`
  outputs are left open (`gabbro_core.sv:1148-1151`, `:1189-1204`).
- **No per-command ODT.** The DFI plane's ODT output is constant 0; the
  core ORs a static ODT level onto it (`gabbro_core.sv:1419-1420`,
  `:1509-1533`).

## Open questions and stale comments

- `perf-efficient-ip/gabbro-ddr3-lpddr3/README.md:23-49` still describes
  gabbro as "Scaffold (2026-10-11), not built", with a "Full storage plane"
  and a RAS plane as configuration intent, and a board "TBD".
  `config/product_config.md` (status line and plane table) and
  `gabbro_core.sv:25` say the opposite: built and board-run on the Genesys2
  since 2026-12-03, no storage plane, no RAS plane. The README is stale.
- `gabbro_core.sv:9-10` and `config/product_config.md` carry history of
  which store the sibling controller used on which date; it has no bearing
  on what gabbro builds.
