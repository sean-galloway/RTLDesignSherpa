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
per-bank queues, one queue entry per DRAM burst, schedules DRAM commands one per DFI word (plus a second row
command on the row lane), and drives a DFI 3.1 PHY. It is granite's
composition, the DDR2 controller of the same line, moved onto the DDR3
blocks (`gabbro_pkg.sv:8-13`, `gabbro_core.sv:8-31`): the axi4-plane
(`mc_axi4_plane`, the one AXI4 front end every controller builds), the per-bank FIFO storage-plane (`mc_store_bank_fifo`), the
BANK_PICK scheduler and the Ocelus plane are the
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
(`gabbro_core.sv:109-117`; memory-controllers MC-058). The Genesys2 board
pass of 2026-12-26 ran with it at 100 MHz: routed worst negative slack
+0.676 ns, eight profiles, 189 cells with no data mismatch (MC-058;
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/results/csv/char_gabbro_board_mc058_old_vs_new_2026-12-26.csv`;
Chapter 18). The board build has no switch for `HAS_AGE`, so that pass is
not an age-on against age-off comparison.

Since 2026-12-28 gabbro's scheduler settings are in one file,
`rtl/includes/gabbro_sched_cfg.svh`, with the same 57 names as every other
controller's file. They equal granite's except two: the restart quiesce, which
gabbro builds because a DDR3 restart drops RESET#, and, since 2026-12-29,
the pool size, 16 entries per direction against granite's 8 (below). One value changed on
that date: the close-page sibling hold (`BANK_AP_SIBLING_HOLD`) went from 0
to 1 (`gabbro_core.sv:1010`). The Genesys2 pass on that build at 100 MHz
(`sku100align`): routed worst setup slack +0.615 ns, 189 cells with no data
mismatch, mean total bandwidth 3,501.4 MB/s against 2,611.0 MB/s on the
build of 2026-12-27, mean read latency 71.9 cycles against 122.3
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/results/csv/char_gabbro_board_aligned_old_vs_new_2026-12-28.csv`;
Chapter 18). The comparison of the settings across controllers is in the
common MAS, [Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what).

The scheduler plane was then converged across the controllers
(memory-controllers MC-063, 2026-12-28). Three things follow in gabbro.
`gabbro_core` binds every policy parameter of `mc_scheduler_plane` straight
from the settings file, as `.X(CFG_X)` (`gabbro_core.sv:993-1054`;
Chapter 9). The scheduler registers are one block shared by every
controller, and an offset means the same register in every controller's
map: six gabbro registers moved to keep that rule and the offsets of
registers gabbro does not build are holes (Chapter 16, Tables 16.36 and
16.37). And two run-time values the core used to tie are now register
fields, `SCHED_POLICY.fast_rd_release` and `fast_rearm_span`, both reset 1,
with `SCHED_POLICY.dual_issue` also reset 1; out of reset the scheduler
behaves as before. The controller has a macro test suite beside its top
suite (Chapter 17, "Verification suites"). The board pass on
this tree (`sku100mc063`, 2026-12-28, 189 cells, 0 mismatches, uncommitted tree) is in Chapter 18.

Those passes ran the store with a pool of 16 entries per direction and bank
queues 16 deep. On 2026-12-29 the Micro Architect ruled twice
(memory-controllers MC-065). The first ruling set 8 entries per direction
for every controller that builds this store. gabbro was run on the board at
that size and at two others, and the second ruling, for gabbro alone, is
"Pool 16, queues 8 deep". gabbro therefore builds a pool of 16 entries per
direction (`CFG_NUM_ENTRIES` 16, with a `DRIFT` comment against granite's
8) and bank queues 8 deep (`BANK_FIFO_DEPTH` 8); granite stays at a pool of
8 with queues 8 deep. On the Genesys2 at 100 MHz, 189 cells and no mismatch
in any run, the changes against pool 16 / depth 16 are, as the mean of the
per-cell percent change: at pool 8 / depth 8, total -6.1 percent (write
-9.5, read -2.8; mean total 3,501.1 to 3,217.4 MB/s, mean read latency 71.7
to 66.3 cycles); at pool 16 / depth 8, the ruled build, total -0.2 percent
(write -0.4, read 0.0). The whole board design at the ruled build is 52,644
LUT and 49,692 FF with a worst setup slack of +0.771 ns, against 54,098,
50,645 and +0.533 ns at 16 / 16 (Chapter 18, and the store chapter, section
"Pool size and queue depth (MC-065, 2026-12-29)").

**The four planes.** A request passes four planes in order: the
axi4-plane (`mc_axi4_plane`), the storage-plane (`mc_store_bank_fifo`),
the scheduler-plane (`mc_scheduler_plane`) and the DFI plane
(`mc_dfi_3p1_plane`). The axi4-plane is the one AXI4 front end of every
controller in the family; it hands the storage-plane records (one per page
chunk of an AW or AR), pads partial DRAM bursts itself and owns the read
return. gabbro builds it with the read return ring (`RD_RETURN_RING` 1,
`gabbro_core.sv:598`), because the bank queues issue reads of one id out
of AR order across banks. The storage-plane is one of the two the family
has; the other, `mc_store_cam`, is the research line's.

**Shared chapters.** The axi4-plane (chapter 7), the store (chapter 8), the
performance counters (chapter 14) and the Ocelus plane (chapter 15) are
built by more than one controller with the same parameter values, so those
chapters are single files under `docs/shared_mas/` that each of those books
includes (the Micro Architect, 2026-12-27). Each keeps gabbro's and
granite's measurements apart; what gabbro sets on the axi4-plane is
gabbro's own chapter 6. Every other chapter is gabbro's own.

## Block diagram

### Figure 3.1: gabbro on the Genesys2 board build: the major parts and the three flows

![gabbro on the Genesys2 board build: the major parts and the three flows](../assets/graphviz/01_gabbro_top.png)

**Source:** [01_gabbro_top.dot](../assets/graphviz/01_gabbro_top.dot)

The figure draws the build this book documents throughout, the Genesys2 board build: `gabbro_char_top` over `gabbro_char_macro` over `gabbro_top_geared`, with one clock (`aclk` = `dfi_clk`, `DFI_CDC_EN` 0), a 256-bit host port equal to the core width, the narrow-burst pack built, the performance counters built and the Ocelus plane not built. Dashed blocks are build options: the width converters and the Ocelus plane are not in the board build; the performance counters are (the board Makefile sets `GABBRO_PERF_CNT` 1, and the board pass of 2026-12-26 read them), and are 0 by default elsewhere. The core defaults differ from the board in `DFI_CDC_EN` (1), `NARROW_EN` (0) and `GABBRO_PERF_CNT` (0); Chapter 17 traces the build.

Read it as three flows. The command flow runs down from the host AXI4 port on the right through the axi4-plane (`mc_axi4_plane`) into the storage-plane (`mc_store_bank_fifo`), then across the wide top edge of the scheduler-plane, out of its narrow edge as one command per cycle, through the DFI 3.1 plane to the PHY bar. Write data leaves the store on its own lane to the right of the scheduler and meets its command in the DFI plane. Read data comes back up the far right, in green, from the DFI plane into the axi4-plane's read return ring and out on R.

The scheduler is the one place where anything is chosen: the store's head records, the init sequencer's commands, the refresh request and the ZQCS request all arrive on its wide edge. On the left, the register port feeds the CSR block, whose configuration reaches every plane (only the edge to the init sequencer is drawn; the block's label names the rest), and the two reset synchronizers release the resets of everything below them. The registered boundaries along the flows are the axi4-plane's intake skids and FIFOs, the store's record expanders and head-record registers, the scheduler's command release line, the DFI command FIFO and the DFI write-data FIFO; the chapters of each plane say which crossings are combinational.

A request enters on the host AXI4 port. The axi4-plane splits each AW and
AR at DRAM page boundaries into records, maps each record's address to
bank, row and column, and hands the records to the storage-plane; it pads
a partial first or last DRAM burst of write data with zero-strobe beats, so
the store receives write beats in whole DRAM bursts
(`gabbro_core.sv:585-699`;
[Chapter 6](../ch04_host_and_store/01_axi4_plane.md) and the
[shared axi4-plane chapter](../../shared_mas/ch_axi4_plane/01_axi4_plane.md)). The
storage-plane, `mc_store_bank_fifo`, expands each record into its DRAM
bursts, one queue entry per burst, and takes one return-ring ticket per
read burst (`common-ip/rtl/macro/mc_store_bank_fifo.sv:7-26`). Behind the
expanders the core store `mc_bank_fifo_store` keeps one read queue and one
write queue per bank and shows the scheduler the front two entries of each
(head and head2). Each bank FIFO holds an age beside every entry, so each head
shows, straight out of its FIFO, whether it is among the oldest of all 16
queues (`gabbro_core.sv:705-788`;
[Chapter 8](../../shared_mas/ch_store_bank_fifo/01_store.md)). The scheduler picks one
command per DFI word among the 16 queues and honors every JEDEC timing
through its bank and global timers (`gabbro_core.sv:978-1239`; Chapter 9).
A column command pops its queue: a read is issued, a write commits and its
beats are sent with the command. The DFI 3.1 plane carries commands and
write data to the PHY and aligns the read data coming back, which returns
through the axi4-plane's read return ring to R
(`gabbro_core.sv:1308-1387`; Chapter 13).

Three DDR3 blocks sit beside the scheduler and reach the DRAM only through
it. The init sequencer owns RESET# and CKE and injects the power-up
commands through the scheduler plane's external-init port until the DRAM is
initialized (`gabbro_core.sv:857-893`; Chapter 10). The refresh controller
keeps the refresh interval and backlog outside the scheduler plane and asks
it for each refresh (`gabbro_core.sv:936-973`; Chapter 11). The training
plane asks for ZQCS commands on its interval and runs write leveling
through the DFI 3.1 leveling handshake (`gabbro_core.sv:1244-1283`;
Chapter 12). The CSR block sets policy, timings and mode registers
(Chapter 16).

## Every block gabbro builds

The table lists every module instance under `gabbro_top_geared`, with the
chapter that describes it. Instance names are those of
`gabbro_top_geared.sv` and `gabbro_core.sv`; on the Genesys2 board the top
is instance `u_ctrl` of the board macro
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv:668-688`).
Synthesized area is in Chapter 18, which reports only what has been
measured on gabbro.

| Block | Instance | Module | Built by default | Chapter |
|---|---|---|---|---|
| Controller top | `u_ctrl` (board) | `gabbro_top_geared` | yes | 4 |
| Reset synchronizers | `u_reset_sync_aclk`, `u_reset_sync_dfi_clk` | `reset_sync` | yes | 4 |
| AXI width gearing | `g_conv.u_wr_conv`, `g_conv.u_rd_conv` | `axi4_dwidth_converter_wr`, `axi4_dwidth_converter_rd` | only when the host width differs from the DFI word | 4 |
| CSR block | `u_csr` | `gabbro_csr` | yes | 4, 16 |
| Core | `u_core` | `gabbro_core` | yes | 5 |
| axi4-plane | `u_axi_plane` | `mc_axi4_plane` | yes | 6, 7 |
| Storage-plane | `g_fifo_store.u_fifo_store` | `mc_store_bank_fifo` | yes (`STORE_BACKEND` 1) | 8 |
| Core store, inside the storage-plane | `g_fifo_store.u_fifo_store.u_store` | `mc_bank_fifo_store` | yes | 8 |
| Scheduler plane | `u_sched_plane` | `mc_scheduler_plane` | yes | 9 |
| Init sequencer | `u_init` | `mc_xddr3_init_sequencer` | yes | 10 |
| Mode-register shadow | `u_mode_reg` | `mc_xddr3_mode_register` | yes | 10 |
| Refresh controller | `u_refresh` | `mc_xddr3_refresh_ctrl` | yes | 11 |
| Training plane | `u_train_plane` | `mc_xddr3_training_plane` | yes | 12 |
| DFI 3.1 plane | `u_dfi_plane` | `mc_dfi_3p1_plane` | yes | 13 |
| Static ODT and write-data offset stages | in `gabbro_core` (`gabbro_core.sv:1389-1445`); `g_odt_sync.u_odt_sync` at `DFI_CDC_EN` 1 | core logic; `cdc_synchronizer` for the ODT level on a two-clock build | yes (the synchronizer is not in the one-clock board build) | 5, 13 |
| Perf counters | `g_perf.u_perf` | `mc_perf_counters` | core default no (`GABBRO_PERF_CNT` 0); the Genesys2 build sets 1 | 14 |
| Pool-age and queue-depth counters | `g_perf.u_age_perf` | `mc_age_perf_counters` | core default no (`GABBRO_PERF_CNT` 0); the Genesys2 build sets 1 | 14 |
| Ocelus plane | `u_ocelus_plane` | `mc_ocelus_plane` | no (`HAS_MON` 0) | 15 |

: Table 3.1: Blocks gabbro builds

## How gabbro differs from granite

| Area | granite | gabbro | Where |
|---|---|---|---|
| DRAM | DDR2, LPDDR2 by `memtype_i` | DDR3 only, a constant | `gabbro_core.sv:396-397` |
| Init | `mc_init_plane` | `mc_xddr3_init_sequencer` + `mc_xddr3_mode_register` in the core; RESET# and CKE are the sequencer's | `gabbro_core.sv:857-918` |
| Refresh | inside the scheduler plane | `mc_xddr3_refresh_ctrl` outside the plane (`HAS_REFRESH_CTRL` 0), elastic postpone and pull-in | `gabbro_core.sv:936-973`, `:990` |
| Training | LPDDR2 ZQ and DQ calibration, build-dependent | ZQCS scheduling and write leveling, always built; the scheduler's `maint_*` port is tied off | `gabbro_core.sv:1244-1283`, `:1213-1221` |
| DFI | DFI 2.1 plane | DFI 3.1 plane, plus a static ODT stage and a `tphy_wrdata` write-data delay line in the core | `gabbro_core.sv:1308-1445` |
| Runtime init restart | an `init_restart_i` input; `RESTART_QUIESCE` is not set in `granite_core.sv` | `CTRL.init_force_restart` re-runs the JEDEC sequence after the core's quiesce condition | `gabbro_core.sv:813-850` |
| Geometry | the DDR2 board part | 8 banks, 15 row bits, 10 column bits, 256-bit DFI word | `gabbro_pkg.sv:31-41` |
| Store sizing | pool of 8 entries per direction, bank queues 8 deep (`BANK_FIFO_DEPTH` 0, the queue follows the pool) | pool of 16 entries per direction, bank queues 8 deep (`BANK_FIFO_DEPTH` 8); the Micro Architect, 2026-12-29, memory-controllers MC-065 | `gabbro_sched_cfg.svh:16`, `gabbro_core.sv:97`, `gabbro_top_geared.sv:74` |

: Table 3.2: gabbro against granite, block by block

The granite column is stated only to orient a reader who knows granite;
granite's own MAS is the authority for it.

## What gabbro leaves out

- **No storage plane CAMs.** The bank queues hold the requests, each bank
  shows head and head2, and only those two issue (`gabbro_core.sv:27`,
  `config/product_config.md`, "Plane selection").
- **No RAS plane.** No ECC transform, no scrub (`gabbro_core.sv:27`,
  `gabbro_pkg.sv:108`).
- **No LPDDR3.** `gabbro_core` has no memtype port and builds DDR3 only
  (`gabbro_pkg.sv:100-101`, `gabbro_core.sv:396-397`); the directory name
  `gabbro-ddr3-lpddr3` names the generation, not what is built. LPDDR work
  starts once there is an LPDDR board.
- **No LPDDR maintenance or DQ calibration path.** DDR3 training is ZQCS
  through the scheduler's ZQ port plus write leveling
  (`gabbro_pkg.sv:109-111`).
- **No page-policy or stall statistics.** `PP_TELEMETRY` and
  `HAS_STALL_STATS` are 0 and the scheduler plane's `stat_*` and `stall_*`
  outputs are left open (`gabbro_core.sv:1029`, `gabbro_core.sv:1035`, `:1072-1087`).
- **No per-command ODT.** The DFI plane's ODT output is constant 0; the
  core ORs a static ODT level onto it (`gabbro_core.sv:1302-1303`,
  `:1392-1416`).

- **No read / write combining, no snarf, no shared address mapper.** The
  single axi4-plane builds none of the three; `gabbro_core` stops
  elaboration if `STORE_MERGE_EN`, `HAS_SNARF` or `SHARED_ADDR_MAP` is set
  (`gabbro_core.sv:581-583`), and the two merge statistics read 0
  (`gabbro_core.sv:789-790`).

## Open questions and stale comments

- `perf-efficient-ip/gabbro-ddr3-lpddr3/README.md:23-49` still describes
  gabbro as "Scaffold (2026-10-11), not built", with a "Full storage plane"
  and a RAS plane as configuration intent, and a board "TBD".
  `config/product_config.md` (status line and plane table) and
  `gabbro_core.sv:27` say the opposite: built and board-run on the Genesys2
  since 2026-12-03, no storage plane, no RAS plane. The README is stale.
- `gabbro_core.sv:9-10` and `config/product_config.md` carry history of
  which store the sibling controller used on which date; it has no bearing
  on what gabbro builds.
