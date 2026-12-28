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

pumice is the DDR2 / LPDDR2 controller of the research line. This chapter
shows the whole controller in one figure, lists every block it builds, and
follows one write and one read through it.

## Block diagram

### Figure 3.1: pumice as the Nexys A7 board SKU builds it

![pumice as the Nexys A7 board SKU builds it](../assets/graphviz/01_pumice_top.png)

**Source:** [01_pumice_top.dot](../assets/graphviz/01_pumice_top.dot)

Read the centre column top to bottom: a host AXI4 burst enters the
axi4-plane (`mc_axi4_plane`) and is cut into records there, the records wait
in the storage-plane (`mc_store_cam`), the scheduler plane picks one DDR
command per cycle from the store's head records, and the command leaves
through the DFI plane to the PHY. These four planes, in this order, are the
request path of every controller in the family; the storage-plane is the
one that differs (granite and gabbro build `mc_store_bank_fifo`). Write data takes its own lane on the right, from the write data
pool in the store to the DFI plane at the moment the scheduler commits the
burst. Read data climbs the green lane on the far right, from the DFI plane
into the axi4-plane's read return FIFO and out on R.

The left column holds what is not on the request path. The CSR block drives
configuration into every plane; those wires are listed in its box, not drawn.
The init plane owns the command bus until `init_done`. The dashed boxes are
instantiated but empty on the board: the two width converters (host width
equals core width), the training clients (`HAS_LPDDR2` 0), the performance
counters (`PUMICE_PERF_CNT` 0) and the Ocelus monitors (`HAS_MON` 0).

## What pumice is

pumice is a single-clock AXI4-to-DFI controller. Its host side stores each
AXI4 burst as **records**: one CAM record per page chunk of an AR or an AW,
16 records per direction on the board (`NUM_ENTRIES`, `pumice_core.sv:60`,
passed as `CAM_N` at `pumice_core.sv:601`, `:863`, `:950`). The axi4-plane
`mc_axi4_plane` (`u_axi_plane`, `pumice_core.sv:852-937`) cuts the bursts
into records and pads partial DRAM bursts; the storage-plane `mc_store_cam`
(`u_store`, `pumice_core.sv:939-1043`) holds the records. The axi4-plane is
the one plane every controller builds; pumice sets `RD_RETURN_RING` 0, so
its read return is a FIFO in issue order (`pumice_core.sv:866`). Its scheduler is the
BANK_PICK core, `mc_cmd_arb_bank`, inside `mc_scheduler_plane`
(`pumice_core.sv:1127-1379`), reading registered per-bank head records and
holding a bank on the record it started (`REC_LOCK` 1, `pumice_core.sv:1128-1176`).

Only pumice builds the record CAM store. granite and gabbro build the
per-bank FIFO store `mc_store_bank_fifo` behind the same axi4-plane; the other controllers will be taken one at a time.

The research line exists to find out how much bandwidth a DDR2 controller
can extract when storage is not rationed: every record is visible to the
store's lookups at once, and the area that costs is accepted. granite, the
perf-efficient DDR2 controller, keeps per-bank FIFOs in place of the record
CAMs and is the contrast this book uses.

**Nothing on pumice has been measured on the board at the documented tree
(commit `ae51a748f` with the fixes of 2026-12-27 applied).** The last two
pumice board runs are `sku75b20` (2026-12-18, commit `b1a0f1b84`) and
`sku75b21` (2026-12-21, commit `1dd9527ec`). Both are older than the changes
to three shared files pumice builds, `mc_cmd_arb_bank.sv`,
`mc_scheduler_plane.sv` and `mc_common_pkg.sv` (commits `9704d998b`,
2026-12-23, and `018d6c6ce`, 2026-12-26), and older than the fixes of
2026-12-27 (listed in chapter 2), which change `pumice_core.sv`,
`pumice_top.sv`, `mc_scheduler_plane.sv`, `mc_training_plane.sv`, the two
record CAMs, the board top, its project script and its constraints. No
Vivado build, board run or formal run has been made with those fixes.
Tables 3.1 and 3.2 are those older builds.

Area, measured on the same board and harness at 75 MHz (three-way
comparison of 2026-12-22, section 5.1; pumice build `sku75b20` at commit
`b1a0f1b84`):

| | pumice | granite |
|---|---|---|
| Instance measured | `pumice_top_geared` | `granite_top_geared` |
| LUT | 26,836 | 7,982 |
| FF | 10,155 | 5,715 |
| LUT in the core / in the CSR block | 26,186 / 668 | 7,284 / 712 |
| RAMB36 | 2 | 2 |

: Table 3.1: Routed controller area at 75 MHz on the xc7a100t, from the three-way comparison of 2026-12-22

Bandwidth on the board (Nexys A7, 75 MHz, DDR2-300, BL4 on x16, port peak
600 MB/s each way; board run `sku75b21`, 2026-12-21, commit `1dd9527ec`,
files
`ddr2-characterization/char_results/csv/char_pumice_sku75b21_every_2026-12-21.csv`
and `..._concurrent_2026-12-21.csv`, scenario `row_major_bl8`, preset
`defaults`):

| Workload (row-major, AxLEN 8 beats, power-on defaults) | Measured |
|---|---|
| Streaming read | 580.5 MB/s |
| Streaming write | 578.4 MB/s |
| One writer and one reader at once, bus total | 533.8 MB/s (266.9 + 266.9) |

: Table 3.2: Board bandwidth, run sku75b21, 2026-12-21

The run `sku75b20` gives the same three figures to 0.1 MB/s. An earlier run,
`sku75iss018` (2026-12-16), recorded 567.6 MB/s (283.8 + 283.8) on the
concurrent cell; the two later runs both record 533.8. The change entered
with memory-controllers BUG-020, whose board results record this cell at
-5.97% (`BUG-020.md:105`).

Chapter 18 holds the per-block area, the timing closure and the board
status.

## Every block pumice builds

The hierarchy on the board is `u_ctrl` (`pumice_top_geared`,
`ddr2_char_macro.sv:545`) -> `u_core` (`pumice_top`,
`pumice_top_geared.sv:396-445`) -> `u_core` (`pumice_core`,
`pumice_top.sv:435`). Instances below are relative to `pumice_core` unless
a path is given.

| Block | Instance | Module | Built on the board | Chapter |
|---|---|---|---|---|
| Outer top | `u_ctrl` | `pumice_top_geared` | yes | 4 |
| Write width converter | `g_conv.u_wr_conv` | `axi4_dwidth_converter_wr` | no (`g_direct`) | 4 |
| Read width converter | `g_conv.u_rd_conv` | `axi4_dwidth_converter_rd` | no (`g_direct`) | 4 |
| Inner top | `u_ctrl.u_core` | `pumice_top` | yes | 4 |
| CSR block | `u_ctrl.u_core.u_csr` | `pumice_csr` | yes | 4, 16 |
| Controller core | `u_ctrl.u_core.u_core` | `pumice_core` | yes | 5 |
| axi4-plane | `u_axi_plane` | `mc_axi4_plane` | yes | 6, 7 |
| Write intake | `u_axi_plane.u_wr_intake` | `mc_rec_wr_intake` | yes | 6 |
| Write padder | `u_axi_plane.u_wr_pad` | `mc_rec_wr_pad` | yes | 6 |
| Read intake | `u_axi_plane.u_rd_intake` | `mc_rec_rd_intake` | yes | 6 |
| Read return | `u_axi_plane.g_fifo.u_rd_ret` | `mc_rec_rd_return` | yes (`RD_RETURN_RING` 0) | 6 |
| Aggregation | `u_axi_plane.g_agg.u_agg_wr`, `u_agg_rd` | `mc_agg_wr`, `mc_agg_rd` | no (`AGG_DEPTH` 0) | 6 |
| Storage-plane | `u_store` | `mc_store_cam` | yes | 8, 9 |
| Write record CAM | `u_store.u_wr_cam` | `mc_rec_wr_cam` | yes | 8 |
| Read record CAM | `u_store.u_rd_cam` | `mc_rec_rd_cam` | yes | 8 |
| Head records | `u_store.u_wr_heads`, `u_rd_heads` | `mc_bank_head_records` | yes | 8 |
| Scheduler plane | `u_sched_plane` | `mc_scheduler_plane` | yes | 10 |
| Pick core | `u_sched_plane.g_bank_pick.u_bank_pick` | `mc_cmd_arb_bank` | yes | 10 |
| Refresh timer | `u_sched_plane.g_refresh.u_refresh` | `mc_xddr2_refresh_ctrl` | yes | 10 |
| Page policy | `u_sched_plane.g_page_policy.u_page_policy` | `mc_page_policy` | yes | 10 |
| Bank timers, global timers | `u_sched_plane.u_bank_timers`, `u_global_timers` | `mc_bank_timers`, `mc_global_timers` | yes | 10 |
| Row-hit tracker | `u_sched_plane.g_hit_track.u_hit_track` | `mc_row_hit_track` | yes | 10 |
| Streak cap block mask | `u_sched_plane.g_streak_cap.u_blk_mask` | `mc_sched_blk_mask` | yes | 10 |
| Command release | `u_sched_plane.u_cmd_release` | `mc_cmd_release` | yes | 10 |
| Init plane | `u_init_plane` | `mc_init_plane` | yes | 11 |
| Init sequencer, MR shadow | `u_init_plane.u_init`, `u_mode_reg` | `mc_xddr2_init_sequencer`, `mc_xddr2_mode_register` | yes | 11 |
| Training plane | `u_train_plane` | `mc_training_plane` | shell only (`HAS_LPDDR2` 0) | 12 |
| Training shell | `u_train_plane.u_shell` | `mc_training_shell` | yes | 12 |
| DFI 2.1 plane | `u_dfi_plane` | `mc_dfi_2p1_plane` | yes | 13 |
| DFI crossing, command path, serializer, aligner | `u_dfi_plane.u_cdc`, `u_cmd`, `u_wr`, `u_rd` | `mc_dfi_cdc`, `mc_dfi_cmd_path`, `mc_dfi_wr_serializer`, `mc_dfi_rd_aligner` | yes | 13 |
| Performance counters | `g_perf.u_perf` | `mc_perf_counters` | no (`PUMICE_PERF_CNT` 0) | 14 |
| Ocelus plane | `u_ocelus_plane` | `mc_ocelus_plane` | contents no (`HAS_MON` 0) | 15 |

: Table 3.3: Every block pumice builds, its instance, its module and the chapter that documents it

Instance lines: `mc_axi4_plane.sv:310-414` (aggregation), `:425-492`
(write intake), `:500-522` (write padder), `:534-602` (read intake),
`:673-703` (read return); `mc_store_cam.sv:308-365` (write CAM), `:390-453`
(read CAM), `:508-577`, `:579-633` (head records);
`mc_scheduler_plane.sv:809-816`, `:862-875`, `:958-966`, `:1012-1018`,
`:610-614`, `:1481-1483`, `:1910-1916`, `:1511-1540`;
`mc_training_plane.sv:290-296`;
`mc_init_plane.sv:98-102`, `:137-139`; `mc_dfi_2p1_plane.sv:243-254`,
`:291-312`, `:344-347`, `:368-376`; `pumice_core.sv:1085-1121`,
`:1384-1428`, `:1433-1510`, `:1529-1579`, `:1585-1677`; the axi4-plane and
the store at `pumice_core.sv:852-937` and `:939-1043`.

Where the area goes, from the same comparison (section 5.1, commit
`b1a0f1b84`): the
record stores 19,085 LUT (read CAM 8,402, write CAM 8,400, read heads 946,
write heads 1,337), the scheduler plane 5,566 (BANK_PICK 1,578), the AXI
intakes and read return 960, the DFI plane 458, the init plane 122, the CSR
block 668.

## The life of a write

1. **AW and W arrive.** The host drives `s_axi_aw*` and `s_axi_w*`. On the
   board the outer top wires them to the core unchanged
   (`pumice_top_geared.sv:258-276`). The first register is in the write
   intake's AXI slave shell (`mc_rec_wr_intake.sv:201`).
2. **The burst becomes records.** The write intake splits the burst at page
   boundaries and maps each chunk's address to bank, row and column
   (`mc_rec_wr_intake.sv:307`, `:338`). Each chunk leaves the axi4-plane as
   one record and is pushed into the write record CAM. The W beats pass
   through the write padder (`mc_rec_wr_pad`, `mc_axi4_plane.sv:500-522`),
   which adds zero-strobe beats so that every DRAM burst is whole, and go
   into the store's write data pool (16 burst slots, `N_SRAM_SLOTS`,
   `pumice_core.sv:80`, `:953`). The store never pads.
3. **The head records expose it.** The write head records present, per bank,
   the next record's summary to the scheduler (`w_wr_head`, `w_wr_head2`,
   `pumice_core.sv:796-811`).
4. **The scheduler picks.** `mc_scheduler_plane` issues PRE and ACT as the
   bank needs them, then one WRITE per DRAM burst when the bank and global
   timers allow. Each column fire is reported back as a commit with the slot
   (`pumice_core.sv:715-720`).
5. **The command and its data leave together.** The command word goes to the
   DFI plane's command FIFO (`pumice_core.sv:748-754`). At the commit the
   store presents the burst's beats `{last, strb, data}` to the DFI
   write-data FIFO (`pumice_core.sv:1472`). The command release line delays
   the command so the data is in place (`CMD_DELAY_EFF`,
   `pumice_core.sv:670`).
6. **The DFI plane drives the pins.** The command path places the command in
   its phase; the write serializer drives `dfi_wrdata`, the mask and
   `dfi_wrdata_en` (chapter 13).
7. **B returns.** When the last burst of the last record of an AW has
   committed, the write record CAM reports one write-done for that AW
   (`w_wdone_*`, `pumice_core.sv:971-973`) and the axi4-plane's write intake
   answers B. Chapter 8 gives the release rule and the order.

## The life of a read

1. **AR arrives** at the read intake's AXI slave shell
   (`mc_rec_rd_intake.sv:226`).
2. **The burst becomes records**, split at page boundaries and mapped
   (`mc_rec_rd_intake.sv:308`, `:339`), one record per chunk in the read
   record store.
3. **The head records expose it** (`w_rd_head`, `w_rd_head2`). A read
   becomes eligible only after every older record of the same id has
   finished issuing, so R keeps AR order within an id (chapter 8).
4. **The scheduler picks**: PRE and ACT as needed, then one READ per DRAM
   burst. Each column fire is reported back as an issue with the slot.
5. **An entry is taken in the read return FIFO at issue.** The FIFO holds
   64 bursts on the board (`RD_RET_DEPTH`, `ddr2_char_top.sv:320-324`; the
   core default is 32, `pumice_core.sv:81`) and is in DRAM issue order
   (`mc_rec_rd_return`, `mc_axi4_plane.sv:673-703`). The store hands the
   entry to the axi4-plane on `w_rda_*` with the burst's window: the beats
   to skip, the last beat to keep and RLAST (`pumice_core.sv:978-984`).
6. **Data comes back.** The DFI plane's read aligner captures `dfi_rddata`
   and hands `{last, resp, data}` to the axi4-plane
   (`pumice_core.sv:1475`, `:893-897`), which queues it, drops the beats
   outside each burst's window and drives R.
7. **R leaves in issue order.** Bursts of different ids can interleave on R,
   which AXI4 allows; a host must match R to its request by id.

## Clocks and resets

pumice has two clock ports, `aclk` (host, CSR, axi4-plane, store, scheduler) and
`dfi_clk` (the PHY side of the DFI plane), each with its own active-low
reset (`pumice_top_geared.sv:145`). `DFI_CDC_EN` selects whether the DFI
plane builds a crossing between them (`pumice_core.sv:198`).

On the board there is one clock:

- The board MMCM makes `w_sys`; `aclk = w_sys` (`ddr2_char_top.sv:198`).
  The frequency is 66.67 MHz by default and 75 MHz with `PUMICE_SYS_75`
  (`ddr2_char_top.sv:118-152`). The board figures in this book are the
  75 MHz build.
- The macro connects `aclk` and `dfi_clk` to the same net, and `aresetn` and
  `dfi_rstn` to the same net (`ddr2_char_macro.sv:585-588`), and builds with
  `DFI_CDC_EN` 0 (the macro's default; the harness does not override it).
- The reset is made outside pumice: `aresetn = r_rst_sync & w_clk_locked &
  w_idelay_rdy` at the board top (`ddr2_char_top.sv:199`), synchronized in
  the harness (`ddr2_char_harness.sv:203-216`), gated by the harness's
  soft-reset counter (`:700-708`) and connected to the controller at
  `:787`.
- Neither top synchronizes a reset. `pumice_csr` takes `rst = ~aresetn`
  (`pumice_top.sv:347-364`).
- Timing is constrained with 0.200 ns of setup uncertainty on the system
  clock, and the config CSR fields are false paths
  (`build-perf/fpga/constraints/ddr2_char_top.xdc:332`, `:262`, `:307`,
  `:317`).

## What pumice leaves out

- **The per-entry FR-FCFS arbiter and the older stores.** The parameters
  that selected them remain so instantiations elaborate, and a value that
  asks for a retired path is an elaboration `$error`
  (`pumice_core.sv:603-622`, chapter 5).
- **Write combining, read combining, snarf, narrow transfers.**
  `WR_MERGE_EN`, `RD_MERGE_EN`, `HAS_SNARF`, `NARROW_EN` must be 0
  (`pumice_core.sv:610-618`).
- **The read return ring.** The axi4-plane has it as a parameter
  (`RD_RETURN_RING`); pumice sets 0 because its store issues the reads of
  one id in AR order, so R is a plain FIFO in issue order. granite and
  gabbro set 1 and keep the ring.
- **A reset synchronizer and a clock generator.** Both belong to the
  system.
- **DFI update and low-power handshakes.** The board macro ties
  `dfi_ctrlupd_req`, `dfi_phyupd_ack` and the clock-disable pins itself
  (`ddr2_char_macro.sv:537-540`); pumice has no such ports.
- **LPDDR2 on a board.** The RTL builds the LPDDR2 paths (`HAS_LPDDR2`, the
  `MEMTYPE_LPDDR2` decode, the training clients) and they have run in
  simulation only. The board build sets `HAS_LPDDR2` 0; board work on LPDDR
  waits for an LPDDR board.
- **DDR4.** There is no DDR4 controller in either class; each controller is
  taken one at a time.

## Open questions and stale comments

- No area, timing or board figure exists for pumice at the documented
  tree, commit `ae51a748f` with the fixes of 2026-12-27 applied (see the statement above Table 3.1; chapter 18 holds
  every measurement and its commit).
