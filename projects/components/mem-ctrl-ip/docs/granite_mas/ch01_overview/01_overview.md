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

## What granite is

granite is the DDR2 / LPDDR2 memory controller of the perf-efficient line:
high performance at modest area. It is four planes in a row: the
axi4-plane (`mc_axi4_plane`) takes AXI4 bursts from a host and turns them
into records; the storage-plane (`mc_store_bank_fifo`) holds them in
per-bank queues, one queue entry per DRAM burst; the scheduler-plane
(`mc_scheduler_plane`) schedules DRAM commands one per DFI word (plus a
second row command on the row lane); the DFI plane (`mc_dfi_2p1_plane`)
drives a DFI 2.1 PHY. The RTL
builds DDR2 and LPDDR2 (`memtype_i`); LPDDR2 is simulated only, and board
work on it waits for an LPDDR board.

On the Nexys A7 board granite runs at 75 MHz and 100 MHz. The board pass of
2026-12-26, with the pool age this book documents (memory-controllers
MC-058), ran the 285-cell characterization suite at both clocks with no
mismatched cell. The mean write-plus-read bandwidth over the 285 cells is
619.2 MB/s at 75 MHz and 830.1 MB/s at 100 MHz; the 2026-12-21 pass, before
the pool age, gave 602.1 and 807.0 MB/s (memory-controllers MC-058;
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/csv/char_granite_board_mc058_old_vs_new_2026-12-26.csv`,
repo-relative).

Those passes ran the store at 16 entries per direction. Since 2026-12-29 the
store runs 8 (the Micro Architect's ruling, memory-controllers MC-065). On
the board at 8 entries the same 285 cells, none mismatched, give 593.6 MB/s
at 75 MHz and 795.3 MB/s at 100 MHz, against 619.2 and 830.1 at 16 entries
(Chapter 17, and the store chapter, section "Pool size and queue depth
(MC-065, 2026-12-29)").

Against the research controller pumice, the comparison of 2026-12-22
(before the pool age, 75 MHz, mean write-plus-read MB/s per page preset,
granite against pumice) reads 570.0 against 572.0 on `defaults`, 571.2
against 572.0 on `open_page`, 1,048.9 against 1,092.0 on `bank_interleave`
and 580.1 against 579.9 on `close_page`, with granite at 7,982 routed LUT
and pumice at 26,836
([comparison](../../../../../fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/compare_three_way_2026-12-22.md),
sections 3.5 and the area table). With the pool age the granite controller
synthesizes to 11,218 LUT (Table 3.2); pumice has not been compared again
since.

granite has no RTL tree of its own beyond its composition core, top, package
and register block. Every functional block is common-ip RTL, configured by
granite's parameters (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv`).
The four controller flavors of the family are:

| Flavor | DDR2 controller | Folder |
|---|---|---|
| budget | aplite (planned, MC-051) | `budget-ip/` |
| PARE-MS | rhyolite (planned, MC-052) | `pare-ms-ip/` |
| perf-efficient | **granite** | `perf-efficient-ip/` |
| research | pumice | `research-ip/` |

: Table 3.1: The DDR2 controller flavors

**Shared chapters.** The axi4-plane (chapter 7) is one module,
`mc_axi4_plane`, in granite, gabbro and pumice (the Micro Architect,
2026-12-27: one axi4-plane for every controller). The storage-plane
(chapter 8), the performance counters (chapter 13) and the Ocelus plane
(chapter 14) are built by granite and by gabbro with the same parameter
values, and the training plane (chapter 11) by granite and by pumice. Those
five chapters are single files under `docs/shared_mas/` that every book
building the block includes (the Micro Architect, 2026-12-27). Each has a
"Per controller" section for what differs and keeps each controller's
measurements apart; the values granite gives the axi4-plane are in chapter
6. Every other chapter is granite's own.

## Block diagram

### Figure 3.1: granite as the Nexys A7 board SKU builds it

![granite as the Nexys A7 board SKU builds it](../assets/graphviz/01_granite_top.png)

**Source:** [01_granite_top.dot](../assets/graphviz/01_granite_top.dot)

Read the figure top to bottom down the centre column: the host AXI4 port,
the axi4-plane, the storage-plane (the per-bank FIFO store), the
scheduler-plane, the DFI 2.1 plane and the DFI pin bus. Write data leaves
the store on its own lane and meets its command at the DFI plane; read data
(data, resp, last, in issue order) climbs the right edge in green from the
DFI plane back to the axi4-plane. The init plane and the training plane enter the scheduler from above,
on the wide edge of the pick, because their commands compete for the one
command bus. The CSR block sits to the left; its configuration reaches every
plane and is listed in its box rather than drawn as edges.

Dashed boxes are in the RTL but not in the board build: the AXI width
gearing (host width 64 equals the core width 64), the two training clients
(`HAS_LPDDR2 = 0`), the performance counters (`GRANITE_PERF_CNT = 0`) and the
contents of the Ocelus plane (`HAS_MON = 0`). The board runs the whole
controller on one clock: `dfi_clk` is tied to `aclk` and `DFI_CDC_EN` is 0,
so every FIFO in the DFI plane is synchronous. The resets `aresetn` and
`dfi_rstn` are used as given; the top holds no reset synchronizer. Of the
build options drawn, the core defaults differ from the board in three:
`HAS_LPDDR2 = 1`, `DFI_CDC_EN = 1` and `RD_RET_DEPTH = 32`. The geometry
defaults differ as well (`ROW_WIDTH` 14, `DRAM_BEAT_WIDTH` 64, `DRAM_BL` 8
against the board's 13, 32 and 4; Chapter 5).

A request enters on the host AXI4 port. The axi4-plane maps the address
to bank, row and column and cuts each AW or AR at the page (row)
boundaries into records: one record per page chunk, holding the bank, the
row, the burst-aligned column, the id, the QoS, the number of DRAM bursts
(`left`) and the window of beats the host asked for in the first and last
burst (`skip`, `keep`)
(`common-ip/rtl/includes/mc_rec_pkg.sv:59-69`, `:122-133`). A write whose
first or last DRAM burst is partial is padded in the axi4-plane with
zero-strobe beats (`mc_rec_wr_pad`), so the storage-plane only ever
receives whole DRAM bursts
(`common-ip/rtl/macro/mc_axi4_plane.sv:500-522`). The storage-plane,
`mc_store_bank_fifo`, takes one record at a time in each direction and
expands it into its DRAM bursts, one push per cycle, into the per-bank FIFO
store `mc_bank_fifo_store` behind it
(`common-ip/rtl/macro/mc_store_bank_fifo.sv:151-187`, `:189-237`,
`:244-343`). The queues therefore hold one entry per DRAM burst. The store
keeps one read queue and one write queue per bank and shows the scheduler
the front two entries of each (head and head2). Each bank FIFO
holds an age beside every entry, set at the push from one youngest register
and stepped toward 0 on every retirement, so each head shows, straight out
of its FIFO, whether it is among the oldest of all 16 queues. The scheduler
picks one command per `aclk` cycle (one DFI word) among the 16 queues, first
ready, then row hits, and inside that the oldest heads first, round-robin
among equals; its row lane can add one ACT or PRE to the same word. It
honors every JEDEC timing through its bank and global timers, and its
refresh timer (inside the scheduler plane) claims the bus when a refresh is
due. A column command pops its queue: a read is issued, a write commits and
its beats are sent with the command. The DFI 2.1 plane carries commands and
write data to the PHY and aligns the read data coming back, which returns
through the axi4-plane's read return ring to R. The ring takes one ticket
per DRAM burst, allocated in AR order when the storage-plane admits the
burst, with that burst's window; at the drain the plane drops the beats
outside the window, which is how a partial read burst is trimmed
(`common-ip/rtl/macro/mc_axi4_plane.sv:604-668`). The init plane owns the
command bus until the DRAM is initialized; the CSR block sets policy,
timings and mode registers.

## Every block granite builds

The table lists every module instance under `granite_top_geared` in the
board SKU, with its synthesized area at 75 MHz (Vivado 2025.1, Nexys A7
xc7a100t, the pool age as built, memory-controllers MC-058). The areas are
those of the 2026-12-26 build, at 16 store entries per direction, taken before the single axi4-plane and
`mc_store_bank_fifo` (2026-12-27); the rows are named as the blocks are
built now. Chapter 17 has the full sub-block breakdown.

| Block | Instance | Module | LUT | FF | Chapter |
|---|---|---|---|---|---|
| Controller top | `u_ctrl` | `granite_top_geared` | 11,218 | 7,588 | 4 |
| CSR block | `u_csr` | `granite_csr` | 764 | 825 | 4, 15 |
| Core | `u_core` | `granite_core` | 10,500 | 6,763 | 5 |
| axi4-plane | `u_axi_plane` | `mc_axi4_plane` | 1,105 | 1,128 | 6, 7 |
| Storage-plane | `g_fifo_store.u_fifo_store` (the store core inside it: `u_store`, `mc_bank_fifo_store`) | `mc_store_bank_fifo` | 5,854 | 3,849 | 8 |
| Scheduler plane | `u_sched_plane` | `mc_scheduler_plane` | 2,954 | 1,355 | 9 |
| Init plane | `u_init_plane` | `mc_init_plane` | 167 | 28 | 10 |
| Training plane | `u_train_plane` | `mc_training_plane` | 2 | 200 | 11 |
| DFI 2.1 plane | `u_dfi_plane` | `mc_dfi_2p1_plane` | 418 | 203 | 12 |
| Perf counters | `g_perf.u_perf`, `g_perf.u_age_perf` | `mc_perf_counters`, `mc_age_perf_counters` | not built | | 13 |
| Ocelus plane | `u_ocelus_plane` | `mc_ocelus_plane` | contents not built | | 14 |

: Table 3.2: Blocks granite builds, with synthesized area

The store and the scheduler are 84 % of the core's LUTs; the store's share
grew with the pool age (memory-controllers MC-058), which takes 2,879 LUT
there, mostly the age held in every FIFO entry, and 269 in the pick core
(Chapter 17). The training plane is two LUTs because the board SKU builds
DDR2 only (`HAS_LPDDR2 = 0`): what remains is its shell (`mc_training_shell`
and its data synchronizer `u_data_sync`). The AXI width gearing is not
built on the board, where the host width equals the DFI width. The Ocelus
plane is always instantiated; at `HAS_MON = 0` its monitors and packet
writer are not built and its outputs are idle.

## What granite leaves out

- **No storage-plane CAMs.** granite never builds the CAM storage-plane
  (`mc_store_cam`) (the Micro Architect, 2026-12-18, "option A": the bank
  queues hold the requests, each bank shows head and head2, and only those
  two issue). In the family only pumice builds it. The record interface
  between the axi4-plane and the storage-plane is the same for both
  stores; granite's store expands each record into per-burst queue entries
  at its intake.
- **No snarf, no read / write combining, no shared address mapper.** The
  single axi4-plane does not carry them. `granite_core` stops elaboration
  if `STORE_MERGE_EN`, `HAS_SNARF` or `SHARED_ADDR_MAP` is set
  (`granite_core.sv:487-489`), and the two merge statistics outputs read 0
  (`granite_core.sv:697-698`). Chapter 16 has what that means for the
  builds.
- **No RAS plane.** No ECC transform, no scrub; only reserved CSR decode.
- **No DDR3-and-later features**: no bank groups, no fine-granularity
  refresh, no DBI, no CA parity.
