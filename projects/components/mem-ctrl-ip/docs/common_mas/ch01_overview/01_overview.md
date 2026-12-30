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

common-ip is the RTL that every memory controller of the family builds. This
chapter shows the stack of planes in one figure, says which controller
builds which plane and in which variant, describes the two interfaces that
join the planes on the request path, and lists every module under
`common-ip/rtl/` with the chapter that documents it.

## Block diagram

### Figure 3.1: The common-ip plane stack

![The common-ip plane stack](../assets/graphviz/common_plane_stack.png)

**Source:** [common_plane_stack.dot](../assets/graphviz/common_plane_stack.dot)

Read the centre column from the top. A host AXI4 burst enters the axi4-plane
(`mc_axi4_plane`), which cuts it into records. The records wait in a
storage-plane. The scheduler plane picks one DDR command per cycle from the
storage-plane's head records, and the command leaves through a DFI plane to
the PHY. These four planes, in this order, are the request path of every
controller. Write data has its own lane on the right: it stays in the
storage-plane until the scheduler commits its burst and then drains to the
DFI plane. Read data climbs the green lane on the far right, from the DFI
plane into the axi4-plane's read return and out on R.

The left columns hold what is not on the request path. Init owns the command
bus until the DRAM is initialized. Training raises maintenance requests (ZQ
calibration, mode-register reads) that the scheduler grants between host
commands. The observers, drawn dashed, are built only when a core parameter
asks for them and drive nothing back. The RAS plane is drawn dashed because
no controller core instantiates it.

Two things in the figure are choices, and the rest of the chapter is about
them: the storage-plane has two kinds, and the axi4-plane's read return has
two forms that follow the kind of storage-plane.

## What common-ip is

common-ip is the directory `projects/components/mem-ctrl-ip/common-ip/`. Its
RTL is in three places:

- `common-ip/rtl/macro/`: 14 modules, the planes. A plane is one stage of a
  controller and is what a controller core instantiates.
- `common-ip/rtl/fub/`: 58 modules, the blocks the planes are built from.
  Five of them are instantiated by a core directly and not through a plane
  (Table 3.6 says which).
- `common-ip/rtl/includes/`: two packages, `mc_common_pkg` and `mc_rec_pkg`
  (the chapter on the family package).

A controller is a core module that wires the planes together and passes its
configuration to them on ports. The CSR block, the top-level wrappers, the
width converters and the board logic are the controller's own RTL and are
not part of common-ip. Six controllers have RTL: granite, gabbro and diorite in
`perf-efficient-ip/`, and pumice, scoria and andesite in `research-ip/`.
andesite and diorite are simulation only (2026-12-29).
diorite and andesite build the DDR4 technology blocks from common-ip
(`mc_xddr4_*`, since 2026-12-29).

Every core builds the same request path:

1. **One `mc_axi4_plane`.** There is one axi4-plane for every controller and
   every storage-plane, and it has no per-store mode
   (`mc_axi4_plane.sv:8-12`). It takes whole AXI4 bursts and emits one record
   per page chunk of an AW or an AR, the write beats padded to whole DRAM
   bursts, and the read return (`mc_axi4_plane.sv:14-24`).
2. **One storage-plane, of one of two kinds.** `mc_store_cam` keeps one CAM
   entry per record (`mc_store_cam.sv:8-22`). `mc_store_bank_fifo` expands
   each record into its DRAM bursts and keeps one queue entry per burst in
   `mc_bank_fifo_store` (`mc_store_bank_fifo.sv:8-26`). Both take the same
   record interface and both present per-bank head records to the scheduler.
3. **One `mc_scheduler_plane` with the BANK_PICK pick core.** The plane can
   build either of two pick cores, selected by `SCHED_CORE`
   (`mc_scheduler_plane.sv:124`, `:1569`, `:1738`): `mc_cmd_arb_bank`, which
   reads the per-bank head records, or `mc_cmd_arb_frfcfs`, which reads
   per-entry vectors. Every core builds `mc_cmd_arb_bank`; each one stops at
   elaboration or fixes the value so that the other core cannot be selected
   (Table 3.2).
4. **One DFI plane**, of the DFI generation of the controller's DRAM.

The read return is the one parameter of the axi4-plane that follows the
storage-plane (`mc_axi4_plane.sv:26-35`, `:76`):

- `RD_RETURN_RING` 1 builds `mc_rd_return_ring` (`mc_axi4_plane.sv:604`,
  `:616`). A ticket is allocated per DRAM burst in AR order, filled in issue
  order and drained in AR order. `mc_store_bank_fifo` needs it, because its
  queues issue the reads of one id out of AR order across banks
  (`mc_store_bank_fifo.sv:31-32`).
- `RD_RETURN_RING` 0 builds `mc_rec_rd_return`, a FIFO whose entry is taken
  at the burst's issue (`mc_axi4_plane.sv:670`, `:673`). `mc_store_cam` needs
  it, because it does not drive the ring's issue notify
  (`mc_store_cam.sv:29-30`); the read CAM's same-id gate makes issue order
  equal AR order for each id (`mc_store_cam.sv:20-22`).

The axi4-plane does not build snarf, read or write combining, or a shared
address mapper (`mc_axi4_plane.sv:50`). The narrow pack needs the ring and
the aggregation CAM needs the FIFO; the plane stops at elaboration otherwise
(`mc_axi4_plane.sv:197-205`).

## Which controller builds which plane

Table 3.1 is read from the six core modules (diorite's from the working tree of 2026-12-29, not committed). A line range is the instance
in that controller's core. "Not built" means the core has no such instance.

| Plane or block | granite (DDR2) | gabbro (DDR3) | pumice (DDR2) | scoria (DDR3) | andesite (DDR4) | diorite (DDR4) |
|---|---|---|---|---|---| --- |
| axi4-plane | `mc_axi4_plane`, `granite_core.sv:491-605` | `mc_axi4_plane`, `gabbro_core.sv:585-699` | `mc_axi4_plane`, `pumice_core.sv:773-858` | `mc_axi4_plane`, `scoria_core.sv:712-797` | `mc_axi4_plane`, `andesite_core.sv:565-682` | `mc_axi4_plane`, `diorite_core.sv:553-574` (`HAS_BG` 0) |
| Read return, `RD_RETURN_RING` | 1, ring (`:504`) | 1, ring (`:598`) | 0, FIFO (`:787`) | 0, FIFO (`:726`) | 0, FIFO (`:580`) | 1, ring (`:567`) |
| Aggregation CAM, `AGG_DEPTH` | 0 (`:507`) | 0 (`:601`) | the core parameter `AGG_DEPTH`, default 0 (`:788`, `:76`) | not passed: the plane default 0 (`mc_axi4_plane.sv:79`) | 0 (`:581`) | 0 (`:570`) |
| Narrow pack, `NARROW_EN` | the core parameter, default 0 (`:508`, `:107`) | the core parameter, default 0 (`:602`, `:124`) | 0 (`:789`) | 0 (`:727`) | 0 (`:582`) | the core parameter, default 0 (`:571`, `:116`) |
| Storage-plane | `mc_store_bank_fifo`, `:618-696` | `mc_store_bank_fifo`, `:710-788` | `mc_store_cam`, `:860-964` | `mc_store_cam`, `:799-901` | `mc_store_cam`, `:689-795` | `mc_store_bank_fifo`, `:678-698` |
| Storage-plane variant | `NUM_QUEUES` = `STORE_QUEUES`, default 0: one queue per bank and direction (`:619`, `:69`) | `NUM_QUEUES` = `STORE_QUEUES`, default 0 (`:713`, `:95`) | `CAM_LOOKUP` = `HR_LOOKUP` (`:876`) | `CAM_LOOKUP` = `HR_LOOKUP` (`:815`) | `CAM_LOOKUP` = `HR_LOOKUP` (`:702`) | one queue per bank and direction, 16 banks (`:678`) |
| Entries per direction, core default | 8 (`:43`, `CFG_NUM_ENTRIES`; the package's `GRANITE_SEAM_N`, `granite_pkg.sv:37`, is also 8); 16 until 2026-12-29 (memory-controllers MC-065) | 16 (`:74`, `CFG_NUM_ENTRIES`; `GABBRO_SEAM_N`, `gabbro_pkg.sv:61`, is also 16), with bank queues 8 deep (`BANK_FIFO_DEPTH` 8, `:97`) since the second ruling of 2026-12-29 (memory-controllers MC-065) | 16 (`:62`) | 16 (`:123`; 8 until 2026-12-28) | 16 (`:64`; 8 until 2026-12-28) | 16 (`CFG_NUM_ENTRIES`, `diorite_sched_cfg.svh:18`, a DRIFT from granite's 8), bank queues 8 deep (`BANK_FIFO_DEPTH` 8, `:110`); not measured (memory-controllers MC-065) |
| Scheduler plane | `mc_scheduler_plane`, `:762-1023` | `mc_scheduler_plane`, `:978-1239` | `mc_scheduler_plane`, `:1077-1355` | `mc_scheduler_plane`, `:1113-1399` | `mc_scheduler_plane` inside the wrapper `andesite_scheduler_plane` (`andesite_core.sv:832`; `andesite_scheduler_plane.sv:574`) | `mc_scheduler_plane`, `:978-1056` |
| Record lock, `REC_LOCK` | `CFG_REC_LOCK`, 0 (`:789`; `granite_sched_cfg.svh:20`) | `CFG_REC_LOCK`, 0 (`:1000`; `gabbro_sched_cfg.svh:20`) | `CFG_REC_LOCK`, 1 (`:1097`; `pumice_sched_cfg.svh:20`) | `CFG_REC_LOCK`, 1 (`:1135`; `scoria_sched_cfg.svh:20`) | `CFG_REC_LOCK`, 1 (`andesite_scheduler_plane.sv:622`; `andesite_sched_cfg.svh:20`) | `CFG_REC_LOCK`, 0 (`:1001`; `diorite_sched_cfg.svh:22`) |
| Scheduler settings | `granite_sched_cfg.svh` | `gabbro_sched_cfg.svh` | `pumice_sched_cfg.svh` | `scoria_sched_cfg.svh` | `andesite_sched_cfg.svh` | `diorite_sched_cfg.svh` |
| Init | `mc_init_plane`, `:724-757` | `mc_xddr3_init_sequencer` and `mc_xddr3_mode_register` in the core, `:857-918` | `mc_init_plane`, `:1006-1042` | `mc_xddr3_init_sequencer` and `mc_xddr3_mode_register` in the core, `:991-1053` | `mc_xddr4_init_sequencer` and `mc_xddr4_mode_register` in its wrapper (`andesite_scheduler_plane.sv:397-451`; they were `andesite_init_sequencer` and `andesite_mode_register` until 2026-12-29) | `mc_xddr4_init_sequencer` and `mc_xddr4_mode_register` in the core, `:804-870` |
| Refresh request | `mc_xddr2_refresh_ctrl` inside the scheduler plane (`HAS_REFRESH_CTRL` not passed: 1, `mc_scheduler_plane.sv:128`, `:824-825`) | `mc_xddr3_refresh_ctrl` in the core, `:936-973`; `HAS_REFRESH_CTRL` 0 (`:990`) | as granite | `mc_xddr3_refresh_ctrl` in the core, `:1069-1102`; `HAS_REFRESH_CTRL` 0 (`:1127`) | `mc_xddr4_refresh_ctrl` in its wrapper (`andesite_scheduler_plane.sv:479`), and `mc_xddr4_zq_ctrl` (`:519`); `HAS_REFRESH_CTRL` 0 | `mc_xddr4_refresh_ctrl` in the core, `:906-912`; `HAS_REFRESH_CTRL` 0 (`:991`) |
| Training | `mc_training_plane`, `:1028-1072` | `mc_xddr3_training_plane`, `:1244-1283` | `mc_training_plane`, `:1360-1404` | `mc_xddr3_training_plane`, `:1404-1443` | `mc_xddr4_training_plane` (was `andesite_training_plane`), `andesite_core.sv:1047` | `mc_xddr4_training_plane`, `:1255-1278` (read leveling and CA / write-data training tied off) |
| DFI plane | `mc_dfi_2p1_plane`, `:1106-1177` | `mc_dfi_3p1_plane`, `:1308-1387` | `mc_dfi_2p1_plane`, `:1409-1486` | `mc_dfi_3p1_plane`, `:1472-1550` | `mc_dfi_4p0_plane`, `:1133-1200` | `mc_dfi_4p0_plane`, `:1346-1363` |
| RAS plane | not built | not built | not built | not built | not built | not built |
| Performance counters | `mc_perf_counters` and `mc_age_perf_counters` when `GRANITE_PERF_CNT` is 1, default 0 (`:1194-1250`, `:111`) | both, when `GABBRO_PERF_CNT` is 1, default 0 (`:1466-1522`, `:128`) | `mc_perf_counters` when `PUMICE_PERF_CNT` is 1, default 0 (`:1505-1551`, `:170`) | not built | not built | both, when `DIORITE_PERF_CNT` is 1, default 0 (`:1477-1523`, `:129`) |
| Ocelus plane | `mc_ocelus_plane`, `:1262-1354`; contents behind `HAS_MON`, default 0 (`:115`) | `mc_ocelus_plane`, `:1534-1626`; `HAS_MON` default 0 (`:130`) | `mc_ocelus_plane`, `:1561-1653`; `HAS_MON` default 0 (`:43`) | `mc_ocelus_plane`, `:1608-1700`; `HAS_MON` default 0 (`:172`) | not built | `mc_ocelus_plane`, `:1542-1552`; `HAS_MON` default 0 (`:131`) |

: Table 3.1: Which controller builds which plane, and in which variant

The values a board build passes, where they differ from these core defaults,
are in each controller's book.

Since memory-controllers MC-063 every policy parameter of
`mc_scheduler_plane` is bound in every controller from that controller's
scheduler settings file, as `.X(CFG_X)`; none is left at the plane's
default. The 57 settings of each file are in the scheduler plane chapter,
Table 8.2c, and the scheduler registers that carry the run-time ones are
in the chapter "Registers".

Table 3.2 lists how each core keeps the pick core at BANK_PICK and rejects
what the single axi4-plane does not build.

| Controller | The pick core | Options the core rejects at elaboration |
|---|---|---|
| granite | `CFG_SCHED_CORE` (a setting, not a core parameter, since MC-063) must be BANK_PICK with `STORE_BACKEND` 1 (`granite_core.sv:614-617`); `STORE_BACKEND` 0 is an error (`:714-719`) | `STORE_MERGE_EN`, `HAS_SNARF`, `SHARED_ADDR_MAP` (`:487-489`) |
| gabbro | the same pair of checks (`gabbro_core.sv:707`, `:810`) | `STORE_MERGE_EN`, `HAS_SNARF`, `SHARED_ADDR_MAP` (`:582`) |
| pumice | the core parameter `SCHED_CORE` must be 1 (`pumice_core.sv:530-532`); the plane is bound from `CFG_SCHED_CORE` (`:1094`) | the non-record head-record settings (`:534`), `WR_MERGE_EN` / `RD_MERGE_EN` (`:537`), `HAS_SNARF` (`:540`), `NARROW_EN` (`:543`), a return other than the issue-order FIFO (`:546`) |
| scoria | the core parameter `SCHED_CORE` must be 1 (`scoria_core.sv:500-502`); the plane is bound from `CFG_SCHED_CORE` (`:1132`) | the non-record head-record settings (`:504`), `WR_MERGE_EN` / `RD_MERGE_EN` (`:507`), `HAS_SNARF` (`:510`), `NARROW_EN` (`:513`), `HAS_STREAK_CAP` 0 (`:516`) |
| andesite | no check and no parameter: the wrapper binds `SCHED_CORE` from `CFG_SCHED_CORE`, 1 (`andesite_scheduler_plane.sv:619`; `andesite_sched_cfg.svh:17`). The wrapper's `REC_STORE` parameter and the per-entry branch behind its value 0 were removed by MC-063 | none of these options is a parameter of `andesite_core` |
| diorite | the same binding as gabbro's: `CFG_SCHED_CORE` 1 (`diorite_core.sv:978-1056`; `diorite_sched_cfg.svh:19`); `g_bad_geo` refuses any bank geometry but 16 banks in 4 groups (`diorite_core.sv:400`) | not parameters of `diorite_core` except `NARROW_EN` (`:116`) |

: Table 3.2: How each core fixes the pick core and what it rejects

So `mc_cmd_arb_frfcfs` is compiled by no controller today, although
`mc_scheduler_plane` still has the branch that instantiates it
(`mc_scheduler_plane.sv:1738-1747`).

## The record interface and the head-record interface

Two interfaces join the planes of the request path. Both are the same for
every controller; the second one has a part that only one kind of
storage-plane drives.

### Figure 3.2: The record interface and the head-record interface, by signal group

![The record interface and the head-record interface, by signal group](../assets/graphviz/common_record_interface.png)

**Source:** [common_record_interface.dot](../assets/graphviz/common_record_interface.dot)

Read each column from the top: the axi4-plane, one kind of storage-plane,
the scheduler plane. The label on each edge lists the signal groups that go
down and the groups that come back. The write data drain to the DFI plane
and the read data from the DFI plane are in Figure 3.1 and are not repeated.

### The record interface: axi4-plane to storage-plane

The record interface is declared once, on the axi4-plane
(`mc_axi4_plane.sv:131-165`), and both storage-planes have the mirror ports
(`mc_store_cam.sv:111-139`, `mc_store_bank_fifo.sv:74-102`). A record is the
part of one AW or one AR that falls in one page chunk: one bank, one row, 1
to 256 DRAM bursts (`mc_rec_pkg.sv:7-10`, `:32-35`). The record types are
described field by field in the chapter on the family package.

| Group | Signals | Direction | What it carries |
|---|---|---|---|
| Write record | `aw_rec_valid`, `aw_rec_ready`, `aw_rec` (`mc_rec_wr_t`) | axi4-plane to store | One record per page chunk of an AW, in AW order |
| Write beats | `wd_valid`, `wd_ready`, `wd_data`, `wd_strb`, `wd_last` | axi4-plane to store | The W beats as whole DRAM bursts: the axi4-plane has added the zero-strobe beats of a partial burst; `wd_last` marks the last beat of a burst (`mc_axi4_plane.sv:137-141`) |
| Write done | `wr_done_valid`, `wr_done_ready`, `wr_done_id` | store to axi4-plane | One per AW, in AW order; the axi4-plane turns it into B (`mc_axi4_plane.sv:142-144`) |
| Read record | `ar_rec_valid`, `ar_rec_ready`, `ar_rec` (`mc_rec_rd_t`), `ar_rec_mlast` | axi4-plane to store | One record per page chunk of an AR, in AR order. `ar_rec_mlast` is the aggregation CAM's member mask (`mc_axi4_plane.sv:148`); `mc_store_bank_fifo` has no such port |
| Read return entry | `rd_alloc_valid`, `rd_alloc_ready`, `rd_alloc_id`, `rd_alloc_skip`, `rd_alloc_keep`, `rd_alloc_last`, `rd_alloc_mlast`, `rd_alloc_ticket` | store to axi4-plane; the ticket comes back | One per DRAM burst: the burst's id and its beat window. With the ring it is taken at the burst's admission, in AR order, and the axi4-plane answers with the ring slot `rd_alloc_ticket`; with the FIFO it is taken at the burst's issue (`mc_axi4_plane.sv:149-158`) |
| Read issue | `rd_iss_valid`, `rd_iss_ready`, `rd_iss_ticket` | store to axi4-plane | Ring only: the ticket whose read command was issued (`mc_axi4_plane.sv:159-162`). `mc_store_cam` has no such port |
| Live records | `agg_wr_live_i`, `agg_rd_live_i` on the axi4-plane; `wr_live_o`, `rd_live_o` on `mc_store_cam` | store to axi4-plane | The records the store holds per direction, read only by the aggregation CAM (`mc_axi4_plane.sv:163-165`; `mc_store_cam.sv:137-139`). `mc_store_bank_fifo` has no such port |

: Table 3.3: The record interface, by signal group

Except in the last row, the port names in the table are the common stem;
the axi4-plane adds `_o` or `_i` and each store the opposite suffix. Three ports of the axi4-plane have a
default value so that a core can leave them open: `rd_alloc_mlast_i`,
`rd_iss_valid_i` with `rd_iss_ticket_i`, and the two live counts
(`mc_axi4_plane.sv:157`, `:160-165`).

A storage-plane never pads and never drops beats. The partial-burst padding
is in the axi4-plane for every store (`mc_axi4_plane.sv:21-24`,
`mc_store_cam.sv:28`, `mc_store_bank_fifo.sv:33`).

### The head-record interface: storage-plane to scheduler plane

The scheduler does not see a store's arrays. Each store presents, per bank
and per direction, a head record and a head2 record of type `mc_head_rec_t`:
the bank's next schedulable entry and the one behind it
(`mc_common_pkg.sv:121-134`, `:142-184`). The scheduler answers with the
slot it commits (a write) or issues (a read). Table 3.4 lists the groups;
the ports are `mc_store_cam.sv:141-209`, `mc_store_bank_fifo.sv:104-128` and
`mc_scheduler_plane.sv:395-479`.

| Group | Signals | Driven by | What it carries |
|---|---|---|---|
| Head records | `wr_head`, `wr_head2`, `rd_head`, `rd_head2` | both stores | One `mc_head_rec_t` per bank for each of the four |
| Lookup lanes | `wr_lu`, `rd_lu` | `mc_store_cam` | One more `mc_head_rec_t` per bank for each lookup kind (`MC_LU_N` kinds, today 1: the bank's oldest candidate on its open row). The scheduler's inputs default to 0 (`mc_scheduler_plane.sv:439-440`) |
| Payload by slot | `wr_sch_row`, `wr_sch_col`, `rd_sch_row`, `rd_sch_col` | both stores | Row and column of every slot; the pick core reads the winner's by slot |
| Commit and issue | `wr_commit_valid`, `wr_commit_slot`, `wr_commit_ready`, `wr_commit_ready_now`; `rd_issue_valid`, `rd_issue_slot`, `rd_issue_ready` | the scheduler; ready from the store | One write burst committed or one read burst issued, by slot |
| Open-row image | `bank_row_active`, `bank_open_row` | the scheduler | The registered row state of each bank; the store forms the record's `hit` from it |
| Pick candidate | `wr_commit_cand`, `rd_issue_cand`, `cand_bank`, `cand_second` | the scheduler | The pick's column candidate a cycle ahead. `mc_store_bank_fifo` reads all four (`mc_store_bank_fifo.sv:115-118`); `mc_store_cam` reads the bank as `iss_bank_i` (`mc_store_cam.sv:195-198`) |
| Lock facts and ids | `rd_slot_x`, `wr_slot_x`, `rd_push_id`, `wr_push_id`, `ins_hold` | `mc_store_cam` | Per-slot facts for the record lock (`MC_HX_*`), the id each CAM is offered, and a per-bank hold at the record insert (`mc_store_cam.sv:162-167`, `:192-194`) |
| Streak block | `wr_sch_blk`, `rd_sch_blk`, `sch_blk_act`, `sch_blk_chg`, `sch_blk_chg_rd_bank`, `sch_blk_chg_wr_bank`, `rd_opening` | the scheduler, to `mc_store_cam` | The scheduler's fairness block per slot, applied by the store's exact head records (`mc_store_cam.sv:182-191`) |
| Per-entry vectors | `wr_sch_valid`, `wr_sch_pend`, `wr_sch_bank`, `wr_sch_older`, `wr_sch_age_exceed`, `wr_sch_old`, `wr_sch_qos` and the read set | `mc_store_cam` | The CAMs' per-slot registered fields (`mc_store_cam.sv:145-161`). With `mc_store_bank_fifo` the cores tie the scheduler's inputs to 0 (`granite_core.sv:699-713`) |
| Age threshold | `sched_age_thresh` | the core, to both stores | The aging threshold behind `age_exceed` |

: Table 3.4: The head-record interface, by signal group

What the scheduler does with the records, and which of the per-entry vectors
BANK_PICK still reads, is in the chapter on `mc_scheduler_plane`. How each
store forms its records is in the chapters on `mc_store_cam` and
`mc_store_bank_fifo`.

## Module inventory

Table 3.5 lists the 14 modules of `common-ip/rtl/macro/`; Table 3.6 lists the
58 modules of `common-ip/rtl/fub/`. "Belongs to" is the plane that
instantiates the module, with the parameter that builds it where there is
one. "Chapter" is the chapter of this book that documents it, named by the
block in its title.

| Module | What it is | Belongs to | Chapter |
|---|---|---|---|
| `mc_axi4_plane` | The one AXI4 front end: record intakes, write padder, read return; optional narrow pack and aggregation CAM | axi4-plane (the plane itself) | `mc_axi4_plane` |
| `mc_store_cam` | The record CAM storage-plane: record registers, the two record CAMs, the head-record stages | storage-plane (the plane itself) | `mc_store_cam` |
| `mc_store_bank_fifo` | The per-bank FIFO storage-plane: two record expanders in front of `mc_bank_fifo_store` | storage-plane (the plane itself) | `mc_store_bank_fifo` |
| `mc_scheduler_plane` | The pick core with the bank and global timers, page policy, refresh request, streak cap and the command release line | scheduler plane (the plane itself) | `mc_scheduler_plane` |
| `mc_init_plane` | DDR2 / LPDDR2 power-up sequencing and mode-register shadow; drives the PHY init handshake and the scheduler plane's external init port | init plane (the plane itself) | `mc_init_plane` |
| `mc_training_plane` | LPDDR2 ZQ and DQ calibration clients on the training shell | training plane (the plane itself) | `mc_training_plane` DDR2 / LPDDR2 |
| `mc_training_shell` | Fixed-priority maintenance-slot bus, one `trn_cmd` output and the calibration-data clock crossing | training plane | the training shell and DDR3 clients |
| `mc_xddr3_training_plane` | DDR3 ZQ calibration and the write-leveling interface on the training shell | training plane (the plane itself) | the training shell and DDR3 clients |
| `mc_xddr4_training_plane` | DDR4 / LPDDR4 write leveling, MPR read leveling and LPDDR4 CA / write-DQ training on the training shell | training plane (the plane itself) | the training shell and DDR3 clients (DDR4 chapters pending) |
| `mc_ras_plane` | Skeleton transform pair on the write-data and read-return seams; straight wiring at `HAS_ECC` 0 | RAS plane (the plane itself) | `mc_ras_plane` |
| `mc_dfi_2p1_plane` | DFI 2.1: clock crossing, command path, write serializer, read aligner | DFI plane (the plane itself) | `mc_dfi_2p1_plane` |
| `mc_dfi_3p1_plane` | DFI 3.1: the same pipeline with the DDR3 command path | DFI plane (the plane itself) | `mc_dfi_3p1_plane` |
| `mc_dfi_4p0_plane` | DFI 4.0: the same pipeline with the bank-group command word | DFI plane (the plane itself) | `mc_dfi_4p0_plane` |
| `mc_ocelus_plane` | Two AXI monitors on the host port, `mc_monlite`, a packet arbiter and the AXI-Lite packet writer | Ocelus plane (the plane itself) | `mc_ocelus_plane` |

: Table 3.5: The modules of common-ip/rtl/macro

| Module | What it is | Belongs to | Chapter |
|---|---|---|---|
| `mc_addr_mapper` | Flat AXI address to rank, bank group, bank, row, column, placed by the runtime `bank_lsb` | axi4-plane (in both record intakes) | `mc_axi4_plane` |
| `mc_age_perf_counters` | Pool-age and queue-depth counters of the per-bank FIFO store, snapped with `mc_perf_counters` | performance counters (in the granite and gabbro cores) | `mc_perf_counters` |
| `mc_agg_cam` | The aggregation CAM's slot core, wrapped by `mc_agg_wr` and `mc_agg_rd` | axi4-plane (`AGG_DEPTH` > 0) | none: see Table 3.7 |
| `mc_agg_rd` | Read side of the aggregation CAM: gathers consecutive same-id sub-burst ARs into one AR with a member mask | axi4-plane (`AGG_DEPTH` > 0) | `mc_axi4_plane` |
| `mc_agg_wr` | Write side of the aggregation CAM: gathers consecutive same-id sub-burst writes into one AW and one W burst | axi4-plane (`AGG_DEPTH` > 0) | `mc_axi4_plane` |
| `mc_axi4_narrow_pack` | Rewrites a narrow INCR burst as full-width beats at the host edge | axi4-plane (`NARROW_EN` 1) | `mc_axi4_plane` |
| `mc_bank_fifo_store` | The bank queues, the pool age, the write-data memory and the head records of the per-bank FIFO store | storage-plane (in `mc_store_bank_fifo`) | `mc_store_bank_fifo` |
| `mc_bank_head_records` | Forms and registers the per-bank head, head2 and lookup-lane records from a CAM's per-entry vectors and events | storage-plane (twice in `mc_store_cam`) | `mc_store_cam` |
| `mc_bank_queue` | One bank queue: a three-entry flop front and a small reset-free memory behind it | storage-plane (in `mc_bank_fifo_store`, `HAS_AGE` 0) | `mc_store_bank_fifo` |
| `mc_bank_timer` | One bank's JEDEC countdown timers and row-open register | scheduler plane (in `mc_bank_timers`) | `mc_scheduler_plane` |
| `mc_bank_timers` | One `mc_bank_timer` per rank and bank; fans the command events out | scheduler plane | `mc_scheduler_plane` |
| `mc_cmd_arb_bank` | BANK_PICK: the pick core every controller builds; one DRAM command per cycle from the head records | scheduler plane | `mc_scheduler_plane` |
| `mc_cmd_arb_frfcfs` | The per-entry pick core (`SCHED_CORE` 0); no controller selects it | scheduler plane (not built) | `mc_scheduler_plane` |
| `mc_cmd_history_checker` | Simulation scoreboard of per-bank JEDEC command sequencing | scheduler plane; DFI 2.1 and 3.1 command paths | `mc_scheduler_plane` |
| `mc_cmd_release` | The command FIFO between the pick and the DFI plane, with the `CMD_DELAY` release and the fast read release | scheduler plane | `mc_scheduler_plane` |
| `mc_dfi_3p1_cmd_path` | DFI 3.1 command path: pops the command stream and drives the multi-phase DFI bus through the DDR3 formatter | DFI plane (in `mc_dfi_3p1_plane`) | `mc_dfi_3p1_plane` |
| `mc_dfi_4p0_cmd_path` | DFI 4.0 command path: presents each command for one cycle and registers the DFI 4.0 pin vector | DFI plane (in `mc_dfi_4p0_plane`) | `mc_dfi_4p0_plane` |
| `mc_dfi_cdc` | The one controller-to-PHY clock crossing, through asynchronous FIFOs | DFI plane (all three) | `mc_dfi_2p1_plane` |
| `mc_dfi_cmd_path` | DFI 2.1 command path: pops the command stream and drives the multi-phase DFI bus through the DDR2 / LPDDR2 formatter | DFI plane (in `mc_dfi_2p1_plane`) | `mc_dfi_2p1_plane` |
| `mc_dfi_rd_aligner` | Drives `dfi_rddata_en` for each read and captures the returned DFI words | DFI plane (all three) | `mc_dfi_2p1_plane` |
| `mc_dfi_wr_serializer` | Streams one DFI word per cycle onto `dfi_wrdata` after `t_phy_wrlat` | DFI plane (all three) | `mc_dfi_2p1_plane` |
| `mc_global_timers` | Rank and bus windows: tFAW, tRRD, tWTR, tRTW, tCCD and the DDR4 long / short pairs | scheduler plane | `mc_scheduler_plane` |
| `mc_lpddr2_dq_cal` | One-shot LPDDR2 DQ calibration sequencer: MRR of MR32 and MR40 and capture | training plane (in `mc_training_plane`) | `mc_training_plane` DDR2 / LPDDR2 |
| `mc_lpddr2_zq_ctrl` | Periodic LPDDR2 ZQ calibration requests and the quiet window after the grant | training plane (in `mc_training_plane`) | `mc_training_plane` DDR2 / LPDDR2 |
| `mc_monlite` | Drop-and-count observer of the controller's internal events; one packet per event | Ocelus plane | `mc_ocelus_plane` |
| `mc_page_policy` | The auto-precharge decision per bank and the idle-timeout precharge request | scheduler plane (`HAS_PAGE_POLICY` 1) | `mc_scheduler_plane` |
| `mc_perf_counters` | Command, row-outcome, stall, queue-occupancy and read-latency counters with snapped shadows | performance counters (in the granite, gabbro and pumice cores) | `mc_perf_counters` |
| `mc_rd_return_ring` | The read return ring: a ticket per DRAM burst in AR order, filled in issue order, drained in AR order | axi4-plane (`RD_RETURN_RING` 1) | `mc_axi4_plane` |
| `mc_rd_return_ring_id` | The ring's per-id release core (`PER_ID` 1); the axi4-plane sets `PER_ID` 0 | none: not built | none: see Table 3.7 |
| `mc_rec_page_split` | The page-split arithmetic: the record that starts at a given beat of an INCR transfer | axi4-plane (in both record intakes) | `mc_axi4_plane` |
| `mc_rec_rd_cam` | The read record CAM with the same-id issue gate | storage-plane (in `mc_store_cam`) | `mc_store_cam` |
| `mc_rec_rd_intake` | The read intake: one record per page chunk of an AR, and the R framing | axi4-plane | `mc_axi4_plane` |
| `mc_rec_rd_return` | The issue-order read return FIFO | axi4-plane (`RD_RETURN_RING` 0) | `mc_axi4_plane` |
| `mc_rec_wr_cam` | The write record CAM with the write-data pool and the B release queue | storage-plane (in `mc_store_cam`) | `mc_store_cam` |
| `mc_rec_wr_intake` | The write intake: one record per page chunk of an AW, the W beats, one B per AW | axi4-plane | `mc_axi4_plane` |
| `mc_rec_wr_pad` | The write padder: zero-strobe beats that complete a partial DRAM burst | axi4-plane | `mc_axi4_plane` |
| `mc_row_hit_track` | A row-hit bit held per store slot for the per-entry pick core | scheduler plane (not built: `ROW_HIT_HELD` acts only off BANK_PICK) | `mc_scheduler_plane` |
| `mc_row_lane` | The `DUAL_ISSUE` row lane: a demand ACT or PRE to another bank beside a column | scheduler plane (in the pick core) | `mc_scheduler_plane` |
| `mc_sched_blk_mask` | Applies the streak block to the head records and lookup lanes the pick core reads | scheduler plane (`HAS_STREAK_CAP` 1) | `mc_scheduler_plane` |
| `mc_xddr2_cmd_formatter` | Abstract command to DDR2 pins or the LPDDR2 CA bus, per DFI phase | DFI plane (in `mc_dfi_cmd_path`) | none: see Table 3.7 |
| `mc_xddr2_init_sequencer` | The JEDEC DDR2 init chain and the LPDDR2 MRW chain | init plane (in `mc_init_plane`) | `mc_init_plane` |
| `mc_xddr2_mode_register` | Per-rank DDR2 mode-register shadow with live CL, CWL and BL decode | init plane (in `mc_init_plane`) | `mc_init_plane` |
| `mc_xddr2_refresh_ctrl` | tREFI tracking and the refresh request | scheduler plane (`HAS_REFRESH_CTRL` 1: granite, pumice) | `mc_scheduler_plane` |
| `mc_xddr3_dfi_cmd_formatter` | Abstract command to DDR3 pins, per DFI phase | DFI plane (in `mc_dfi_3p1_cmd_path`) | `mc_dfi_3p1_plane` |
| `mc_xddr3_init_sequencer` | The JEDEC DDR3 init chain, with the runtime restart | init (in the gabbro and scoria cores) | `mc_init_plane` |
| `mc_xddr3_mode_register` | Per-rank DDR3 mode-register shadow with live decode | init (in the gabbro and scoria cores) | `mc_init_plane` |
| `mc_xddr3_refresh_ctrl` | tREFI accumulator with postponed refreshes and the refresh request | refresh (in the gabbro and scoria cores) | `mc_init_plane` |
| `mc_xddr3_wrlvl_ifc` | The DDR3 write-leveling interface (not the search) | training plane (in `mc_xddr3_training_plane`) | the training shell and DDR3 clients |
| `mc_xddr3_zq_ctrl` | Periodic DDR3 ZQCS requests | training plane (in `mc_xddr3_training_plane`) | the training shell and DDR3 clients |

| `mc_xddr4_ca_train_ifc` | LPDDR4 CA / write-DQ training interface; drops `cmd_req_o` on a handshake timeout (BUG-033) | training plane (in `mc_xddr4_training_plane`) | none yet |
| `mc_xddr4_dfi_cmd_formatter` | Abstract command to the DFI 4.0 DDR4 pin vector: ACT_n, row bits A16 to A14 on RAS_n / CAS_n / WE_n for an ACT, CA parity; idle is DESELECT (BUG-024, BUG-025) | DFI plane (in `mc_dfi_4p0_cmd_path`) | `mc_dfi_4p0_plane` |
| `mc_xddr4_init_sequencer` | The JEDEC DDR4 init chain (RESET#, CKE, MR3 to MR0, ZQCL), with the runtime restart | init (in the andesite wrapper and the diorite core) | none yet |
| `mc_xddr4_mode_register` | DDR4 MR0 to MR6 image store with live decode | init (in the andesite wrapper and the diorite core) | none yet |
| `mc_xddr4_rdlvl_ifc` | DDR4 MPR read-leveling interface | training plane (in `mc_xddr4_training_plane`) | none yet |
| `mc_xddr4_refresh_ctrl` | tREFI accumulator and refresh request with fine-granularity refresh | refresh (in the andesite wrapper and the diorite core) | none yet |
| `mc_xddr4_wrlvl_ifc` | The DDR4 write-leveling interface | training plane (in `mc_xddr4_training_plane`) | none yet |
| `mc_xddr4_zq_ctrl` | Periodic ZQCS requests (the init ZQCL is the init sequencer's); LPDDR4 through `mc_xddr4_zq_mpc_lpddr4` | refresh / ZQ (in the andesite wrapper and the diorite core) | none yet |
| `mc_xddr4_zq_mpc_lpddr4` | LPDDR4 multi-purpose-command ZQ calibration sequencer | `mc_xddr4_zq_ctrl` | none yet |

: Table 3.6: The modules of common-ip/rtl/fub

### Not yet documented

Seven modules under `common-ip/rtl/fub/` are named by no chapter of this
book at the time of writing (2026-12-28).

| Module | Where it is instantiated | Why no chapter has it |
|---|---|---|
| `mc_agg_cam` | `mc_agg_wr.sv:189`, `mc_agg_rd.sv:143` | The chapter on `mc_axi4_plane` describes the aggregation CAM through its two wrappers and does not name the slot core. No controller builds it by default (`AGG_DEPTH` 0, Table 3.1) |
| `mc_xddr2_cmd_formatter` | `mc_dfi_cmd_path.sv:294`, `:352` | The chapter on `mc_dfi_2p1_plane` describes the command path and does not name the formatter. granite and pumice build it |
| `mc_rd_return_ring_id` | `mc_rd_return_ring.sv:444`, under `PER_ID` | The axi4-plane sets `PER_ID` 0 (`mc_axi4_plane.sv:623`), so no controller builds it |

: Table 3.7: Modules outside the archive that no chapter documents

## What is archived

A module under an `archive/` directory is built by no controller. The
filelists of the archived modules are in `common-ip/rtl/filelists/archive/`.

| Archived module | Where | What it was |
|---|---|---|
| `mc_axi4_plane` (the per-burst plane) | `common-ip/rtl/macro/archive/mc_axi4_plane.sv` | The AXI4 front end that chopped a burst into one sub-command per DRAM burst |
| `mc_axi4_rec_plane` | `common-ip/rtl/macro/archive/mc_axi4_rec_plane.sv` | The record intakes and the record CAM store in one module |
| `mc_storage_plane` | `common-ip/rtl/macro/archive/mc_storage_plane.sv` | The pooled CAM store: one CAM entry per DRAM burst |
| `mc_wr_data_cam`, `mc_rd_cmd_cam` | `common-ip/rtl/fub/archive/` | The two pooled CAMs of `mc_storage_plane` |
| `mc_xddr2_entry_store` | `common-ip/rtl/fub/archive/` | The in-order entry store (the cores' `STORE_BACKEND` 0) |
| `mc_dir_fifo_store` | `common-ip/rtl/fub/archive/` | A store with one FIFO per direction |
| `mc_tagq_fifo_store` | `common-ip/rtl/fub/archive/` | A store with tag-bound queues |
| `mc_rd_return_fifo` | `common-ip/rtl/fub/archive/` | A read return FIFO with the ring's ports |
| `mc_rd_intake`, `mc_wr_intake`, `mc_wr_splitter`, `mc_axi_burst_chopper` | `common-ip/rtl/fub/archive/` | The per-burst plane's intakes, its write splitter and its burst chopper (archived 2026-12-28) |

: Table 3.8: Archived modules

The archive dates from 2026-12-27, when the Micro Architect ruled that there
is one axi4-plane for every controller and two approved storage-planes
(memory-controllers MC-062), and scoria and andesite were moved from the
pooled CAM store to `mc_store_cam` (memory-controllers MC-060).

## The chapters of this book

- Overview (this chapter).
- The family package, `mc_common_pkg`, with `mc_rec_pkg`.
- `mc_axi4_plane`.
- `mc_store_cam`.
- `mc_store_bank_fifo`.
- `mc_scheduler_plane`.
- `mc_init_plane`.
- `mc_xddr4_*`: DDR4 init, mode register, refresh and ZQ.
- `mc_training_plane` for DDR2 and LPDDR2.
- The training shell and the DDR3 clients.
- `mc_ras_plane`.
- `mc_dfi_2p1_plane`.
- `mc_dfi_3p1_plane`.
- `mc_dfi_4p0_plane`.
- `mc_perf_counters`.
- `mc_ocelus_plane`.

The list is in book order.

## Open questions and stale comments

1. **Four modules outside the archive are built by no controller.** Three
   sit behind a parameter value that no core passes: `mc_rd_return_ring_id`
   (`PER_ID` 0, `mc_axi4_plane.sv:623`), `mc_cmd_arb_frfcfs` (`SCHED_CORE` 0,
   Table 3.2) and `mc_row_hit_track` (built only off BANK_PICK,
   `mc_scheduler_plane.sv:622-625`). The fourth is `mc_ras_plane`, which no
   core instantiates. Whether the per-entry pick core stays selectable in
   the plane is a question for the Micro Architect. The per-burst plane's
   four blocks were archived on 2026-12-28.
2. **The tests of the archived per-burst blocks and of the per-entry pick
   core are stale.** The scoria and andesite fub suites still run them
   against the archive and fail: 3 cells on scoria, 15 on andesite
   (2026-12-28), on test benches last changed 2026-10-09.
3. **`mc_axi4_narrow_pack.sv:9` describes the controller below it as
   stepped by `mc_axi_burst_chopper`.** The single axi4-plane has no
   chopper; the comment describes the archived plane.
4. **`mc_scheduler_plane.sv:8-14` describes the plane's default children as
   matching "the pumice reference wiring".** pumice builds the plane with
   `HAS_INIT_SEQUENCER` 0 and `HAS_MODE_REGISTER` 0 (`pumice_core.sv:1088-1089`)
   and takes init from `mc_init_plane`, so the plane's defaults (both 1,
   `mc_scheduler_plane.sv:126-127`) match no controller.
5. **The `mc_xddr4_*` blocks have no chapter of this book yet.** They
   moved from andesite's tree to common-ip on 2026-12-29 and are used by
   andesite and diorite (Tables 3.1 and 3.6). The shared chapter for init, mode
   register, refresh and ZQ is `docs/shared_mas/ch_xddr4_init_refresh/`; the
   one for the training plane (`ch_xddr4_training_plane`) was not yet
   written when this was checked, and this book's index links only what
   exists.
