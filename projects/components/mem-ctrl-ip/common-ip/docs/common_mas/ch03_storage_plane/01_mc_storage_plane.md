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

# `mc_storage_plane` — Storage Plane and Entry-Pool FUBs

**Files:** `macro/mc_storage_plane.sv`, `fub/mc_wr_data_cam.sv`, `fub/mc_rd_cmd_cam.sv`, `fub/mc_bank_head_records.sv`, `fub/mc_bank_fifo_store.sv`, `fub/mc_bank_queue.sv`, `fub/mc_xddr2_entry_store.sv`, `fub/mc_addr_mapper.sv`

The storage plane holds the family’s schedulable-entry pools: the write-data CAM (write buffer + snarf source) and the read-command CAM (read scheduling window). It presents the scheduler-facing per-entry image and the registered per-bank head records (`mc_bank_head_records`), and accepts the read-snoop probe from the upstream AXI4 plane. With `HEAD_EXACT`, `CAM_LOOKUP` and `BANK_CNT` the pooled CAM store becomes the head-record CAM store (section "`mc_bank_head_records`" below), the store BANK_PICK runs on in scoria's `HEAD_REC_STORE` configuration (scoria_core default 1, exact records when the store is pooled and age-ordered: `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:132`, `:518`). Within the eight-plane family stack it is the N=8 full provider of the descriptor seam; the stack architecture is documented in [common_has](../../common_has/common_has_index.md).

## Which product builds which store

The storage plane is one of four stores in the family. Each presents the same plane contract to the scheduler (per-bank head records, chapter 1), so the scheduler plane does not change with the store.

| Store | Blocks | Built by |
|---|---|---|
| Record store | `mc_axi4_rec_plane` (chapter 12): record CAMs, `mc_bank_head_records` with `RECORD` | pumice since memory-controllers MC-043 (2026-12-12); granite built it from MC-045 (2026-12-15) until the Micro Architect reverted it on 2026-12-18 |
| Per-bank FIFO store | `mc_bank_fifo_store` (its own head registers; queues `mc_bank_queue` or `gaxi_age_fifo_sync`) beside `mc_axi4_plane` | granite and gabbro, `STORE_BACKEND = 1` (the default of both); gabbro stays on it (2026-12-20, MC-046 not taken) |
| Entry store | `mc_xddr2_entry_store` + two `mc_bank_head_records` beside `mc_axi4_plane` | granite and gabbro, `STORE_BACKEND = 0` (the A/B build) |
| Pooled CAM store / head-record CAM store / per-bank CAM store | `mc_storage_plane` (`mc_wr_data_cam`, `mc_rd_cmd_cam`, two `mc_bank_head_records`) | scoria, andesite |

: Storage backends by product (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:599-861`, `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:697-960`, `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:757`, `research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:561`)

granite and gabbro instantiate their store directly in the core, not through `mc_storage_plane`; pumice builds neither `mc_storage_plane` nor `mc_axi4_plane`.

### Figure 3.1: `mc_storage_plane` internal block diagram

![mc_storage_plane internal block diagram](../assets/graphviz/02_mc_storage_plane.png)

## `mc_storage_plane` parameters

| Parameter | Default | Description |
|---|---|---|
| `AXI_ID_WIDTH` | 8 | AXI ID width (`IW`) |
| `AXI_DATA_WIDTH` | 64 | AXI data width (`DW`) |
| `NUM_RANKS` | 1 | Rank count |
| `NUM_BANKS` | 8 | Bank count (`BKW = $clog2`) |
| `ROW_WIDTH` | 14 | Row field width |
| `COL_WIDTH` | 10 | Column field width |
| `AXI_BEATS_PER_BURST` | 4 | Beats per AXI burst |
| `NUM_ENTRIES` | 8 | CAM / scheduling-window depth (`PTRW = $clog2`) |
| `N_SRAM_SLOTS` | `NUM_ENTRIES` | Write-data SRAM slots |
| `N_SCHED_LU` | 4 | Parallel scheduler lookup ports |
| `AGE_WIDTH` | 16 | Free-running age width |
| `RD_RET_DEPTH` | 32 | Return-ring depth / ticket space; power of 2 |
| `WR_MERGE_EN` | 0 | `mc_wr_data_cam` `MERGE_EN`: write combining (pumice TASK-060) |
| `RD_MERGE_EN` | 0 | `mc_rd_cmd_cam` `MERGE_EN`: read combining through the return ring (pumice TASK-060) |
| `WR_B_AW_ORDER` | 0 | `mc_wr_data_cam` `B_AW_ORDER`: write Bs released in AW order (pumice BUG-034); 0 = commit order |
| `HEAD_HIT_FIRST` | 0 | `mc_bank_head_records` `HIT_FIRST`: per-bank head = oldest row hit (memory-controllers MC-034); 0 = oldest |
| `BANK_CAM_DEPTH` | 0 | Per-bank CAM store: both CAMs split into `NUM_BANKS` groups of this many slots (`NUM_ENTRIES` must equal `NUM_BANKS * BANK_CAM_DEPTH`); 0 = the pooled CAM store |
| `HEAD_EXACT` | 0 | `mc_bank_head_records` `HEAD_EXACT`: exact (lag-free) per-bank records built from the CAMs' next-edge events (`mc_store_ev_t`); pooled CAM store and `HEAD_HIT_FIRST = 0` only (pumice TASK-063, from scoria TASK-013) |
| `CAM_LOOKUP` | `'0` | `mc_bank_head_records` `CAM_LOOKUP`: bit mask over the CAM lookup kinds `MC_LU_*` to build, out on `wr_lu_o` / `rd_lu_o`; works on either CAM store (exact with `HEAD_EXACT`, one cycle lagged otherwise) |
| `BANK_CNT` | 0 | `mc_bank_head_records` `BANK_CNT`: per-bank allocated-entry counts on `wr_bank_cnt_o` / `rd_bank_cnt_o` |
| `IW` | `AXI_ID_WIDTH` | Derived alias |
| `DW` | `AXI_DATA_WIDTH` | Derived alias |
| `SW` | `AXI_DATA_WIDTH/8` | Derived strobe width |
| `BKW` | `$clog2(NUM_BANKS)` | Derived bank-index width |
| `PTRW` | `$clog2(NUM_ENTRIES)` | Derived pointer width |
| `RKW` | `(NUM_RANKS>1) ? ... : 1` | Derived rank-index width |
| `CNTW` | `$clog2(NUM_ENTRIES+1)` | Derived bank-count width |

: mc_storage_plane parameters

*Parameter block:* `macro/mc_storage_plane.sv:22-69`. With all three head-record parameters at their defaults the CAM stores are bit-identical to the builds before pumice TASK-063.

## `mc_storage_plane` ports

| Group | Signals | Direction | Width | Description |
|---|---|---|---|---|
| Clock/reset | `aclk`, `aresetn` | input | 1, 1 | Clock, active-low reset |
| WR intake cmd | `aw_push_valid_i`, `aw_push_ready_o` | in / out | 1, 1 | AW push handshake |
| WR intake cmd | `aw_push_bank_i`, `aw_push_row_i`, `aw_push_col_i`, `aw_push_id_i`, `aw_push_qos_i`, `aw_push_agg_i`, `aw_push_last_i` | input | `BKW`, `ROW_WIDTH`, `COL_WIDTH`, `IW`, 4, 1, 1 | Decoded key, ID, QoS, aggregate, last |
| WR intake data | `wd_valid_i`, `wd_ready_o`, `wd_data_i`, `wd_strb_i`, `wd_last_i` | in / out / in / in / in | 1, 1, `DW`, `SW`, 1 | W-data handshake, data, strobes, last |
| WR done | `wr_done_valid_o`, `wr_done_ready_i`, `wr_done_id_o` | out / in / out | 1, 1, `IW` | Commit-done B response; ready is the write intake's B FIFO room |
| Merge stats | `stat_merge_o`, `stat_rd_merge_o` | output | 32, 32 | Write and read merges performed (free-running) |
| RD snarf probe | `snarf_probe_valid_i`, `snarf_probe_bank_i`, `snarf_probe_row_i`, `snarf_probe_col_i`, `snarf_probe_id_i`, `snarf_probe_len_i`, `snarf_hit_o`, `snarf_accept_i` | in / in / in / in / in / in / out / in | 1, `BKW`, `ROW_WIDTH`, `COL_WIDTH`, `IW`, 8, 1, 1 | Read probe key/id/len, hit, accept |
| RD snarf stream | `snarf_rd_valid_o`, `snarf_rd_ready_i`, `snarf_rd_data_o`, `snarf_rd_last_o` | out / in / out / out | 1, 1, `DW`, 1 | Forwarded write-data stream |
| RD intake cmd | `ar_push_valid_i`, `ar_push_ready_o`, `ar_push_bank_i`, `ar_push_row_i`, `ar_push_col_i`, `ar_push_id_i`, `ar_push_qos_i` | in / out / in / in / in / in / in | 1, 1, `BKW`, `ROW_WIDTH`, `COL_WIDTH`, `IW`, 4 | AR push key/id/QoS |
| Return ring | `rt_alloc_ready_i`, `rt_alloc_ticket_i`, `rd_iss_ready_i`, `rd_iss_valid_o`, `rd_iss_ticket_o`, `rd_cam_ins_ready_o` | in / in / in / out / out / out | 1, `$clog2(RD_RET_DEPTH)`, 1, 1, `$clog2(RD_RET_DEPTH)`, 1 | Ticket allocation, issue notify, CAM ready |
| Return ring | `rd_ins_merge_o`, `rd_ins_merge_ticket_o` | output | 1, `$clog2(RD_RET_DEPTH)` | Read combining: the insert shadows this older ticket |
| Scheduler ctrl | `sched_age_thresh_i` | input | 8 | Age threshold / 16 (0 = off) |
| Scheduler ctrl | `wr_commit_valid_i`, `wr_commit_ready_o`, `wr_commit_ready_now_o`, `wr_commit_slot_i` | in / out / out / in | 1, 1, 1, `PTRW` | Write commit; `ready_now` is the accept condition from registers only |
| Scheduler ctrl | `rd_issue_valid_i`, `rd_issue_ready_o`, `rd_issue_slot_i` | in / out / in | 1, 1, `PTRW` | Read issue |
| WR sched vectors | `wr_sch_valid_o`, `wr_sch_bank_o`, `wr_sch_row_o`, `wr_sch_col_o`, `wr_sch_older_o`, `wr_sch_pend_o`, `wr_sch_age_exceed_o`, `wr_sch_qos_o`, `wr_sch_head_rel_o` | output | `NUM_ENTRIES`, `NUM_ENTRIES*BKW`, `NUM_ENTRIES*ROW_WIDTH`, `NUM_ENTRIES*COL_WIDTH`, `NUM_ENTRIES*NUM_ENTRIES`, `NUM_ENTRIES`, `NUM_ENTRIES`, `NUM_ENTRIES*4`, 16 | Per-entry WR scheduling image; `pend` = allocated, data not landed |
| RD sched vectors | `rd_sch_valid_o`, `rd_sch_bank_o`, `rd_sch_row_o`, `rd_sch_col_o`, `rd_sch_older_o`, `rd_sch_age_exceed_o`, `rd_sch_qos_o`, `rd_sch_head_rel_o` | output | (same as WR, no `pend`) | Per-entry RD scheduling image |
| WR commit data | `wr_cm_rd_valid_o`, `wr_cm_rd_ready_i`, `wr_cm_rd_data_o`, `wr_cm_rd_strb_o`, `wr_cm_rd_last_o` | out / in / out / out / out | 1, 1, `DW`, `SW`, 1 | Commit data stream |
| Head records | `bank_row_active_i`, `bank_open_row_i` | input | `NUM_BANKS`, `NUM_BANKS*ROW_WIDTH` | Scheduler's registered row image, for the records' hit flag |
| Head records | `wr_head_o`, `wr_head2_o`, `rd_head_o`, `rd_head2_o` | output | `mc_head_rec_t [NUM_BANKS]` each | Registered per-bank head and second records (chapter 1) |
| CAM lookups | `wr_lu_o`, `rd_lu_o` | output | `mc_head_rec_t [MC_LU_N][NUM_BANKS]` each | `CAM_LOOKUP` lanes, one registered record per bank per lookup kind; `'0` for an unbuilt kind |
| Bank counts | `wr_bank_cnt_o`, `rd_bank_cnt_o` | output | `[NUM_BANKS][CNTW]` each | `BANK_CNT`: allocated entries per bank, 0..`NUM_ENTRIES`; `'0` otherwise |
| Streak block | `wr_sch_blk_i`, `rd_sch_blk_i`, `sch_blk_act_i`, `sch_blk_chg_i` | input | `NUM_ENTRIES`, `NUM_ENTRIES`, 1, 1 | `HEAD_EXACT`: the scheduler plane's MC-037 streak block (registered), applied inside the records; tie 0 otherwise |
| Status | `busy_o` | output | 1 | Plane busy |

: mc_storage_plane ports

*Port block:* `macro/mc_storage_plane.sv:70-219`.

## Internal wiring

`mc_storage_plane` instantiates `mc_wr_data_cam` at `macro/mc_storage_plane.sv:228` and `mc_rd_cmd_cam` at `macro/mc_storage_plane.sv:321`, plus one `mc_bank_head_records` per direction that derives the registered per-bank head records (and, when built, the lookup lanes and bank counts) from each CAM's vectors, age matrix and next-edge events `ev_o` (`macro/mc_storage_plane.sv:381-439`). The legacy `oldest_*` and `sched_lu_*` ports on both CAMs are tied off and pruned by synthesis (`macro/mc_storage_plane.sv:246-262` and `macro/mc_storage_plane.sv:320-334`). A read is admitted only when both the CAM and the return ring have room: `assign ar_push_ready_o = rd_cam_ins_ready_o && rt_alloc_ready_i;` (`macro/mc_storage_plane.sv:318`). The return ring hands out a ticket at insert (`macro/mc_storage_plane.sv:119-120`) that the CAM stores and forwards on issue (`macro/mc_storage_plane.sv:316`, `macro/mc_storage_plane.sv:347-349`).

## `mc_wr_data_cam` — write-data CAM / write buffer

| Parameter | Default | Description |
|---|---|---|
| `NUM_ENTRIES` | 8 | CAM depth (`PTRW`) |
| `N_SCHED_LU` | 4 | Parallel scheduler lookups |
| `NUM_BANKS` | 8 | Bank count (`BKW`) |
| `ROW_WIDTH` | 14 | Row width |
| `COL_WIDTH` | 10 | Column width |
| `AXI_ID_WIDTH` | 8 | AXI ID width (`IW`) |
| `AXI_DATA_WIDTH` | 64 | Data width (`DW`) |
| `AXI_BEATS_PER_BURST` | 4 | Beats per burst |
| `AGE_WIDTH` | 16 | Age-counter width |
| `N_SRAM_SLOTS` | `NUM_ENTRIES` | SRAM data slots |
| `WR_DRAIN_AHEAD` | 2 | Bursts allowed in drain queue |
| `MERGE_EN` | 0 | Write combining: a same-key, same-id write merges into a live unscheduled entry and commits once with two Bs (pumice TASK-060) |
| `B_AW_ORDER` | 0 | Bs released in AW order through a release queue (pumice BUG-034); 0 = commit order |
| `BANK_CAM_DEPTH` | 0 | Per-bank CAM store group size; 0 = pooled |
| `IW` / `DW` / `SW` / `BKW` / `PTRW` / `SPTRW` / `BCW` | derived | Width aliases |

*Parameter block:* `fub/mc_wr_data_cam.sv:24-76`.

| Signals | Direction | Width | Description |
|---|---|---|---|
| `aclk`, `aresetn` | input | 1, 1 | Clock, reset |
| `ins_valid_i`, `ins_ready_o` | in / out | 1, 1 | Insert handshake |
| `ins_bank_i`, `ins_row_i`, `ins_col_i`, `ins_id_i`, `ins_qos_i`, `ins_agg_i`, `ins_last_i` | input | `BKW`, `ROW_WIDTH`, `COL_WIDTH`, `IW`, 4, 1, 1 | Command key/id/QoS/aggregate/last |
| `wd_valid_i`, `wd_ready_o`, `wd_data_i`, `wd_strb_i`, `wd_last_i` | in / out / in / in / in | 1, 1, `DW`, `SW`, 1 | Fill data handshake and beat |
| `snarf_probe_valid_i`, `snarf_probe_bank_i`, `snarf_probe_row_i`, `snarf_probe_col_i`, `snarf_probe_id_i`, `snarf_probe_len_i` | input | 1, `BKW`, `ROW_WIDTH`, `COL_WIDTH`, `IW`, 8 | Read probe |
| `snarf_hit_o`, `snarf_accept_i` | out / in | 1, 1 | Hit / accepted |
| `snarf_rd_valid_o`, `snarf_rd_ready_i`, `snarf_rd_data_o`, `snarf_rd_last_o` | out / in / out / out | 1, 1, `DW`, 1 | Snarf data stream |
| `oldest_valid_o`, `oldest_bank_o`, `oldest_row_o`, `oldest_col_o`, `oldest_id_o`, `oldest_slot_o` | output | 1, `BKW`, `ROW_WIDTH`, `COL_WIDTH`, `IW`, `PTRW` | Oldest schedulable entry |
| `sched_lu_valid_i`, `sched_lu_bank_i`, `sched_lu_row_i` | input | `N_SCHED_LU`, `N_SCHED_LU*BKW`, `N_SCHED_LU*ROW_WIDTH` | Scheduler lookup requests |
| `sched_lu_hit_o`, `sched_lu_slot_o`, `sched_lu_col_o`, `sched_lu_id_o`, `sched_lu_age_o` | output | `N_SCHED_LU`, `N_SCHED_LU*PTRW`, `N_SCHED_LU*COL_WIDTH`, `N_SCHED_LU*IW`, `N_SCHED_LU*AGE_WIDTH` | Scheduler lookup results |
| `sch_valid_o`, `sch_pend_o`, `sch_bank_o`, `sch_row_o`, `sch_col_o`, `sch_older_o`, `age_thresh_i`, `sch_age_exceed_o`, `sch_qos_o`, `sch_head_rel_o` | out / out / out / out / out / out / in / out / out / out | `NUM_ENTRIES`, `NUM_ENTRIES`, `NUM_ENTRIES*BKW`, `NUM_ENTRIES*ROW_WIDTH`, `NUM_ENTRIES*COL_WIDTH`, `NUM_ENTRIES*NUM_ENTRIES`, 8, `NUM_ENTRIES`, `NUM_ENTRIES*4`, `AGE_WIDTH` | Per-entry scheduling image; `sch_pend_o` = allocated, fill not complete |
| `commit_valid_i`, `commit_ready_o`, `commit_ready_now_o`, `commit_slot_i` | in / out / out / in | 1, 1, 1, `PTRW` | Commit handshake; `commit_ready_now_o` is the accept condition from registers only (no pop term) |
| `cm_rd_valid_o`, `cm_rd_ready_i`, `cm_rd_data_o`, `cm_rd_strb_o`, `cm_rd_last_o` | out / in / out / out / out | 1, 1, `DW`, `SW`, 1 | Commit data stream |
| `commit_done_valid_o`, `commit_done_ready_i`, `commit_done_id_o` | out / in / out | 1, 1, `IW` | B response: commit order, or AW order with `B_AW_ORDER` (the plane's `WR_B_AW_ORDER`, pumice BUG-034) |
| `stat_merge_o` | output | 32 | Write merges performed (free-running) |
| `ev_o` | output | `mc_store_ev_t` | Next-edge events for the head-record CAM store: `ins` = the last beat of a non-merge fill (the youngest schedulable entry of its bank), `pop` = commit, `rsync` = a merge's first / last beat or an out-of-age merge-fallback fill, `alloc` = AW admission or merge fallback, `free` = drain-queue pop (`fub/mc_wr_data_cam.sv:904-942`) |
| `busy_o` | output | 1 | CAM busy |

: mc_wr_data_cam ports

*Port block:* `fub/mc_wr_data_cam.sv:76-195`.

The per-entry state is `r_valid`, `r_bank`, `r_row`, `r_col`, `r_id`, `r_qos`, `r_age`, `r_ptr` (SRAM slot), `r_pv`, `r_fdone` (fill complete), `r_sched` (committed), `r_agg`, `r_last`, the merge fields `r_mgv`, `r_mgid`, `r_mgfill`, plus the age-order matrix `r_older` (`fub/mc_wr_data_cam.sv:201-235`). The burst data lives in one BRAM word per `(slot, beat)` holding the data only, written with byte enables so a merge lands its strobed bytes without a read-modify-write; the strobes live in flops beside it and are snapshotted into the skid tag at fetch (`SRW = DW`, `fub/mc_wr_data_cam.sv:258-276`). A single read port is shared by the snarf and commit streams; a 2-deep prefetch skid decouples fetch from consume (`fub/mc_wr_data_cam.sv:278-302`). Commit has priority, but snarf anti-starvation caps priority preemption at `SN_STARVE_LIMIT = 16` cycles (`fub/mc_wr_data_cam.sv:304-314`).

Read snooping against the un-coalesced write pool (the snarf path) is limited to the safe case documented in the RTL: a read may snarf a write only when (1) the write is not yet scheduled (`!r_sched`), (2) the AXI IDs match, and (3) the read burst length equals the write burst length, which reduces to `arlen == AXI_BEATS_PER_BURST - 1` because every admitted write is exactly `AXI_BEATS_PER_BURST` beats (`fub/mc_wr_data_cam.sv:524-535`). The match also requires `r_fdone`; among candidates the **youngest** match wins, computed from the age-order matrix rather than a 16-bit relative-age reduction (`fub/mc_wr_data_cam.sv:548-573`).

The scheduler lookup ports return the **oldest** `{bank, row}` match (`max rel`) among entries that are valid, fill-complete, and not yet scheduled (`fub/mc_wr_data_cam.sv:600-624`), and the per-entry scheduling vectors expose the same qualified state plus the age-order matrix (`fub/mc_wr_data_cam.sv:660-677`). The oldest-schedulable pick was replaced by the age-order matrix for timing: the RTL records that the previous 16-bit age-reduce path was the worst path in the design after the mode work, measuring 63.6 ns against a 15 ns period, 89 logic levels, 30 carry chains, and 17.8 ns of logic alone — pumice ISSUE-005 (was PUMICE-017) (`fub/mc_wr_data_cam.sv:626-641`).

Commit is rate-matched: `WR_DRAIN_AHEAD = 2` bounds how far the command stream can run ahead of the data drain. The RTL comments note that the old FIFO-room gate let the command stream run up to 16 commands (a measured 20 aclk) ahead of the data. Commit readiness is also split into a decision-time predicate (`commit_ready_o`, occupancy after this cycle's accept and pop) and the accept-time one; without the split two back-to-back writes could fire a DRAM WR whose data never drains, a measured 29373-cycle DFI hold (`fub/mc_wr_data_cam.sv:717-735`). Entry eviction happens at fetch-last so the slot frees before the DFI serialization wait (`fub/mc_wr_data_cam.sv:1124-1141`).

## `mc_rd_cmd_cam` — read-command scheduling window

| Parameter | Default | Description |
|---|---|---|
| `NUM_ENTRIES` | 8 | Scheduling-window depth (`PTRW`) |
| `N_SCHED_LU` | 4 | Parallel scheduler lookups |
| `NUM_BANKS` | 8 | Bank count (`BKW`) |
| `ROW_WIDTH` | 14 | Row width |
| `COL_WIDTH` | 10 | Column width |
| `AXI_ID_WIDTH` | 8 | AXI ID width (`IW`) |
| `AGE_WIDTH` | 16 | Age-counter width |
| `RD_RET_DEPTH` | 32 | Return-ring ticket space (`TW`) |
| `MERGE_EN` | 0 | Read combining: an insert matching a live entry's key and id takes no entry and shadows its ticket in the return ring (pumice TASK-060) |
| `BANK_CAM_DEPTH` | 0 | Per-bank CAM store group size; 0 = pooled |
| `IW` / `BKW` / `PTRW` / `TW` | derived | Width aliases |

*Parameter block:* `fub/mc_rd_cmd_cam.sv:46-74`.

| Signals | Direction | Width | Description |
|---|---|---|---|
| `aclk`, `aresetn` | input | 1, 1 | Clock, reset |
| `ins_valid_i`, `ins_ready_o` | in / out | 1, 1 | Insert handshake |
| `ins_bank_i`, `ins_row_i`, `ins_col_i`, `ins_id_i`, `ins_qos_i`, `ins_ticket_i` | input | `BKW`, `ROW_WIDTH`, `COL_WIDTH`, `IW`, 4, `TW` | Read key/id/QoS + ring ticket |
| `ins_merge_o`, `ins_merge_ticket_o` | output | 1, `TW` | Read combining: this insert shadows the matched entry's ticket (0 when `MERGE_EN=0`) |
| `sched_lu_valid_i`, `sched_lu_bank_i`, `sched_lu_row_i` | input | `N_SCHED_LU`, `N_SCHED_LU*BKW`, `N_SCHED_LU*ROW_WIDTH` | Scheduler lookup requests |
| `sched_lu_hit_o`, `sched_lu_slot_o`, `sched_lu_col_o`, `sched_lu_id_o`, `sched_lu_age_o` | output | `N_SCHED_LU`, `N_SCHED_LU*PTRW`, `N_SCHED_LU*COL_WIDTH`, `N_SCHED_LU*IW`, `N_SCHED_LU*AGE_WIDTH` | Scheduler lookup results |
| `sch_valid_o`, `sch_bank_o`, `sch_row_o`, `sch_col_o`, `sch_older_o`, `age_thresh_i`, `sch_age_exceed_o`, `sch_qos_o`, `sch_head_rel_o` | out / out / out / out / out / in / out / out / out | `NUM_ENTRIES`, `NUM_ENTRIES*BKW`, `NUM_ENTRIES*ROW_WIDTH`, `NUM_ENTRIES*COL_WIDTH`, `NUM_ENTRIES*NUM_ENTRIES`, 8, `NUM_ENTRIES`, `NUM_ENTRIES*4`, `AGE_WIDTH` | Per-entry scheduling image |
| `oldest_valid_o`, `oldest_bank_o`, `oldest_row_o`, `oldest_col_o`, `oldest_id_o`, `oldest_slot_o` | output | 1, `BKW`, `ROW_WIDTH`, `COL_WIDTH`, `IW`, `PTRW` | Oldest valid entry |
| `issue_valid_i`, `issue_ready_o`, `issue_slot_i` | in / out / in | 1, 1, `PTRW` | Issue notify |
| `iss_valid_o`, `iss_ready_i`, `iss_ticket_o` | out / in / out | 1, 1, `TW` | Issue ticket forward |
| `stat_merge_o` | output | 32 | Read merges performed (free-running) |
| `ev_o` | output | `mc_store_ev_t` | Next-edge events for the head-record CAM store: `ins` = `alloc` = the allocating insert, `pop` = `free` = issue (`fub/mc_rd_cmd_cam.sv:362-377`) |
| `busy_o` | output | 1 | CAM busy |

: mc_rd_cmd_cam ports

*Port block:* `fub/mc_rd_cmd_cam.sv:74-163`.

`mc_rd_cmd_cam` is the mirror of the write CAM on the read issue side. It stores the read key, ID, QoS, and the ring ticket (`fub/mc_rd_cmd_cam.sv:168-177`). The entry lives from insert to issue only; the return ring owns the DRAM round trip (`fub/mc_rd_cmd_cam.sv:13-18`). Until 2026-09-08 this CAM also buffered returned data, which made `NUM_ENTRIES` the in-flight read limit and capped board read bandwidth at roughly 180 MB/s by Little’s law (`fub/mc_rd_cmd_cam.sv:20-23`). Free-slot allocation takes the lowest free slot, restricted to the request's bank group when `BANK_CAM_DEPTH > 0` (`fub/mc_rd_cmd_cam.sv:197-210`). Scheduler lookups return the oldest `{bank, row}` match (`fub/mc_rd_cmd_cam.sv:270-292`), and the per-entry scheduling vectors plus age-order matrix follow the same idiom as the write CAM (`fub/mc_rd_cmd_cam.sv:294-335`). On issue the entry is freed and its ticket is forwarded to the return ring (`fub/mc_rd_cmd_cam.sv:245-250`).

## `mc_bank_head_records` — per-bank head records and the head-record CAM store

**File:** `fub/mc_bank_head_records.sv` (one instance per direction in `mc_storage_plane`).

`mc_bank_head_records` is the storage-to-scheduler contract. From a backend's per-entry vectors (`sch_valid`, `sch_pend`, `sch_bank`, `sch_row`, the insert-time age matrix `sch_older`, `sch_age_exceed`) it finds, per bank, the oldest schedulable entry (`head`) and the one behind it (`head2`), and registers both as `mc_head_rec_t` (chapter 1, section 1.3.1). The scheduler plane sees only these flops: no array view, no pointer-indexed read and no state of another plane crosses the boundary combinationally (`fub/mc_bank_head_records.sv:7-20`). The record's `hit` flag is classified here against the scheduler's registered row image, one cycle stale by contract, which keeps the row compare off the scheduler's fire cone.

When the backend is a CAM (the pooled CAM store, or the per-bank CAM store with `BANK_CAM_DEPTH > 0`), three optional parameters turn the records into the **head-record CAM store**: exact records (`HEAD_EXACT`), CAM lookup lanes (`CAM_LOOKUP`) and per-bank counts (`BANK_CNT`). The per-bank FIFO store (`mc_bank_fifo_store`, granite and gabbro) carries its own head registers and builds none of them; it `$error`s on a non-zero `CAM_LOOKUP` because it has no CAM to look up (`fub/mc_bank_fifo_store.sv:182-186`, `:307`).

### Figure 3.2: The head-record CAM store (`mc_bank_head_records` on a pooled CAM)

![The head-record CAM store: mc_bank_head_records on a pooled CAM](../assets/graphviz/09_mc_head_rec_store.png)

**Source:** [09_mc_head_rec_store.dot](../assets/graphviz/09_mc_head_rec_store.dot)

### Parameters

| Parameter | Default | Description |
|---|---|---|
| `NUM_ENTRIES` | 8 | Entries in the backend (`CNTW = $clog2(NUM_ENTRIES+1)`) |
| `NUM_BANKS` | 8 | Banks (`BKW = $clog2`) |
| `ROW_WIDTH` | 14 | Row width of the hit and same-row compares |
| `HIT_FIRST` | 0 | Rank a bank's candidates by (row hit, then age) instead of age alone; a bank holding an age-exceeded candidate ranks by age (memory-controllers MC-034). Lagged builds only |
| `BANK_CAM_DEPTH` | 0 | > 0: the per-bank CAM store; each bank ranks its own `BANK_CAM_DEPTH` slots (`NUM_ENTRIES` must equal `NUM_BANKS * BANK_CAM_DEPTH`) |
| `HEAD_EXACT` | 0 | Exact (lag-free) records from the CAM's next-edge events `ev_i`; pooled CAM store and `HIT_FIRST = 0` only (`$error` otherwise) |
| `CAM_LOOKUP` | `'0` | Bit mask over `MC_LU_*`: the lookup lanes to build on `lu_o` (exact with `HEAD_EXACT`, one cycle lagged otherwise) |
| `BANK_CNT` | 0 | Per-bank allocated-entry counts on `cnt_o` |
| `RECORD` | 0 | The backend holds records (`mc_rec_rd_cam` / `mc_rec_wr_cam`) that issue `left` bursts each and report a STEP event; `HEAD_EXACT` only (`$error` otherwise). Chapter 12, section 12.7 |
| `LEFT_W` | 9 | Width of the backend's `sch_left` field (`RECORD`) |
| `LEFT_FLAGS` | 0 | Take left > 1 / > 2 / > 3 from the CAM's flops (`sch_lgt*_i`) instead of comparing `sch_left_i` (`RECORD`; the record plane's write side sets it) |
| `ISS_FROM_BANK` | 0 | `RECORD`: derive the issuing entry from the pick core's winner bank (`iss_bank_i`) and this block's own records instead of decoding the issue slot; for a store whose issues are `mc_cmd_arb_bank` `REC_LOCK`'s |
| `ISS_OH_REG` | 0 | MC-049: decode the issuing entry from registered per-entry head / lane flags (`r_hoh`, `r_loh`) and drive it on `iss_oh_o`; needs `RECORD` and `ISS_FROM_BANK` (`$error` otherwise) |
| `GS_HIT_REG` | 0 | MC-049: the gate-soon hint's row-hit guard reads a registered hit (`r_hitd`) or the row being opened; needs `RECORD` (`$error` otherwise) |

: mc_bank_head_records parameters

*Parameter block:* `fub/mc_bank_head_records.sv:127-193`; the build checks are at `:324-350`. The column width and pointer width the module once took (`COL_WIDTH`, `PTRW`) and its `sch_col_i` port were removed in pumice TASK-063 with the record's row and column fields; nothing read them.

### Ports

| Signals | Direction | Width | Description |
|---|---|---|---|
| `clk`, `rst_n` | input | 1, 1 | Clock, active-low reset (the plane connects `aclk`, `aresetn`) |
| `sch_valid_i`, `sch_pend_i` | input | `NUM_ENTRIES` each | Schedulable; allocated but not yet schedulable (a write whose data has not landed) |
| `sch_bank_i`, `sch_row_i` | input | `NUM_ENTRIES*BKW`, `NUM_ENTRIES*ROW_WIDTH` | Per-entry bank and row |
| `sch_older_i` | input | `NUM_ENTRIES*NUM_ENTRIES` | Age matrix: bit `[j*N+i]` = entry j was inserted before entry i |
| `sch_age_exceed_i` | input | `NUM_ENTRIES` | Backend aging flag |
| `bank_row_active_i`, `bank_open_row_i` | input | `NUM_BANKS`, `NUM_BANKS*ROW_WIDTH` | Scheduler's registered row image (bank timers' flops) |
| `ev_i` | input | `mc_store_ev_t` | The CAM's next-edge events (`HEAD_EXACT`, `BANK_CNT`, and the lagged lane's pop and allocation terms) |
| `blk_i`, `blk_act_i`, `blk_chg_i` | input | `NUM_ENTRIES`, 1, 1 | `HEAD_EXACT`: the MC-037 streak block (blocked entries, batch active, mask changes at the next edge) |
| `head_o`, `head2_o` | output | `mc_head_rec_t [NUM_BANKS]` each | Registered per-bank oldest and second-oldest records |
| `lu_o` | output | `mc_head_rec_t [MC_LU_N][NUM_BANKS]` | `CAM_LOOKUP` lanes, registered; `'0` for an unbuilt kind |
| `cnt_o` | output | `[NUM_BANKS][CNTW]` | `BANK_CNT` per-bank allocated-entry counts; `'0` otherwise |
| `blk_chg_bank_i` | input | `NUM_BANKS` | MC-043 B2: the banks a block change resyncs (default all ones, the earlier all-bank behaviour) |
| `step_i`, `step_slot_i`, `sch_col_ok_i`, `sch_left_i`, `ins_left_i`, `iss_i`, `sch_drop_i`, `sch_lgt1_i`..`sch_lgt3_i` | input | per entry or scalar | `RECORD`: the STEP event, column permission, bursts left, the single late issue strobe and the entry's own pop / step / drop flags |
| `sch_colok_nx_i`, `sch_gsoon_nx_i`, `ins_gated_i`, `sch_colok_iss_i`, `sch_gsoon_iss_i`, `ins_gated_iss_i`, `sch_gp1_*`, `sch_gp2_*`, `sch_pred_oh_i`, `sch_pred2_oh_i`, `sch_opening_i` | input | per entry | `RECORD`, read side: the read CAM's post-edge gate and hints, both without and with this cycle's issue |
| `sch_bsr_pend_i`, `alloc_bsr_i`, `pins_*`, `pins1_*` | input | per entry / scalar | `RECORD`: which pending entries, allocations and waiting intake records count in `behind_same_row` (defaults count every pending entry and allocation, and no intake record) |
| `iss_bank_i` | input | `BKW` | `ISS_FROM_BANK`: the pick core's winner bank |
| `iss_oh_o` | output | `NUM_ENTRIES` | `RECORD`: the entry that issues if the core fires (one-hot); tied off at every non-record instance |

: mc_bank_head_records ports

Every input after `ev_i` has a default, so a non-record instance leaves it unconnected. *Port block:* `fub/mc_bank_head_records.sv:193-322`.

### Build forms

The module has three generate branches (`fub/mc_bank_head_records.sv:455-1214`); `HEAD_EXACT` picks the first and `BANK_CAM_DEPTH > 0` the second.

| Branch | Selected by | Records | Rank |
|---|---|---|---|
| `g_exact` | `HEAD_EXACT = 1` | post-edge state, no lag: the edge's pop and insert are applied before registering; with `RECORD` also the STEP event and the record bits (chapter 12) | per entry, from flops; the late pop enters only through a slot decode and one AND-OR |
| `g_banked` | `BANK_CAM_DEPTH > 0` | one cycle lagged | per bank over its own `BANK_CAM_DEPTH` slots (a D x D rank instead of N x N); optional `HIT_FIRST` |
| `g_flat` | otherwise | one cycle lagged | once per entry over its own bank's candidates (`ahead[i][j]`), then a one-hot select per bank; optional `HIT_FIRST` |

: mc_bank_head_records build forms

**Lagged records.** On `g_flat` and `g_banked` a record is registered from this cycle's CAM flops, so a push into an empty bank is visible the cycle after it lands and a pop is still shown the cycle after it fires. BANK_PICK's pop shadow covers the lag: the cycle after a column fires from a pair, that pair's candidate is `head2` (common MAS chapter 4). The rank is formed once per entry; the earlier form re-ranked every entry for every bank, an 8x replication of the 16 x 16 popcounts (about 5 k LUT on the Nexys A7 pumice build), with the same records bit for bit (`fub/mc_bank_head_records.sv:1146-1150`).

**Exact records (`HEAD_EXACT`).** The CAM reports what its next edge does (`ev_i`: one insert, one pop, a resync), and the records register the post-edge state (`fub/mc_bank_head_records.sv:48-72`). The rules below are for a burst-per-entry CAM; a record CAM adds the STEP event (chapter 12, section 12.7):

| Event at the edge | Records of the bank after the edge |
|---|---|
| pop of `head` | `head` takes rank 1, `head2` takes rank 2 |
| pop of `head2` | `head2` takes rank 2 |
| pop deeper in the bank | unchanged (only the count moves) |
| insert | `head` if the bank is empty after the pop, `head2` if it holds one, otherwise nothing |
| pop and insert together | the pop first, then the insert |
| `rsync` on the bank, or a streak-block change (`blk_chg_i`) | every record of the bank (for `blk_chg_i`, every bank set in `blk_chg_bank_i`, all by default) shows `vld = 0` for one cycle; the next cycle is exact again |

: HEAD_EXACT record update rules

The MC-037 streak block is applied inside the records on this branch: a blocked entry is not a candidate, an insert during a batch (`blk_act_i`) is blocked, and the scheduler plane stops masking the records itself. The pop is the scheduler's fire of this cycle, the end of the pick cone, so every term except the pop is formed from flops once per entry and the pop enters through a slot decode, one 16-wide AND-OR and the record select: `rank'(i) = rank(i) - [the popped slot is an older same-bank candidate]`. The first form, the pop inside a per-bank re-rank, was 19 logic levels and -1.13 ns at 75 MHz on the Nexys A7 (`fub/mc_bank_head_records.sv:455-470`). After two restructures the exact cone still moved between +0.002 and -0.835 ns between two builds of the same RTL, so pumice's board configuration on the pooled store ran the lagged records (`HEAD_REC_EXACT = 0`). That parameter is now unread: pumice's record store is always exact (`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:592`), and so is granite's. On `mc_storage_plane` the exact form is the scoria TASK-013 configuration.

**`behind_same_row`.** A record's `behind_same_row` is set when a younger entry of the same bank and row exists, schedulable or pending. With `CAM_LOOKUP` built, a lagged record also counts the entry the CAM allocates at this edge (`ev_i.alloc`, the AXI side, early), as the exact records always did (`w_bsr_al`). Without it a burst's last column, inserted the cycle the column ahead of it fires, read "nothing behind", took the auto-precharge and re-opened the row for one column: windows random reads split 92 rows where the per-entry arbiter split 31 (pumice TASK-063 tweak 3; `fub/mc_bank_head_records.sv:422-434`). A `CAM_LOOKUP = 0` build (gabbro's entry-store option) keeps its records bit for bit.

### CAM lookup lanes (`CAM_LOOKUP`)

Each built lookup kind is one registered per-bank record lane on `lu_o[kind]` (`fub/mc_bank_head_records.sv:1229-1239`). The one kind defined, `MC_LU_ROW_HIT`, is the bank's **oldest candidate whose row is the registered open row**, anywhere in the CAM, not only among `head` and `head2`:

- **Ranked on a held per-slot hit.** `r_lu_hit[i]` registers each live slot's open-row compare, and the lane ranks on last cycle's compare (the per-entry arbiter's held hit, MC-033 cut 1). Every branch then shows its pick only if it is still a hit against this cycle's image (`vld &= hit`), so the lane never offers a miss and a row opened last cycle reaches the lane one cycle after the head's `hit`. The direct compare, a 16 x 16 older-hit matrix and select, was the 75 MHz cone (10 levels, 80 % route, -0.29 ns on the Nexys A7) (`fub/mc_bank_head_records.sv:403-453`).
- **Exact branch.** The popped slot is excluded from the post-edge lane like any other record; an insert shows a cycle later.
- **Lagged branches.** Each bank ranks its oldest (A) and second-oldest (B) held hit from flops; when the CAM pops A's slot at this edge (`ev_i.pop`, late) the lane registers B instead (`f_lu_pick`, `fub/mc_bank_head_records.sv:436-438`). The lane registered at the edge of a lane fire is therefore already right the next cycle, and BANK_PICK re-takes it at once instead of idling the pair (pumice TASK-063 tweak 1: multigen incremental 0.825 / 0.840 -> 0.978 / 0.984 of the per-entry arbiter). Masking the whole rank with the late pop closed 75 MHz at only +0.006 ns; the A/B select is cycle-identical and left the worst path elsewhere (+0.487 ns).

The consumer re-qualifies the lane's entry at issue against the live bank timers, as it does the head's (common MAS chapter 4, "BANK_PICK: CAM lookups").

### Per-bank counts (`BANK_CNT`)

`cnt_o[b]` counts the allocated entries of bank b, 0..`NUM_ENTRIES`, from `ev_i.alloc` / `ev_i.free`: a write counts from AW admission (pending data included) to its eviction, a read from insert to issue. It is exact the cycle after each event (`fub/mc_bank_head_records.sv:1242-1262`). In pumice (on the record store, where the counts are of records) they reach the read-only debug CSRs `SCHED_BANK_CNT_RD0..3` (0x1B0-0x1BC, `research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl:1050`) and `SCHED_BANK_CNT_WR0..3` (0x1C0-0x1CC), one 8-bit lane per bank. No scheduler term reads them: the write-pressure term they could refine is off by measurement, so the direction policy's depth measure stays the head records, which works on both stores.

### Verification name: `mc_head_rec_store`

`mc_head_rec_store` is not an RTL module. It names the verification of the head-record CAM store as a unit: the macro test `common-ip/dv/tests/macro/test_mc_head_rec_store.py` on `common-ip/dv/rtl/mc_head_rec_store_tb_top.sv` (both CAMs and both record instances, the `HEAD_EXACT` records checked cycle for cycle against a per-bank re-rank), and the formal proof `formal/mc_common/mc_head_rec_store/` (prove, bmc and cover pass on the current RTL).

## `mc_bank_fifo_store` — the per-bank FIFO store (granite, gabbro)

**File:** `fub/mc_bank_fifo_store.sv`. Built by granite and gabbro with `STORE_BACKEND = 1`, the default of both (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:602-717`, `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:700-816`). Granite left it for the record store from MC-045 (2026-12-15) until the Micro Architect reverted that on 2026-12-18; his ruling for granite is that the bank queues hold the records and only the exposed head and head2 issue, never a record CAM. It pairs only with `SCHED_CORE = BANK_PICK` (granite_core and gabbro_core `$error` otherwise), because it produces head records and none of the FR-FCFS core's N-wide vectors.

It has the same ports and data path as `mc_xddr2_entry_store`: write beats in one simple-dual-port block RAM, a 2-deep prefetch skid, a drain queue in commit order, B consolidation from the carried skid tag, and read tickets forwarded at issue. The scheduler's view is not an N x N age matrix. Descriptors are slots in a pool; each (direction, bank) keeps a FIFO of slots in arrival order, and the per-bank head and second records are read off the FIFO fronts and registered at the edge. Because write data arrives in AW order, a global fill-order FIFO names the slot each W beat belongs to, and a bank FIFO head that is still filling has nothing schedulable behind it (`fub/mc_bank_fifo_store.sv:7-110`).

- **`behind_same_row` is a stored bit.** At push the incoming row is compared with the bank's tail row and the result rides the queue position; for an in-order per-bank queue that is exactly "the entry behind this one shares its row". head2's `hit` is the same stored bit: the pick core reads head2 only under its one-cycle pop shadow, when head2's row matching the open row is the same as matching head's row. The only per-cycle row compares are the two heads' hits.
- **Records carry no row or column.** The pick core looks the payload up by slot from `wr_sch_row_o` / `wr_sch_col_o` / `rd_sch_row_o` / `rd_sch_col_o`.
- **A commit or issue always names a bank queue's head** (or, under the pop shadow, the second record, which is then the head).
- **The queues.** With `HAS_AGE = 1` each queue is a `gaxi_age_fifo_sync` with a pool age column: every queue shares one rank space, so the head at age 0 is the oldest entry in the pool and its age flag is the record's `age_exceed` (CSR `SCHED_POLICY.age_thresh` non-zero enables it; its magnitude is not read). With `HAS_AGE = 0` (granite's and gabbro's setting) each queue is an `mc_bank_queue`, the FPGA form with the same handshakes and timing (below) (`fub/mc_bank_fifo_store.sv:1150-1240`).
- **Admission hold.** A push lands in a one-entry register per direction and is admitted from it a cycle later, so the intake's meta-FIFO pointer no longer runs through every bank FIFO's flags (granite TASK-003 census, -0.346 ns at 100 MHz). Pops decode by comparing the fired slot with each queue's live head.

| Parameter | Default | granite / gabbro | Meaning |
|---|---|---|---|
| `NUM_ENTRIES` | 8 | 16 | Descriptor slots per direction (the write data buffer size) |
| `BANK_FIFO_DEPTH` | 0 | 0 | Per (direction, bank) queue depth; 0 = `NUM_ENTRIES` (pool-only admission). A cap below the pool is measured, not recommended: at 4 an 8-beat burst blocked the address channel half way through and eight threads lost 23 % |
| `BANK_CAP_MIXED` | 0 | 6 | Per-bank cap applied only while the other direction holds entries; 0 = off |
| `HAS_AGE` | 1 | 0 | Pool-age oldest-first promotion; 0 folds the age column away and `SCHED_POLICY.age_thresh` is inert |
| `MERGE_EN` | 0 | 0 (`STORE_MERGE_EN`) | Same-key, same-id write and read combining (granite TASK-006); different ids never combine |
| `HEAD2_EN` | 1 | 1 | 0 = one head record per bank (head2 constant 0); costs the one-column-per-cycle single-bank stream |
| `HEAD_BYPASS` | 0 | 1 | A read entering an empty bank queue is that bank's head record in the cycle it is written |
| `AR_DIRECT` | 0 | 1 | An AR that can be placed at once goes into its bank queue in the push cycle, not through the hold |
| `POP_REG` | 0 | 0 | A commit or issue pops its bank FIFO a cycle late from a register, behind a logical view that keeps records cycle-identical |
| `CAM_LOOKUP` | `'0` | `'0` | Must be `'0`: the store is not a CAM (`$error` otherwise) |
| `WR_DATA_BUF_WORDS` | 16 | `GRANITE_WR_DATA_BUF_WORDS` / `GABBRO_WR_DATA_BUF_WORDS` (16 each) | Port compatibility with the entry store; unused |

: mc_bank_fifo_store parameters (`fub/mc_bank_fifo_store.sv:118-195`; granite values `granite_core.sv:39`, `:66-67`, `:81-82`, `:606-624`, `granite_pkg.sv`; gabbro values `gabbro_core.sv:87-107`, `gabbro_pkg.sv:59`, `:86-93`). The two products set the same values

Its ports are the entry store's (`aw_push_*`, `wd_*`, `wr_done_*`, the tied-off snarf group, `ar_push_*`, the return-ring handshake, commit / issue), plus the pick's column candidate as coordinates (`wr_commit_cand_i`, `rd_issue_cand_i`, `cand_bank_i`, `cand_second_i`, which the merge searches skip), the row image, the four head-record arrays, the slot payload arrays and the merge outputs `ar_merge_o`, `ar_merge_ticket_o`, `stat_wr_merge_o`, `stat_rd_merge_o` (`fub/mc_bank_fifo_store.sv:195-305`).

### `mc_bank_queue` — one FPGA bank queue

**File:** `fub/mc_bank_queue.sv`. One per-(direction, bank) command queue for `mc_bank_fifo_store` when `HAS_AGE = 0`. The head and the `PEEK` entries behind it live in a shift register of flops, so the three values the record build reads every cycle are register outputs; the rest sits in a small reset-free LUTRAM touched once per push and once per pop. There is no FIFO controller: the valids and the ready are flags registered from one count's next value (memory-controllers MC-011: as compares on the count they were one LUT level on every granite 100 MHz failing path). It is a drop-in for `gaxi_age_fifo_sync` with the age column off, with the same handshake and observable timing, and `formal/mc_common/mc_bank_queue` proves the two agree on every output (`fub/mc_bank_queue.sv:4-40`). Parameters: `DATA_WIDTH` (`{same-row-as-previous, slot}` in the store), `DEPTH` (>= `PEEK + 1`, not necessarily a power of two), `PEEK` (entries behind the head exposed on `pk_*`).

## `mc_xddr2_entry_store` — the N-deep in-order entry store

**File:** `fub/mc_xddr2_entry_store.sv`. Built by granite and gabbro with `STORE_BACKEND = 0` (the A/B build), together with one `mc_bank_head_records` per direction (`granite_core.sv:718-861`, `gabbro_core.sv:817-960`). It allocates read and write descriptors in FIFO order and presents the scheduler with N-wide schedulable-entry vectors plus the age-order matrix, from which the head records are formed. Read tickets are forwarded to the return ring at issue; a write descriptor is freed when its last beat has been fetched from the data SRAM. Write beats live in one simple-dual-port block RAM (one word per (slot, beat), `{strb, data}`, registered read) with a 2-deep prefetch skid, the pattern of `mc_wr_data_cam`; fill and drain never touch the same entry in one cycle because W beats arrive in AW order. It has no combiner, so granite and gabbro tie the shadow allocation and merge counters to 0 on this branch (`fub/mc_xddr2_entry_store.sv:7-60`). `NUM_ENTRIES` defaults to 1 (never zero); granite and gabbro pass their `NUM_ENTRIES`.

## `mc_addr_mapper` — flat address to DRAM tuple

| Parameter | Default | Description |
|---|---|---|
| `AXI_ADDR_WIDTH` | 32 | Flat byte-address width |
| `NUM_RANKS` | 1 | 1, 2, or 4 |
| `NUM_BANKS` | 8 | 4 or 8 |
| `ROW_WIDTH` | 14 | Row width |
| `COL_WIDTH` | 10 | Column width |
| `BYTE_OFFSET_WIDTH` | 3 | `log2(beat byte size)` |
| `BG_WIDTH` | 1 | Bank-group width (DDR4) |
| `HAS_BG` | 0 | Enable bank-group field |

*Parameter block:* `fub/mc_addr_mapper.sv:57-67`.

| Signal | Direction | Width | Description |
|---|---|---|---|
| `axi_addr_i` | input | `AXI_ADDR_WIDTH` | Flat AXI byte address |
| `bank_lsb_i` | input | 5 | Bank-field LSB in word address |
| `hash_en_i` | input | 1 | Enable bank XOR-hash |
| `hash_seed_i` | input | 8 | XOR-hash seed |
| `rank_o` | output | `$clog2(max(NR,2))` | Decoded rank |
| `bank_o` | output | `$clog2(NUM_BANKS)` | Decoded bank |
| `bg_o` | output | `BG_WIDTH` | Bank group (`'0` when `!HAS_BG`) |
| `row_o` | output | `ROW_WIDTH` | Decoded row |
| `col_o` | output | `COL_WIDTH` | Decoded column |

*Port block:* `fub/mc_addr_mapper.sv:69-82`.

The mapper strips byte offsets to a 32-bit word address and slides a `BW`-bit bank field through the column region at `bank_lsb_i`; the column is split into `col_lo` below the bank and `col_hi` above it, while row and rank sit at invariant positions. Each legal `bank_lsb` position is a constant slice selected by a one-hot decode of the clamped CSR, with no barrel shifter (memory-controllers MC-006) (`fub/mc_addr_mapper.sv:94-158`). `bank_lsb_i` is clamped to `[0, COL_WIDTH]` (`fub/mc_addr_mapper.sv:102-103`). `bank_lsb == COL_WIDTH` gives ROW_MAJOR placement, `bank_lsb == log2(DRAM_BL)` gives maximal bank interleaving, and intermediate values give partial interleave. The RTL comment notes that the safe lower bound was measured, not derived, and that two older formulas were wrong in opposite directions — pumice BUG-022 (`fub/mc_addr_mapper.sv:36-41`).

When `hash_en_i` is set, each bank bit is folded with row bits and the seed: `bank_hashed[i] = bank_raw[i] ^ row[i] ^ row[MID] ^ hash_seed[i]` where `MID` is clamped to `ROW_WIDTH-1` (`fub/mc_addr_mapper.sv:160-166`). `HAS_BG` adds the bank-group field above bank for generation-4 geometries while keeping generation-2/3 arithmetic bit-identical (`fub/mc_addr_mapper.sv:63-65`).

`mc_addr_mapper` was extracted on 2026-10-10 (`fub/mc_addr_mapper.sv:43`). It is not instantiated in this plane: `mc_wr_intake` and `mc_rd_intake` each instantiate one (`fub/mc_wr_intake.sv:346`, `fub/mc_rd_intake.sv:268`), or with `SHARED_ADDR_MAP=1` `mc_axi4_plane` instantiates a single one shared by both, so it sits in `mc_axi4_plane`, and granite, gabbro, scoria and andesite reach it through that plane. On the record store each intake (`mc_rec_rd_intake`, `mc_rec_wr_intake`, `HAS_ADDR_MAP = 1`) instantiates its own, on the record's burst-aligned address (chapter 12). It is documented here because it produces the `{bank,row,col}` key the pools are searched on.

## Open questions

- The legacy `sched_lu_*` and `oldest_*` ports on both CAMs are tied off inside `mc_storage_plane`. Will they be removed or reconnected for a future scheduler variant?
- The headers of `mc_bank_fifo_store` (`fub/mc_bank_fifo_store.sv:8-10`) and `mc_xddr2_entry_store` (`fub/mc_xddr2_entry_store.sv:8-10`) still say granite used the store until MC-045 moved it to the record store, and the CAM-lookup comment in `mc_common_pkg` (`includes/mc_common_pkg.sv:220`) names only gabbro as the FIFO-store user; both predate the 2026-12-18 revert, after which granite builds the store again.

## References

- Tomasulo, "An Efficient Algorithm for Exploiting Multiple Arithmetic Units," IBM JRD 1967. [PDF](../../../../references/MultipleArithmeticUnits__Tomasulo1967.pdf) (conceptual convergence: CAM scoreboard)
- Jacob, Ng, Wang, *Memory Systems: Cache, DRAM, Disk*, Morgan Kaufmann 2007. [Publisher page](https://www.elsevier.com/books/memory-systems/jacob/978-0-12-379751-3) (wr2rd snarf/forwarding; citation-only, book)
