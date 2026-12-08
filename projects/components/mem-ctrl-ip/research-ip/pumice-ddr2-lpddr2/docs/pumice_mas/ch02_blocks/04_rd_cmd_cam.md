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

> **Status (2026-10-10): this block lives in common-ip now.** The RTL is `mc_storage_plane`; its microarchitecture is owned by [common_mas mc_storage_plane — Storage Plane and Entry-Pool FUBs](../../../../../common-ip/docs/common_mas/ch03_storage_plane/01_mc_storage_plane.md). This chapter keeps the pumice provenance and measured history; for current interfaces and parameters, read the common chapter.

# Read Command CAM (`mc_rd_cmd_cam`)

**Module:** `mc_rd_cmd_cam.sv`
**Location:** `common-ip/rtl/fub/`
**Category:** FUB
**Parent:** `mc_storage_plane` (`u_rd_cam`, `mc_storage_plane.sv:295-351`)
**Status:** Implemented (scheduling window; frees at issue)

> **Rearchitected:** the SWAG CAM was keyed by AXI ID and drove a `match_pending`
> vector with per-slot beat counters and an issue FSM. The live
> `mc_rd_cmd_cam` is keyed by `{bank, row, col}` with a free-running age and
> an age-order matrix, and exposes per-entry scheduling vectors (`sch_*`) to
> the arbiter. It holds no read data.

---

## Purpose

`mc_rd_cmd_cam` is the read **scheduling window**: every DRAM read (the miss
path; snarf hits never enter it) waits here from AR admission until its column
command issues. It is the write CAM's mirror on the scheduling side
(`mc_rd_cmd_cam.sv:7-40`) and nothing more:

- an entry lives from **insert to issue** only;
- at insert it stores the read's **ticket**, a slot of
  [`mc_rd_return_ring`](22_rd_return_ring.md) allocated in the same cycle in AR
  order;
- at issue it **frees the entry** and forwards the ticket to the ring's
  issue-order FIFO. The ring holds the read for its DRAM round trip, fills
  returns by ticket, and drains in AR order (see [ch02/18](18_rd_data_path.md)).

So `NUM_ENTRIES` sizes only the scheduling window; the number of reads in
flight is the ring's `RD_RET_DEPTH`. There is no snarf port (a write-CAM
concept) and no DFI-return or drain port.

**History.** Until 2026-09-08 this CAM also buffered the returned data in an
SRAM and drained it in AR order (issue-order fill, oldest-valid drain,
`r_issued` / `r_ready` per entry), so an entry lived for the whole DRAM round
trip. Eight entries over a ~27-cycle round trip capped board reads by Little's
law at about 180 MB/s; moving the return into the ticketed ring took board reads
to ~572 MB/s.

## Parameters

| Parameter       | Default        | Purpose                                         |
|-----------------|----------------|-------------------------------------------------|
| `NUM_ENTRIES`   | 8              | Scheduling-window slots (`PTRW = $clog2`); pumice binds `CAM_N` = 16 |
| `N_SCHED_LU`    | 4              | Legacy lookup ports; tied off in `mc_storage_plane` (pumice binds `N_LU = NUM_BANKS`) |
| `NUM_BANKS`     | 8              | `BKW = $clog2(NUM_BANKS)`                        |
| `ROW_WIDTH`     | 14             |                                                 |
| `COL_WIDTH`     | 10             |                                                 |
| `AXI_ID_WIDTH`  | 8              | `IW`                                            |
| `AGE_WIDTH`     | 16             | Free-running age counter width                  |
| `RD_RET_DEPTH`  | 32             | `mc_rd_return_ring` depth: the ticket width `TW` |
| `MERGE_EN`      | 0 (`RD_MERGE_EN`: 0 on the FPGA SKU, 1 in the research build) | Read combining (TASK-060): a read matching a live entry's `{bank,row,col}` and id takes no entry and rides that entry's burst through the return ring |
| `BANK_CAM_DEPTH` | 0             | 0 = pooled CAM store (pumice); N > 0 = this CAM's half of the per-bank CAM store (slot `i` belongs to bank `i / N`) |

`mc_rd_cmd_cam.sv:46-74`. The CAM has no data-width or burst-length parameter:
it stores no data.

## Entry state (per slot)

| Field       | Description                                                    |
|-------------|----------------------------------------------------------------|
| `r_valid`   | Slot occupied (= schedulable; issue clears it)                 |
| `r_bank`    | Decoded bank (key); with `BANK_CAM_DEPTH > 0` the slot's constant instead |
| `r_row`     | Decoded row (key)                                             |
| `r_col`     | Decoded column (key)                                          |
| `r_id`      | AXI ID (merge key; not used for ordering)                     |
| `r_qos`     | AxQOS from the AR handshake                                   |
| `r_ticket`  | Return-ring slot allocated at insert                          |
| `r_age`     | Insert-time snapshot of `r_age_ctr`                           |
| `r_older`   | Age-order matrix row: `r_older[i][j]` = entry `i` inserted before `j` |

`mc_rd_cmd_cam.sv:168-195`. Relative age is `w_rel[i] = r_age_ctr - r_age[i]`
(wrap-safe; larger = older). The key/id/qos/ticket/age fields are reset-free
tag storage written once at insert (`mc_rd_cmd_cam.sv:354-370`, memory-controllers
MC-005), so Vivado can infer RAM; only `r_valid`, `r_older` and the age counter
are reset (`:371-398`).

## Interfaces

### Insert (from `mc_rd_intake` `ar_push`, AR order)

`ins_valid_i` / `ins_ready_o` with `{bank, row, col, id, qos, ticket}`.
`ins_ready_o` is "a free slot exists" (in the request's bank group when
`BANK_CAM_DEPTH > 0`; `mc_rd_cmd_cam.sv:197-214`). On an allocating insert the
lowest free slot is written, `r_valid` set, and the age matrix updated: the new
slot is older than nobody and every other slot (of its bank group when
banked) is older than it (`:381-391`). In `mc_storage_plane` the CAM's insert is
`ar_push_valid && rt_alloc_ready` and `ar_push_ready = rd_cam_ins_ready &&
rt_alloc_ready` (`mc_storage_plane.sv:292`); `mc_axi4_plane` gates the ring's
allocation on the CAM's ready the same way, so the CAM entry and the ticket are
taken in one cycle.

### Read combining (`MERGE_EN`, pumice TASK-060)

Every live entry is a read that has not issued (issue frees the entry), so an
insert whose `{bank, row, col}` **and AXI id** equal a live entry's is a second
read of a DRAM burst still to come (`mc_rd_cmd_cam.sv:216-243`; two ids never
combine). With `MERGE_EN` that insert **allocates nothing**: `ins_merge_o` goes
high with `ins_merge_ticket_o` = the matched entry's ticket, and the ring
allocates the new ticket as a *shadow* of it. One column command issues; the
ring hands the burst out twice, in AR order; `mc_rd_intake` frames each read's
own AxLEN from it. `stat_merge_o` counts the merges (`STORE_STATS_RD_MERGE`).

Two properties follow from the key being the exact column word:

* a read of a *different beat window* of the same burst (a wider geometry,
  where a half burst is a shorter AxLEN at a higher start address) has a
  different column and issues its own burst -- which is required, because the
  intake forwards the first `AxLEN + 1` beats of whatever burst it is handed;
* on the board (one AXI beat per DRAM burst) two narrow halves of a beat map
  to the same column and merge.

The merge decision is not in `ins_ready_o`: a merge still waits for a free
entry, so the compare cone never reaches the admit path. The window is "the
first read has not issued", shorter than the write combiner's "not committed".
`pumice_core` builds `RD_MERGE_EN = 0` on the FPGA SKU.

### Scheduler vectors (to `mc_scheduler_plane`)

All registered fields, one derive level (`mc_rd_cmd_cam.sv:318-346`):

| Port                | Width                     | Meaning                                       |
|---------------------|---------------------------|-----------------------------------------------|
| `sch_valid_o`       | `NUM_ENTRIES`             | `r_valid`: every live read is schedulable at insert |
| `sch_bank/row/col_o`| `NUM_ENTRIES x` field     | The entry's key                               |
| `sch_older_o`       | `NUM_ENTRIES^2`           | The age-order matrix, flattened (1-bit compares on the pick path) |
| `sch_age_exceed_o`  | `NUM_ENTRIES`             | Relative age >= `age_thresh_i x 16` (`SCHED_POLICY.age_thresh`, 0 = off), registered |
| `sch_qos_o`         | `NUM_ENTRIES x 4`         | AxQOS                                         |
| `sch_head_rel_o`    | `AGE_WIDTH`               | Relative age of the oldest live entry (via the matrix, `:294-316`), the cross-CAM key for global in_order |

`mc_storage_plane` exports these as `rd_sch_*`. `mc_cmd_arb_frfcfs` classifies
each entry (row hit -> column candidate, miss -> ACT or PRE candidate) and picks
the oldest by `sch_older_o`; with `ROW_HIT_HELD` the row hit is the
`mc_row_hit_track` bit, loaded from the AR push the cycle before the slot
appears (see [ch02/07](07_scheduler.md)). The same vectors feed the read-side
`mc_bank_head_records` (`u_rd_heads`) at the plane edge; the per-entry arbiter does
not use the head records. BANK_PICK does (`HEAD_REC_STORE`), and then the CAM's
next-edge events `ev_o` (`mc_store_ev_t`: insert = alloc, issue = pop = free)
feed the records' exact form, the lookup lane's pop select and the per-bank counts
([ch02/25](25_head_rec_store.md)).

### Legacy lookup and oldest ports (tied off)

The CAM still has `N_SCHED_LU` `{bank, row}` lookup ports returning the oldest
match (`mc_rd_cmd_cam.sv:270-292`) and an issue-side oldest port (`:252-268`).
They served the pumice-era arbiter. `mc_storage_plane` drives the lookup inputs
`'0` and leaves every lookup and oldest output open
(`mc_storage_plane.sv:321-334`).

### Issue notify (from the arbiter) and the ticket to the ring

`issue_valid_i` / `issue_ready_o` / `issue_slot_i`. `issue_ready_o` is the
ring's issue-FIFO ready (`iss_ready_i`), and the CAM forwards the issue as
`iss_valid_o` with `iss_ticket_o = r_ticket[issue_slot_i]`
(`mc_rd_cmd_cam.sv:245-250`). On the fire the slot's `r_valid` clears
(`:395-396`), so it leaves `sch_valid_o` the next cycle; the arbiter's
per-entry in-flight guards cover the cycles before that.

## De-FSM'd sequencing

There is no FSM and no burst state: an entry is `r_valid` or not. Insert sets
it, issue clears it. The ring owns everything after issue.

## Eviction

Eviction **is** issue: `r_valid[issue_slot_i] <= 0` on the issue fire. A
simulation assertion checks that an issued slot was valid, and that a merge
target is live (`mc_rd_cmd_cam.sv:400-410`).

## Reset

`ALWAYS_FF_RST(aclk, aresetn, ...)` clears `r_age_ctr`, every `r_valid`, the
age matrix, the age flags and `stat_merge_o`; the tag storage is reset-free
(above). `busy_o` is "any entry valid" (`mc_rd_cmd_cam.sv:348-352`).

## Notes / flags

- AR order is not this CAM's job: the ring's ticket order is AR order, and the
  intake's order FIFO carries the R id (with `RD_PER_ID = 1` the ring's
  per-read metadata carries it instead, and the release is per AXI ID). The CAM's `r_id` is the merge key only.
- QoS is carried per entry (`sch_qos_o`) for the arbiter's `SCHED_POLICY.qos_en`
  key; the CAM itself selects nothing.
