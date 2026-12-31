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


# The storage-plane: `mc_store_bank_fifo`

The storage-plane sits between the axi4-plane and the scheduler. It is the module `mc_store_bank_fifo` (`common-ip/rtl/macro/mc_store_bank_fifo.sv`), one of the two approved storage-planes; the other is `mc_store_cam`. It takes the axi4-plane's record interface, which is the same for every storage-plane, and is built of three parts: a write record expander, a read record expander, and the per-bank FIFO store core `mc_bank_fifo_store` (instance `u_store`, `mc_store_bank_fifo.sv:244-343`).

A record is one page chunk of an AW or an AR and covers one or more DRAM bursts. The expanders turn each record into its DRAM bursts and push them into the core one at a time, so the core holds **one queue entry per DRAM burst**. The core holds every write burst and its data from the burst's admission until the data has gone to the DFI plane, and every read burst from its admission until its column issues. It presents the scheduler with one registered head record per (direction, bank) and the second record behind it.

In this chapter "the storage-plane" is `mc_store_bank_fifo` and "the store" or "the core" is `mc_bank_fifo_store` inside it. The core, its queues, its pool age and its head records were not changed when the expanders were put in front of it (2026-12-27); the one addition inside the core is the ring-ticket gate of the section "Queue count: `NUM_QUEUES`".

## Block diagram

### Figure SB.1: The per-bank FIFO store: what is pushed, the pool age, the head records

![The per-bank FIFO store: what is pushed, the pool age, the head records](../assets/graphviz/store_bank_fifo_pool_age.png)

**Source:** [store_bank_fifo_pool_age.dot](../assets/graphviz/store_bank_fifo_pool_age.dot)

The figure is the same for granite, gabbro and diorite. It reads in three columns. The left column is the write side and the right column is the read side; each is built once per bank, eight times. The middle column is built once per store and is shared by all sixteen queues: the retirement strobe register `r_age_dec`, the youngest register `r_young` and the pushed age. The two sides meet at the head-record registers at the bottom, which carry the write and read records to the scheduler; the table under them is the record type, field by field.

Every register in the figure is on `aclk`. The registered boundaries are the bank FIFOs (an entry is visible at a FIFO's head the cycle after its push), the retirement strobe `r_age_dec` (a commit or issue of cycle N steps the ages in cycle N + 1), the aged-head counters, and the head-record registers, which are the only thing the scheduler sees. The pick fire that pops a queue arrives combinationally from the scheduler.

The figure shows the queue entries, the pool age and the head records. The other parts have their own figures: the record expanders in front of the core (Figure SB.2), one bank queue inside (Figure SB.3), the write path from admission to the write-data stream and the B release (Figure SB.4), and the read path from admission to the issue (Figure SB.5). The fields of the figure are walked through in the section "The pool age", with the slot fields in Table SB.4 and the queue entry in Table SB.5.

**This chapter is shared.** granite, gabbro and diorite build the same module, `mc_store_bank_fifo`; only the widths that follow the DRAM device and the build differ (section "Per controller"). The Micro Architect ruled on 2026-12-27 that a plane built the same way by several controllers has one set of Markdown files and one set of figures, so this file and its figures are included by both the granite book and the gabbro book. The mechanism is described once, controller-neutral. Everything that belongs to one controller (instance path, line citations into its core, alternative backends, measurements) is in the section "Per controller" and the two "Measured on" sections, each labelled with the controller it belongs to. No measurement of one controller is used for the other.

Citations are `file:line`, read in the working tree of 2026-12-27 (commit `ae51a748f` plus the single axi4-plane change of that day). Paths are relative to `projects/components/mem-ctrl-ip/` unless they start with `rtl/` or `projects/`, in which case they are relative to the repository root. In this chapter a bare `:N` is a line of the core, `common-ip/rtl/fub/mc_bank_fifo_store.sv`; lines of the storage-plane are written out as `mc_store_bank_fifo.sv:N` (`common-ip/rtl/macro/mc_store_bank_fifo.sv`). `granite_core.sv` is `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv` and `gabbro_core.sv` is `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv`. Other chapters of the book are named by title, because their numbers differ between the two books.

The head-record type `mc_head_rec_t` is described field by field in the family package chapter of the common MAS (`docs/common_mas/ch02_package/01_mc_common_pkg.md`).

## The record expanders

### Figure SB.2: `mc_store_bank_fifo`: the two record expanders in front of the core

![mc_store_bank_fifo: the two record expanders in front of the core](../assets/graphviz/store_rec_expanders.png)

**Source:** [store_rec_expanders.dot](../assets/graphviz/store_rec_expanders.dot)

The figure is the same for granite, gabbro and diorite. The top row is the record interface to the axi4-plane; the bar at the bottom is the edge to the scheduler plane, the DFI plane and the return ring. A write record enters the write record expander and a read record the read record expander. Each expander is a set of registers that holds one record and offers its DRAM bursts to the core one at a time. The W beats and the B do not pass through an expander: the beats go straight into the core and the B comes straight out of it (green). On the right, the read record expander asks the return ring in the axi4-plane for one ticket per burst; the ring's ready and ticket go to the core, which keeps the ticket in the burst's read slot.

The registered boundaries in the figure are the expanders' registers (`r_w_*`, `r_r_*`) and, inside the core, everything Figures SB.1 and SB.3 to SB.5 show. The record interface itself is combinational out of the axi4-plane, so a record is registered once here before any of it reaches the core.

**What the storage-plane stores, stated plainly.**

- **One queue entry per DRAM burst.** A record of `left` bursts becomes `left` pushes, each of which takes one slot and one entry in the queue of its bank (`mc_store_bank_fifo.sv:11-15`, `:268-276`, `:297-303`).
- **The age is per burst.** Each pushed burst takes the pool's pushed age at its own admission (section "The pool age").
- **The age is held in, and output by, the FIFO.** Each bank queue is a `gaxi_age_fifo_sync`, which keeps the age beside the entry and reports the age-0 flags of its head and the two entries behind it. The store keeps no copy.
- **None of this changed** when the expanders were put in front of the core. The per-bank cap, the pool bound and the age rule all count bursts, as before (`mc_store_bank_fifo.sv:23-26`).
- **No padding here.** W beats arrive as whole DRAM bursts; the axi4-plane pads a partial first or last burst. The storage-plane does not read the write record's `skip`, `keep` or `first` (`mc_store_bank_fifo.sv:33`, `:80`, `:349`).
- **No combining and no snarf.** The storage-plane ties the core's `MERGE_EN` to 0 and its snarf inputs to 0 (`mc_store_bank_fifo.sv:250`, `:285-296`).
- **The read return ring is required.** The queues issue reads of one id out of AR order across banks, so the axi4-plane must be built with `RD_RETURN_RING = 1` (`mc_store_bank_fifo.sv:31-32`; `granite_core.sv:504`, `gabbro_core.sv:598`).

### The write record expander

The registers are `r_w_vld`, `r_w_bank`, `r_w_row`, `r_w_col`, `r_w_id`, `r_w_qos`, `r_w_left` and `r_w_last` (`mc_store_bank_fifo.sv:153-160`). Only `r_w_vld` has a reset (`mc_store_bank_fifo.sv:168-186`).

- **Take.** `aw_rec_ready_o` is high when the expander is empty, or in the cycle its last burst is taken by the core (`!r_w_vld || (w_aw_fire && w_w_lastb)`, `mc_store_bank_fifo.sv:165`). So the next record can load in the cycle the last burst of the previous one leaves, with no empty cycle between records.
- **Push.** `r_w_vld` is the core's `aw_push_valid_i`, and the burst is `{r_w_bank, r_w_row, r_w_col, r_w_id, r_w_qos}` (`mc_store_bank_fifo.sv:268-274`). A burst is taken when the core's `aw_push_ready_o` is high (`w_aw_fire`, `mc_store_bank_fifo.sv:164`).
- **Step.** After each burst taken, `r_w_col` rises by `COL_STRIDE` and `r_w_left` falls by 1 (`mc_store_bank_fifo.sv:182-185`). The last burst is the one with `r_w_left` = 1 (`w_w_lastb`, `mc_store_bank_fifo.sv:163`); when it is taken `r_w_vld` clears unless a new record loads (`mc_store_bank_fifo.sv:170-171`).
- **`aw_push_last_i`** is `r_w_last && w_w_lastb` (`mc_store_bank_fifo.sv:276`): high only on the last burst of a record whose `last` is set, which is the last record of its AW. That burst takes the AW's entry in the B release queue, so there is one B per AW.
- **`aw_push_agg_i`** is tied to 0 (`mc_store_bank_fifo.sv:275`).

A write record with `left` = 3, column C, `last` = 1, with the core ready every cycle:

| Cycle | `r_w_left` | Pushed column (`aw_push_col_i`) | `aw_push_last_i` | What the core does with it | `aw_rec_ready_o` |
|---|---|---|---|---|---|
| 0 | - | - | - | The record is taken from the axi4-plane at the end of this cycle | 1 (empty) |
| 1 | 3 | C | 0 | Queue entry 1: one write slot, one entry in the bank's write queue, its own age | 0 |
| 2 | 2 | C + `COL_STRIDE` | 0 | Queue entry 2, the same bank and row | 0 |
| 3 | 1 | C + 2 x `COL_STRIDE` | 1 | Queue entry 3; this one also takes the AW's B release entry | 1 (the next record may load) |

: Table SB.23: One write record of three bursts becoming three queue entries

With `last` = 0 on the record (the AW continues in another page, so another record follows) `aw_push_last_i` stays 0 on all three and the B entry is taken by the last burst of the AW's last record. Bank, row, id and QoS are the record's and do not change between its bursts. If the core's AW hold is not free in a cycle, the expander holds the same burst until it is.

### The read record expander

The registers are `r_r_vld`, `r_r_first`, `r_r_bank`, `r_r_row`, `r_r_col`, `r_r_id`, `r_r_qos`, `r_r_left`, `r_r_skip`, `r_r_keep` and `r_r_rlast` (`mc_store_bank_fifo.sv:191-199`). The take, push and step are the write expander's (`mc_store_bank_fifo.sv:202-229`, `:297-303`). `r_r_first` is set when a record loads and cleared when its first burst is taken (`mc_store_bank_fifo.sv:223`, `:227`).

Each burst also takes one ticket in the axi4-plane's read return ring, in the same handshake as its push, with the window of AXI beats the ring is to keep from that burst (`mc_store_bank_fifo.sv:231-237`):

- `rd_alloc_valid_o` = `r_r_vld` AND the core's `rd_cam_ins_ready_o` (the core's AR hold can take the burst; with `NUM_QUEUES` above 0 also "a queue exists for this bank").
- `rd_alloc_id_o` = the record's id.
- `rd_alloc_skip_o` = the record's `skip` on its first burst, 0 on every later burst: the leading beats to drop.
- `rd_alloc_keep_o` = the record's `keep` on its last burst, `AXI_BEATS_PER_BURST` - 1 on every earlier burst: the index of the last beat to keep.
- `rd_alloc_last_o` = the record's `rlast` AND last burst: RLAST rides beat `keep` of that burst.

The ring's `rd_alloc_ready_i` and `rd_alloc_ticket_i` go to the core as `rt_alloc_ready_i` and `rt_alloc_ticket_i` (`mc_store_bank_fifo.sv:304-305`). The core takes the push when its AR hold is free and the ring is ready (`:1145`), and the ring takes the allocation when `rd_alloc_valid_o` and its ready are both high, so the two happen in the same cycle. The ticket is allocated at the burst's admission, which is in AR order; the core sends it back on `rd_iss_*` when the burst's read command issues (`mc_store_bank_fifo.sv:306-308`).

A read record with `left` = 3, column C, `skip` = s, `keep` = k, `rlast` = 1, with the core and the ring ready every cycle; B is `AXI_BEATS_PER_BURST`:

| Cycle | `r_r_left` | Pushed column | `rd_alloc_skip_o` | `rd_alloc_keep_o` | `rd_alloc_last_o` | Beats of this burst returned on R |
|---|---|---|---|---|---|---|
| 1 | 3 | C | s | B - 1 | 0 | s to B - 1 |
| 2 | 2 | C + `COL_STRIDE` | 0 | B - 1 | 0 | 0 to B - 1 (all) |
| 3 | 1 | C + 2 x `COL_STRIDE` | 0 | k | 1 | 0 to k; RLAST on beat k |

: Table SB.24: One read record of three bursts becoming three ring allocations and three queue entries

With `rlast` = 0 (the AR continues in another record) `rd_alloc_last_o` stays 0 on all three. A record of one burst is both first and last: its one allocation carries `skip` = s and `keep` = k. At one AXI beat per DRAM burst (gabbro, and granite's board build) `skip` and `keep` are both 0 and every burst returns its one beat. Each of the three pushes takes one read slot and one entry in the bank's read queue, with its ticket in the slot.

### `mc_store_bank_fifo` parameters

| Parameter | Default | Meaning | Lines |
|---|---|---|---|
| `NUM_QUEUES` | 0 | 0 = one queue per bank per direction; N above 0 = N tag-bound queues per direction | `:42` |
| `NUM_ENTRIES` | 8 | Burst slots per direction | `:43` |
| `BANK_FIFO_DEPTH` | 0 | Depth of each queue; 0 = `NUM_ENTRIES` | `:44` |
| `BANK_CAP_MIXED` | 0 | Per-bank cap while the other direction holds entries; 0 = none | `:45` |
| `HAS_AGE` | 1 | The pool age | `:46` |
| `HEAD2_EN` | 1 | The second record per bank | `:47` |
| `AXI_ID_WIDTH` | 8 | AXI id width (`IW`) | `:48` |
| `AXI_DATA_WIDTH` | 64 | Width of one write beat (`DW`); strobe width `SW` = `DW` / 8 | `:49` |
| `NUM_RANKS` | 1 | Passed to the core | `:50` |
| `NUM_BANKS` | 8 | Banks (`BKW` = `$clog2`) | `:51` |
| `ROW_WIDTH` | 14 | Row field width | `:52` |
| `COL_WIDTH` | 10 | Column field width | `:53` |
| `AXI_BEATS_PER_BURST` | 4 | AXI beats in one DRAM burst (`BCW` = `$clog2`, at least 1) | `:54` |
| `COL_STRIDE` | 8 | Column step per DRAM burst, in mapper column units; read only by the expanders | `:55` |
| `RD_RET_DEPTH` | 32 | Depth of the read return ring; sets the ticket width `RTW` | `:56` |
| `WR_DATA_BUF_WORDS` | 16 | Passed to the core, where it is unused | `:57` |
| `HEAD_BYPASS` | 0 | Core: a read entering an empty queue is the head record a cycle sooner | `:58` |
| `AR_DIRECT` | 0 | Core: a read burst that can be placed at once skips the AR hold | `:59` |
| `POP_REG` | 0 | Core: pops one cycle late from a register | `:60` |
| `CAM_LOOKUP` | `'0` | Passed to the core, where it must be 0 | `:61` |

: Table SB.21: `mc_store_bank_fifo` parameters and their module defaults (lines of `mc_store_bank_fifo.sv`). The values granite and gabbro pass are in Table SB.1

Every parameter but `COL_STRIDE` is passed to the core under the same name (`mc_store_bank_fifo.sv:244-264`). The core's `MERGE_EN` is not a parameter of the storage-plane; it is tied to 0 (`mc_store_bank_fifo.sv:250`).

### `mc_store_bank_fifo` ports

| Group | Port | Direction | Width | Meaning |
|---|---|---|---|---|
| Clock, reset | `aclk`, `aresetn` | in | 1 | `:72-73` |
| **Record interface** (`:77-102`) | `aw_rec_valid_i`, `aw_rec_ready_o` | in, out | 1 | Write record handshake |
| | `aw_rec_i` | in | `mc_rec_wr_t` | bank, row, col, id, qos, left, last are read; skip, keep, first are not |
| | `wd_valid_i`, `wd_ready_o` | in, out | 1 | W beat handshake; whole DRAM bursts, padded by the axi4-plane |
| | `wd_data_i`, `wd_strb_i`, `wd_last_i` | in | `DW`, `SW`, 1 | Beat, strobes, last beat of a DRAM burst |
| | `wr_done_valid_o`, `wr_done_ready_i`, `wr_done_id_o` | out, in, out | 1, 1, `IW` | B, one per AW, in AW order |
| | `ar_rec_valid_i`, `ar_rec_ready_o` | in, out | 1 | Read record handshake |
| | `ar_rec_i` | in | `mc_rec_rd_t` | bank, row, col, id, qos, left, skip, keep, rlast |
| | `rd_alloc_valid_o`, `rd_alloc_ready_i` | out, in | 1 | Return-ring ticket request, one per DRAM burst, at the burst's admission |
| | `rd_alloc_id_o`, `rd_alloc_skip_o`, `rd_alloc_keep_o`, `rd_alloc_last_o` | out | `IW`, `BCW`, `BCW`, 1 | The burst's id and window |
| | `rd_alloc_ticket_i` | in | `RTW` | The ticket the ring gives |
| | `rd_iss_valid_o`, `rd_iss_ready_i`, `rd_iss_ticket_o` | out, in, out | 1, 1, `RTW` | The burst's read command issued: its ticket to the ring |
| **Scheduler contract** (`:107-128`) | `sched_age_thresh_i` | in | 8 | Aged-head threshold |
| | `wr_commit_valid_i`, `wr_commit_slot_i` | in | 1, `PTRW` | Write commit of one burst |
| | `wr_commit_ready_o`, `wr_commit_ready_now_o` | out | 1 | Commit ready |
| | `rd_issue_valid_i`, `rd_issue_slot_i`, `rd_issue_ready_o` | in, in, out | 1, `PTRW`, 1 | Read issue of one burst |
| | `wr_commit_cand_i`, `rd_issue_cand_i`, `cand_bank_i`, `cand_second_i` | in | 1, 1, `BKW`, 1 | The pick's column candidate; inert with combining tied off |
| | `bank_row_active_i`, `bank_open_row_i` | in | `NUM_BANKS`, `NUM_BANKS` x `ROW_WIDTH` | Row image |
| | `wr_head_o`, `wr_head2_o`, `rd_head_o`, `rd_head2_o` | out | `mc_head_rec_t` x `NUM_BANKS` | Head records (Table SB.7) |
| | `wr_sch_row_o`, `rd_sch_row_o` | out | `NUM_ENTRIES` x `ROW_WIDTH` | Row by slot |
| | `wr_sch_col_o`, `rd_sch_col_o` | out | `NUM_ENTRIES` x `COL_WIDTH` | Column by slot |
| **Write data to the DFI plane** (`:133-137`) | `wr_cm_rd_valid_o`, `wr_cm_rd_ready_i` | out, in | 1 | Write-data stream handshake |
| | `wr_cm_rd_data_o`, `wr_cm_rd_strb_o`, `wr_cm_rd_last_o` | out | `DW`, `SW`, 1 | Beat, strobes, last beat of the burst |
| **Observability** (`:142-145`) | `ev_aw_stall_o` | out | 1 | A write burst waits for the core: `r_w_vld && !aw_push_ready` (`:345`) |
| | `ev_ar_stall_o` | out | 1 | A read burst waits for the core (`:346`) |
| | `age_evt_o` | out | `mc_age_evt_t` | Table SB.6 |
| | `busy_o` | out | 1 | The core's busy OR either expander holding a record (`:347`) |

: Table SB.22: `mc_store_bank_fifo` ports (lines of `mc_store_bank_fifo.sv`): the record interface on top, the scheduler contract and the data to the DFI plane below

The scheduler contract, the write-data stream and `age_evt_o` are the core's ports wired straight through (`mc_store_bank_fifo.sv:310-342`). The storage-plane has no `rd_alloc_mlast` port; both cores tie the axi4-plane's `rd_alloc_mlast_i` to 0 and leave its `ar_rec_mlast_o` open (`granite_core.sv:575`, `:582`; `gabbro_core.sv:669`, `:676`).

## Parameters as the three controllers set them

granite, gabbro and, since 2026-12-29, diorite build this storage-plane. All three cores instantiate it as `g_fifo_store.u_fifo_store` and pass its parameters by name: the same nineteen in each (`gabbro_core.sv:710-730`; `granite_core.sv:618-638`; `diorite_core.sv:678-698`). diorite's values are gabbro's except the bank count: 16 banks, the flat DDR4 index {BG, BA}, so 16 write queues and 16 read queues where granite and gabbro have 8 and 8. diorite has been simulated only: no synthesis, no timing and no board result exists for it, and every measurement in this chapter is granite's or gabbro's. The storage-plane passes each one on to the core `u_store` except `COL_STRIDE`, which only the expanders read (`mc_store_bank_fifo.sv:244-264`). The values in Table SB.1 are the same in the three controllers except `NUM_ENTRIES`, `BANK_FIFO_DEPTH` and `NUM_BANKS`, for which the table gives each; the per-controller sources are in Table SB.13 (granite, gabbro) and Table SB.36 (diorite).

| Parameter | Value (all three unless named) | Meaning |
|---|---|---|
| `NUM_QUEUES` | 0 | One queue per bank per direction (section "Queue count: `NUM_QUEUES`"). Each core passes its `STORE_QUEUES`, default 0 |
| `NUM_ENTRIES` | granite 8, gabbro 16, diorite 16 | Burst slots per direction (the pool); also the write-data buffer in bursts. Both were 16 until 2026-12-29 (memory-controllers MC-065, section "Pool size and queue depth (MC-065, 2026-12-29)") |
| `BANK_FIFO_DEPTH` | granite 0, so each queue is `NUM_ENTRIES` = 8 deep; gabbro and diorite 8, so each queue is 8 deep under a pool of 16 | Per (direction, bank) queue depth; 0 = pool-only admission (`:503-504`) |
| `HEAD2_EN` | 1 | Second record per bank is built |
| `BANK_CAP_MIXED` | 6 | Per-bank cap while the other direction holds entries |
| `HAS_AGE` | 1 | Pool age: oldest first across the bank queues of both directions (16 on granite and gabbro, 32 on diorite), read by the pick as its tie-break (memory-controllers MC-058; the Micro Architect, 2026-12-25 for granite, ported to gabbro 2026-12-26) |
| `MERGE_EN` (core only) | 0 | Not a parameter of the storage-plane: it ties the core's `MERGE_EN` to 0 (`mc_store_bank_fifo.sv:250`). Combining and snarf are tied off by the storage-plane |
| `COL_STRIDE` | `REC_COL_STRIDE` | Column step from one DRAM burst of a record to the next; read by the expanders only (Table SB.13) |
| `AXI_ID_WIDTH` | `IW` = 8 | ID width |
| `NUM_RANKS` / `NUM_BANKS` | 1 / 8 on granite and gabbro; 1 / 16 on diorite | Rank and bank count; one write queue and one read queue per bank: 8 and 8, or 16 and 16 on diorite |
| `COL_WIDTH` | 10 | Column field width |
| `WR_DATA_BUF_WORDS` | 16 | Port compatibility only; unused (`:163`) |
| `HEAD_BYPASS` | 1 | A read entering an empty bank queue is the head record a cycle sooner |
| `AR_DIRECT` | 1 | A read burst that can be placed at once skips the AR hold |
| `POP_REG` | 0 | Pops are live, not one cycle late from a register |
| `CAM_LOOKUP` | `'0` (default, not passed) | Must be 0 (`g_bad_cam_lookup`, `:497-499`) |
| `ROW_WIDTH`, `AXI_DATA_WIDTH`, `AXI_BEATS_PER_BURST`, `RD_RET_DEPTH` | follow the device and the build | Table SB.13 |

: Table SB.1: `u_fifo_store` parameters as the three cores pass them; one value where granite, gabbro and diorite agree, each where they differ

The four parameters in the last row set widths and the size of the write-beat RAM. They do not change which blocks exist or how they connect, with one exception stated here so it is not missed: at `AXI_BEATS_PER_BURST` = 1 (gabbro, diorite, and granite's board build) a write slot holds one beat and the slot's last beat is its only beat; at 4 (granite_core's own default) a slot holds four.

The core's localparams that follow (`:197-202`, `:501-521`, `:602-604`):

| Localparam | Expression | Follows | granite (pool 8, depth 0) | gabbro and diorite (pool 16, depth 8) |
|---|---|---|---|---|
| `PTRW` | `$clog2(NUM_ENTRIES)` (`:201`) | pool | 3 | 4 |
| `RTW` | `$clog2(RD_RET_DEPTH)` | ring | 5 at `RD_RET_DEPTH` 32, 6 at 64 (Table SB.13) | 5 |
| `BCW` | `$clog2(AXI_BEATS_PER_BURST)`, at least 1 (`:501`) | burst | 1 at 1 beat per burst, 2 at 4 | 1 |
| `DQ_DEPTH` | `NUM_ENTRIES` (`:502`) | pool | 8 | 16 |
| `QD` | `NUM_ENTRIES` when `BANK_FIFO_DEPTH` is 0 or above `NUM_ENTRIES`, else `BANK_FIFO_DEPTH` (`:503-504`) | queue depth | 8 | 8 |
| `QCW` | `$clog2(QD + 1)` (per-queue occupancy, `:505`) | queue depth | 4 | 4 |
| `FO_DEPTH` | `MERGE_EN ? 2 * NUM_ENTRIES : NUM_ENTRIES` (`:512`) | pool | 8 | 16 |
| `AGEW` | `$clog2(2 * NUM_ENTRIES)` (`:517`) | pool | 4 (ages 0..15) | 5 (ages 0..31) |
| `QDW` | `PTRW + 1` (`{same-row-as-previous, slot}`, `:518`) | pool | 4 | 5 |
| `QPK` | `POP_REG ? 3 : 2` (`:519`) | neither | 2 | 2 |
| `QDF` | physical queue depth: `QD`, plus 1 at `POP_REG` 1 (`:520-521`) | queue depth | 8 | 8 |
| `BQ_DEPTH` | `4 * NUM_ENTRIES` (`:602`) | pool | 32 | 64 |

: Table SB.2: Derived sizes of the core `u_store`, per controller. "Follows" says which of the two sizing parameters moves the value: the pool (`NUM_ENTRIES`) or the queue depth (`BANK_FIFO_DEPTH`). None of them follows the bank count, so diorite's 16 banks change the number of queues and not their size

The age width and the queue entry width follow the pool, not the queue depth: an age ranks an entry among the live entries of both directions' pools, and the entry names a slot of the pool. So gabbro's 8-deep queues carry the same 5-bit entry and 5-bit age as a 16-deep queue would.

## Child hierarchy

`mc_store_bank_fifo` (`g_fifo_store.u_fifo_store`) has one child, the core `u_store` (`mc_store_bank_fifo.sv:244-343`); the two expanders are registers and logic in its body (`mc_store_bank_fifo.sv:153-237`). The core `mc_bank_fifo_store` has two module types as children; the rest is logic in the module body. Paths in Table SB.3 are under `g_fifo_store.u_fifo_store.u_store`.

| Instance or block | Module / kind | Condition | Built | Lines |
|---|---|---|---|---|
| `u_wr_drain_q` | `gaxi_fifo_sync` (`DATA_WIDTH = PTRW`, `DEPTH = DQ_DEPTH`: 3 and 8 on granite, 4 and 16 on gabbro) | always | Yes | `:814-824` |
| `g_q_age.g_q[0..7].u_wq`, `.u_rq` | `gaxi_age_fifo_sync` (`DATA_WIDTH = QDW`, `AGE_WIDTH = AGEW`, `DEPTH = QDF`, `PEEK = 2`: 4, 4 and 8 on granite; 5, 5 and 8 on gabbro): the write and read queue of each bank, each entry with its age | `HAS_AGE` | Yes, 16 FIFOs | `:1327-1377` |
| `g_q_fifo.g_q[0..7].u_wq`, `.u_rq` | `mc_bank_queue` | `!HAS_AGE` | No | `:1378-1423` |
| Pool age: the youngest register `r_young`, the pushed age `w_new_age`, the retirement strobe register `r_age_dec` | registers and logic | always (inert at `HAS_AGE` 0) | Yes | `:1268-1316` |
| `g_pop_live` / `g_pop_reg` | logic: the logical queue view | `POP_REG` | `g_pop_live` | `:1439-1503` |
| Wait counters `r_wq_wait`, `r_rq_wait`; `g_aged[0..7]` | registers and logic: aged-head compares against `age_thresh` | always generated | Yes | `:1515-1538` |
| Event registers: pool age `r_ev_wpop`, `r_ev_rpop`, `r_ev_wthr`, `r_ev_rthr`, `r_ev_wh2`, `r_ev_rh2`; queue depth `r_ev_wqd`, `r_ev_rqd`, `r_ev_wpd`, `r_ev_rpd`, `r_ev_wpush`, `r_ev_rpush` | streaming registers (reload every cycle) and the decode of `age_evt_o` | always written; kept only where `age_evt_o` is read | Only in a build with the core's performance-counter parameter at 1 (Table SB.13); at the default 0 nothing reads `age_evt_o`, so synthesis removes them | `:1540-1617` |
| `g_bad_cam_lookup` | elaboration check | `CAM_LOOKUP != 0` | No (cannot fire) | `:497-499` |
| AW and AR admission holds | registers | always | Yes | `:662-774`, `:1116-1209` |
| Write slots, read slots | register arrays | always | Yes | `:552-571`, `:1091-1102` |
| Fill-order FIFO | circular register array | always | Yes | `:629-648` |
| Write-beat BRAM `r_mem`, strobes `r_strb` | memory | always | Yes | `:573-579`, `:1076-1089` |
| Drain fetch engine and 2-deep skid | registers | always | Yes | `:826-861`, `:913-936` |
| B release queue | register array | always | Yes | `:590-614`, `:1054-1074`, `:1785-1796` |
| Write and read merge search | logic | `MERGE_EN` | Folds to 0 (`MERGE_EN` tied 0 by the storage-plane) | `:673-735`, `:1147-1173` |
| Merge counters `stat_wr_merge_o`, `stat_rd_merge_o` | registers | always | Never increment; the outputs are left unconnected by the storage-plane (`mc_store_bank_fifo.sv:340-341`), so synthesis removes them | `:1175-1184` |
| Head-record formation and output registers | logic and registers | always | Yes | `:1619-1766` |
| Pick-candidate resolution | logic | always | Feeds only the merge search, so inert | `:1736-1775` |

: Table SB.3: Everything inside the core `mc_bank_fifo_store` (`u_store`) as granite and gabbro build it

### `gaxi_age_fifo_sync` (16 instances)

#### Figure SB.3: One bank queue: gaxi_age_fifo_sync with an age beside every entry

![One bank queue: gaxi_age_fifo_sync with an age beside every entry](../assets/graphviz/store_age_fifo.png)

**Source:** [store_age_fifo.dot](../assets/graphviz/store_age_fifo.dot)

The figure draws one of the sixteen queues, with the values the store gives it: depth 8 and two peeks in both controllers, a 4-bit entry and a 4-bit age on granite, a 5-bit entry and a 5-bit age on gabbro. The structure is the same for both. The push enters top left and the pop top right; each moves its own pointer, and the flags block between them makes `wr_ready` and `rd_valid` from the two next-pointer values. Under the write pointer sit the two storages: the entry array, which has no reset, and the age column, which holds the age, the age-0 flag and the valid bit of every position in reset flops. The retirement strobe comes down the middle and steps every valid age.

Everything the store reads leaves through the read muxes at the bottom, and none of it is flopped again: the head and the two entries behind it are selected by the read pointer straight from the entry flops. The registered boundaries are therefore the pointers, the flags and the entries themselves. The dashed box lists the outputs the store leaves unconnected.

`gaxi_age_fifo_sync` (`rtl/amba/gaxi/gaxi_age_fifo_sync.sv`) is one (direction, bank) FIFO of `{same-row-as-previous, slot}` entries, each with an age beside it (header, `gaxi_age_fifo_sync.sv:24-75`). The store gives the age at the push (`wr_data_age`); every valid entry's age steps toward 0 on `age_dec` and stops at 0, and each entry carries an age-0 flag flop (`:300-320` of that file). An entry written at the same edge as `age_dec` is stored as given: the writer holds the same-edge term (`gaxi_age_fifo_sync.sv:306-310`). The read side is a mux on the entry arrays: the head's record and its age-0 flag `rd_age_thresh`, and the `PEEK` = 2 entries behind it with their flags `pk_age_thresh[k]` (`gaxi_age_fifo_sync.sv:323`, `:341`). The store connects `rd_age_thresh` and `pk_age_thresh` as its head and peek age-0 flags (`mc_bank_fifo_store.sv:1348-1351`, `:1372-1375`) and leaves `count`, `youngest` and `rd_data_age` unconnected (`:1343-1344`, `:1347`, `:1367-1368`, `:1371`). The FIFO's `youngest` output is the age of the last entry pushed, read through one mux off a last-pushed-slot register `r_young_id` (`gaxi_age_fifo_sync.sv:356-363`; the Micro Architect, 2026-12-26, in place of a compare tree over the entries). Unconnected here, it is pruned by synthesis. The FIFO is a leaf.

## How the store works

### Figure SB.4: The store's write path: admission, write beats, commit and drain, B release

![The store's write path: admission, write beats, commit and drain, B release](../assets/graphviz/store_wr_data_path.png)

**Source:** [store_wr_data_path.dot](../assets/graphviz/store_wr_data_path.dot)

The figure is the same for granite, gabbro and diorite and covers the next four sections. The figure starts at the core's push ports, below the write record expander of Figure SB.2. The burst descriptor comes down the middle: into the one-entry AW hold, and from there, at admission, into a write slot, the fill-order FIFO, the bank write queue of its bank (Figure SB.1) and, for the last DRAM burst of an AW, the B release queue. The write beats come down the left: the fill-order FIFO names the slot each beat belongs to and the beat is written into the write-beat RAM.

The scheduler's commit enters top right and puts the committed slot into the drain queue. The drain fetch reads that slot's beats from the RAM one beat ahead and hands them to the 2-deep skid, which is the write-data stream to the DFI plane at the bottom bar. The green edge is the return: when the AW's last beat leaves the skid its B release entry is marked done, and Bs leave from the head of that queue to the axi4-plane.

The registered boundaries on this path are the AW hold, the slot flops, the RAM (one cycle from fetch to `r_rd_q`), the drain fetch registers and the skid. The commit and the B handshake are combinational at the store's edge.

### Admission holds

Each direction of the core takes its push into a one-entry hold register first and admits it from there a cycle later. The hold was added to keep the pushing block's logic out of the cone that reaches every bank queue's flags (granite TASK-003, `:97-109`; that comment names the intake FIFOs that pushed at the time). The pushes now come from the expanders' registers `r_w_*` and `r_r_*`; the holds are as they were.

- **AW hold** `r_awh_*` (bank, row, column, id, last; `:664-670`, `:747-765`). `aw_push_ready_o` is high when the hold is empty or leaves this cycle (`:741`).
- **AR hold** `r_arh_*` (bank, row, column, ticket, id; `:1119-1124`, `:1191-1209`). With `AR_DIRECT = 1` a read burst that arrives with the hold empty and can be placed at once goes into its bank queue in the push cycle; only a burst that cannot be placed waits in the hold (`:1126-1141`, `:1199`).

### Write slots, fill order and the write-beat RAM

A write is placed in the lowest free write slot (`:616-627`). Its tags (bank, row, column, id, last, B-queue position) are written once into reset-free arrays so they can map to RAM; valid, fill-done and beat count are reset flops (`:893-911`, `:970-982`).

Write data arrives in AW order, in whole DRAM bursts: the axi4-plane pads a partial burst before it reaches the storage-plane, and the store never sees a partial burst or pads one (`mc_store_bank_fifo.sv:33`, `:80`). So the **fill-order FIFO** `r_fo` (`FO_DEPTH` entries, circular: 8 on granite, 16 on gabbro) names the slot the next W beat belongs to. `wd_ready_o` is high whenever that FIFO is non-empty (`:629-648`, `:745`, `:992-1002`). Each beat goes into **`r_mem`**, one `DW`-bit word per (slot, beat), `ram_style = "block"`, `NUM_ENTRIES * AXI_BEATS_PER_BURST` words (sizes per controller in Table SB.13). The strobes are a separate array `r_strb` beside the data RAM (`:573-579`, `:1076-1089`). The slot's fill-done bit is set by its last beat, which is the beat with `wd_last_i` or the beat that brings the slot's count to `AXI_BEATS_PER_BURST` - 1 (`:744`, `:1012-1021`).

### Commit, drain and the write-data stream

A commit names the head of its bank queue; the store pops the queue whose live head equals the committed slot (`:864-881`). The slot goes into **`u_wr_drain_q`** in commit order. `wr_commit_ready_o` is that FIFO's ready AND a registered room flag `r_dq_room`, which keeps a compare out of the commit-to-pop path (memory-controllers MC-011, `:782-824`). `wr_commit_ready_now_o` is the same signal (`:795-796`).

A fetch engine reads the drain queue's head slot from `r_mem` one beat ahead of the output; a 2-deep skid with a credit count holds the beats and their tags, so the stream runs at one beat per cycle across slot boundaries (`:826-861`, `:913-936`, `:1029-1044`). The slot is freed at its last fetch, not at its last drain beat (`:1046-1053`). The DFI plane takes the stream on `wr_cm_rd_*` (Table SB.13).

### B release queue

Every AW owes one B and takes one entry in the release queue (`BQ_DEPTH` entries: 32 on granite, 64 on gabbro): only the burst pushed with `aw_push_last_i` takes one, at its admission (`:1787-1793`), and the write record expander raises `aw_push_last_i` only on the last burst of the AW's last record (`mc_store_bank_fifo.sv:276`). The drain's last beat of that burst marks the entry done, and Bs leave from the head, one per cycle, only while the head is done and the axi4-plane takes it (`wr_done_ready_i`) (`:1054-1074`, `:1785`, `:1794-1796`). All Bs therefore leave in AW order, whatever order the pick commits in (granite BUG-001, `:590-601`). The drain never waits for the B side (`:838-839`).

### Read slots and issue

#### Figure SB.5: The store's read path: admission, the read slot, the issue

![The store's read path: admission, the read slot, the issue](../assets/graphviz/store_rd_path.png)

**Source:** [store_rd_path.dot](../assets/graphviz/store_rd_path.dot)

The figure is the same for granite, gabbro and diorite and starts at the core's push ports, below the read record expander of Figure SB.2. The burst descriptor, with the return-ring ticket the axi4-plane allocates in the same handshake, comes down the middle into the placement logic. With `AR_DIRECT` = 1 a burst that can be placed goes into its read slot and its bank read queue in the push cycle; only a burst that cannot be placed is parked in the one-entry AR hold on the left and placed from there. The scheduler's issue comes down the right: it names a slot, the slot's ticket is looked up and sent to the read return ring at the bottom bar, and the slot is freed. The only registers on the path are the AR hold and the slot table; the issue is combinational from the scheduler to the ring. The bank read queue's entries and their ages are in Figure SB.1.

A read is placed in the lowest free read slot, with its ring ticket (`:1104-1114`, `:1222-1233`). An issue pops the bank queue whose live head is the issued slot, frees the slot, and forwards the slot's ticket to the ring: `rd_iss_valid_o = rd_issue_valid_i && rd_iss_ready_i`, `rd_iss_ticket_o = r_rd_ticket[rd_issue_slot_i]` (`:1186-1189`, `:1211-1219`, `:1248`). `rd_issue_ready_o` is the ring's issue-queue room, passed straight through (`:1187`).

### Per-bank queue bookkeeping and the same-row bit

Beside each queue the store keeps a registered occupancy and the row of the last pushed entry (`:650-657`, `:1100-1102`). A pushed entry's same-row-as-previous bit is "the queue is not empty and the new row equals the tail row" (`:888`, `:1220`). That stored bit is the record's `behind_same_row` when read one position behind the head, so there is no row-compare matrix anywhere (`:27-34`). The only `ROW_WIDTH`-bit row compares per cycle are the two tail-row compares at the pushes and the head-against-open-row compare of each head record.

### The pool age (`HAS_AGE = 1`): held in, and read from, the bank FIFOs

**The rule** (the Micro Architect, memory-controllers MC-058, 2026-12-25). An entry is pushed at the pool's youngest age, across ALL 16 bank queues, both directions, plus one; at the youngest age itself when a retirement (a write commit or a read issue) is seen at the same edge; at 0 into an empty pool. Every age steps toward 0 on each retirement and saturates there, so age 0 marks the pool's oldest entries, and several can sit at 0 together (`:1268-1294`).

**Where the age lives.** In the bank FIFOs. Each of the 16 `gaxi_age_fifo_sync` queues keeps an age beside every entry: the store gives it at the push (`wr_data_age`), the FIFO steps every valid entry's age toward 0 on `age_dec` and stops it at 0, and the FIFO reports whether its head (`rd_age_thresh`) and each of the two entries behind it (`pk_age_thresh[k]`) are at age 0 (`:1327-1377`; section "`gaxi_age_fifo_sync` (16 instances)" above). The store keeps no copy of the ages.

**The pushed age: one youngest register** (`:1296-1316`). `r_young`, `AGEW` bits (4 on granite, 5 on gabbro), once per store, holds the pool's youngest age. A push loads it with the pushed age, since the pushed entry is the youngest; otherwise each retirement steps it toward 0, saturating, as every entry steps (`:1312-1316`). The pushed age `w_new_age` is 0 into an empty pool, `r_young` when a retirement is seen at the same edge, `r_young` held at the clamp (all ones: 15 on granite, 31 on gabbro), else `r_young` + 1 (`:1306-1311`). There is no compare tree: an AW and an AR accepted in the same cycle both take the same age and tie.

**The retirement strobe comes off a register** (`:1298-1305`). `age_dec` is one strobe per commit or issue, to all 16 FIFOs, and it is the flop `r_age_dec`: the commit or issue of cycle N raises `age_dec` in cycle N + 1 (the Micro Architect, 2026-12-26). The pop is not delayed; the queue whose head retires pops on the fire of cycle N (`:877-878`, `:1215-1216`, `:1437-1438`). So the retirement and the pop are two signals: the pop takes the head at once, and every valid age, `r_young` and the pushed-age choice see the retirement one cycle later. Because the strobe is one cycle late, the "retirement at the same edge" an incoming entry sees is the retirement of the previous cycle. The reason for the register is a timing miss measured on granite's 100 MHz board build with the strobe taken in the same cycle (`:1280-1285`; section "Measured on granite"); it has not been reproduced on gabbro, which builds the registered form because the shared store has only that form.

**Where `r_young` and the youngest live age differ.** When the youngest entry retires while older entries remain, `r_young` stays above the youngest live age until retirements bring it down or the pool empties. An entry pushed in that window lands higher than youngest + 1. The order is kept: a new entry is still younger than every live one, so age 0 still means the oldest, and ties at 0 still round-robin (`:1287-1293`). This is the accepted cost of having no tree (the Micro Architect, 2026-12-25).

**The aged head** (`:1515-1538`). A per-queue 8-bit saturating counter counts the cycles the head has sat at age 0, and clears on a pop or when the head is not at 0 (`:1528-1531`). With `SCHED_POLICY.age_thresh` non-zero, the head is aged once the count reaches `age_thresh` - 1; 0 turns the aged flag off (`w_aged_en`, `:1519`, `:1536-1537`). At the reset value 4 (both controllers) a head is aged after three cycles at age 0. The record carries `age_exceed` = aged AND at age 0 (Table SB.7).

**What the pick does with it.** BANK_PICK keeps the aged members of the selected class set when it has any and round-robins among them: the age is the tie-break inside a class, nothing more. Both controllers build the pick with `LANE_AGED` 0 and `PRE_COURTESY_AGED` 0. The two are settings, `CFG_LANE_AGED` and `CFG_PRE_COURTESY_AGED` in `granite_sched_cfg.svh` and `gabbro_sched_cfg.svh`. Before memory-controllers MC-063 each core exposed them as core parameters defaulted to the setting; MC-063 removed the core parameters and binds the settings directly at the scheduler plane instance (`granite_core.sv:94-101`, `:801-802`; `gabbro_core.sv:113-116`, `:1012-1013`), so the row lane and the precharge courtesy ignore it (the scheduler chapter of this book).

### Figure SB.1, part by part

Figure SB.1 is at the head of this chapter. This section walks through it.

Top of each side: an admitted write or read does two things in the same cycle. It **writes a slot** in its direction's slot table (the lowest free slot), and it **pushes a queue entry** that names that slot into the bank queue of its bank.

**What an admit writes: the slot fields.** The slot tables are register arrays indexed by slot number, `NUM_ENTRIES` slots per direction: 8 on granite, 16 on gabbro (`:552-571`, `:1091-1102`).

| Slot field | Width | Write slot | Read slot | Read by |
|---|---|---|---|---|
| `r_wr_bank` / `r_rd_bank` | 3 | Yes | Yes | The pick-candidate resolution and the merge search (inert at `MERGE_EN` 0) |
| `r_wr_row` / `r_rd_row` | `ROW_WIDTH` | Yes | Yes | The scheduler by slot (`wr_sch_row_o`, `rd_sch_row_o`); the head record's `hit` compare |
| `r_wr_col` / `r_rd_col` | 10 | Yes | Yes | The scheduler by slot (`wr_sch_col_o`, `rd_sch_col_o`) |
| `r_wr_id` / `r_rd_id` | 8 | Yes | Yes | Only the merge searches (`:723`, `:1099`, `:1163`), so unused at `MERGE_EN` 0. The B release queue takes the write's id from the AW hold at admission (`:1073`), not from the slot |
| `r_wr_last` | 1 | Yes | - | The mark of an AW's last burst (`aw_push_last_i`), read back by the drain (`:932`) for the B release |
| `r_wr_bcnt` | `BCW` | Yes | - | Beats landed in the slot so far |
| `r_wr_valid` / `r_rd_valid` | 1 | Yes | Yes | Slot allocation; the mixed cap's "other direction holds entries" |
| `r_wr_fdone` | 1 | Yes | - | Write data has landed: gates the write record's `vld` |
| `r_rd_ticket` | `RTW` | - | Yes | Sent to the return ring at issue (`rd_iss_ticket_o`) |
| `r_wr_cmt`, `r_wr_mgv`, `r_wr_mgfill`, `r_wr_yng` | 1 each | Yes | - | Combining state; inert at `MERGE_EN` 0 (`:561-571`) |

: Table SB.4: What an admitted write or read stores in its slot

**What an admit pushes: the queue entry.** The FIFO's `wr_data` is `{same-row bit, slot}`, `QDW` bits, and its `wr_data_age` is the pushed age, `AGEW` bits: 4 and 4 on granite, so each queue position holds 8 bits, and 5 and 5 on gabbro, 10 bits (`:517-518`, `:1338-1341`, `:1362-1365`).

| Part of the entry | Bits | Signal at the push (write / read) | Meaning |
|---|---|---|---|
| Age | 4 on granite, 5 on gabbro (`AGEW`) | `w_new_age` (both) | The pool's pushed age (section "The pool age"). Stored in the FIFO's age column; steps toward 0 on every `age_dec` |
| Same-row bit | 1 | `w_wq_sp_new` / `w_rq_sp_new` | The queue was not empty and this entry's row equals the row of the entry pushed before it (`:888`, `:1220`) |
| Slot | 3 on granite, 4 on gabbro (`PTRW`) | `w_wr_free_slot` / `w_rd_free_slot` | Index into that direction's slot table |

: Table SB.5: The queue entry pushed into a bank FIFO (8 bits per position on granite, 10 on gabbro)

The entry carries no bank (the queue is the bank), no row, column or id (they stay in the slot table) and no direction (each direction has its own eight queues).

**Out of the FIFO.** Each FIFO reads out its head and the two entries behind it (`PEEK` = 2). The head is the bank's first record and the first peek is its second record (head2); the second peek is read only to say what is behind head2. With each of them comes its age-0 flag. The aged-head counter (`r_wq_wait`, `r_rq_wait`) counts the cycles the head's flag has been up and compares against the CSR `SCHED_POLICY.age_thresh`. The head-record registers reload every cycle from the FIFO heads, the slot tables (the head slot's row for `hit`, and `r_wr_fdone` for a write) and the aged flags. Table SB.7 gives every field of the record.

**The middle column.** The pick's fire (a write commit or a read issue) pops the one queue whose head it names in the same cycle, and is registered into `r_age_dec`; one cycle later `age_dec` steps every age in all sixteen FIFOs and steps `r_young` when nothing is pushed. The pushed age comes from `r_young` and goes to both sides.

### The age and queue-depth events (`age_evt_o`)

The store registers, every cycle, what the performance counters need and decodes one `mc_age_evt_t` from those registers (`:1540-1617`; type at `common-ip/rtl/includes/mc_common_pkg.sv:400-414`). Nothing inside the store reads them.

| Field | Width | Meaning | Source in the store |
|---|---|---|---|
| `ret` | 1 | A retirement: some bank queue popped last cycle | `:1604` |
| `ret_at0` | 1 | The popped head's age-0 flag was up | `:1605` |
| `heads0` | 6 | Queue heads at age 0, both directions (0..16 with 8 banks) | `:1614-1616` |
| `h2_any0` | 1 | At least one second record at age 0 | `:1570-1571`, `:1606` |
| `ret_h2_at0` | 1 | The popped queue's second record was at age 0 too | `:1607` |
| `wq_depth`, `rq_depth` | 6 each | Entries in the deepest write / read bank queue | `:1560-1567`, `:1608-1609` |
| `wq_push`, `rq_push` | 1 each | A write / read record entered a bank queue | `:1593-1594`, `:1610`, `:1612` |
| `wq_push_depth`, `rq_push_depth` | 6 each | How many entries that queue already held | `:1591-1592`, `:1611`, `:1613` |

: Table SB.6: `mc_age_evt_t` as `mc_bank_fifo_store` drives it

Every field is one register behind the store's own cycle. The pool-age fields are forced to 0 at `HAS_AGE` 0; the queue-depth fields come from the occupancy counts `r_wq_cnt` / `r_rq_cnt` and are live with or without the age column (`:1554-1558`, `:1589-1600`). The performance counters chapter of this book describes the counters that read them.

### Built but inert

The storage-plane ties combining and snarf off: `MERGE_EN` is 0 and every snarf input is 0, with the snarf and merge outputs left unconnected (`mc_store_bank_fifo.sv:250`, `:275`, `:285-296`, `:338-341`). What that leaves in the core:

- **Combining.** With `MERGE_EN = 0` every merge match term is 0 (`:698-699`, `:1160`), so no write merges, `ar_merge_o` is 0, and the merge counters hold 0 (`:1172-1184`). The pick-candidate inputs `wr_commit_cand_i`, `rd_issue_cand_i`, `cand_bank_i`, `cand_second_i` feed only the merge searches (`:735`, `:1161`), so they change nothing. The registered compares of the held AW against the write slots (`r_awh_am`, `r_awh_ie`, `:713-726`, `:766-774`) feed only the merge match as well. The core's two counter outputs are unconnected; each controller core drives its own `stat_wr_merge_o` and `stat_rd_merge_o` to 0 (Table SB.13), so the CSR fields `STORE_STATS_MERGE` and `STORE_STATS_RD_MERGE` read 0 (Table SB.11).
- **Snarf.** The core ties `snarf_hit_o` and `snarf_rd_*` to 0 and does not read the snarf probe inputs (`:1780-1783`, `:1805-1808`).

## The head-record contract: `mc_head_rec_t`

The core presents four registered arrays of `mc_head_rec_t`, which the storage-plane passes straight out (`mc_store_bank_fifo.sv:324-327`), one element per bank: `wr_head_o`, `wr_head2_o`, `rd_head_o`, `rd_head2_o` (`:284-288`, `:1751-1766`). The type is defined in `common-ip/rtl/includes/mc_common_pkg.sv:142-184` and is 17 bits wide (`MC_HEAD_SLOT_W = 8`, `mc_common_pkg.sv:140`). The record's index is its bank; it carries no bank, row, column or id (`mc_common_pkg.sv:131-133`, `:144-147`).

In the table, "position 0" is the FIFO head, "position 1" the first peek and "position 2" the second peek; `has0..2` say the position holds an entry, and `sp1`, `sp2` are the stored same-row bits of positions 1 and 2 (`:1644-1656`, `:1696-1707`). Every record starts from `'0` (`:1674`, `:1681`, `:1708`, `:1715`).

| Field | Bits | Meaning (`mc_common_pkg.sv`) | Head (first record) | Head2 (second record) |
|---|---|---|---|---|
| `vld` | 1 | A schedulable entry exists (`:149`) | Write: `has0` AND the head slot's `r_wr_fdone` AND not the target of a merge admitted this cycle (`:1675`). Read: `has0` (`:1709`) | Write: `has1` AND position 1's `r_wr_fdone` AND not a merge target (`:1682`). Read: `has1` (`:1716`) |
| `slot` | 8 | Commit / issue handle (`:154`) | Position 0's slot, zero-extended from `PTRW` bits, 3 on granite and 4 on gabbro (`:1676`, `:1710`) | Position 1's slot (`:1683`, `:1717`) |
| `behind_empty` | 1 | No younger schedulable entry of this bank behind this one (`:155`) | Write: `vld` AND NOT (`has1` AND position 1 filled) (`:1677`). Read: `has0` AND NOT `has1` (`:1711`) | Write: `vld` AND NOT (`has2` AND position 2 filled) (`:1684`). Read: `has1` AND NOT `has2` (`:1718`) |
| `behind_same_row` | 1 | A younger entry of this bank with the same row exists, schedulable or pending (`:156-162`) | `vld` (read: `has0`) AND `has1` AND `sp1`: the stored same-row bit of the next position, filled or not (`:1678`, `:1712`) | `vld` (read: `has1`) AND `has2` AND `sp2` (`:1685`, `:1719`) |
| `age_exceed` | 1 | The backend's aging flag (`:163`) | The queue's aged flag (`w_wq_aged` / `w_rq_aged`) AND the head's age-0 flag (`:1679`, `:1713`) | The same queue's aged flag AND the first peek's age-0 flag (`:1686`, `:1720`) |
| `hit` | 1 | Row hit against the scheduler's registered row image when the record was formed (`:164-172`) | `bank_row_active_i[b]` AND the head slot's row equals `bank_open_row_i[b]` (`:1680`, `:1714`) | `has1` AND `sp1`: the stored same-row bit, because head2 is read only in the cycle after the head fired a column to that row (`:1687`, `:1721`, `:36-48`) |
| `gated` | 1 | A same-id-gated read: a row candidate, never a column (`:173-186`) | Constant 0: never assigned in this store | Constant 0 |
| `more` | 1 | Bursts after the record's next one (`:181`, `:187`) | Constant 0 | Constant 0 |
| `more2` | 1 | ... and after the one behind that (`:182`, `:188`) | Constant 0 | Constant 0 |
| `gsoon` | 1 | A gated read whose gate opens soon (`:183-184`, `:189`) | Constant 0 | Constant 0 |

: Table SB.7: `mc_head_rec_t`, 17 bits: how `mc_bank_fifo_store` forms each field for the head and for head2

The four last fields are extension bits of other storage backends; the package says they are constant 0 in every other build and pruned (`mc_common_pkg.sv:167-169`). With `HEAD2_EN` 0 the whole head2 record would be `'0` (`:1511`, `:1545`); both controllers build it.

The row image `bank_row_active_i` / `bank_open_row_i` comes from the scheduler's bank timers, rank 0 (Table SB.13). Details that matter to the pick:

- A write record is masked in the very cycle a merge into it is admitted, so a commit can never take a write whose merged beats have not landed (`:1657-1675`). Inert with `MERGE_EN = 0`.
- With `HEAD_BYPASS = 1`, a read placed into an empty bank queue becomes that bank's read head in the same cycle, registered at the edge the queue takes it: `vld = 1`, `slot` = the free slot it takes, `behind_empty = 1`, `hit` from the incoming row (`:1723-1730`). That bypassed record has `age_exceed = 0` and `behind_same_row = 0` for its first cycle whatever its age: the record is rebuilt from `'0` (`:1725`).
- Head2's `age_exceed` uses the queue's one wait counter, which counts the head's time at age 0 (`:1686`, `:1720`): a second record is flagged aged only while the head in front of it is aged too.

The records carry no row or column. The pick reads the command payload by slot from `wr_sch_row_o`, `wr_sch_col_o`, `rd_sch_row_o`, `rd_sch_col_o`, which are the slot tag arrays laid out flat, no mux (`:289-294`, `:1632-1640`): `NUM_ENTRIES` x `ROW_WIDTH` row bits and `NUM_ENTRIES` x 10 column bits per direction, with `NUM_ENTRIES` 8 on granite and 16 on gabbro.

## Admission and backpressure rules

| Event | Condition (all must hold) | Lines |
|---|---|---|
| Write burst taken into the hold (`aw_push_ready_o`) | hold empty, or the held burst is admitted this cycle | `:741-742` |
| Held write burst admitted | a free write slot; its bank queue holds fewer than `QD` = 8 (both controllers); the queue is ready; the mixed cap passes; the B queue is not full | `:738-740` |
| Mixed cap, writes | `BANK_CAP_MIXED` = 6: while any read slot is live, the write's bank queue holds fewer than 6 | `:1256-1265` |
| W beat accepted (`wd_ready_o`) | the fill-order FIFO is non-empty (an admitted write still owes beats) | `:745` |
| Read burst accepted (`ar_push_ready_o`) | the AR hold is empty or placed this cycle, AND the return ring can allocate (`rt_alloc_ready_i`); with `NUM_QUEUES` above 0 also a queue for the bank | `:1143-1146`, `:408` |
| Read burst placed | a free read slot; its bank queue holds fewer than `QD` = 8; the queue is ready; the mixed cap passes | `:1132-1141` |
| Mixed cap, reads | while any write slot is live, the read's bank queue holds fewer than 6 | `:1266` |
| Commit accepted (`wr_commit_ready_o`) | `u_wr_drain_q` ready and `r_dq_room` | `:792-796` |
| Issue accepted (`rd_issue_ready_o`) | the ring's issue queue has room | `:1187` |
| B released (`wr_done_valid_o`) | the B queue head is done; leaves when the axi4-plane is ready (`wr_done_ready_i`) | `:1794-1796` |

: Table SB.8: When the core `u_store` accepts and releases

A write burst blocked at admission holds the AW hold, so `aw_push_ready_o` drops, the write record expander keeps its record, `aw_rec_ready_o` drops (`mc_store_bank_fifo.sv:165`) and the back-pressure reaches the axi4-plane. W beats are not accepted ahead of their burst's admission (`wd_ready_o` is low while the fill-order FIFO is empty), so they wait in the axi4-plane. A read burst blocked at placement holds the AR hold and the read record expander the same way (`mc_store_bank_fifo.sv:204`). On granite there is no cap per bank below the pool depth: `BANK_FIFO_DEPTH = 0`. On gabbro there is one since 2026-12-29: `BANK_FIFO_DEPTH = 8` under a pool of 16, so a burst can wait in its hold for room in its bank queue while the pool still has free slots; the gabbro board run priced that cap at -0.2 percent of total bandwidth (next section). A cap of 4 was measured at -23 percent on eight threads (`:90-95`; a granite-era measurement).

Since 2026-12-29 granite runs a pool of 8 slots per direction with `BANK_FIFO_DEPTH = 0`, so one bank queue may hold all 8, and gabbro runs a pool of 16 slots per direction with `BANK_FIFO_DEPTH = 8`, so one bank queue may hold 8 of the 16. Both ran a pool of 16 with 16-deep queues before; the next section gives the two rulings and what each size measured. The queue-depth counters report how deep the queues run (`PERF_QDEPTH_WR_MAX`, `PERF_QDEPTH_RD_MAX` and the over-threshold counters, the performance counters chapter); what each controller measured with them, at 16 entries, is in its "Measured on" section.

### Pool size and queue depth (MC-065, 2026-12-29)

The Micro Architect ruled twice on 2026-12-29 (memory-controllers MC-065).

The first ruling, for every controller that builds this store: "let's keep the fifo system at 8 entries for granite/gabbro and others that use this store."

The second ruling, for gabbro alone, after the gabbro board trials below: "Pool 16, queues 8 deep".

What each controller builds since the two rulings:

| | granite | gabbro | diorite |
|---|---|---|---|
| Pool, `NUM_ENTRIES` = `CFG_NUM_ENTRIES` | 8 (`granite_sched_cfg.svh:16`) | 16, with a `DRIFT` comment against granite's 8 (`gabbro_sched_cfg.svh:16`) | 16, with a `DRIFT` comment against granite's 8 (`diorite_sched_cfg.svh:18`); a starting value taken from gabbro, not measured |
| `BANK_FIFO_DEPTH` | 0: the queue follows the pool, 8 deep (`granite_core.sv:77`, `granite_top_geared.sv:81`) | 8: each queue is 8 deep (`gabbro_core.sv:97`, `gabbro_top_geared.sv:74`) | 8, as gabbro: each queue is 8 deep (`diorite_core.sv:110`, `diorite_top_geared.sv:75`); not measured on diorite |
| Package constant (no core or top reads it; the build uses `CFG_NUM_ENTRIES`) | `GRANITE_SEAM_N` 8 (`granite_pkg.sv:37`) | `GABBRO_SEAM_N` 16 (`gabbro_pkg.sv:61`) | `DIORITE_SEAM_N` 16 (`diorite_pkg.sv:67`) |
| Before 2026-12-29 | pool 16, depth 0 | pool 16, depth 0 | a settings file only (pool 16, then 8 for a few hours); the core was written on 2026-12-29 |

: Table SB.28: Pool size and queue depth per controller since 2026-12-29 (MC-065)

The settings files are under `perf-efficient-ip/<controller>/rtl/includes/`. The granite board harness defaults `NUM_ENTRIES` to 8 (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_harness.sv:84`). The research controllers (pumice, scoria, andesite), which build `mc_store_cam`, stay at 16.

The sizes that follow are in Table SB.2. On granite everything follows the pool of 8: the slot index is 3 bits, the age is 4 bits (ages 0 to 15), a queue position holds 8 bits, the fill-order FIFO and the drain queue hold 8 entries, the B release queue holds 32, and the write-beat RAM is 32 words of 128 bits at granite's core default, where it was 64 words of 128 bits. On gabbro everything sized by the pool is at its 16-entry value, as before the first ruling (4-bit slot index, 5-bit age, 10 bits per queue position, 16-entry fill-order FIFO and drain queue, 64-entry B release queue, 16 write-beat words of 256 bits), and only the per-queue sizes changed: each of the 16 bank queues is 8 positions deep where it was 16, and its occupancy count is 4 bits where it was 5. Nothing else changed in either controller: one queue per bank per direction, the second record (head2), the age column, `BANK_CAP_MIXED` = 6 and the read return ring are as before.

#### What the first ruling measured: pool 16 against pool 8

Pool 16 with 16-deep queues against pool 8 with 8-deep queues, same tree otherwise. In the board tables the "Change" columns are the mean of the per-cell percent change, not the change of the mean; the MB/s columns are means over the cells.

| ASAP7, granite controller only, commit 1a2913a8b | 16 entries | 8 entries |
|---|---|---|
| Whole controller, um2 | 32,859.2 | 29,700.6 |
| Whole controller, flip-flops | 36,946 | 34,472 |
| Store, um2 | 7,522.8 | 4,620.6 |
| Store, flip-flops | 6,429 | 4,165 |
| AXI4 plane, um2 | 3,354.6 | 3,190.5 |
| Scheduler plane, um2 | 3,052.1 | 2,959.8 |
| DFI plane, um2 | 17,266.2 | 17,266.2 |
| Controller without the DFI plane, um2 | 15,593.0 | 12,434.4 |

: Table SB.25: granite: ASAP7 area at 16 and at 8 entries per direction (MC-065)

| granite on the board (Nexys A7; 285 cells per clock, 0 mismatches, `--txn-scale 4000`) | 75 MHz, 16 entries | 75 MHz, 8 entries | 75 MHz, change | 100 MHz, 16 entries | 100 MHz, 8 entries | 100 MHz, change |
|---|---|---|---|---|---|---|
| Total, MB/s | 619.2 | 593.6 | -3.0 % | 830.1 | 795.3 | -3.0 % |
| Write, MB/s | 303.3 | 283.4 | -5.0 % | 406.7 | 379.7 | -5.0 % |
| Read, MB/s | 315.9 | 310.2 | -1.0 % | 423.3 | 415.6 | -1.0 % |
| Worst cell | - | - | not recorded here | - | - | -24.5 % |
| Mean read latency, cycles | 67.2 | 58.6 | | 67.2 | 58.1 | |
| Cells down 2 percent or more | - | 96 | | - | 103 | |
| Cells up | - | 0 | | - | 1 | |
| Whole board design, LUT | 43,480 | 40,934 | | 44,155 | 41,254 | |
| Whole board design, FF | 38,169 | 36,533 | | 38,184 | 36,532 | |
| Worst setup slack, ns | +0.292 | +0.909 | | +0.008 | +0.019 | |

: Table SB.26: granite: board characterization and the routed board design at 16 and at 8 entries per direction (MC-065)

On granite at 100 MHz the `every/bank_interleave` cells go from 1,408.0 to 1,141.4 MB/s (17 cells, 13 of them down).

| gabbro on the board (Genesys2, 100 MHz; 189 cells, 0 mismatches, `--txn-scale 4000`) | 16 entries | 8 entries | Change |
|---|---|---|---|
| Total, MB/s | 3,501.1 | 3,217.4 | -6.1 % |
| Write, MB/s | 1,708.8 | 1,491.8 | -9.5 % |
| Read, MB/s | 1,792.2 | 1,725.6 | -2.8 % |
| Worst cell | - | - | -33.7 % |
| Mean read latency, cycles | 71.7 | 66.3 | |
| Cells down 2 percent or more | - | 70 | |
| Cells up | - | 1 | |
| Whole board design, LUT | 54,098 | 51,352 | |
| Whole board design, FF | 50,645 | 48,954 | |
| Worst setup slack, ns | +0.533 | +0.646 | |

: Table SB.27: gabbro: board characterization and the routed board design at 16 and at 8 entries per direction (MC-065)

On gabbro the `every/bank_interleave` row-major and incremental cells go from 5,979.8 to 3,964.4 MB/s.

The LUT and FF counts in the board tables are the whole board design (controller, harness, PHY and the rest of the rig), not the controller alone; the controller alone is the ASAP7 table.

Suites, each from a clean build at 8 entries, func level:

- common macro: 258 passed, 1 skipped, 6 expected failures.
- granite: macro 4 passed; top 47 passed, 5 skipped, 1 expected failure.
- gabbro: macro 4 passed; top 39 passed.

The loss is on the write side, and it is largest where the traffic is spread across many banks at once. gabbro's write loss is about twice granite's. Per group at 100 MHz, write bandwidth, mean of the per-cell percent change:

| Group, 100 MHz, write bandwidth at pool 8 / depth 8 against 16 / 16 | granite | gabbro |
|---|---|---|
| All cells | -5.0 % | -9.5 % |
| Bank interleave | -17.6 % | -30.7 % |
| `every`, other configurations | -4.4 % | -6.2 % |
| `windows`, open and close page | -5.9 % | -16.8 % |
| `half_threads`, open and close page | -10.9 % | -20.0 % |
| `half_burst8`, open and close page | -8.9 % | -16.5 % |

: Table SB.29: Write bandwidth change at pool 8 / depth 8, granite against gabbro, per group at 100 MHz (MC-065)

That first run halved the pool and the per-queue depth together, so on its own it did not say how much of the loss is the smaller pool and how much the shallower queue. The gabbro trials separate the two.

#### The gabbro trials and the second ruling

gabbro was built and run at three sizes besides the original. Every run: Genesys2, 100 MHz, 189 cells, `--txn-scale 4000`, 0 mismatches. The bandwidth rows are the mean of the per-cell percent change against pool 16 / depth 16; the area and slack rows are the whole routed board design.

| gabbro, pool / queue depth | 16 / 16 | 8 / 8 | 12 / 12 | 16 / 8 (ruled) |
|---|---|---|---|---|
| Write bandwidth, change | reference | -9.5 % | -0.3 % | -0.4 % |
| Read bandwidth, change | reference | -2.8 % | 0.0 % | 0.0 % |
| Total bandwidth, change | reference | -6.1 % | -0.2 % | -0.2 % |
| Worst cell, change | - | -33.7 % | -6.9 % | -5.4 % |
| Cells down 2 percent or more | - | 70 | 5 | 7 |
| Whole board design, LUT | 54,098 | 51,352 | 53,215 | 52,644 |
| Whole board design, FF | 50,645 | 48,954 | 49,905 | 49,692 |
| Worst setup slack, ns | +0.533 | +0.646 | +0.712 | +0.771 |

: Table SB.30: gabbro at four store sizes: board bandwidth change and the routed board design (MC-065)

Pool 12 / depth 12 was not simulated; the board data check is the only test of a store size that is not a power of two.

At pool 16 / depth 8, the ruled size, the groups that move 1 percent or more are `every` at the defaults, open page and close page (write -1.1 %, read 0.0 %) and `windows` at open and close page (write -1.9 %, read -1.1 %). No ASAP7 figure and no controller-only figure exists yet for pool 16 / depth 8.

**The mechanism: the pool size, not the queue depth.** The on-board counters of one cell, `every/bank_interleave/row_major_bl8`, at the four sizes:

| `every/bank_interleave/row_major_bl8`, gabbro, pool / queue depth | 16 / 16 | 8 / 8 | 12 / 12 | 16 / 8 |
|---|---|---|---|---|
| Deepest bank queue | 3 | 1 | 3 | 3 |
| Read row hits | 98.2 % | 0.0 % | 98.2 % | 98.2 % |
| Writes issued with auto-precharge | 1,449 | 524,280 | 24,036 | 1,448 |
| Activates per column command | 0.014 | 1.005 | 0.057 (write side only) | 0.014 |

: Table SB.31: gabbro: on-board counters of one bank-interleave cell at four store sizes (MC-065)

With a pool of 8 spread over 8 banks, each bank queue holds one record. The head record then has no follower, so the page policy sees nothing behind it and closes the row on every command: every write goes out with auto-precharge, no read hits an open row, and there is one activate per column command. With a pool of 12 or 16 the queues on this cell reach 3, the head has a follower, and the row stays open. The queues never exceed 3 on this cell, so a depth of 8 does not bind there: it is the pool size that decides, not the queue depth. That is why pool 16 with 8-deep queues measures the same as pool 16 with 16-deep queues within 0.2 percent of total bandwidth, and why the second ruling keeps the pool and takes the area of the shallower queues.

**Why gabbro's writes lose about twice granite's.** Once every command closes its row, each command to a bank pays the whole close and reopen of that bank, and that sequence is longer on DDR3. The timings programmed at 100 MHz, in controller cycles:

| Timing at 100 MHz, controller cycles | granite | gabbro |
|---|---|---|
| tRCD | 2 | 3 |
| Write to precharge | 4 | 5 |
| Read to precharge | 2 | 2 |
| tRP | 2 | 3 |
| tRC | 7 | 6 |
| Shortest revisit of one bank, write | 8 | 11 |
| Shortest revisit of one bank, read | 7 | 8 |

: Table SB.32: Timings programmed at 100 MHz and the shortest revisit of one bank, granite against gabbro

Measured on gabbro at pool 8 / depth 8 on that cell: 1.84 cycles per write command and 1.44 cycles per read command, against 1.07 each at 16 / 16. Over 8 banks that is a revisit of one bank every 14.7 cycles for writes and every 11.5 for reads, about 3.5 cycles above the minimums of 11 and 8. If the same allowance applies on granite, its write revisit at pool 8 would be about 11.5 cycles against gabbro's 14.7, which is the direction of the measured difference. The 3.5-cycle allowance and its application to granite are inferred, not measured, and only this one cell's counters were read.

gabbro's settings file records the same reason in its `DRIFT` comment (`gabbro_sched_cfg.svh:16`): the DDR3 write-to-reopen is 11 controller cycles against granite's 8, and a pool of 8 leaves each bank queue one deep.

#### Realistic and unrealistic cells (ruled 2026-12-29)

The Micro Architect, 2026-12-29: "Many cells are pathological and unrealistic."
and "Always run all cells when we are checking things completely. just have the
unrealistic in a seperate table." The unrealistic patterns "all might happen for
small bursts, but never for 20-30us we make happen in the generators."

Every cell of the eight board profiles carries a tag, in
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/csv/cell_realism_tags_2026-12-29.csv`
(profile, configuration, scenario, tag, reason, and whether the tag was ruled or
is still a proposal). Every cell is always run; the realistic cells decide a
sizing, and the unrealistic cells are reported in a table of their own as a
check that nothing breaks or collapses.

| Tag | Cells | Why |
|---|---|---|
| Unrealistic | the `bank_interleave` configuration | Strict rotation over all 8 banks, one request per bank |
| Unrealistic | `col_major` and `col_major_interleaved` scenarios | Every burst is a row miss by construction |
| Unrealistic | `row_thrash` | One bank, two rows alternating |
| Unrealistic | `half_oct` scenarios | Eight low halves, then their eight high halves |
| Unrealistic | `_sweep` scenarios | The gap between transactions loops 0 to 7 clocks |
| Unrealistic (ruled) | the `open_page` and `close_page` configurations | Page policy forced away from the shipped default |
| Unrealistic (ruled) | `half_pair` cells with a rotating id | A single agent keeps one id |
| Unrealistic (ruled) | `half_threads` above 4 threads | Many copies of identical half-burst traffic |
| Realistic | `incremental` and `row_major` under `defaults` | Sequential streams: alone, reads with writes, several at once |
| Realistic | `windows` `mixed_bl8` and `random_bl8` under `defaults` | Several requestors, row hits and conflicts mixed |
| Realistic | fixed-id `half_pair` cells under `defaults`, 1 to 4 threads | One agent sending half bursts on one id |

: Table SB.33: The realistic and unrealistic cells of the board suite

That is 28 realistic and 257 unrealistic cells per controller. gabbro's runner
had dropped the id axis of the shared suite builder, so it ran 189 cells with no
fixed-id half-burst cell; since 2026-12-29 it runs the same 285 cells as granite
(`gabbro_char_profiles.py` passes `id_axis`). scoria's runner still has the
omission.

| Controller, build | Cells | Write | Read | Total | Worst cell | Cells down 2 % or more |
|---|---|---|---|---|---|---|
| granite, pool 8, 75 MHz | 28 | -0.4 % | -0.1 % | -0.3 % | -7.3 % | 1 |
| granite, pool 8, 100 MHz | 28 | -0.3 % | 0.0 % | -0.2 % | -7.5 % | 1 |
| gabbro, pool 8 (189-cell run) | 14 | -2.9 % | -1.5 % | -2.2 % | -21.6 % | 2 |
| gabbro, pool 12 (189-cell run) | 14 | -0.5 % | -0.2 % | -0.3 % | -4.1 % | 1 |
| gabbro, pool 16, depth 8 (285-cell run) | 28 | -0.2 % | -0.1 % | -0.2 % | -0.8 % | 0 |

: Table SB.34: Realistic cells: mean of the per-cell bandwidth change against pool 16 / depth 16

| Controller, build | Cells | Write | Read | Total | Worst cell | Cells down 2 % or more |
|---|---|---|---|---|---|---|
| granite, pool 8, 75 MHz | 257 | -5.5 % | -1.1 % | -3.3 % | -23.9 % | 95 |
| granite, pool 8, 100 MHz | 257 | -5.5 % | -1.2 % | -3.3 % | -24.5 % | 102 |
| gabbro, pool 8 (189-cell run) | 175 | -10.1 % | -2.9 % | -6.5 % | -33.7 % | 68 |
| gabbro, pool 12 (189-cell run) | 175 | -0.3 % | 0.0 % | -0.2 % | -6.9 % | 4 |
| gabbro, pool 16, depth 8 (285-cell run) | 257 | -0.3 % | 0.0 % | -0.2 % | -5.4 % | 7 |

: Table SB.35: Unrealistic cells: the same comparison

Every run had 0 mismatches. On the realistic cells granite at pool 8 loses 0.2
to 0.3 percent; its one cell down 2 percent or more is
`windows/defaults/random_bl8` (write -12.0 %, read -3.2 % at 100 MHz). gabbro at
pool 8 loses on two of its 14 realistic cells, both multi-requestor
(`windows/defaults/mixed_bl8`, write -23.3 %, read -19.9 %; `random_bl8`, write
-6.6 %), which is the case for its pool of 16. At the ruled gabbro build no
realistic cell loses more than 0.8 percent; the worst are sequential streams
(`multigen/defaults/incremental_bl8` -0.8 %). Mean read latency at the ruled
gabbro build: realistic cells -6.6 %, unrealistic -4.3 %.

Queue depths reached on gabbro at pool 16 / depth 16, deepest queue per measured
window, 193 windows with traffic: writes 21 windows at 2 to 4, 78 at 5 to 8, 30
at 9 to 15, 64 at 16; reads 22, 77, 25 and 69. With 8-deep queues 109 write
windows and 112 read windows sit at the limit of 8. The limit is reached often
and costs 0.2 percent.

## A write through the store

1. The write record expander presents one DRAM burst of its record on `aw_push_*` (`mc_store_bank_fifo.sv:268-276`); the core takes it into the AW hold (`:755-761`).
2. Next cycle (at the earliest) the hold is admitted: the lowest free slot takes its tags, the slot is pushed with its same-row bit and the pool's pushed age onto its bank's write queue, appended to the fill-order FIFO, and, if it is the AW's last burst (`aw_push_last_i`), given a B-queue entry (`:901-909`, `:972-982`, `:998-1002`, `:1058-1061`, `:1072-1074`, `:1338-1341`).
3. W beats land in `r_mem` at (slot, beat); the last beat sets fill-done and pops the fill-order FIFO (`:997`, `:1012-1021`, `:1076-1089`).
4. Once the slot is the head of its queue and filled, the next edge registers a valid write record for its bank (`:1675`, `:1759`).
5. The pick commits the slot: the queue pops, the slot enters the drain queue, and one cycle later `age_dec` steps every age in the pool (`:792-824`, `:877-878`, `:1301-1305`).
6. The fetch engine reads the slot's beats into the skid and frees the slot at its last fetch; the DFI plane drains them (`:850-861`, `:1046-1053`).
7. The last beat of the AW's last burst marks the B entry done; the B leaves in AW order (`:1062-1065`, `:1794-1796`).

## A read through the store

1. The read record expander presents one DRAM burst of its record on `ar_push_*` and, in the same cycle, asks the axi4-plane's return ring for the burst's ticket on `rd_alloc_*` (`mc_store_bank_fifo.sv:233-237`, `:297-305`). The core accepts the push in the same handshake as the ring's ticket allocation (`:1143-1146`; the ring side at `common-ip/rtl/macro/mc_axi4_plane.sv:614-631`).
2. With `AR_DIRECT`, if the AR hold is empty and the burst can be placed, it takes the lowest free read slot and its bank queue, with the pool's pushed age, in that cycle; otherwise it waits in the hold (`:1140`, `:1199-1207`, `:1225-1233`, `:1362-1365`).
3. With `HEAD_BYPASS`, into an empty bank queue it is that bank's read record at the next edge; otherwise the record appears when it reaches the head (`:1708-1730`).
4. The pick issues the slot: the queue pops, the slot frees, the ticket goes to the ring's issue queue, and one cycle later `age_dec` steps every age (`:1186-1189`, `:1215-1216`, `:1248`, `:1301-1305`).
5. The DFI data returns to the ring in the axi4-plane, which drains it in AR order to R, dropping the beats outside the burst's window (the axi4-plane chapter).

## Registered and combinational outputs

| Output | Registered or combinational | Lines |
|---|---|---|
| `wr_head_o`, `wr_head2_o`, `rd_head_o`, `rd_head2_o` | Registered | `:1751-1766` |
| `wr_sch_row_o`, `wr_sch_col_o`, `rd_sch_row_o`, `rd_sch_col_o` | Register arrays, wired out | `:1632-1640` |
| `aw_push_ready_o` | Combinational from registers only (no `aw_push_valid_i` term) | `:738-741` |
| `wd_ready_o` | From a register (fill-order count) | `:645`, `:745` |
| `ar_push_ready_o`, `rd_cam_ins_ready_o` | Combinational from registers, ANDed with `rt_alloc_ready_i` for `ar_push_ready_o`. With `NUM_QUEUES` above 0 both also carry the queue pick of the pushed bank, so they follow `ar_push_bank_i` | `:1137-1146`, `:408-409` |
| `wr_commit_ready_o`, `wr_commit_ready_now_o` | FIFO flag AND a register | `:792-796` |
| `rd_issue_ready_o` | Combinational pass of `rd_iss_ready_i` | `:1187` |
| `rd_iss_valid_o`, `rd_iss_ticket_o` | Combinational from the scheduler's issue and a slot-indexed read | `:1188-1189` |
| `wr_cm_rd_valid_o`, `_data_o`, `_strb_o`, `_last_o` | From the skid registers | `:833-847` |
| `wr_done_valid_o`, `wr_done_id_o` | From the B queue registers | `:1794-1795` |
| `ar_merge_o`, `ar_merge_ticket_o` | Combinational from `ar_push_*`; 0 at `MERGE_EN` 0; unconnected in the storage-plane | `:1172-1173` |
| `stat_wr_merge_o`, `stat_rd_merge_o` | Registered counters; 0 at `MERGE_EN` 0; unconnected in the storage-plane | `:1176-1184` |
| `age_evt_o` | Decoded from the event registers (Table SB.6), one cycle late; feeds only `mc_age_perf_counters` | `:313-318`, `:1603-1617` |
| `snarf_hit_o`, `snarf_rd_*` | Constant 0; unconnected in the storage-plane | `:1780-1783` |
| `busy_o` | Combinational OR of state. The storage-plane ORs it with the two expanders' valid flops for its own `busy_o` (`mc_store_bank_fifo.sv:347`), which both cores leave open | `:1798-1803` |

: Table SB.9: Outputs of the core `u_store`. Every one that is connected passes through the storage-plane unchanged (`mc_store_bank_fifo.sv:265-343`); the storage-plane's own outputs are in Table SB.22

## Ports between the storage-plane and the scheduler

These ports are the core's; the storage-plane wires each of them straight through (`mc_store_bank_fifo.sv:310-331`). The full port list of the storage-plane is Table SB.22.

| Group | Direction | Signals | Notes |
|---|---|---|---|
| Head records | store to scheduler | `wr_head_o`, `wr_head2_o`, `rd_head_o`, `rd_head2_o` | Table SB.7 |
| Slot payload | store to scheduler | `wr_sch_row_o`, `wr_sch_col_o`, `rd_sch_row_o`, `rd_sch_col_o` | Row and column by slot |
| Write commit | scheduler to store | `wr_commit_valid_i`, `wr_commit_slot_i`; back `wr_commit_ready_o`, `wr_commit_ready_now_o` | Names a bank queue head |
| Read issue | scheduler to store | `rd_issue_valid_i`, `rd_issue_slot_i`; back `rd_issue_ready_o` | Names a bank queue head |
| Column candidate | scheduler to store | `wr_commit_cand_i`, `rd_issue_cand_i`, `cand_bank_i`, `cand_second_i` | Merge exclusion only; inert at `MERGE_EN` 0 |
| Row image | scheduler to store | `bank_row_active_i`, `bank_open_row_i` | Rank 0 of the bank timers |
| Age CSR | CSR to store | `sched_age_thresh_i` (`SCHED_POLICY.age_thresh`) | Aged-head threshold, reset 4; 0 turns the aged flag off |

: Table SB.10: Signal groups between `u_fifo_store` and `u_sched_plane`

The per-entry N-wide vectors of the other pick core (`w_wr_sch_v`, `w_wr_sch_older` and the rest) do not exist on this backend; each core drives them to 0 and the scheduler's `BANK_PICK` branch sinks them (`granite_core.sv:701-713`, `gabbro_core.sv:793-805`). The write-data stream to the DFI plane is in Table SB.9 (`wr_cm_rd_*`). The port lines in each core are in Table SB.13.

## CSR fields that reach the store

The field names, offsets and reset values are the same in both controllers' register blocks; the Registers chapter of this book owns them.

| CSR field | Offset | Reset | Reaches | Effect |
|---|---|---|---|---|
| `SCHED_POLICY.age_thresh[23:16]` | 0x068 | 4 | `sched_age_thresh_i` | Enable (non-zero) and bound of the aged head: aged after `age_thresh` - 1 cycles at age 0 (`:1519`, `:1536-1537`). Inert at `HAS_AGE` 0 |
| `STORE_STATS_MERGE`, `STORE_STATS_RD_MERGE` | 0x18C, 0x190 | 0 | from each core's `stat_wr_merge_o`, `stat_rd_merge_o`, which are constant 0 | Read-only combine counters; always 0, because the storage-plane builds no combining |
| `PERF_QDEPTH_CFG.wr_thresh`, `.rd_thresh` | 0x374 | 8, 8 | `mc_age_perf_counters`, not the store | The queue depths under test; the store only exports the events |

: Table SB.11: CSR fields and the store

Sources: `age_thresh` is a field of the shared scheduler register block since memory-controllers MC-063 (`common-ip/regs/mc_sched_csr.rdl:122-124`), with its reset, 4, given at each controller's instance; granite `perf-efficient-ip/granite-ddr2-lpddr2/regs/granite_csr.rdl:624` (`age_thresh` reset), `:771`, `:780` (the merge counters), `:1068-1074` (`PERF_QDEPTH_CFG`), wired at `granite_top_geared.sv:589`, `:412-413`; gabbro `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl:511`, `:586`, `:593`, `:888-892`, wired at `gabbro_top_geared.sv:729`, `:543-544`, `:824-825`.

## Queue count: `NUM_QUEUES`

Added 2026-12-27 at the Micro Architect's ruling: the store has a queue-count parameter, so the budget form is this store and not a separate module. `mc_store_bank_fifo` carries the parameter under the same name and passes it to the core (`mc_store_bank_fifo.sv:42`, `:245`).

| `NUM_QUEUES` | Queues per direction | Who builds it | How a push finds its queue |
|---|---|---|---|
| 0 (default) | One per bank (8 on granite and gabbro) | granite, gabbro | The bank number is the queue number (`g_bankq`, `:344-359`) |
| N, 1 to `NUM_BANKS` - 1 | N, each holding one bank at a time | No controller sets it yet; granite and gabbro pass it from their `STORE_QUEUES` parameter (default 0); the budget build (1 to 3) | A bank tag per queue (`g_tagq`, `:360-495`) |

: Table SB.20: `NUM_QUEUES`

### Figure SB.6: The store with `NUM_QUEUES` above 0: a bank tag per queue binds banks to queues

![The store with NUM_QUEUES above 0: a bank tag per queue binds banks to queues](../assets/graphviz/store_queue_binding.png)

**Source:** [store_queue_binding.dot](../assets/graphviz/store_queue_binding.dot)

With `NUM_QUEUES` at 0 nothing changes: the queue-domain nets `w_q_*` are the ports, and the store is the one this chapter describes. With N above 0:

- **Queues.** The store builds 2N queue indices (`NQB`, `:332`): index q is write queue q and N + q is read queue q. Each index carries one live direction, so each queue has its own open-row image.
- **Tags and counts.** `r_wtag`, `r_rtag` hold the bank each queue is bound to; `r_wcnt`, `r_rcnt` count its entries (`:373-376`, `:434-452`).
- **Push.** `pick_q` sends a push to the queue tagged with its bank, even an empty one, so a bank never sits in two queues. Otherwise it binds the lowest empty queue and loads the tag at the take. With no such queue the push waits with ready low (`:378-415`).
- **Row image.** Each queue reads the open row of its tag's bank (`:455-462`).
- **Records.** Each queue's head and head2 are placed on the `NUM_BANKS`-wide arrays at the bank its tag names, so the scheduler sees the same per-bank head records as with one queue per bank (`:475-492`).
- **Retire.** A commit or an issue takes 1 off the count of the queue whose head or head2 carries the fired slot (`:417-432`).
- **The ring-ticket gate** (`w_q_ar_gate`, `:336-338`). A read burst takes its return-ring ticket in the handshake that pushes it, and the read record expander asks for the ticket only while the core's `rd_cam_ins_ready_o` is high (`mc_store_bank_fifo.sv:233`, `:309`). That output is "the AR hold is free or leaving" AND `w_q_ar_gate` (`:1143-1144`). With `NUM_QUEUES` at 0 the gate is constant 1 (`:350`). With N above 0 it is `w_ar_ok`, the read side's "`pick_q` found a queue for this bank" (`:409`), and the push ready carries the same term (`:408`). So a burst whose bank has no queue asks for no ticket and is not pushed; the ticket and the push are always taken in the same cycle, and the ring never holds a ticket for a burst the store did not take.
- **Read order.** Reads may issue in any order across queues; the read return ring restores AR order, as for the per-bank form. The archived wrapper hid out-of-turn read records so a plain FIFO could return them; that gate is not built.
- **Checks.** `NUM_QUEUES` must be 0 or 1 to `NUM_BANKS` - 1, and `MERGE_EN` must be 0 with N above 0, each an elaboration error (`:365-370`).
- **Body naming.** Below the queue-domain block the body sizes its arrays with `NQB` and `QBW` where it used `NUM_BANKS` and `BKW`; at `NUM_QUEUES` 0 the values are the same.

`granite_core` passes its `STORE_QUEUES` parameter (default 0) to the storage-plane's `NUM_QUEUES` (`granite_core.sv:66-69`, `:619`); `granite_top_geared` passes `STORE_QUEUES` through (`granite_top_geared.sv:78`, `:557`). `gabbro_core` has the same parameter and connection (`gabbro_core.sv:93-95`, `:713`); `gabbro_top_geared` does not pass it, so gabbro builds 0.

Not measured: area, timing and bandwidth with N above 0. Simulated only by the store and arbiter contract bench at N = 1, 2 and 3.

## Per controller

### Which store each core builds

Each core selects the store with `STORE_BACKEND` in one generate block. Backend 1, this chapter's store, is the default and the product build of granite and gabbro, and the only build of diorite: `diorite_core` has the same `STORE_BACKEND` parameter (default 1, `diorite_core.sv:104`), builds `g_fifo_store` for any non-zero value with the same BANK_PICK check (`:673-676`), and stops elaboration at 0 (`:775`); `diorite_top_geared` passes it through with default 1 (`diorite_top_geared.sv:74`, `:687`). Table SB.12 gives granite and gabbro.

| `STORE_BACKEND` | Generate branch | Module | granite | gabbro |
|---|---|---|---|---|
| 1 (default; in fact any non-zero value on both cores) | `g_fifo_store` | `mc_store_bank_fifo` (the core `mc_bank_fifo_store` inside it) | Yes: every granite build unless overridden (`granite_core.sv:65`, `:614-713`). Needs `SCHED_CORE == BANK_PICK` (`g_bad_core`, `:612-614`) | Yes: every gabbro build (`gabbro_core.sv:92`, `:705-805`). Same check (`:703-706`). The Micro Architect ruled on 2026-12-20 that gabbro stays on the per-bank FIFO store (`perf-efficient-ip/gabbro-ddr3-lpddr3/config/product_config.md`, plane-selection table) |
| 0 (archived 2026-12-27) | `g_no_store` | none; was `mc_xddr2_entry_store` + two `mc_bank_head_records` | Elaboration error (`granite_core.sv:714-719`) | Elaboration error (`gabbro_core.sv:806-811`) |
| 2, 3 (archived 2026-12-27) | none | were `mc_dir_fifo_store` and `mc_tagq_fifo_store` | Build backend 1 (`granite_core.sv:614`) | Build backend 1 (`gabbro_core.sv:705`) |

: Table SB.12: Store backends each core can build

`granite_top_geared` passes `STORE_BACKEND` through with default 1 (`granite_top_geared.sv:77`, `:556`), and the Nexys A7 rig overrides it only when `GRANITE_STORE_BACKEND` is defined (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv:546-547`). `gabbro_top_geared` passes it through with default 1 (`gabbro_top_geared.sv:69`, `:676`), and the Genesys2 rig does not override it (`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv:668-687`).

### `u_fifo_store` per controller

| Item | granite | gabbro |
|---|---|---|
| Instance of `mc_store_bank_fifo` | `granite_core.g_fifo_store.u_fifo_store`, `granite_core.sv:618-696`; the core is `...u_fifo_store.u_store` | `gabbro_core.g_fifo_store.u_fifo_store`, `gabbro_core.sv:710-788`; the core is `...u_fifo_store.u_store` |
| `NUM_QUEUES` = 0 | `STORE_QUEUES` (`granite_core.sv:619`, `:69`) | `STORE_QUEUES` (`gabbro_core.sv:713`, `:95`) |
| `NUM_ENTRIES`: granite 8, gabbro 16 (both 16 until 2026-12-29, memory-controllers MC-065) | 8: `CFG_NUM_ENTRIES`, the scheduler settings file's value since 2026-12-28, equal to `GRANITE_SEAM_N` (`granite_core.sv:620`, `:43`; `granite_sched_cfg.svh:16`; `granite_pkg.sv:37`) | 16: `CFG_NUM_ENTRIES`, with a `DRIFT` comment against granite's 8, equal to `GABBRO_SEAM_N` (`gabbro_core.sv:711`, `:74`; `gabbro_sched_cfg.svh:16`; `gabbro_pkg.sv:61`) |
| `BANK_FIFO_DEPTH`: granite 0, gabbro 8 | 0, the queue is as deep as the pool, 8 (`granite_core.sv:621`, `:77`) | 8, each queue 8 deep under the pool of 16; 0 until 2026-12-29 (`gabbro_core.sv:712`, `:97`) |
| `HEAD2_EN` = 1 | `granite_core.sv:622`, `:78` | `gabbro_core.sv:714`, `:98` |
| `BANK_CAP_MIXED` = 6 | `granite_core.sv:623`, `:92` | `gabbro_core.sv:715`, `:108` |
| `HAS_AGE` = 1 | `granite_core.sv:624`, `:93` | `gabbro_core.sv:716`, `:112` |
| Combining and snarf | Not passed to the storage-plane, which ties them off. The core parameter `STORE_MERGE_EN` (default 0, `granite_core.sv:106`) must be 0: with it, `HAS_SNARF` or `SHARED_ADDR_MAP` set, the core stops elaboration (`g_bad_axi_opt`, `granite_core.sv:487-489`) | The same: `STORE_MERGE_EN` default 0 (`gabbro_core.sv:123`), elaboration error otherwise (`gabbro_core.sv:581-583`) |
| `COL_STRIDE` = `REC_COL_STRIDE` = `(BURST_WORDS * (DW / 8)) >> BYTE_OFFSET_WIDTH`: the columns one DRAM burst covers | `granite_core.sv:625`, `:470` | `gabbro_core.sv:717`, `:564` |
| `AXI_ID_WIDTH` = 8 | `granite_core.sv:626` | `gabbro_core.sv:718` |
| `NUM_RANKS` / `NUM_BANKS` / `COL_WIDTH` = 1 / 8 / 10 | `granite_core.sv:628-629`, `:631` | `gabbro_core.sv:720-721`, `:723` |
| `WR_DATA_BUF_WORDS` = 16 | `GRANITE_WR_DATA_BUF_WORDS` (`granite_core.sv:634`; `granite_pkg.sv:45`) | `GABBRO_WR_DATA_BUF_WORDS` (`gabbro_core.sv:726`; `gabbro_pkg.sv:67`) |
| `HEAD_BYPASS` = 1 | `GRANITE_STORE_HEAD_BYPASS` (`granite_core.sv:635`; `granite_pkg.sv:92`) | `GABBRO_STORE_HEAD_BYPASS` (`gabbro_core.sv:727`; `gabbro_pkg.sv:88`) |
| `AR_DIRECT` = 1 | `GRANITE_STORE_AR_DIRECT` (`granite_core.sv:636`; `granite_pkg.sv:99`) | `GABBRO_STORE_AR_DIRECT` (`gabbro_core.sv:728`; `gabbro_pkg.sv:91`) |
| `POP_REG` = 0 | `GRANITE_STORE_POP_REG` (`granite_core.sv:637`; `granite_pkg.sv:113`). 1 was measured at 100 MHz on the pool-age build (MC-058): same results, worse timing | `GABBRO_STORE_POP_REG` (`gabbro_core.sv:729`; `gabbro_pkg.sv:95`). 1 not measured on gabbro |
| **Differs:** `ROW_WIDTH` | 14 at the core default (`granite_core.sv:630`, `:37`); 13 on the Nexys A7 rig (`granite_char_top.sv:29`, `:631`) | 15 (`gabbro_core.sv:722`, `:68`; `gabbro_pkg.sv:33`) |
| **Differs:** `AXI_DATA_WIDTH` (`DW`) | 128 at the core default (64-bit beat, DFI 1:2); 64 or 128 on the rig (32-bit beat, DFI 1:2 or 1:4) (`granite_core.sv:627`, `:154-155`) | 256 (64-bit beat, DFI 1:4) (`gabbro_core.sv:719`, `:181-182`) |
| **Differs:** `AXI_BEATS_PER_BURST` (`BURST_WORDS`) | 4 at the core default, 1 on the rig (both board geometries) (`granite_core.sv:632`, `:149`) | 1 (`gabbro_core.sv:724`, `:166`) |
| **Differs:** `RD_RET_DEPTH` | 32 at the core and top defaults (`granite_core.sv:633`, `:44`); 64 on the rig (`granite_char_top.sv:615-619`), so the ticket is 6 bits there | 32 in every build (`gabbro_core.sv:725`, `:75`), a 5-bit ticket |
| Write-beat RAM `r_mem` | 32 words of 128 bits at the core default; 8 words of 64 or 128 bits on the rig | 16 words of 256 bits; strobes 16 words of 32 bits |
| Pass-through at the top | `granite_top_geared` carries `BANK_FIFO_DEPTH`, `HEAD2_EN`, `BANK_CAP_MIXED`, `HAS_AGE`, `STORE_MERGE_EN` with the same defaults (`granite_top_geared.sv:57-58`, `:62`, `:81-82`); the rig overrides each only under its own define (`granite_char_top.sv:552-582`) | `gabbro_top_geared` carries the same five (`gabbro_top_geared.sv:74-75`, `:83-84`, `:88`, `:678-679`, `:686-687`, `:691`); the Genesys2 rig overrides none |
| Age threshold input | `granite_core.sv:667`; `granite_top_geared.sv:589` | `gabbro_core.sv:759`; `gabbro_top_geared.sv:729` |
| Row image (rank 0 of the bank timers) | `granite_core.sv:679-680` | `gabbro_core.sv:771-772` |
| Write-data stream to the DFI plane | `granite_core.sv:689-693`, `:1137-1139` | `gabbro_core.sv:781-785`, `:1340-1342` |
| `busy_o` left open; `age_evt_o`; the core's merge counters driven to 0 | `granite_core.sv:694`, `:695`, `:697-698` | `gabbro_core.sv:786`, `:787`, `:789-790` |
| Event registers kept when | `GRANITE_PERF_CNT` = 1 (default 0, `granite_core.sv:111`, `:1194`) | `GABBRO_PERF_CNT` = 1 (default 0, `gabbro_core.sv:128`, `:1466`) |
| Other readers of the head records | The scheduler only | Also the refresh controller's demand term, which ORs every bank's `wr_head.vld` and `rd_head.vld` (`gabbro_core.sv:929-934`; the refresh control chapter), and the restart quiesce counters `r_wr_infl` / `r_rd_infl`, fed by the commit and issue handshakes (`gabbro_core.sv:840-843`; the scheduler chapter) |
| Where the settings come from | Measured on granite (granite TASK-003, MC-058); the pool of 8 by the ruling of 2026-12-29 (MC-065) | Carried from granite and not re-measured on DDR3 (`gabbro_pkg.sv:15-17`), except the pool size and queue depth, measured on the Genesys2 and ruled on 2026-12-29 (MC-065; `gabbro_pkg.sv:55-61`); the pool age was ported on 2026-12-26 at the Micro Architect's request (`gabbro_core.sv:109-112`) |

: Table SB.13: The store instance, per controller

diorite's instance, added on 2026-12-29 (memory-controllers MC-066), follows gabbro's line for line; Table SB.36 gives its sources and the two things that differ from gabbro.

| Item | diorite |
|---|---|
| Instance of `mc_store_bank_fifo` | `diorite_core.g_fifo_store.u_fifo_store`, `diorite_core.sv:678-756`; the core is `...u_fifo_store.u_store` |
| `NUM_QUEUES` = 0 | `STORE_QUEUES` (`diorite_core.sv:681`, `:107`) |
| `NUM_ENTRIES` = 16 | `CFG_NUM_ENTRIES`, with a `DRIFT` comment against granite's 8, equal to `DIORITE_SEAM_N` (`diorite_core.sv:679`, `:96`; `diorite_sched_cfg.svh:18`; `diorite_pkg.sv:67`) |
| `BANK_FIFO_DEPTH` = 8 | `diorite_core.sv:680`, `:110` |
| `HEAD2_EN` = 1, `BANK_CAP_MIXED` = 6, `HAS_AGE` = 1 | `diorite_core.sv:682-684`, `:111`, `:119`, `:122` |
| `COL_STRIDE` = `REC_COL_STRIDE` | `diorite_core.sv:685`, `:536` |
| **Differs from gabbro:** `NUM_BANKS` = 16 | The flat bank index {BG, BA}, 4 bank groups of 4 banks (`diorite_core.sv:689`, `:87`; `diorite_pkg.sv:40`). 16 write queues and 16 read queues, 32 `gaxi_age_fifo_sync` instances where gabbro has 16; the pool age is the oldest across 32 queue heads. The core stops elaboration on any other DDR4 geometry (`g_bad_geo`, `diorite_core.sv:400-402`) |
| `NUM_RANKS` / `COL_WIDTH` / `ROW_WIDTH` = 1 / 10 / 15 | `diorite_core.sv:688`, `:690-691`; `diorite_pkg.sv:39`, `:42-43` |
| `AXI_DATA_WIDTH` (`DW`) = 256, `AXI_BEATS_PER_BURST` (`BURST_WORDS`) = 1 | 64-bit beat, DFI 1:4, 32-bit device, BL8 (`diorite_core.sv:687`, `:692`, `:166`; `diorite_pkg.sv:45-50`) |
| `RD_RET_DEPTH` = 32 | `diorite_core.sv:693`, `:97`: a 5-bit ticket of the axi4-plane's read return ring (`RD_RETURN_RING` 1, `diorite_core.sv:567`) |
| `WR_DATA_BUF_WORDS` = 16, `HEAD_BYPASS` = 1, `AR_DIRECT` = 1, `POP_REG` = 0 | `diorite_core.sv:694-697`; `diorite_pkg.sv:71`, `:82-84` |
| Pass-through at the top | `diorite_top_geared` carries `STORE_BACKEND`, `BANK_FIFO_DEPTH`, `HEAD2_EN`, `BANK_CAP_MIXED`, `HAS_AGE` with the same defaults (`diorite_top_geared.sv:74-76`, `:81`, `:84`, `:687-689`, `:693-694`) |
| Age threshold input | `diorite_core.sv:727`; `diorite_top_geared.sv:737` (`SCHED_POLICY.age_thresh`, reset 4) |
| Write-data stream to the DFI 4.0 plane; `busy_o` open; `age_evt_o` | `diorite_core.sv:749-755` |
| Event registers kept when | `DIORITE_PERF_CNT` = 1 (default 0, `diorite_core.sv:129`, `:1456`) |
| Other readers of the head records | The DDR4 refresh controller's and the ZQ controller's demand term, which ORs every bank's `wr_head.vld` and `rd_head.vld` (`diorite_core.sv:900-902`, `:919`, `:958`). **Differs from gabbro:** no restart quiesce counters (`CFG_RESTART_QUIESCE` 0; the DDR4 init sequencer has no restart quiesce, MC-066) |
| Where the settings come from | Carried from gabbro and not measured: diorite has no model run, no synthesis, no timing and no board (`diorite_pkg.sv:63-67`). A 16-bank device may need a pool of 32 (the `DRIFT` comment, `diorite_sched_cfg.svh:18`) |

: Table SB.36: The store instance in diorite

The shared figures of this chapter are drawn at granite's and gabbro's 8 banks (16 queues). On diorite read every "8 banks" as 16 and every "16 queues" as 32; nothing else in the figures changes.

### Archived: `STORE_BACKEND = 0` (granite and gabbro; diorite never built it)

Backend 0 was the flat pool: `mc_xddr2_entry_store` with two `mc_bank_head_records`. The Micro Architect ruled on 2026-12-27 that it is not an approved storage plane, and it was archived the same day. The module is in `common-ip/rtl/fub/archive/mc_xddr2_entry_store.sv` and its filelist in `common-ip/rtl/filelists/archive/`. Both cores now stop elaboration with a `$error` when `STORE_BACKEND` is 0 (`granite_core.sv:714-719`; `gabbro_core.sv:806-811`), and neither core's filelist compiles the module. The only remaining user is the store and arbiter contract bench (`common-ip/dv/filelists/mc_store_arbiter_macro.f`), which compiles the archived file for its entry-store and FR-FCFS cells.

### Archived: `STORE_BACKEND = 2` and `3`, and the plain return FIFO

`mc_dir_fifo_store`, `mc_tagq_fifo_store` and `mc_rd_return_fifo` were archived on 2026-12-27 by the Micro Architect's ruling (`common-ip/rtl/fub/archive/`). `granite_core` no longer has a branch for either backend: any non-zero `STORE_BACKEND` builds `mc_store_bank_fifo` (`granite_core.sv:614`). The budget form they served is now this store with `NUM_QUEUES` above 0 (section "Queue count: `NUM_QUEUES`"). `mc_rd_return_ring` stops elaboration when `RET_FIFO` is 1 (`mc_rd_return_ring.sv:462-465`), so every build returns reads through the ring.

## Measured on granite

Everything in this section was measured on granite (DDR2, Nexys A7 board, granite's 285-cell characterization suite). None of it is a gabbro result. All of it was measured at 16 entries per direction (queues 16 deep, a 5-bit age that clamps at 31), before memory-controllers MC-065; the measurements at a pool of 8 are in the section "Pool size and queue depth (MC-065, 2026-12-29)".

**The pool age** (memory-controllers MC-058, 2026-12-26). On the 285-cell characterization suite every cell is 0 mismatched; against ages off (`granite_char_perf_mc058_a0.csv`), means over the 285 cells: total bandwidth 619.75 -> 619.04 MB/s, mean read latency 56.52 -> 54.51 cycles, worst read latency 88.44 -> 83.55 cycles (`granite_char_perf_mc058_ret.csv`). With the retirement taken in the cycle of the fire the means were 619.11 MB/s, 54.36 and 82.53 cycles (`granite_char_perf_mc058_fifo.csv`); the registered strobe costs 0.15 cycles of mean and 1.02 cycles of worst read latency, 147 cells identical. Of that same-cycle run, 221 cells are bit-identical to an exact youngest age (a max over the queues' youngest entries), so the register's overstatement costs nothing measurable. Routed on the board top at 018d6c6ce: 75 MHz WNS +0.420 ns, 100 MHz +0.006 ns (the Area, Timing and Status chapter of the granite book).

**Board pass, area, seeds and queue depth after the push of 018d6c6ce** (MC-058 tracker item, 2026-12-26). Board, 285 cells at 75 and 100 MHz, 0 mismatched; against the 12-21 pass on older RTL, means over the cells (bandwidth over all 285, read latency over the 282 that read in both passes; `char_granite_board_mc058_old_vs_new_2026-12-26.csv`): 75 MHz total 602.1 -> 619.2 MB/s, read latency mean 63.6 -> 61.4, mean of the per-cell maximum 95.9 -> 91.4 cycles; 100 MHz total 807.0 -> 830.1 MB/s, 63.9 -> 61.3, 99.2 -> 95.1. The bandwidth gain is nine `every/col_major` cells where the 12-21 board ran older RTL (cause not traced). Routed: 75 MHz WNS +0.420 ns; 100 MHz +0.006 ns (met, inside the 0.2 ns placement spread). ASAP7, acdf31cdd -> 018d6c6ce, counters off: controller 27,195.1 -> 29,823.2 um2, flops 26,318 -> 28,244, all of it the 16 bank queues (one queue 79.5 -> 258.3 um2, 97 -> 208 flops): the age FIFO carries a 5-bit age, a flag and a valid per slot with a per-slot decrement, and reads the head and the two records behind it through 16-to-1 muxes. Seeds 1..3, 285 cells, 0 mismatched: bandwidth unchanged and read latency lower with the age at every seed. Queue depth, suite at depth 16: the deepest write queue exceeds 8 in 103 cells and reaches 15-16 in 78; read exceeds 8 in 99 and reaches 15-16 in 68; about 9 % of pushes found the queue at 8 or more; the cells that fill are single-bank streams. What a shallower queue costs was not priced (`granite_char_perf_mc058_qdepth.csv`).

**`SCHED_POLICY.age_thresh` = 4** is the value granite's suite chose; the comparisons quoted in the field's description in both RDL files were taken on granite.

### 100 MHz on the age path: what was measured on granite (MC-058)

The registered retirement strobe is option (c) of four forms measured on 2026-12-25 and built on the Micro Architect's ruling of 2026-12-26. The other three are recorded here; none is in the tree. "The same-cycle form" below is the tree before the ruling, with `age_dec` taken straight from the fire.

**The same-cycle form.** One strobe, `age_dec`, reached all 16 FIFOs at the same edge as the pop of the queue whose head retires. At 100 MHz it failed by 0.231 ns on 62 endpoints, 47 inside the bank FIFOs (`board_fifo/reports100`). The worst path, cell by cell: the pick's winner register `r_win_pair`, six levels of pick logic, the fire strobe, `age_dec`, then the pushed age `w_new_age` (fanout 259), then the written entry's age and age-0 flag. The FIFO does not decrement an entry written at the same edge as `age_dec`; its header leaves that to the writer. So the store picks the pushed age, `r_young` when a retirement lands at that edge and `r_young` + 1 otherwise, and that choice waited on the late fire strobe and then fanned out to every queue's write.

**(a) Always push `r_young` + 1** (0 into an empty pool, clamped at 31). The same-edge term leaves the pushed age, which then comes off registers only; `age_dec` still reaches every entry with the pop and still steps `r_young` when nothing is pushed. An entry pushed at a retirement edge sits one higher than the strict rule. Store only, one line. **Measured and rejected** (2026-12-25, `granite_char_perf_mc058_pushp1.csv`, `board_pushp1`): 100 MHz +0.005 ns with 0 failing endpoints, but 255 of the 285 cells are identical to ages off and mean read latency is 56.45 cycles against 56.52 with ages off (the same-cycle form 54.36). Under load a push and a retirement share most edges, so `r_young` rises by one per push and never takes the retirement off; it climbs to 31 and clamps, new entries need about 31 retirements to reach age 0, and heads are almost never aged. The overstate is not bounded, unlike `r_young`'s in the built form.

**(b) The FIFO decrements the entry being written.** The writer always gives `r_young` + 1; an entry written at the same edge as `age_dec` is stored one lower, saturating, so the age stays exact and `r_young` cannot drift. This is the Micro Architect's direction of 2026-12-25: the pushed age comes from the youngest flops, and the retirement only decrements every valid age, the entry being written included. The change to `gaxi_age_fifo_sync` is one parameter, `WR_AGE_DEC` (default 0); the store sets it to 1. **Measured, not taken** (2026-12-25, `granite_char_perf_mc058_wragedec.csv`, `board_wragedec`; worktree only). Suites clean; all 285 cells identical to the same-cycle form, so the age is exact. 100 MHz routed -0.417 ns on 641 endpoints (409 on the FIFOs' age registers), worse than the same-cycle form. The worst path is now the retirement itself: `r_win_pair`, six levels of pick logic to the fire strobe, `age_dec`, then two LUTs into the entry (8 levels, 9.5 ns, 84 % route). The retirement is the pick's fire of that cycle, not a signal off a register, and it has to reach 16 x 16 entries; the pushed-age mux was hiding that, not causing it. Only a retirement strobe that is separate from the pop, (c), makes the decrement a shallow path.

**(c) The retirement strobe from a register** (built). One flop, `r_age_dec`, feeding the FIFOs and `r_young`, so every reader sees a retirement one cycle late. Suites clean; 285 cells, 0 mismatched, 149 identical to the same-cycle form; means over the 285 cells against the same-cycle form: bandwidth 619.11 -> 619.04 MB/s, mean read latency 54.36 -> 54.51 cycles, worst read latency 82.53 -> 83.55 cycles (`granite_char_perf_mc058_fifo.csv`, `granite_char_perf_mc058_agedecreg.csv`; the 68 cells of the `every` group: mean read latency 63.84 -> 64.25 cycles; largest bandwidth fall `every` `bank_interleave/col_major_interleaved_bl4`, 1,134.1 -> 1,123.9 MB/s). 100 MHz routed +0.005 ns, 0 failing endpoints (44,352 LUT, `board_agedecreg`): met, but inside the 0.2 ns placement spread, so not a predictable closure under the Micro Architect's timing rule (2026-11-08).

**What none of them fixes.** The pick's own class select (`r_win_pair` to `r_win_cls`, -0.230 ns in the same-cycle form) and the test generator's read engine (-0.050 ns) are not age logic; 100 MHz needs a structural fix there as well.

### How often the age rule decides: measured on granite (MC-058, 2026-12-26)

Asked by the Micro Architect: the age rule was designed for orderly flow, where every age is distinct and one head sits at age 0. How often does the pool leave that case? The pool-age counters (the performance counters chapter) answer it from the controller's own registers. The perf proxy snaps them around each of the 285 char cells (`granite_char_perf_mc058_agecnt.csv`, columns `age_*`).

Each retirement is one of three cases, by the flags the pick reads in that cycle:

- **At age 0.** The retired head carried the age-0 flag: in age order.
- **No head flagged.** No head was at age 0. The retirement strobe is a register (`r_age_dec`), so after a pop the next-oldest entry shows age 1 for one more cycle. A column in that cycle finds nothing flagged.
- **Passed over.** Another head was at age 0 and the pick retired a different one. The pick is first-ready-first-served and age only breaks ties inside a class, so a head that is not ready (row closed, timing not met, other direction) is passed.

| Profile | Cells | Retirements | At age 0 | No head flagged | Passed over | Ties at age 0 | Cycles with 2+ heads at 0 | Most heads at 0 |
|---|---|---|---|---|---|---|---|---|
| `half_gap` | 48 | 98,304 | 59.4 % | 40.6 % | 0.0 % | 0.0 % | 0.0 % | 1 |
| `half_burst` | 24 | 1,536,000 | 30.1 % | 69.5 % | 0.5 % | 0.0 % | 0.0 % | 1 |
| `half_burst8` | 24 | 6,144,000 | 37.8 % | 38.2 % | 24.0 % | 6.2 % | 11.5 % | 4 |
| `half_threads` | 96 | 19,968,000 | 39.3 % | 32.7 % | 27.9 % | 8.5 % | 16.0 % | 4 |
| `every` | 68 | 2,998,264 | 32.9 % | 40.8 % | 26.4 % | 16.4 % | 43.5 % | 5 |
| `concurrent` | 8 | 49,152 | 38.0 % | 25.8 % | 36.2 % | 11.0 % | 19.3 % | 3 |
| `multigen` | 8 | 81,920 | 30.8 % | 31.0 % | 38.1 % | 14.4 % | 29.2 % | 3 |
| `windows` | 9 | 172,032 | 43.0 % | 15.7 % | 41.3 % | 20.8 % | 30.2 % | 3 |
| All | 285 | 31,047,672 | 38.0 % | 36.3 % | 25.7 % | 8.4 % | 15.6 % | 5 |

: Table SB.14: granite: retirements by age case, per char profile (percent of retirements; the cycle column is a percent of the cycles with any head at age 0)

"Ties at age 0" is the part of the at-age-0 retirements that had a second head at age 0 beside them, so the pick's rotation chose.

| Most heads at age 0 in the cell | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| Cells (of 285) | 115 | 44 | 87 | 28 | 11 |

: Table SB.15: granite: cells by the most queue heads ever at age 0 together

**The second record (head2).** The FIFO exposes each queue's head and the record behind it, and the pick reads both. Inside one queue the ages rise from head to tail, so a second record at age 0 means two entries of the same queue are aged.

| Profile | Cells with a second record at age 0 | Retirements whose queue's second record was at age 0 | Cycles with a second record at age 0 (of the cycles with any head at 0) |
|---|---|---|---|
| `half_gap` | 0 of 48 | 0.0 % | 0.0 % |
| `half_burst` | 12 of 24 | 0.4 % | 0.4 % |
| `half_burst8` | 24 of 24 | 1.2 % | 2.9 % |
| `half_threads` | 96 of 96 | 3.8 % | 9.1 % |
| `every` | 49 of 68 | 10.5 % | 34.8 % |
| `multigen` | 8 of 8 | 21.0 % | 88.1 % |
| `windows` | 9 of 9 | 30.7 % | 80.4 % |
| `concurrent` | 8 of 8 | 31.7 % | 89.6 % |
| All | 206 of 285 | 4.0 % | 9.9 % |

: Table SB.16: granite: the second record at age 0, per char profile

In the three profiles closest to mixed traffic (`concurrent`, `multigen`, `windows`) a second record is aged in 80 to 90 % of the cycles that have any aged head. The overall 9.9 % is low only because the single-stream profiles carry most of the retirements.

What the numbers say:

1. **Several heads at age 0 is common, not an edge.** 170 of 285 cells reach two or more, up to five. A second head reaches age 0 only through a passed-over retirement (the store rule above), and one retirement in four is passed over. The rotation among aged heads is therefore doing real work: 8.4 % of all retirements are decided by it.
2. **Orderly flow holds where it should.** 75 cells have no passed-over retirement at all, and the single-stream profiles (`half_gap`, `half_burst`) never show two heads at age 0.
3. **The registered strobe blinds the rule on a third of the columns.** 36 % of retirements see no flagged head, and in a single back-to-back stream (`half_burst`) it is 70 %. In those cycles the class pick falls back to plain rotation. This is the cost of option (c) above, the price paid for the shallow decrement path; it was known as "one cycle late" but had not been counted until now.
4. **Under mixed traffic the aged entries pile up inside one queue.** The second record is aged most of the time there, so the age flag on head2 is live information for the pick's cost function, not a rare case.
5. **The passed-over share peaks at half.** The worst cells are the interleaved column streams (`col_major_interleaved_*`) at 50 %: two streams alternating, where the ready head is the younger one every other column.

Caution on reading this, per the Micro Architect's standing note: these are the generators' patterns, not real traffic. The cells with one stream say little about a cache's mixed traffic; the `concurrent`, `multigen` and `windows` rows (36 to 41 % passed over) are the closest to it.

The counters do not move the suite: against `mc058_ret` every bandwidth, cycle-count and latency column is identical in all 285 cells with 0 mismatches. Only the write back-pressure percentage differs (179 cells, at most 0.26 points, mean 0.015), because the snap and readback accesses between cells shift where the meter window starts.

The same check at the top level (`test_granite_top_perf`, three windows; the stimulus is seeded per run, so the counts move a few percent between runs): one read at a time retires 512 of 512 at age 0; a 96-read storm on 16 ids passes over 298 of 768; mixed reads and writes pass over 667 of 1,024, with up to three heads at age 0.

## Measured on gabbro

Everything in this section was measured on gabbro (DDR3, Genesys2 board). Source: the last section of the MC-058 tracker item, "gabbro board pass with the age on (`sku100mc058`)", 2026-12-26. All of it was measured with a pool of 16 entries per direction and 16-deep queues, before memory-controllers MC-065; the measurements at the other sizes, and at the pool of 16 with 8-deep queues that gabbro builds now, are in the section "Pool size and queue depth (MC-065, 2026-12-29)".

- **Simulation, at the port** (2026-12-26, clean builds): gabbro top 39 passed (the perf test equals the store probe on every age and depth register); the Genesys2 harness suite 8 passed.
- **Board build** at b8c1131c8, 100 MHz on the Genesys2: routed WNS +0.676 ns, WHS +0.031 ns; controller 15,721 LUT / 11,827 flops, of which the store 6,433 LUT / 4,042 flops. The gate (`make sim`) 24 passed.
- **Board characterization**, eight profiles at txn-scale 4000: 189 cells OK, 0 mismatched. Against gabbro's 12-21 pass (`sku100b21`), means over 189 cells: total 2616.0 -> 2614.4 MB/s; read latency mean 101.1 -> 100.2 cycles, worst 173.3 -> 170.1. Six cells fell by more than 2 % (largest `every/bank_interleave/col_major_interleaved_bl8_multiid`, 4057.2 -> 3824.1), four rose (largest `every/bank_interleave/row_major_bl16`, 3215.4 -> 3751.7). Mean latency lower in 30 cells, higher in 17 of 186; `half_gap/defaults/half_pair_gap5` rose 118.6 -> 159.7, not traced. Other shared-RTL commits landed between the two passes, so this is not a pure age comparison; gabbro has no board knob for `HAS_AGE`.
- **Queue depth** (queues 16, thresholds 8 / 8): the write queue exceeds 8 in 92 cells and the read queue in 99; of 122,235,712 retirements, 24,341,265 write pushes and 24,179,220 read pushes met a queue holding 8 or more.
- Per-cell table: `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/results/csv/char_gabbro_board_mc058_old_vs_new_2026-12-26.csv`. The board host records `PERF_AGE_*` / `PERF_QDEPTH_*` per window in the `_perf` CSVs.

Not measured on gabbro:

- An ages-on against ages-off comparison in simulation or on the board (the 56.52 -> 54.51 cycle mean read latency figure is granite's).
- Whether the same-cycle form of the retirement strobe would close timing on the Genesys2 build.
- `SCHED_POLICY.age_thresh` values other than the reset 4.
- The breakdown of retirements by age case (the equivalent of Tables SB.14 to SB.16). The counters are recorded per window in the board CSVs named above; the analysis has not been written up for gabbro.
- ASAP7 area for gabbro with the age column.
- ASAP7 or controller-only area at the pool of 16 with 8-deep queues; only the whole board design is recorded (Table SB.30).
- A simulation run at pool 12; that size ran on the board only.
- The on-board counters of any cell but `every/bank_interleave/row_major_bl8` at the four store sizes (Table SB.31).

## Considered and not taken: removing the read return ring (MC-059)

The Micro Architect's ruling, 2026-12-27: the ring stays. The storage-plane and the axi4-plane are as the sections above and the axi4-plane chapter describe them; nothing in this section is built. It records what was modelled and why the ring is kept.

The alternative was to issue the id with the read, return R in issue order through a plain FIFO (`mc_rec_rd_return`), and keep reads of one id in AR order with a gate in the store. Inside one bank the queue already keeps that order, so the gate acts only between banks: a read head whose id has an older read still queued in another bank holds its column until that read has issued. The ring needs no such gate, because it takes columns in any order and puts the data back in AR order.

### Model results (Ramulator2, granite at 75 MHz, 2026-12-26)

Ring as built (`..._gate_col_2026-12-26.csv`, the `_ids` configurations) against the ring removed (`..._gate_soon2_2026-12-26.csv`), both `model_mc059_ring_removal_sku75_*` files in `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/csv/`, over the 28-cell `everything` suite: bandwidth and mean read latency are means over the cells, worst read latency is the largest of the 28 cells. Bandwidth in MB/s, latency in MC cycles.

| Preset | Write, ring | Write, removed | Read, ring | Read, removed | Mean read latency, ring | Removed | Worst read latency, ring | Removed |
|---|---|---|---|---|---|---|---|---|
| defaults | 448.3 | 448.3 | 462.8 | 466.3 | 32.6 | 27.3 | 496.5 | 496.5 |
| bank interleave | 452.7 | 452.9 | 462.9 | 439.5 | 50.3 | 34.6 | 1040.5 | 1006.5 |
| close page | 452.9 | 452.9 | 468.3 | 471.4 | 32.5 | 27.4 | 496.5 | 496.5 |
| open page | 452.9 | 452.9 | 468.3 | 471.4 | 32.5 | 27.4 | 496.5 | 496.5 |

: Table SB.17: Model: the return ring against the ring removed, per preset

On the defaults, close-page and open-page presets no cell loses more than 2 percent of read bandwidth and one gains (`col_ilv_s4_bl8`, 490.8 to 579.0). On the bank-interleave preset eleven cells lose more than 2 percent and two gain:

| Cell (bank interleave) | Read, ring | Read, removed |
|---|---|---|
| `col_major_bl16` | 574.8 | 377.8 |
| `col_ilv_s4_bl8` | 574.8 | 377.8 |
| `col_ilv_s2_bl8` | 574.8 | 459.9 |
| `col_major_interleaved_bl8` | 574.8 | 503.7 |
| `col_major_interleaved_bl16` | 574.7 | 532.5 |
| `col_major_interleaved_bl4` | 574.8 | 542.0 |
| `rw30_bl8` | 324.7 | 297.2 |
| `mixed_bl4` | 185.7 | 176.4 |
| `mixed_bl16` | 187.4 | 181.4 |
| `mixed_bl8_t2` | 133.3 | 125.1 |
| `rw70_bl8` | 139.3 | 131.3 |
| `mixed_bl8` | 181.3 | 300.6 |
| `mixed_bl8_t8` | 186.6 | 196.6 |

: Table SB.18: Model: bank-interleave cells that move more than 2 percent

Why these lose: every generator in the suite uses one AXI id, and on the bank-interleave map consecutive reads of that id land in different banks. The ring let their columns go in any order; the gate holds them to AR order across the banks.

Forms of the gate tried, same suite, mean read MB/s on defaults and on bank interleave (ring: 462.8 and 462.9):

| Form | Defaults | Bank interleave | Note |
|---|---|---|---|
| Gated heads always request | 418.0 | 388.1 | `col_major_interleaved_bl4` 570.7 to 230.0 |
| Request with at most one older read | 454.0 | 314.2 | |
| Request with at most two older reads, no front test | 466.3 | 409.9 | bank-interleave `mixed_bl16` 187.4 to 10.1 |
| At most two, front at its column (the form in Tables SB.17 and SB.18) | 466.3 | 439.5 | |

: Table SB.19: Model: forms of the gate

### Why the ring is kept

On the bank-interleave map consecutive reads of an id land in different banks, and a read that needs a row change stalls the columns of the reads behind it; the ring lets those columns fill the wait. Two further points were left open and are not pursued: the count of two in the gate was sensitive (`col_major_interleaved_bl4` on defaults: 574.8 at two, 457.5 at three, 254.6 at seven), and traffic with several ids per master, which the gate would hold less, was not modelled.

## Open questions and stale comments

1. **`mc_bank_fifo_store` header describes an older age form.** `:57-72` says the pushed age is "one above the largest `youngest` across the queues" and that `SCHED_POLICY.age_thresh` "is the enable (non-zero) and its magnitude is not read". The body uses the single register `r_young`, not the FIFOs' `youngest` outputs (`:1296-1316`; `youngest` is unconnected at `:1344`, `:1368`), and the magnitude is read as the aged-head bound (`:1515-1538`). The body's own comment block (`:1268-1294`) is correct; the header is stale.
2. **`age_evt_o` port comment.** `:314-318` says the events are "'0 at HAS_AGE 0". The pool-age fields are, but the queue-depth fields added on 2026-12-26 are driven from `r_wq_cnt` / `r_rq_cnt` with no `HAS_AGE` term (`:1554-1558`, `:1589-1594`, `:1608-1613`). The comment predates the queue-depth fields.
3. **`mc_age_evt_t.heads0` range comment.** `common-ip/rtl/includes/mc_common_pkg.sv:413` gives the range as "0 .. 32"; the store sums one flag per write queue and one per read queue (`:1614-1616`), so with 8 banks the range is 0..16.
4. **`gaxi_age_fifo_sync` header disagrees with itself on `youngest`.** `rtl/amba/gaxi/gaxi_age_fifo_sync.sv:30-35` reads as the largest age among the valid entries; the feature list and the code make it the age of the last entry pushed (`:67-71`, `:356-363` of that file). No effect in either controller, where the output is unconnected.
5. **`mc_head_rec_t` comment says the record has no hit flag.** `common-ip/rtl/includes/mc_common_pkg.sv:131-134` lists "any hit/miss flag" among what is deliberately not in the record; the struct carries `hit` (`:158-166`) and the pick reads it.
6. **The `age_thresh` description quotes granite's measurements without saying so** (gabbro). Since memory-controllers MC-063 the description is one text for every controller, `common-ip/regs/mc_sched_csr.rdl:123`; it says "Reset 4 on the perf-efficient class" and gives "against 0 on the 285-cell char suite, bandwidth 0.999x and read latency mean 0.955x" and the 1 / 16 / 64 comparisons; they were taken on granite. The same text says an entry is pushed at "the largest live age across ALL bank queues", which is the rule the single `r_young` register approximates, not what the RTL computes when the youngest entry has retired (`:1306-1316`), and "unless a retirement lands at the same edge", which with the registered strobe is the retirement of the previous cycle (`:1301-1305`).
7. **`r_young` under a push and a retirement on most edges.** `r_young` is loaded on any push and stepped down only on a retirement with no push in the same cycle (`:1312-1316`: the push branch wins); on a retirement edge the pushed age is `r_young` itself (`:1308`), so the register then holds. It can only rise to the clamp (`:1309`; 15 at granite's 8 entries, 31 at gabbro's 16 and at the 16 entries of granite's measurement) if pushes outnumber the retirements they coincide with. granite's option (a) measurement shows what the clamp costs when it is reached; how far `r_young` drifts above the youngest live age in the built form has no measurement on either controller.
8. **Head2 aged flag depends on the head's wait counter.** `:1686` and `:1720` AND the first peek's age-0 flag with the queue's one counter, which counts the head's cycles at age 0. After a pop the counter clears (`:1528`, `:1530`), so the new head, which may already have been at age 0 as head2, waits `age_thresh` - 1 cycles again before it is aged. Whether that restart is intended is not stated in the RTL.
9. **The bypassed read head carries no age flag for one cycle.** With `HEAD_BYPASS` the record of a read entering an empty queue is rebuilt from `'0` (`:1723-1730`), so `age_exceed` is 0 in that cycle even when the entry was pushed at age 0 into an empty pool. With `age_thresh` at 4 the head could not be aged that early anyway; at `age_thresh` 1 it could. Not stated in the RTL whether this is intended.
10. **`WR_DATA_BUF_WORDS` and the `*_ENTRY_STORE_DEPTH` constants.** `WR_DATA_BUF_WORDS` = 16 is passed by both cores and unused (`:163`), although `gabbro_pkg.sv:64-67` describes it as write-data staging to "re-derive at gabbro board bring-up". `GABBRO_ENTRY_STORE_DEPTH` = 8 (`gabbro_pkg.sv:62`) is read by nothing in gabbro_core or `gabbro_top_geared`; `GRANITE_ENTRY_STORE_DEPTH` = 8 (`granite_pkg.sv:38`) has no reader under granite's `rtl/` either.
11. **Store depth on gabbro: ruled 2026-12-29** (gabbro). The depth was carried from granite at 16 and not derived on DDR3, and the gabbro board pass at 16 showed queues deeper than 8 in about half the cells. The Micro Architect first ruled 8 entries for every controller that uses this store, then, on the gabbro board trials, "Pool 16, queues 8 deep" for gabbro (memory-controllers MC-065; section "Pool size and queue depth (MC-065, 2026-12-29)"). `GABBRO_SEAM_N` is 16 (`gabbro_pkg.sv:61`) and the comment above it gives the ruling and its two board numbers (`gabbro_pkg.sv:56-60`). Still open: the ruled size cost 0.2 percent of total bandwidth on the board although about half the cells ran queues deeper than 8 at 16 / 16; which cells pay for the 8-deep cap has been read only at the group level (`every` and `windows`).
12. **Ticket width differs between the two board builds.** granite's rig builds `RD_RET_DEPTH` 64 and gabbro's 32, so the read slot's ticket is 6 bits on granite's board and 5 on gabbro's. This is a width only. Since 2026-12-29 the two board builds also differ in the pool (granite 8, gabbro 16), which is a ruled difference (section "Pool size and queue depth (MC-065, 2026-12-29)"); the queue depth is 8 in both.
13. **granite_core comment on backend 1.** `granite_core.sv:614` selects the FIFO store for any non-zero `STORE_BACKEND`, while the `$error` text at `:613` speaks only of the value 1 (the parameter comment at `:52-63` says 2 and 3 build backend 1); `gabbro_core.sv:705` does the same for any non-zero value.
14. **Comments that still name the blocks in front of the core before 2026-12-27.** The core's header describes the admission hold in terms of the intake's meta FIFOs (`:97-109`) and the B queue comment speaks of "chopped" host bursts (`:1787-1792`). Neither changes behaviour.
15. **The write record's `skip`, `keep` and `first` are not read by this storage-plane** (`mc_store_bank_fifo.sv:349`). The axi4-plane pads every write burst to a whole burst before it arrives, so the storage-plane needs no write window. Recorded so the unused fields are not taken for a missing connection.
16. **`aw_push_qos_i` / `ar_push_qos_i`.** The expanders carry the record's QoS to the core (`mc_store_bank_fifo.sv:274`, `:303`). The core does not read either (they are in its unused list, `:1807-1808`), and the head record carries no QoS field (Table SB.7): QoS does not order anything in this storage-plane.
17. **One burst per cycle from an expander is an upper bound, not a measurement.** An expander offers its next burst in the cycle after the previous one is taken (`mc_store_bank_fifo.sv:164`, `:182-185`); whether the core's hold takes one every cycle depends on the admission of the burst in front (Table SB.8). No measurement of the push rate with the expanders exists for either controller; the "Measured on" sections were taken before the expanders, with the previous blocks pushing one burst at a time into the same core.
