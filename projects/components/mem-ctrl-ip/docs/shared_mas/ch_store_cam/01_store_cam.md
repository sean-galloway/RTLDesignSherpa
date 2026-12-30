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


# The storage-plane: `mc_store_cam`

`mc_store_cam` (`common-ip/rtl/macro/mc_store_cam.sv`) is the record CAM storage-plane, one of the two approved storage-planes; the other is `mc_store_bank_fifo`. It sits between the axi4-plane and the scheduler plane. It takes the axi4-plane's record interface, which is the same for every storage-plane, and keeps every accepted request as **records** in two pooled CAMs: the write record CAM `mc_rec_wr_cam` and the read record CAM `mc_rec_rd_cam`. One record is one page chunk of one AW or AR; it covers one or more DRAM bursts and issues them one at a time, in column order. Two `mc_bank_head_records` instances turn the records into per-bank head records, which are all the scheduler reads to pick a command. The write CAM also holds the write data and streams it to the DFI plane.

pumice, scoria and andesite build it (scoria and andesite since 2026-12-27, memory-controllers MC-060). Table SC.13 gives pumice's and andesite's instances; each book's own chapter "`mc_store_cam` as <controller> builds it" gives that controller's instance and values.

## Block diagram

### Figure SC.1: `mc_store_cam`: the record registers, the two record CAMs and the head records

![mc_store_cam: the record registers, the two record CAMs and the head records](../assets/graphviz/store_cam_overview.png)

**Source:** [store_cam_overview.dot](../assets/graphviz/store_cam_overview.dot)

Write is on the left and read on the right. Read each side from the top: a record arrives from the axi4-plane, waits in the storage-plane's record register and is inserted into its CAM; the CAM's per-slot vectors and events feed its head-record stage; the head records leave at the bottom bar to the scheduler plane. The scheduler's fire (top centre) comes back into both CAMs: a write commit or a read issue, one DRAM burst each.

The two sides differ in three places. The write CAM also takes the W beats, holds them in block RAM and streams them to the DFI plane, and it returns one B per AW to the axi4-plane (the green edge). The read CAM carries the same-id gate and hands one return entry per issued burst to the axi4-plane's return FIFO (`rd_alloc_*`). The read head-record stage sends the issuing-entry one-hot back up to the read CAM (the two-headed edge).

**This chapter is shared.** It describes the module once, controller-neutral, for every controller that builds it (the Micro Architect, 2026-12-27: a plane built the same way by several controllers has one set of Markdown files and one set of figures). The values a controller passes, its instance and its measurements are in that controller's book: for pumice, the chapter "`mc_store_cam` as pumice builds it". The figures of this chapter are drawn with pumice's board values where a number is needed (16 records per CAM, 16 data slots, 8 banks, one AXI beat per DRAM burst); the text gives the parameter behind each number.

Citations are `file:line`, read in the working tree of 2026-12-27 (commit `ae51a748f` plus the single axi4-plane change of that day). Short forms used in this chapter: `sc:N` is `common-ip/rtl/macro/mc_store_cam.sv`, `wr:N` is `common-ip/rtl/fub/mc_rec_wr_cam.sv`, `rd:N` is `common-ip/rtl/fub/mc_rec_rd_cam.sv`, `hr:N` is `common-ip/rtl/fub/mc_bank_head_records.sv`, `pkg:N` is `common-ip/rtl/includes/mc_common_pkg.sv` and `rpkg:N` is `common-ip/rtl/includes/mc_rec_pkg.sv`. Paths are relative to `projects/components/mem-ctrl-ip/`.

What is in front of the storage-plane (the AXI4 intakes, the page split, the write padder, the aggregation CAM, the read return) is the axi4-plane chapter. What the scheduler does with the head records is the scheduler chapter.

**What the storage-plane does not do.**

- **It does not pad.** W beats arrive as whole DRAM bursts; the axi4-plane pads a partial first or last burst with zero-strobe beats (`sc:16`, `sc:28`, `wr:33-37`). The write CAM does not read a record's `skip` or `keep`, and the port `wd_last_i` is unused: the CAM counts beats (`sc:121`).
- **It does not drive `rd_iss_*`.** The read return entry is taken at the issue, in issue order, so the axi4-plane must be built with `RD_RETURN_RING = 0`, the issue-order return FIFO (`sc:20-22`, `sc:29-30`). The read CAM's same-id gate makes issue order equal AR order for each id.
- **No write merge, no read combine, no snarf** (`wr:114-115`, `rd:61-63`).

## Parameters

| Parameter | Default | Meaning | Lines |
|---|---|---|---|
| `AXI_ID_WIDTH` | 8 | AXI id width (`IW`) | `sc:39` |
| `AXI_DATA_WIDTH` | 64 | Width of one write beat (`DW`); strobes `SW` = `DW` / 8 | `sc:40` |
| `NUM_BANKS` | 8 | Banks; head records per direction | `sc:41` |
| `ROW_WIDTH` | 14 | Stored row width | `sc:42` |
| `COL_WIDTH` | 10 | Stored column width | `sc:43` |
| `AXI_BEATS_PER_BURST` | 4 | AXI beats in one DRAM burst | `sc:44` |
| `COL_STRIDE` | 8 | Column step of a record per issued burst, in mapper column units | `sc:45` |
| `NUM_ENTRIES` | 16 | Records per CAM, each direction | `sc:46` |
| `N_SRAM_SLOTS` | 16 | Write-data burst slots in the write CAM | `sc:47` |
| `AGE_WIDTH` | 16 | Age counter and stamp width in both CAMs | `sc:48` |
| `CAM_LOOKUP` | the `MC_LU_ROW_HIT` bit | Which lookup lanes the head records build | `sc:49` |
| `BANK_CNT` | 1 | Build the per-bank record counts | `sc:50` |
| `ISS_FROM_BANK` | 0 | 1: the head records and the read CAM take the issuing record from the pick's registered winner bank (`iss_bank_i`), for a scheduler that drives it; 0: decode the issue slot | `sc:51-56` |
| `REC_MAX_BURSTS` | 255 | Longest record in DRAM bursts, 1 to 256; sizes every bursts-left counter (`LW`) | `sc:58-65` |
| `FAIR_OLD_AGE` | 0 | Cycles in the store after which a record's `old` flag sets (a power of 2); 0 = off | `sc:66-68` |
| `AGG_DEPTH` | 0 | Only whether the axi4-plane builds the aggregation CAM: above 0 the read records carry a member mask | `sc:25-26`, `sc:69-72` |
| `RD_ISS_PIPE` | 0 | One pipeline stage on the read issue into the read CAM (`ISS_REG`) | `sc:73-84` |
| `HR_ISS_OH` | 1 | Head records: the issuing entry from registered head / lane flags; needs `ISS_FROM_BANK` | `sc:85-91` |
| `HR_GS_REG` | 1 | Read head records: the gate-soon guard on a registered row hit | `sc:85-92` |
| `HR_INS_TOT` | 1 | Read CAM: the same-id total from flops (`TOT_SPLIT`) | `sc:93-96` |

: Table SC.1: `mc_store_cam` parameters and their module defaults

| Derived value | Expression | Where | Meaning |
|---|---|---|---|
| `PTRW` | `$clog2(NUM_ENTRIES)` | `sc:102` | Slot index width |
| `CNTW` | `$clog2(NUM_ENTRIES + 1)` | `sc:103` | Per-bank count and live-count width |
| `LW` | `$clog2(REC_MAX_BURSTS + 1)` | `sc:104` | Bursts-left width |
| `BCW` | `$clog2(AXI_BEATS_PER_BURST)`, at least 1 | `sc:105` | Beat-in-burst width |
| `AHW` | `LW + PTRW` | `rd:252` | Read CAM `r_ahead` width |
| `PW` | `$clog2(NUM_ENTRIES * MAX_BURSTS + N_SRAM_SLOTS) + 1` | `wr:158` | Write stream position width |
| `B_Q_DEPTH` | `2 * NUM_ENTRIES` | `wr:143` | B release queue entries |
| `RCW` | `$clog2(NUM_ENTRIES + 1)` | `wr:231` | Live records of one AW |
| `KW` | `$clog2(256 + 1)` = 9 | `wr:154` | Records per AW counter |
| `DQ_DEPTH` | 4 | `wr:232` | Drain queue depth |
| `WR_DRAIN_AHEAD` | 2 | `wr:142` | Commits allowed ahead of the drain |
| `FQW` | `PTRW + LW` | `wr:336` | Fill queue item width: `{entry, left}` |
| `MW` | `SW + DW` | `wr:525` | Write-beat RAM word, `{strb, data}` |
| `r_mem` | `N_SRAM_SLOTS * AXI_BEATS_PER_BURST` words of `MW` bits | `wr:527` | Write-beat RAM |

: Table SC.2: Derived sizes

Two elaboration checks stop a build: `REC_MAX_BURSTS` outside 1 to 256 (`g_bad_cap`, `sc:230-232`) and an `LW` that cannot hold a `REC_MAX_BURSTS`-burst record or is wider than the record struct's `left` field (`g_bad_lw`, `sc:233-235`).

How the storage-plane's parameters reach its children:

| Child parameter | Set from | Lines |
|---|---|---|
| Write CAM `MAX_BURSTS`, `OLD_AGE` | `REC_MAX_BURSTS`, `FAIR_OLD_AGE` | `sc:317`, `sc:319` |
| Read CAM `LW`, `OLD_AGE` | `LW`, `FAIR_OLD_AGE` | `sc:397`, `sc:400` |
| Read CAM `ISS_OH` / `HAS_MLAST` / `ISS_REG` / `TOT_SPLIT` | `ISS_FROM_BANK` / `AGG_DEPTH > 0` / `RD_ISS_PIPE` / `HR_INS_TOT` | `sc:401-404` |
| Head records `HEAD_EXACT`, `RECORD` (both instances) | 1, 1: exact, lag-free records with the record fields | `sc:512`, `sc:515`, `sc:583`, `sc:586` |
| Head records `ISS_OH_REG` (both) | `HR_ISS_OH && ISS_FROM_BANK` | `sc:519`, `sc:589` |
| Head records `LEFT_FLAGS` | 1 on the write instance (it uses the CAM's left flags); not passed on the read instance, which compares `sch_left` | `sc:517` |
| Head records `GS_HIT_REG` | `HR_GS_REG` on the read instance; not passed on the write instance | `sc:590` |

: Table SC.3: Child parameters set by `mc_store_cam`

## Ports

| Group | Port | Direction | Width | Meaning |
|---|---|---|---|---|
| Clock, reset | `aclk`, `aresetn` | in | 1 | `sc:108-109` |
| **Record interface** (`sc:114-139`) | `aw_rec_valid_i`, `aw_rec_ready_o` | in, out | 1 | Write record handshake |
| | `aw_rec_i` | in | `mc_rec_wr_t` | One write record |
| | `wd_valid_i`, `wd_ready_o` | in, out | 1 | W beat handshake; whole DRAM bursts, padded by the axi4-plane |
| | `wd_data_i`, `wd_strb_i` | in | `DW`, `SW` | Beat and strobes |
| | `wd_last_i` | in | 1 | Last beat of a burst; unused, the CAM counts |
| | `wr_done_valid_o`, `wr_done_ready_i`, `wr_done_id_o` | out, in, out | 1, 1, `IW` | B, one per AW, in AW order |
| | `ar_rec_valid_i`, `ar_rec_ready_o` | in, out | 1 | Read record handshake |
| | `ar_rec_i` | in | `mc_rec_rd_t` | One read record |
| | `ar_rec_mlast_i` | in | `AXI_BEATS_PER_BURST` | The record's member mask from the aggregation CAM; 0 unless `AGG_DEPTH` > 0 |
| | `rd_alloc_valid_o`, `rd_alloc_ready_i` | out, in | 1 | Read return entry, one per DRAM burst, taken at the issue |
| | `rd_alloc_id_o`, `rd_alloc_skip_o`, `rd_alloc_keep_o`, `rd_alloc_last_o` | out | `IW`, `BCW`, `BCW`, 1 | The burst's id and beat window; RLAST |
| | `rd_alloc_mlast_o` | out | `AXI_BEATS_PER_BURST` | The burst's member mask |
| | `wr_live_o`, `rd_live_o` | out | `CNTW` | Live records per direction, for the axi4-plane's aggregation backlog |
| **Scheduler: per-slot vectors** (`sc:144-167`) | `sched_age_thresh_i` | in | 8 | Age threshold for `age_exceed`, to both CAMs |
| | `wr_sch_valid_o`, `rd_sch_valid_o` | out | `NUM_ENTRIES` | Write: next burst's data is in. Read: live, a row candidate |
| | `wr_sch_pend_o` | out | `NUM_ENTRIES` | Write record with bursts left whose data is not in |
| | `*_sch_bank_o`, `*_sch_row_o`, `*_sch_col_o` | out | `NUM_ENTRIES` x `BKW`, `ROW_WIDTH`, `COL_WIDTH` | Command payload by slot; the column is the next burst's |
| | `*_sch_older_o` | out | `NUM_ENTRIES` x `NUM_ENTRIES` | Age matrix |
| | `*_sch_age_exceed_o`, `*_sch_old_o`, `*_sch_qos_o` | out | `NUM_ENTRIES`, `NUM_ENTRIES`, `NUM_ENTRIES` x 4 | Age flags and QoS |
| | `wr_slot_x_o`, `rd_slot_x_o` | out | `NUM_ENTRIES` x `MC_HX_W` | Per-slot facts for the pick's record lock: MORE, MORE2, COLOK, GSOON, OLDEST |
| | `wr_push_id_o`, `rd_push_id_o` | out | `IW` | Id of the record each CAM is offered this cycle |
| **Scheduler: head records** (`sc:172-198`) | `bank_row_active_i`, `bank_open_row_i` | in | `NUM_BANKS`, `NUM_BANKS` x `ROW_WIDTH` | The scheduler's registered row image |
| | `wr_head_o`, `wr_head2_o`, `rd_head_o`, `rd_head2_o` | out | `mc_head_rec_t` x `NUM_BANKS` | Head and second record per bank |
| | `wr_lu_o`, `rd_lu_o` | out | `mc_head_rec_t` x `MC_LU_N` x `NUM_BANKS` | Lookup-lane record per bank |
| | `wr_bank_cnt_o`, `rd_bank_cnt_o` | out | `NUM_BANKS` x `CNTW` | Allocated records per bank |
| | `wr_sch_blk_i`, `rd_sch_blk_i` | in | `NUM_ENTRIES` | Streak-cap block mask per slot |
| | `sch_blk_act_i`, `sch_blk_chg_i` | in | 1 | A batch is active; the mask changed |
| | `sch_blk_chg_rd_bank_i`, `sch_blk_chg_wr_bank_i` | in | `NUM_BANKS` | The banks the mask change resyncs (default all) |
| | `rd_opening_i` | in | `NUM_ENTRIES` | Read slots whose row is being opened (default 0) |
| | `ins_hold_o` | out | `NUM_BANKS` | A record for the bank's open row is refused at the insert during a batch |
| | `iss_bank_i` | in | `BKW` | The pick's registered winner bank (default 0) |
| **Scheduler: commit and issue** (`sc:203-209`) | `wr_commit_valid_i`, `wr_commit_slot_i` | in | 1, `PTRW` | Write commit, one burst |
| | `wr_commit_ready_o`, `wr_commit_ready_now_o` | out | 1 | Decision-time predicate; the fire qualifier |
| | `rd_issue_valid_i`, `rd_issue_slot_i` | in | 1, `PTRW` | Read issue, one burst |
| | `rd_issue_ready_o` | out | 1 | The return FIFO has room for an entry |
| **Write data to the DFI plane** (`sc:213-217`) | `wr_cm_rd_valid_o`, `wr_cm_rd_ready_i` | out, in | 1 | Write-data stream handshake |
| | `wr_cm_rd_data_o`, `wr_cm_rd_strb_o`, `wr_cm_rd_last_o` | out | `DW`, `SW`, 1 | Beat, strobes, last beat of the burst |
| **Observability** (`sc:222-224`) | `ev_aw_stall_o` | out | 1 | The offered write record is refused by the CAM (`sc:638`) |
| | `ev_ar_stall_o` | out | 1 | The offered read record is refused by the CAM (`sc:639`) |
| | `busy_o` | out | 1 | Either CAM busy or any record register full (`sc:640`) |

: Table SC.4: `mc_store_cam` ports: the record interface on top, the scheduler interface and the data to the DFI plane below

The contract on the write side: `wr_commit_valid_i` only for a slot with `wr_sch_valid_o` set that cycle, and the commit fires on `wr_commit_valid_i && wr_commit_ready_now_o` (`wr:110-112`, `sc:563`).

## Child hierarchy

| Instance | Module | Condition | Lines |
|---|---|---|---|
| Write record register `r_aw_rec`, `r_aw_rec1` | registers in the module body | always | `sc:244-291` |
| Read record register `r_ar_rec`, `r_ar_mlast` | registers in the module body | always | `sc:369-388` |
| `u_wr_cam` | `mc_rec_wr_cam` | always | `sc:308-365` |
| `u_wr_cam.u_fill_q` | `gaxi_fifo_sync`, depth `NUM_ENTRIES` | always | `wr:340` |
| `u_wr_cam.u_drain_q` | `gaxi_fifo_sync`, depth 4 | always | `wr:432` |
| `u_rd_cam` | `mc_rec_rd_cam` | always | `sc:390-453` |
| `u_rd_cam.g_tot_split` / `g_tot_stored` | generate | `TOT_SPLIT` / `!TOT_SPLIT` | `rd:381-386`, `rd:387-416` |
| `u_rd_cam.g_mlast` / `g_nomlast` | generate | `HAS_MLAST` / `!HAS_MLAST` | `rd:338-342`, `rd:343-346` |
| `u_wr_heads` | `mc_bank_head_records` | always | `sc:508-577` |
| `u_rd_heads` | `mc_bank_head_records` | always | `sc:579-633` |
| `g_exact.g_late_rec`, `g_pair_reg`, `g_iss_oh` in each head-record instance | generate | `HEAD_EXACT`, `RECORD`, `ISS_OH_REG` | `hr:455-1016` |
| `g_gs_hit_reg` / `g_gs_hit_now` | generate | `GS_HIT_REG` / `!GS_HIT_REG` | `hr:662-671`, `hr:672-675` |
| `g_lu_hit`, `g_lu[0].g_on`, `g_cnt` | generate | `CAM_LOOKUP`, `BANK_CNT` | `hr:446-449`, `hr:1229-1259` |
| Issuing-entry one-hot `w_rd_iss_oh` | logic in the module body | always | `sc:484-493` |
| Live counts, `ins_hold_o` | logic and one register per bank in the module body | always | `sc:227-228`, `sc:644-673` |

: Table SC.5: Everything inside `mc_store_cam`

## One record

A record is one page chunk of one AXI request: `left` DRAM bursts on one bank and one row, starting at column `col`. The axi4-plane cuts a request at page boundaries and at `REC_MAX_BURSTS`; a request that stays in one row and under the cap is one record. Each time the scheduler issues the record's next burst, the record steps: `col += COL_STRIDE`, `left -= 1`. This is a STEP. The issue of its last burst (`left == 1`) is a pop: the record leaves the schedulable set.

The inserted structs are `mc_rec_wr_t` (`rpkg:122-133`) and `mc_rec_rd_t` (`rpkg:59-69`). The structs are sized for the largest build; the CAMs store only the low bits each build needs.

| Field | Struct width | Stored width | Write CAM register | Read CAM register | Meaning |
|---|---|---|---|---|---|
| `bank` | 4 | `BKW` | `r_bank` | `r_bank` | Bank; fixed for the record's life |
| `row` | 18 | `ROW_WIDTH` | `r_row` | `r_row` | Row; fixed for the record's life |
| `col` | 14 | `COL_WIDTH` | `r_col` | `r_col` | Column of the next burst; steps by `COL_STRIDE` |
| `id` | 16 | `IW` | B release queue `r_rq_id` | `r_id` | AXI id |
| `qos` | 4 | 4 | `r_qos` | `r_qos` | AxQOS |
| `left` | 9 | `LW` | `r_left` plus flags `r_lnz`, `r_lgt1`, `r_lgt2`, `r_lgt3` | `r_left` | Bursts still to issue |
| `skip` | 4 | `BCW` | not read: the axi4-plane has padded the burst | `r_skip` | Read: leading beats of the first burst dropped on R |
| `keep` | 4 | `BCW` | not read | `r_keep` | Read: index of the last beat of the last burst kept on R |
| `first` | 1 | - | not stored: opens the AW's B entry | - | First record of its AW |
| `last` | 1 | - | not stored: closes the AW's B entry | - | Last record of its AW |
| `rlast` | 1 | 1 | - | `r_rlast` | RLAST rides the record's last burst |

: Table SC.6: Record fields at the insert

Each CAM adds its own state per record.

| State | Width | Write CAM | Read CAM | Meaning |
|---|---|---|---|---|
| `r_valid` | 1 | yes | yes | Slot allocated |
| `r_din` | 1 | yes | - | The record's next burst is filled: schedulable |
| `r_wpos` | `PW` | yes | - | Stream position of the record's next burst |
| `r_nslot` | `$clog2(N_SRAM_SLOTS)` | yes | - | Data slot holding the record's next burst |
| `r_bpos` | `$clog2(B_Q_DEPTH)` | yes | - | The record's B release queue entry |
| `r_age` | `AGE_WIDTH` | yes | yes | Insert stamp of the free-running `r_age_ctr` |
| `r_older[i][j]` | `NUM_ENTRIES` x `NUM_ENTRIES` bits | yes | yes | Slot i was inserted before slot j |
| `r_age_exceed` | 1 | yes | yes | Age reached `sched_age_thresh_i` x 16 cycles; sticky until the slot frees or the threshold is written 0 |
| `r_old` | 1 | yes | yes | Age reached `FAIR_OLD_AGE` cycles; sticky until the slot frees |
| `r_ahead` | `AHW` | - | yes | Bursts of older live same-id records not yet issued |
| `r_sm[i]` | `NUM_ENTRIES` | - | yes | Which slots hold those older same-id records |
| `r_sid` | 1 | - | yes | Gated: `r_ahead` is not 0 |
| `r_gsoon` | 1 | - | yes | Gated, and 1 or 2 bursts ahead after the edge |

: Table SC.7: Per-record state the CAMs add

The payload written at insert has no reset. In the write CAM that is bank, row, qos, the age stamp and the B position (`wr:647-654`); the write CAM's column, bursts left and left flags are reset flops (`wr:708-715`). In the read CAM it is bank, row, column, id, qos, bursts left, the beat window, `rlast` and the age stamp (`rd:548-560`). Every valid, flag, counter and matrix bit is reset.

### Matching: what the CAMs compare

No same-address lookup is built anywhere in the storage-plane. The compares that are built:

- Same id, read CAM only, at insert: `w_ins_m[k] = r_valid[k] && (r_id[k] == w_in_id)` (`rd:365`). It feeds the same-id gate and nothing else.
- Same bank and same row between two slots, in the head-record stage: the registered pair matrices `r_sb` and `r_sr`, reloaded for one slot at its allocation (`hr:507-546`).
- Slot row against the bank's open row, in the head-record stage: `w_hit` and the held copy `r_lu_hit` (`hr:413-453`, `hr:567-568`).

The Micro Architect's rule that a combine never crosses AXI ids holds here because nothing combines.

### Order and age

Both CAMs are pooled: a record takes a free slot whatever its bank. Order is kept by the insert-age matrix. At insert the new slot's row is cleared and its column is set in every other row (`wr:766-770`, `rd:638-641`), so `r_older[i][j]` reads "i is older than j" for any two live slots. Per-bank order is the same matrix masked by "same bank"; nothing else stores order.

Age is a stamp. `r_age_ctr` runs free; a record's age is `r_age_ctr - r_age[i]`. The difference is `AGE_WIDTH` bits wide and wraps, so both flags taken from it are sticky: once set, a flag holds for as long as its record is valid, whatever the difference reads later. Two flags are registered from it each cycle (`wr:729-737`, `rd:590-599`):

- `r_age_exceed`: set when the age is at or above `{age_thresh, 4'h0}` cycles, and only when `age_thresh` is not 0. Sticky while the slot is valid and `age_thresh` stays non-zero (`wr:733-734`, `rd:594-595`); writing `age_thresh` 0 clears it in every slot at the next edge. The write CAM shows it only while the record is schedulable (`wr:604`). The read CAM's block test `test_mc_rec_rd_cam_age_wrap` (`common-ip/dv/tests/fub/test_mc_rec_rd_cam.py`) builds the CAM with `AGE_WIDTH` 6 and checks that the flag of a record that is never issued rises once and stays set for four wrap periods of the counter.
- `r_old`: age reached `FAIR_OLD_AGE` cycles. Sticky while the slot is valid. Read by the scheduler's streak-cap age gate (the scheduler chapter).

## The record registers

### Figure SC.2: The record registers: write two deep, read one deep

![The record registers: write two deep, read one deep](../assets/graphviz/store_cam_rec_regs.png)

**Source:** [store_cam_rec_regs.dot](../assets/graphviz/store_cam_rec_regs.dot)

The records arrive at the top, combinational out of the axi4-plane's page split and address map. Each direction ends that path at a register before the CAM's insert: the write side on the left with two registers, the read side on the right with one. The bar at the bottom is the insert port of each CAM. The dashed edges on the left carry the bank and row of both waiting write records to the write head records.

**Why a register** (`sc:244-250`). The axi4-plane's record is combinational from its AXI skid head. Without the register that cone would run on into the CAM's insert and the head records' insert and allocation compares. The register costs one cycle from an AW or AR to its first record in the CAM and runs at full rate: one record per cycle.

**The read record register** is one deep: `r_ar_rec`, with the member mask `r_ar_mlast` beside it and the valid `r_ar_rec_valid` (`sc:373-388`). `ar_rec_ready_o = !r_ar_rec_valid || w_ar_rec_ready` (`sc:377`): empty, or the read CAM takes the offered record this cycle. `r_ar_rec_valid` is the read CAM's `ins_valid_i` (`sc:378`, `sc:408`).

**The write record register** is two deep: `r_aw_rec` is the record offered to the write CAM and `r_aw_rec1` is the record waiting behind it (`sc:256-291`).

- `aw_rec_ready_o = !r_aw_rec1_valid || w_aw_rec_ready` (`sc:259`): the second register is empty, or the CAM takes the offered record this cycle.
- An arriving record loads `r_aw_rec` when that register is empty, or when it is being taken this cycle with `r_aw_rec1` empty (`sc:286`, `sc:289`). It loads `r_aw_rec1` when `r_aw_rec` is full and not being taken (`sc:287`).
- When the CAM takes `r_aw_rec` while `r_aw_rec1` is full, `r_aw_rec1` moves up and an arriving record refills `r_aw_rec1` in the same cycle (`sc:270`, `sc:281-284`).
- `r_aw_rec1` therefore fills only while the CAM refuses the offered record.

**Why two deep on the write side** (`sc:251-255`). While the write CAM has no free entry, the record behind the offered one waits in `r_aw_rec1`, where the write head records can count it as demand for its row: both registers feed `u_wr_heads` (`pins_*` from `r_aw_rec`, `pins1_*` from `r_aw_rec1`, `sc:557-562`). Otherwise the same-row record that should keep a row open would still be in the axi4-plane when the row's last column decided its auto-precharge.

The id of each offered record goes to the scheduler's streak cap: `wr_push_id_o` and `rd_push_id_o` (`sc:473`, `sc:503`).

## The write record CAM: `u_wr_cam`

### Figure SC.3: The write record CAM: insert, fill, commit, drain and B release

![The write record CAM: insert, fill, commit, drain and B release](../assets/graphviz/store_cam_wr_cam.png)

**Source:** [store_cam_wr_cam.dot](../assets/graphviz/store_cam_wr_cam.dot)

The record (top centre) is inserted into three places at once: a record entry, the fill queue and the B release queue. The W beats (top left) go down the left column: the fill engine writes each beat into the write-beat RAM at a reserved data slot. The scheduler's commit (top right) pushes one item into the drain queue; the drain fetch reads the RAM at that item's data slot and feeds the 2-deep skid, which is the write-data stream to the DFI plane.

The dashed edges are bookkeeping: the fill engine tells the entries how many bursts are filled, and the skid tells the B release queue when a record's last beat has drained.

**The CAM does not pad.** Every beat of every burst arrives on `wd_*`: the axi4-plane pads a partial burst with zero-strobe beats before the storage-plane (`wr:33-37`). The fill queue therefore carries only `{entry, left}` per record (`FQW = PTRW + LW`, `wr:336`, `wr:345`, `wr:351`); it carries no beat window, and the CAM has no filler-beat logic.

**Insert.** A record takes the lowest free entry (`wr:313-323`). `ins_ready_o = w_have_free && w_fq_wr_ready && (r_aw_open || w_b_room)` (`wr:330`): a free entry, room in the fill queue, and, for the first record of an AW, a free B release queue entry. A later record of an open AW joins the AW's B entry. The entry starts pending (`r_din = 0`), with `r_wpos` loaded from the allocation position `r_walloc`, which then advances by the record's `left` (`wr:740-764`, `wr:776`).

**Fill.** W beats arrive in AW order, so the fill queue `u_fill_q` holds one item per record in insert order and the fill engine fills the record at its head, burst by burst. `wd_ready_o = w_fq_rd_valid && w_room` (`wr:365`): a record is waiting and a data slot is reserved. A beat is written to `r_mem` as `{wd_strb_i, wd_data_i}` (`wr:856`). A slot is reserved from the free list `r_sfree` (lowest free first) as soon as none is reserved or the reserved one fills (`wr:787-793`). `r_wfill` counts bursts fully written. The fill queue item is popped by the last beat of the record's last burst (`wr:367`).

**Eligibility and promotion.** An entry's next burst is filled when `r_wpos < r_wfill` (`wr:463`). A pending record whose next burst is filled is promoted to schedulable through a one-stage pipeline: chosen this cycle from flops (`w_pc`, lowest entry first, `wr:498`), applied at the next edge (`r_din <= 1`, `wr:762-763`). At most one record is promoted per edge. A record becomes schedulable two cycles after the last W beat of its next burst (`wr:487-488`).

**Commit.** The scheduler commits the next burst of a schedulable entry: `commit_valid_i`, `commit_slot_i`. The CAM fires on `commit_valid_i && commit_ready_now_o`, where `commit_ready_now_o = w_dq_wr_ready && (r_dq_occ < WR_DRAIN_AHEAD)` (`wr:413-414`): at most 2 committed bursts wait in the drain queue. The entry steps: `col += COL_STRIDE`, `left -= 1`, `wpos += 1` (`wr:752-760`). It stays schedulable only if the burst after this one is already filled (`w_stay`, `wr:466`); otherwise it goes back to pending and is promoted again when that burst fills.

**Data slots.** A data slot holds one burst. Slots are freed out of order: the slot returns to `r_sfree` at the fetch of its burst's last beat (`wr:794`), whatever older bursts are still pending. A record's slots are chained through `r_link` so the entry finds its following slot at commit (`wr:412`, `wr:797-804`).

**Drain.** The drain queue item is `{data slot, record's last burst, entry, B position}` (`wr:437`). The drain fetch reads `r_mem` one beat ahead (read latency one cycle, `wr:857`) into a 2-deep skid; `cm_rd_valid_o`, `cm_rd_data_o`, `cm_rd_strb_o` and `cm_rd_last_o` come from the skid's flops (`wr:549-552`). The record entry is freed at the fetch of the last beat of its last burst (`wr:772-773`).

**B release and B order.** The release queue has one entry per AW: `{id, k, cnt, closed}`. The AW's first record allocates it, every record of the AW adds one to `cnt`, the AW's last record sets `closed`, and each record takes one from `cnt` when the last beat of its last burst is consumed by the DFI plane (`w_rec_done`, `wr:563`, `wr:807-831`). The queue is a FIFO read at its head only: `commit_done_valid_o` is the head entry closed with `cnt == 0` (`wr:580-581`). So one B is released per AW, in AW order, whatever order the records drained in. It leaves the storage-plane as `wr_done_*` (`sc:356-358`); the axi4-plane turns it into the B channel.

A first record of an AW is refused when all `B_Q_DEPTH` B entries are in use; the bound is applied at admission so the drain never waits for B. A B entry outlives its records (it lives until the B is taken), which is why the queue is twice the record count (`wr:143`, pumice BUG-036).

No deadlock on data slots: when every slot is held, each holds a filled burst of a record whose earlier bursts have issued, so the oldest record holding a slot is schedulable (`wr:62-66`).

## The read record CAM and the same-id gate: `u_rd_cam`

### Figure SC.4: The read record CAM: insert, the same-id gate and issue

![The read record CAM: insert, the same-id gate and issue](../assets/graphviz/store_cam_rd_cam.png)

**Source:** [store_cam_rd_cam.dot](../assets/graphviz/store_cam_rd_cam.dot)

The record enters at the top right. Its payload goes into a record entry at the registered free slot; its id goes through the same-id match, which loads the new record's gate state. The scheduler's issue enters at the top centre: the issue decode steps or pops the issued entry, takes one burst off the `r_ahead` of every record waiting behind it, and sends the burst's return entry out on the left.

The figure has one line crossing, at a right angle beside the record entries: the insert payload edge crosses the decode-to-gate edge. Both the insert and the issue decode write both the record entries and the gate state, so one crossing cannot be avoided.

**Insert.** `ins_ready_o = w_have_free`, which is the flop `r_have_free` (`rd:274-283`): the free slot is registered. It is the lowest slot free after the edge, counting this edge's insert but not this edge's pop, so a slot popped at edge E is offered one cycle later than it could be (`rd:267-297`). That costs a cycle only when every record slot is live.

**Issue.** `issue_ready_o = iss_ready_i` (`rd:301`), which the storage-plane connects to `rd_alloc_ready_i` (`sc:445`): the axi4-plane's return FIFO has room for an entry. It is never qualified by the slot. The fire is `issue_valid_i && iss_ready_i` (`rd:303`). On a STEP the entry's `col += COL_STRIDE`, `left -= 1` and `skip` clears; on a pop `r_valid` clears (`rd:548-569`, `rd:616`). In the same cycle the burst's return entry leaves combinationally on `rd_alloc_*` (`sc:444-450`): the id, `skip`, `keep` (the record's `keep` on its last burst, else the last beat index), `last` (`rd:330-333`), and the member mask when `HAS_MLAST` is built (`rd:338-346`). A read record retires when its last burst takes its return entry; the data returns later through the axi4-plane.

**Why a read is held.** The return FIFO answers in issue order. AXI4 requires the R data of one id in AR order. So two records of one id must issue their bursts in AR order: a younger record may not issue a column while an older record of its id still has a burst to issue. Records of different ids are not held against each other, and that is where this storage-plane interleaves reads across banks.

**The gate state.** Per record (`rd:224-255`):

- `r_ahead`: bursts of older live records of my id not yet issued.
- `r_sm`: one bit per slot, the older live records of my id.
- `r_sid`: registered `r_ahead != 0`. A gated record is not a column candidate: `sch_col_ok_o = r_valid && !r_sid` (`rd:496`). It stays a row candidate (`sch_valid_o = r_valid`), so the scheduler may open its row while the older record streams.

At insert, `r_ahead` is loaded with the total of the youngest live record of the same id, that record's own `r_ahead` plus its `r_left` (`rd:367-370`, `rd:386`), less one if a burst of that id issues at the same edge (`rd:632`). `r_sm` is loaded with the match vector (`rd:635`). At each issue, every record whose `r_sm` row names the issuing entry takes one off `r_ahead` (`w_dec`, `rd:425`, `rd:609`); a popped slot's column is cleared from every `r_sm` row (`rd:613-614`). The gate opens at the edge the predecessor's last burst issues: `r_sid <= !(a0 || (a1 && w_dec))` (`rd:611`).

**Gate-soon.** `r_gsoon` is a hint, not a permission. It is set while 1 or 2 bursts are ahead after the edge (`rd:470`, `rd:478`, `rd:612`). The scheduler's column request reaches the fire two edges after the head records show it, so a record that shows its request this early can follow its predecessor's last burst at tCCD instead of two cycles later (`rd:457-463`). The head-record stage guards the hint: it passes only while every older same-id record named in `r_sm` is a row hit (`hr:679-685`). With `GS_HIT_REG` 1 the hit the guard uses is the registered one, a cycle old, ORed with the scheduler's "this row is being opened" input (`hr:662-671`). The fire still needs the gate open.

| Edge | Event | A: `left` | A: `r_ahead` | B: `r_ahead` | B: `r_sid` (gated) | B: gate-soon | C: `r_ahead` |
|---|---|---|---|---|---|---|---|
| 0 | A, B, C inserted | 2 | 0 | 2 | 1 | 1 | 0 |
| 1 | A issues burst 1 | 1 | 0 | 1 | 1 | 1 | 0 |
| 2 | A issues burst 2 (pop) | - | - | 0 | 0 | 0 | 0 |
| 3 | B may issue | - | - | 0 | 0 | 0 | 0 |

: Table SC.8: The same-id gate on three reads: A (id 5, bank 0, 2 bursts), B (id 5, bank 1, 1 burst), C (id 7, bank 1, 1 burst)

Table SC.8 is a worked example from the rules above, not a captured waveform. B is held behind A because they share id 5; its row in bank 1 may be opened meanwhile. C has a different id and is never gated: it may issue between A's bursts. The gate-soon column is the CAM's term `r_ahead` in 1..2; `r_gsoon` itself is written 0 at the insert edge and follows from the next edge (`rd:636`).

**The issuing entry** (`sc:475-502`). With `ISS_FROM_BANK` the read CAM takes the entry that issues if the scheduler fires as a one-hot, `w_rd_iss_oh`, formed from flops and the scheduler's registered winner bank instead of decoding the late issue slot. With `HR_ISS_OH && ISS_FROM_BANK` it is the read head records' own one-hot `iss_oh_o` (`sc:491`, `sc:632`); otherwise it is formed in the storage-plane from the registered head and lane records of the winner bank (`sc:486-492`). A simulation-only assertion checks it against the issued slot (`sc:494-502`).

## The head-record stage: `u_wr_heads`, `u_rd_heads`

### Figure SC.5: The head-record stage: rank from flops, two versions, selected by the fire

![The head-record stage: rank from flops, two versions, selected by the fire](../assets/graphviz/store_cam_head_records.png)

**Source:** [store_cam_head_records.dot](../assets/graphviz/store_cam_head_records.dot)

One instance is drawn; the write and read instances are the same module, `mc_bank_head_records`. Inputs are at the top: the CAM's events and per-slot vectors, the scheduler's registered row image and block masks, and the scheduler's fire. Everything down to the pick is combinational from flops. The pick is the only place the fire enters. Everything below the pick is a flop.

The per-bank count has no input arrow in the figure: it counts the CAM's alloc and free events (`hr:1229-1259`), and an edge from the events at the top left to the count at the bottom right would cross every flow in between. The box states the rule instead.

The stage registers, for each bank, three records and a count:

- `head_o[b]`: the oldest candidate of the bank (rank 0).
- `head2_o[b]`: the candidate behind it (rank 1).
- `lu_o[MC_LU_ROW_HIT][b]`: the oldest candidate of the bank whose row is the open row, when that is not necessarily the head.
- `cnt_o[b]`: allocated records of the bank.

The records are exact: the value registered at an edge already accounts for what that edge does (insert, step, pop), so the scheduler never sees a stale head.

**Candidates.** A slot is a candidate when it is schedulable and not blocked: `w_cand = sch_valid_i && !blk_i` (`hr:552`). `blk_i` is the scheduler's streak-cap mask. On the write side `sch_valid` means the next burst's data is filled; on the read side it means the record is live, gated or not. The lane's candidates also need `sch_col_ok` (`hr:566`): a gated read is never the lane record.

**Rank.** For each slot the stage counts the older candidates of its bank from the registered pair matrix and the CAM's age matrix (`w_ao`, `hr:594`), with a thermometer count that saturates (`f_therm`, `hr:371-391`). Rank 0 is the head, rank 1 is head2. Rank 2 is formed only so that head2 can be refilled at the same edge a head pops: it is the third candidate, never shown on its own.

**Two versions.** The scheduler's fire is the latest signal in the design, so the stage forms the next records twice from flops: once as if no burst issues, once as if the winner bank's candidate issues (`hr:687-801`). The issuing entry is known before the fire: it is the winner bank's head or lane slot, read from the registered membership flags `r_hoh` and `r_loh` and the scheduler's registered winner bank `iss_bank_i` (`hr:617-643`). The fire then only selects (`hr:952-967`). An issue changes the rank of one bank only, so the issue version is formed for the winner bank alone; the `gated` and `gsoon` bits are carried in both versions for every bank, because a predecessor's last burst ungates its successor in whatever bank that lives.

**Insert.** A record inserted at this edge is the youngest of its bank. It becomes the head only if the bank has no rank-0 candidate, and head2 only if it has exactly one (`hr:893-895`). During a streak-cap batch (`blk_act_i`) an insert is not shown.

**Resync.** A bank's three records are cleared for one cycle when the block mask changes for that bank (`blk_chg_i`) or when the write CAM promotes a record behind a younger schedulable one (`ev.rsync`) (`hr:909-914`). The next cycle the rank shows the right records.

**The lane.** The row-hit lane uses a held hit (`r_lu_hit`, one cycle old) for its rank and shows its pick only if it is still a hit against this cycle's image (`hr:907`), so the lane never offers a miss.

**How the two instances differ** (`sc:508-633`):

| Input or parameter | `u_wr_heads` | `u_rd_heads` |
|---|---|---|
| `sch_pend_i` | The write CAM's pending vector | 0: a read record is schedulable from insert (`sc:595`) |
| `sch_col_ok_i`, `sch_colok_nx_i`, `sch_colok_iss_i` | All 1: a write is never gated (`sc:541`, `sc:565`, `sc:568`) | The read CAM's gate terms (`sc:609`, `sc:614`, `sc:617`) |
| `sch_gsoon_nx_i`, `sch_gsoon_iss_i` | 0 (`sc:566`, `sc:569`) | 0: the hint rides `sch_gp1_*`, guarded by the row hit (`sc:615`, `sc:618-619`, `sc:622`) |
| Left flags | `LEFT_FLAGS` 1: `sch_lgt1/2/3_i` from the CAM's flops (`sc:517`, `sc:525-527`) | Compares on `sch_left_i` (`sc:610`) |
| `ins_left_i` | 0: a write insert event is a pending record returning (`sc:543`) | The offered record's `left` (`sc:611`) |
| `sch_bsr_pend_i`, `alloc_bsr_i` | 1: a pending write record and this cycle's admission hold a same-row auto-precharge back (`sc:544-556`) | Not connected |
| `pins_*`, `pins1_*` | The two write record registers (`sc:557-562`) | Not connected |
| `sch_drop_i` | The write CAM's drop vector (`sc:564`) | 0: a read record never goes pending (`sc:613`) |
| `iss_i` | `wr_commit_valid_i && wr_commit_ready_now_o` (`sc:563`) | `rd_issue_valid_i && rd_issue_ready_o` (`sc:612`) |
| `sch_opening_i` | Not connected | `rd_opening_i` (`sc:620`) |
| `iss_oh_o` | Unconnected (`sc:576`) | `w_rd_iss_oh_hr`, to the read CAM (`sc:632`) |

: Table SC.9: The write and read head-record instances

## The live counts and `ins_hold_o`

### Figure SC.6: The live record counts and the insert hold

![The live record counts and the insert hold](../assets/graphviz/store_cam_live_hold.png)

**Source:** [store_cam_live_hold.dot](../assets/graphviz/store_cam_live_hold.dot)

Two small blocks in the module body, drawn side by side. The left column is the live counts, which have no register of their own. The right column is the insert hold: one combinational term per bank and one register per bank.

**The live counts** (`sc:227-228`). `wr_live_o` is the number of write slots with `wr_sch_valid_o` or `wr_sch_pend_o` set; `rd_live_o` is the number of read slots with `rd_sch_valid_o` set. Both are a population count of CAM flops, `CNTW` bits wide. They go to the axi4-plane, which uses them as the backlog for its aggregation CAM (`sc:137-139`); the axi4-plane chapter describes that use. With `AGG_DEPTH` 0 the axi4-plane builds no aggregation CAM.

**`ins_hold_o`** (`sc:644-673`). For each bank b, the hold term `w_ins_hold[b]` is high when all of these hold (`sc:662-668`):

- the bank's row is open (`bank_row_active_i[b]`);
- a streak-cap batch is active (`sch_blk_act_i`);
- an offered record is refused by its CAM this cycle: the read record register (`r_ar_rec_valid && !w_ar_rec_ready`) or the offered write record (`r_aw_rec_valid && !w_aw_rec_ready`);
- that record's bank is b and its row equals the bank's open row (`bank_open_row_i`).

The term is registered once, `r_ins_hold`, and the register is the output (`sc:669-673`): everything it reads is a flop, and the extra register keeps it out of the pick's auto-precharge term (`sc:649-650`). The scheduler uses it to lift the row's streak-cap block, so a request that is late only because of the batch still reaches its open row (the scheduler chapter).

Only the offered write record `r_aw_rec` is checked, not `r_aw_rec1` behind it, on purpose (`sc:651-661`): the hold names a request the insert refused, and only the offered record is refused; `r_aw_rec1` is queued. Row demand from both registers is counted by the write head records' `behind_same_row` through `pins_*` and `pins1_*`.

## The head-record contract: `mc_head_rec_t`

The struct is 17 bits (`pkg:142-184`). Every field is the record's value after the edge that registered it.

| Field | Bits | Meaning | Driven on this storage-plane by |
|---|---|---|---|
| `vld` | 1 | The bank has this record | Rank 0 (head), rank 1 (head2), oldest held hit still a hit (lane); 0 for one cycle on a resync |
| `slot` | 8 | CAM slot: the commit or issue handle | The selected slot, or the event's `ins_slot` for a record inserted this edge |
| `behind_empty` | 1 | No younger candidate of this bank behind this one | The per-bank candidate count `w_nge`, adjusted for the insert and the issue (`hr:902-906`, `hr:931-937`) |
| `behind_same_row` | 1 | A younger record of this bank on the same row exists, schedulable or pending, or the record itself has more bursts | `v_bsr = w_bsr_al || bsurv || more` (`hr:745`); includes a record allocated this edge and, on the write side, the two records waiting in the record registers (`pins_*`, `pins1_*`) |
| `age_exceed` | 1 | The CAM's age flag for the slot | `sch_age_exceed_i` (`hr:752`); 0 for a record inserted this edge |
| `hit` | 1 | The slot's row is the bank's open row, against the scheduler's registered row image | `w_hit` (`hr:753`) |
| `gated` | 1 | Same-id gated read: a row candidate, never a column | Read: `!sch_colok_nx` or `!sch_colok_iss` (`hr:756`); write: always 0 (col-ok tied to 1) |
| `more` | 1 | The record has bursts after its next one (`left > 1` after the edge) | Write: the CAM's left flags; read: compares on `sch_left` |
| `more2` | 1 | ... and after that one (`left > 2` after the edge) | Same |
| `gsoon` | 1 | Gated read whose gate opens soon: a request hint | Read: `sch_gp1_*` guarded by "every predecessor is a row hit", on the registered hit or the row being opened (`hr:662-671`, `hr:679-685`); write: always 0 |

: Table SC.10: `mc_head_rec_t` fields on `mc_store_cam`

Because a record with `more` set counts as "same row behind", a last-of-row column never carries auto-precharge while its own record still has bursts to issue.

The per-slot facts `wr_slot_x_o` / `rd_slot_x_o` are formed in the storage-plane from CAM flops (`sc:458-471`; bit positions at `pkg:249-257`): MORE and MORE2 from the bursts left, COLOK, GSOON and OLDEST from the read CAM. On the write side COLOK is 1 and GSOON and OLDEST are 0.

## Admission and backpressure rules

| Rule | Condition | Where |
|---|---|---|
| Write record taken into the record register (`aw_rec_ready_o`) | `r_aw_rec1` empty, or the CAM takes `r_aw_rec` this cycle | `sc:259` |
| Write record accepted by the CAM | A free entry AND fill queue room AND (the AW is open OR a free B entry) | `wr:330` |
| W beat accepted (`wd_ready_o`) | A record at the fill queue head AND a data slot reserved | `wr:365` |
| Write commit accepted | Drain queue ready AND fewer than 2 bursts queued | `wr:413` |
| Read record taken into the record register (`ar_rec_ready_o`) | Empty, or the CAM takes it this cycle | `sc:377` |
| Read record accepted by the CAM | The registered free slot is valid | `rd:282` |
| Read issue accepted (`rd_issue_ready_o`) | The axi4-plane's return FIFO has room for an entry (`rd_alloc_ready_i`) | `rd:301`, `sc:442`, `sc:445` |
| B released (`wr_done_valid_o`) | Head B entry closed AND its live-record count is 0 | `wr:580-581` |

: Table SC.11: Admission and backpressure rules

## A write through the storage-plane

1. The axi4-plane presents a write record; it loads `r_aw_rec` (or `r_aw_rec1` behind a refused record). The CAM accepts the offered record into the lowest free entry, pushes `{entry, left}` into the fill queue, and opens or joins the AW's B entry. The write head records get `ev.alloc`.
2. The record is pending. Its bank's `cnt_o` rises. It already counts as "same row behind" for older records of its row.
3. The W beats of its first burst are written to `r_mem` at the reserved data slot; `r_wfill` advances at the burst's last beat.
4. Two cycles after that beat the record is promoted: `r_din = 1`, `ev.ins` (or `ev.rsync` if a younger record of its bank is already schedulable).
5. The head-record stage shows it as its bank's head, head2 or lane record when its rank allows.
6. The scheduler commits it. The burst's item enters the drain queue; the record steps or, on its last burst, pops.
7. The drain fetch reads the burst from `r_mem` into the skid; the DFI plane takes it from `wr_cm_rd_*`. The data slot is freed at the fetch.
8. When the last beat of the record's last burst is consumed, the AW's B entry count falls. When the AW's entry is at the queue head, closed and at 0, the B is released on `wr_done_*`.

## A read through the storage-plane

1. The axi4-plane presents a read record; it loads `r_ar_rec`. The CAM accepts it at the registered free slot, loads the gate state from the same-id match, and raises `ev.alloc` and `ev.ins` together.
2. The head-record stage shows it as its bank's head or head2 when its rank allows, with `gated` set if an older record of its id is live.
3. While gated the scheduler may open its row; it issues no column for it.
4. Each issue of an older same-id burst takes one off `r_ahead`. At 1 or 2 ahead the record shows `gsoon`. When the predecessor's last burst issues the gate opens.
5. The scheduler issues the record's next burst. The return entry `{id, skip, keep, last}` goes to the axi4-plane on `rd_alloc_*` in the same cycle; the record steps or pops.
6. At the pop the slot is freed and offered for insert one cycle later.

## Registered and combinational outputs

| Output | Registered or combinational | Note |
|---|---|---|
| `aw_rec_ready_o`, `ar_rec_ready_o` | Combinational from the record register valid and the CAM's insert ready, which is from flops | `sc:259`, `sc:377`, `wr:330`, `rd:282` |
| `wd_ready_o` | From flops: fill queue not empty AND the registered slot-reserved flag | `wr:362-365` |
| `wr_done_valid_o`, `wr_done_id_o` | From B queue flops | `wr:580-582` |
| `rd_alloc_valid_o`, `rd_alloc_id_o`, `_skip_o`, `_keep_o`, `_last_o`, `_mlast_o` | Combinational: the scheduler's issue and entry flops indexed by the scheduler's slot | `rd:302`, `rd:330-346` |
| `wr_live_o`, `rd_live_o` | Combinational population count of CAM flops | `sc:227-228` |
| `wr_head_o`, `wr_head2_o`, `wr_lu_o`, `wr_bank_cnt_o` | Registered | `hr:1217-1259` |
| `rd_head_o`, `rd_head2_o`, `rd_lu_o`, `rd_bank_cnt_o` | Registered | Same |
| `wr_sch_*`, `rd_sch_*` slot vectors | From entry flops | Simple AND or OR of flops |
| `wr_slot_x_o`, `rd_slot_x_o` | From entry flops | `sc:458-471` |
| `wr_push_id_o`, `rd_push_id_o` | From the record register flops | `sc:473`, `sc:503` |
| `wr_commit_ready_now_o` | From flops | Drain queue ready and the registered occupancy |
| `wr_commit_ready_o` | Combinational behind the commit | Reads the occupancy after this cycle's commit and pop (`wr:420`) |
| `rd_issue_ready_o` | Combinational pass of `rd_alloc_ready_i` | `rd:301` |
| `wr_cm_rd_valid_o`, `_data_o`, `_strb_o`, `_last_o` | From the skid flops | `wr:549-552` |
| `ins_hold_o` | Registered | `sc:669-673` |
| Head-record next state | Combinational from flops, selected by the fire | One select level after the fire |

: Table SC.12: Registered and combinational outputs

## What each controller sets

pumice and andesite pass the following to `u_store` (read at the working tree of 2026-12-29); scoria's instance is in its own book. diorite does not build this module: it builds `mc_store_bank_fifo` (see [the bank FIFO store chapter](../ch_store_bank_fifo/01_store.md)). andesite is the DDR4 build: 16 flat banks {BG, BA}, so its per-bank head-record arrays are 16 wide where pumice's are 8.

| `mc_store_cam` parameter | pumice | andesite |
|---|---|---|
| Instance | `pumice_core.sv:860-879` | `andesite_core.sv:689-706` |
| `NUM_BANKS` | core parameter | 16, the flat {BG, BA} (`andesite_core.sv:75`, `:693`) |
| `NUM_ENTRIES` | `CAM_N` = `NUM_ENTRIES`, 16 (`pumice_core.sv:527`) | `CFG_NUM_ENTRIES` = 16 (`andesite_core.sv:84`; `andesite_sched_cfg.svh:16`) |
| `REC_MAX_BURSTS` | 255 (`pumice_core.sv:67`) | 255 (`andesite_core.sv:87`) |
| `FAIR_OLD_AGE` | `REC_FAIR_AGE` = `CFG_REC_FAIR_AGE` = 2048 (`pumice_core.sv:71`; `pumice_sched_cfg.svh:50`) | the same, 2048 (`andesite_core.sv:88`; `andesite_sched_cfg.svh:50`) |
| `N_SRAM_SLOTS` | `NUM_ENTRIES` (`pumice_core.sv:82`) | `NUM_ENTRIES` (`andesite_core.sv:89`) |
| `AXI_BEATS_PER_BURST` | `BURST_WORDS`, 4 at the defaults | `BURST_WORDS`, 4 at the defaults (`andesite_core.sv:102`) |
| `CAM_LOOKUP` | `CAM_LOOKUP`, `CFG_CAM_LOOKUP` = 1, the row-hit lookup (`pumice_core.sv:155`) | the row-hit lookup, `HR_LOOKUP` (`andesite_core.sv:423`, `:702`) |
| `BANK_CNT` | 1: per-bank counts out to the `SCHED_BANK_CNT_*` registers | 0: no per-bank counts (`andesite_core.sv:703`) |
| `ISS_FROM_BANK` | 1 | 1 (`andesite_core.sv:704`) |
| `AGG_DEPTH` | `AGG_DEPTH`, default 0 (`pumice_core.sv:76`) | 0 |
| `RD_ISS_PIPE` | `RD_ISS_PIPE`, default 0 (`pumice_core.sv:81`) | not passed: the module default |

: Table SC.13: The `u_store` instance in pumice and andesite

None of this table is measured on DDR4: no model run, synthesis, timing or board exists for andesite at this geometry.

## Built but unconnected or constant

- Read CAM `sch_sid_o`, `sch_more_o`, `sch_id_o`: unconnected (`sc:429-430`, `sc:434`).
- Read CAM `sch_gsoon_nx_o`, `sch_gsoon_iss_o`: driven, but the head-record inputs are tied to 0; the hint reaches the head records through `sch_gp1_*` instead (`sc:615`, `sc:618`).
- Read CAM `sch_gp2_nx_o`, `sch_gp2_iss_o`, `sch_pred2_oh_o`: constant 0 (`rd:472-474`, `rd:480`).
- Write CAM `sch_more_o`, `commit_done_nrec_o`, `pool_head_o`, `pool_fill_o`, `pool_alloc_o`: unconnected (`sc:345`, `sc:359`, `sc:361-363`).
- Write slot facts `MC_HX_GSOON` and `MC_HX_OLDEST` in `wr_slot_x_o`: constant 0 (`sc:466-469`).
- `wd_last_i`: unused (`sc:121`).
- `age_exceed` in both CAMs: 0 while `sched_age_thresh_i` is 0.
- `r_qos` / `*_sch_qos_o`: stored and exported; whether anything reads them is the scheduler's choice (the controller chapter).

## The two storage-planes

`mc_store_bank_fifo` keeps one queue entry per DRAM burst in a queue per bank; order is the queue position, the age is held in the FIFO, and the head and second entry of each queue are the only issue candidates. It needs the read return ring. `mc_store_cam` keeps one record per page chunk in a pooled CAM per direction; order is the age matrix, the head records are computed by `mc_bank_head_records`, and reads of one id are held to AR order by the same-id gate, so the read return is the issue-order FIFO. Both present the same `mc_head_rec_t` to the scheduler and take the same record interface from the axi4-plane. The fields `gated`, `more`, `more2` and `gsoon` are driven only by `mc_store_cam`.

## Open questions and stale comments

1. `rpkg:112-121` says a write step into pending "carries rsync on its bank". The CAM raises no event for it; the head records drop the record through `sch_drop_o` (`wr:95-100`, `wr:484-486`, `wr:597`). Stale comment.
2. `pkg:131-134` says the head record has no hit flag; the struct has `hit` (`pkg:158-166`). Stale comment.
3. `pkg:241-247` describes `MC_HX_GSOON` as "at most 3 bursts left a cycle ago"; the read CAM sets the hint at 1 or 2 bursts ahead after the edge (`rd:470`). The comment and the RTL give different thresholds.
4. `rd:349-356` describes the insert in terms of `r_tot`; with `TOT_SPLIT = 1` no `r_tot` is built (`rd:381-386`). Stale comment for that build.
5. `mc_store_cam`'s header points its documentation at `common-ip/docs/mc_record_store.md` (`sc:12`, `sc:31`, and the parameter comments at `sc:74`, `sc:86`). That file is the design note of the former `mc_axi4_rec_plane`; this chapter is the module's MAS chapter. The header also says the parameters are "as the former mc_axi4_rec_plane" (`sc:24`).
6. The section comments say "intake -> CAM" (`sc:238`, `sc:244`, `sc:367`), where the block in front is now the axi4-plane. The write CAM's own header still lists `skip` and `keep` among the record fields it is given (`wr:20`); it does not read them (`wr:36-37`).
7. `wd_last_i` is carried on the record interface and unused here (`sc:121`): the write CAM counts beats to `AXI_BEATS_PER_BURST`. Nothing checks that the axi4-plane's `wd_last` agrees with the CAM's count. Not stated in the RTL whether a check is wanted.
8. `ins_hold_o` checks the read record register and the offered write record but not `r_aw_rec1`; the RTL comment says this is on purpose (`sc:651-661`). Recorded so it is not taken for an omission.
9. `AGG_DEPTH` above 0 (the member mask path `ar_rec_mlast_i` to `rd_alloc_mlast_o`, and `wr_live_o` / `rd_live_o` as the aggregation backlog) is described here from the RTL only. No controller builds it by default.
