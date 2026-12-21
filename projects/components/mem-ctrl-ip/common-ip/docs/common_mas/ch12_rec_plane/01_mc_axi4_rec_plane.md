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

# Chapter 12: `mc_axi4_rec_plane` — the record store

**Module:** `macro/mc_axi4_rec_plane.sv`
**Child FUBs:** `fub/mc_rec_wr_intake.sv`, `fub/mc_rec_rd_intake.sv` (each with `fub/mc_rec_page_split.sv` and `fub/mc_addr_mapper.sv`), `fub/mc_rec_wr_cam.sv`, `fub/mc_rec_rd_cam.sv`, `fub/mc_rec_rd_return.sv`, `fub/mc_bank_head_records.sv` (x 2), and with `AGG_DEPTH > 0` `fub/mc_agg_wr.sv` / `fub/mc_agg_rd.sv` (each around `fub/mc_agg_cam.sv`)
**Package:** `includes/mc_rec_pkg.sv` (chapter 1, section 1.8)
**Design note:** [mc_record_store.md](../../mc_record_store.md) (memory-controllers MC-043, with MC-048 and MC-049 in its sections 13 and 14); [mc_agg_cam.md](../../mc_agg_cam.md) (MC-044)

`mc_axi4_rec_plane` is the record store's host plane: host AXI4 in, the scheduler contract out. It replaces both `mc_axi4_plane` (chapter 2: splitter, chopper, per-burst intakes, return ring) and `mc_storage_plane` (chapter 3: per-burst CAMs, head records) for a controller that has moved to records. A record is one CAM entry holding the part of one AR or AW that falls in one page chunk; it issues `left` DRAM bursts in column order and keeps its entry until its last burst issues. Neither of the two per-burst planes is changed by it (`macro/mc_axi4_rec_plane.sv:7-37`).

| Product | Host plane and store | Since |
|---|---|---|
| pumice | `mc_axi4_rec_plane` | memory-controllers MC-043 (2026-12-12) |
| granite | `mc_axi4_plane` + `mc_bank_fifo_store` (chapter 3) | 2026-12-18 again: it built this plane from MC-045 (2026-12-15) until the Micro Architect reverted it |
| gabbro | `mc_axi4_plane` + `mc_bank_fifo_store` (chapter 3); stays there (2026-12-20, MC-046 not taken) | |
| scoria, andesite | `mc_axi4_plane` + `mc_storage_plane` | |

: Which products build the record store (`pumice_core.sv:832`)

Pumice, the one controller that builds it, sets `ISS_FROM_BANK = 1`, because its scheduler is `mc_cmd_arb_bank` with `REC_LOCK` (chapter 4), and `BANK_CNT = 1`. It passes `AGG_DEPTH` and `RD_ISS_PIPE` through from its top (both default 0) and takes the `HR_*` stages at their default 1 (`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:832`). Granite's record-store build (2026-12-15 to 2026-12-18) set the same, with `AGG_DEPTH` tied to 0.

### Figure 12.1: `mc_axi4_rec_plane` block diagram

![mc_axi4_rec_plane block diagram](../assets/graphviz/12_mc_axi4_rec_plane.png)

**Source:** [12_mc_axi4_rec_plane.dot](../assets/graphviz/12_mc_axi4_rec_plane.dot)

## 12.1 Child-instance map

| Instance | Module | Role | Lines |
|---|---|---|---|
| `g_agg.u_agg_wr`, `g_agg.u_agg_rd` | `mc_agg_wr`, `mc_agg_rd` | The aggregation CAM between the host port and the intakes (`AGG_DEPTH > 0`; straight wires in `g_noagg`) (section 12.8) | `macro/mc_axi4_rec_plane.sv:307-411` |
| `u_wr_intake` | `mc_rec_wr_intake` | Whole host AW in, one write record per page chunk, W beats out unpadded, one B per AW | `:434-498` |
| (record register) | flops | Two-deep forward register between the write intake and the write CAM (`r_aw_rec`, `r_aw_rec1`) | `:500-561` |
| `u_wr_cam` | `mc_rec_wr_cam` | Write record CAM, the write data pool and the B release queue | `:564-621` |
| (record register) | flops | One-deep forward register between the read intake and the read CAM (`r_ar_rec`) | `:639-655` |
| `u_rd_intake` | `mc_rec_rd_intake` | Whole host AR in, one read record per page chunk; frames R | `:657-722` |
| `u_rd_cam` | `mc_rec_rd_cam` | Read record CAM with the same-id issue gate | `:724-787` |
| `u_rd_ret` | `mc_rec_rd_return` | Read return: a FIFO in issue order, an entry per burst taken at issue | `:789-819` |
| `u_wr_heads`, `u_rd_heads` | `mc_bank_head_records` | Exact per-bank head records over the record CAMs (`HEAD_EXACT`, `RECORD`) | `:874-943`, `:945-999` |

: mc_axi4_rec_plane child instances

Besides the instances the plane forms the per-slot record-extension bits (`rd_slot_x_o` / `wr_slot_x_o`, `:821-838`; chapter 1, section 1.3.4), the read record that issues if the pick core fires (`w_rd_iss_oh`, `:841-870`), the observability pulses (`:1001-1010`) and the insert hold (`ins_hold_o`, `:1012-1041`).

## 12.2 Page split and the record length cap

`mc_rec_page_split` is the combinational arithmetic both intakes share. Given the next requested beat of an INCR transfer and the beats still to cover, it describes the record that starts there: the part of the transfer inside one page chunk, the span over which the address map's (bank, row) is constant, 2^min(`bank_lsb`, `COL_WIDTH`) device words. Row-major (`bank_lsb == COL_WIDTH`) makes the chunk the page. Its outputs per record are the first DRAM burst's burst-aligned address (BUG-010 was a beat-aligned column that straddled two bursts), `skip` (index of the first requested beat in that burst), `keep` (index of the last requested beat in the last burst), `left` (bursts covered), `beats`, `last` (the record ends the transfer) and `nrec` (chunks to the end, which no intake reads). Every shift by the `bank_lsb` CSR is a constant slice under a one-hot select, as in `mc_addr_mapper` (`fub/mc_rec_page_split.sv:7-51`).

`MAX_BURSTS` caps a record: it ends at its chunk end or after `MAX_BURSTS` bursts, whichever comes first, so a legal AXI burst longer than the cap becomes more records (the Micro Architect's width ruling, 2026-12-11). The plane's `REC_MAX_BURSTS` (default 255, legal 1..256, `$error` otherwise) sets it for both intakes and sizes every record `left` counter, `LW = $clog2(REC_MAX_BURSTS + 1)` (`macro/mc_axi4_rec_plane.sv:89-96`, `:413-418`). Software must keep log2(DRAM burst words) <= `bank_lsb` so that a burst never spans two chunks; below that the outputs are undefined.

## 12.3 The record intakes

Both intakes take the whole host transfer: there is no chopper or splitter in front. Each has an `axi4_slave_rd` / `axi4_slave_wr` skid, a split stage that presents the first record straight from the skid head and, when the transfer crosses a chunk end, latches the remainder and presents the next record the next cycle with the skid's ready held low until the last record is pushed (one record per cycle), and an address mapper on the record's burst-aligned address. Both are FSM-free (`fub/mc_rec_rd_intake.sv:16-51`, `fub/mc_rec_wr_intake.sv:14-45`).

- **Read intake.** Frames R. With `RET_FRAMED = 1`, which the plane sets, the return arrives already framed by `mc_rec_rd_return` (only the requested beats, `RLAST` on `ret_rlast_i`) and every beat is forwarded. A `FIXED` or `WRAP` AR gets no record; once every earlier read has returned its `RLAST` the intake answers `len+1` SLVERR beats under the AR's id (`dbg_ar_slverr_o`). With `HAS_MLAST` (set when `AGG_DEPTH > 0`) an AR may carry a member-boundary mask from the aggregation CAM, and then owes one `RLAST` per set bit (`fub/mc_rec_rd_intake.sv:87-97`).
- **Write intake.** A `{err, len}` W-info FIFO (`WINFO_DEPTH`, default 4) is pushed per AW with its first record; a good AW's `len+1` beats pass straight to the write CAM with no `WLAST` (the CAM counts beats by each record's window and writes the zero-strobe padding itself). An error AW's beats are drained and dropped, and it is answered SLVERR once its W is drained and every earlier AW has had its B. W beats are taken only once their AW has pushed its first record. Every legal `AxLEN` works, 0 included (`fub/mc_rec_wr_intake.sv:21-55`).

A sub-beat start aligns down to the beat with the byte lanes riding the data. A narrow INCR transfer is treated as full width: the record store does not build `mc_axi4_narrow_pack`, and pumice refuses `NARROW_EN = 1` and `HAS_SNARF = 1` with an elaboration error (`pumice_core.sv:613-617`).

**The record register.** Each direction's record passes a forward register slice before the CAM, so the intake's page split and address map end at a flop instead of running into the CAM's insert and the head records' compares. It runs at one record per cycle and adds one cycle from an AR or AW to its first record in the CAM (MC-043 timing round 1). The write side is two deep (build c24): while the CAM has no free entry, the record behind the offered one waits there too, where the write head records count it as demand for its row (`pins1_*`, section 12.7) (`macro/mc_axi4_rec_plane.sv:500-561`, `:639-655`).

## 12.4 The read record CAM (`mc_rec_rd_cam`)

The read CAM is the pooled CAM store of `mc_rd_cmd_cam` holding records instead of bursts (`fub/mc_rec_rd_cam.sv:7-62`). The life of a record:

| Step | What happens |
|---|---|
| insert | the lowest free slot; the youngest in the age matrix; its same-id gate bit registered |
| STEP | a burst issues and the record has more: `col` += `COL_STRIDE`, `left` -= 1, `skip` -> 0. No pop: the head records do not move (`ev_o.step`) |
| pop | its last burst (`left == 1`) issues: the slot frees (`ev_o.base.pop` / `free`). A read record retires exactly when its last burst takes its return entry |

: mc_rec_rd_cam record life

**Same-id issue gate** (design note section 6, option A, ruled NQ2). One bit per record, `r_sid` = "an older live read record has my AXI id". It is registered at insert (the new id against every live one, excluding a record popping at the same edge) and cleared when the older same-id record retires: on a pop, the oldest remaining live record of the popped id drops its bit. A gated record is not a column candidate (`sch_col_ok_o` low) but stays a row candidate (`sch_valid_o`), so the row lane may open its row while the older record streams. Because return entries are taken at issue, same-id issue order is AR order and the return FIFO keeps the AXI same-id order on R.

**Hints the head records consume.** The CAM drives the post-edge gate and gate-soon hint both ways, as they are if no burst issues (`*_nx_o`) and if the burst at `issue_slot_i` issues (`*_iss_o`), so the head records pick with the fire (MC-043 timing round 2). For same-id chains it also drives the early-request hints `sch_gp1_*` (the predecessor is ungated with `left` <= 2) and `sch_gp2_*` (the predecessor is gated with `left == 1` and its own predecessor ungated with `left == 1`), with one-hot predecessor masks; the head records AND these with the predecessors' row hits so that a hinted column never holds the pick against an ACT its predecessor waits for (the level-hint livelock, `rec_pick` bound SEED 34418). `sch_oldest_o` marks the oldest live record (`fub/mc_rec_rd_cam.sv:143-175`).

**Parameters beyond the widths.**

| Parameter | Default | Meaning |
|---|---|---|
| `OLD_AGE` | 0 | Fairness age gate (MC-043, Micro Architect 2026-12-12): `sch_old_o[i]` = the record has been in the store at least `OLD_AGE` cycles; registered, sticky while the record lives, a power of 2 or 0 = off. The plane passes `FAIR_OLD_AGE` |
| `COL_STRIDE` | 8 | Columns per DRAM burst |
| `ISS_OH` | 0 | The `*_iss` precomputes take the issuing entry from `iss_oh_i` (one-hot from flops) instead of decoding `issue_slot_i`. The plane passes `ISS_FROM_BANK` |
| `HAS_MLAST` | 0 | Each record keeps the aggregation CAM's member mask and hands it to the return at issue |
| `ISS_REG` | 0 | MC-048 (`RD_ISS_PIPE`): one pipeline stage on the issue's way into the same-id counters (section 12.4.1) |
| `TOT_SPLIT` | 0 | MC-049 (`HR_INS_TOT`): the same-id total is `r_ahead + r_left` from flops; builds no `r_tot` at all (section 12.4.1) |

: mc_rec_rd_cam behavioural parameters (`fub/mc_rec_rd_cam.sv:71-122`)

### 12.4.1 `RD_ISS_PIPE` (MC-048) and `HR_INS_TOT` (MC-049)

`RD_ISS_PIPE` (plane default 0, and 0 in pumice) builds `ISS_REG`: the read CAM's same-id counters take each issue a cycle after the scheduler's fire, from registers loaded at the fire (`r_dd`: an older same-id burst issued; `r_do`: the record's own), and the gate's bursts-ahead compares become registers (`r_ae`). Every other CAM load takes the issuing entry from the plane's one-hot (`w_rd_iss_oh`, from flops) ANDed with the fire instead of decoding the late issue slot. The CAM's outputs, the head records and the scheduler are unchanged cycle for cycle. It is a build parameter, not a CSR: a runtime select would keep the combinational path in the netlist (`macro/mc_axi4_rec_plane.sv:101-113`, `fub/mc_rec_rd_cam.sv:100-111`).

`HR_INS_TOT` (default 1) builds `TOT_SPLIT`: a record's same-id total (bursts ahead plus its own) is formed as `r_ahead + r_left` per entry, so the insert selects that total and loads `r_ahead` only, with the add beside the id compare instead of after the select. `r_tot == r_ahead + r_left` held at every edge, so the counters equal the stored form cycle for cycle (`fub/mc_rec_rd_cam.sv:112-122`; commit 7b1090405 removed the unused `r_tot` under it).

## 12.5 The write record CAM (`mc_rec_wr_cam`)

One entry per write record; its data lives in a pool of `N_SRAM_SLOTS` burst-sized slots (`fub/mc_rec_wr_cam.sv:7-115`). The entry keeps `{bank, row, qos, age, r_older}` for its life and steps `col` and `left` at each issue; it adds `wpos`, the W stream position of its next burst, and `bpos`, its AW's B release-queue entry.

- **Positions.** `r_walloc` counts every burst admitted; an insert takes `wpos = r_walloc` and adds its `left`, so the intake's record carries no position. Positions order the stream; since build c22 they no longer name the data slot.
- **Fill.** Host W beats arrive in AW order; the fill writes the burst at position `r_wfill` beat by beat, the record's window deciding which beats are host beats and which are zero-strobe filler. Each burst lands in a slot from the free list (`r_sfree`); `r_fslot` is the reserved slot, re-reserved the cycle the burst's last beat lands. W is back-pressured only while no slot is reserved; admission never waits for a slot.
- **Eligibility.** A record is schedulable (`sch_valid_o`) when its next burst's position is below `r_wfill`; otherwise it is pending (`sch_pend_o`) and still counts in the head records' `behind_same_row` (BUG-027).
- **Slots of a record (c22).** `r_nslot` holds the slot of the record's next burst; a commit that keeps the record schedulable loads it from `r_link[r_nslot]`, the per-slot link to the record's following burst. Commit reads one 16:1 select, with no list walk on the fire path.
- **Reclaim (c22, Micro Architect ruling 2026-12-12: out of order).** A slot returns to the free list when its burst's last beat is read out of the SRAM, whatever is still pending ahead of it. The earlier in-order head held a hole until every older burst drained (windows close_page random_bl8: 731 of 1,145 W-stall cycles had drained holes). With every slot held, each holds a filled burst whose record's earlier bursts have issued, so the oldest record holding a slot is schedulable and there is no deadlock.
- **Commit.** The scheduler commits a schedulable record's next burst; the burst joins the drain queue `{slot, rec_last, entry, bpos}`, the record steps, and on its last burst it leaves the schedulable set and frees at that burst's fetch. Rate matching (`WR_DRAIN_AHEAD`, default 2; `commit_ready_o` / `commit_ready_now_o`) is `mc_wr_data_cam`'s, unchanged (chapter 3).
- **B.** One B per AW, in AW order (`B_AW_ORDER` semantics, always on). The AW's first record takes a release-queue entry `{id, k, cnt, closed}`; each record adds one to `k` and `cnt`; the last record sets `closed`; each record's completion takes one from `cnt`. The head entry leaves when closed with `cnt == 0`. A first record is admitted only with a free entry (the BUG-001 rule). `B_Q_DEPTH` defaults to 2 x `NUM_ENTRIES` because an entry outlives its record by the DFI write latency and the B channel: at `NUM_ENTRIES` the queue filled on a back-to-back single-burst write stream and refused inserts (pumice BUG-036, 105 W-stall cycles on 256 bursts) (`fub/mc_rec_wr_cam.sv:73-86`, `:141`).
- **Events.** `alloc` / `free` at insert and at the fetch of the last burst; `pop` at a commit of the last burst; `step` at any other commit. A step that leaves the record pending is reported to the head records through `sch_drop_o` (per entry, from flops), not as a pop or resync (MC-043 timing round 1). `ins` / `rsync` report a pending record coming back. Eligibility, promotion and every event except pop and step are formed from flops only.

Write merging, snarf and the per-entry lookup and oldest ports of `mc_wr_data_cam` are not built.

## 12.6 The read return (`mc_rec_rd_return`)

The record store returns R through a plain FIFO in issue order (the Micro Architect's ruling, 2026-12-10). Return entries are taken at issue and the DRAM answers in issue order, so a per-AXI-ID ring would reorder nothing: same-id order is the read CAM's gate's job. The record plane therefore does not build `mc_rd_return_ring` or `mc_rd_return_ring_id` (`fub/mc_rec_rd_return.sv:7-58`).

- **Issue-time credit.** `alloc_ready_o` is "the burst FIFO has a free entry"; the plane drives it out as `rd_issue_ready_o`. One entry per DRAM burst is taken at issue and freed when the burst's last beat leaves on R or is dropped by the window. The beat FIFO holds `DEPTH` bursts of beats, so `dfi_ret_ready_o` is never low on a legal return.
- **The beat window** (BUG-010). Beats before `skip` and after `keep` are consumed without an R beat; `RLAST` rides beat `keep` of the AR's last burst. With `HAS_MLAST` it also rides every beat the aggregation mask marks, so each member AR gets its own beats and `RLAST`.
- **Structure.** `u_meta` (`DEPTH` x `{last, keep, skip, id}`, pushed at issue; its fullness is the credit), `u_data` (`DEPTH` x `AXI_BEATS_PER_BURST` beats in block RAM, registered read) and `u_skid` (credited so a beat popped from block RAM always has a place; four credits cover the two-cycle pop-to-visible loop, so R streams a beat a cycle with no combinational path from `r_ready_i` into the block RAM read).
- `err_orphan_o` (registered) flags a DFI beat with no issued burst owing beats; the plane drives it out as `dbg_ret_orphan_o`.

`DEPTH` is the plane's `RD_RET_DEPTH` (default 32, a power of 2): read bursts in flight from issue to R.

## 12.7 Head records on records

Both `mc_bank_head_records` instances are built with `HEAD_EXACT = 1` and `RECORD = 1` (the latter `$error`s without the former), plus `CAM_LOOKUP`, `BANK_CNT`, `LEFT_W = LW` and `ISS_FROM_BANK`; the write side adds `LEFT_FLAGS` and the read side `GS_HIT_REG = HR_GS_REG`; both take `ISS_OH_REG = HR_ISS_OH && ISS_FROM_BANK` (`macro/mc_axi4_rec_plane.sv:874-999`). Chapter 3 lists the module's parameters and its other build forms; what `RECORD` changes is this (`fub/mc_bank_head_records.sv:84-114`):

- **STEP.** `HEAD_EXACT` gains one event: a non-last burst issued. The record stays; head and head2 do not move; only its `left` drops. The issue arrives as one late strobe (`iss_i`) and is split into pop or step by the entry's own flops, and a step of an entry flagged `sch_drop_i` (a write record going pending) leaves the rank at the edge like a pop.
- **`behind_same_row`** = the record's own `left > 1` after the edge, or the younger live same-row term (pending write records counted, BUG-027). Close-on-drain can therefore put auto-precharge only on a record's last burst, and only with nothing behind it. On the write side a pending record and this cycle's admission count, and so do the records waiting in the record register (`pins_*` for the offered record, `pins1_*` for the one behind it, c23 / c24): without them a last column took the auto-precharge while the next record of the same row waited for the entry that column's fetch frees (`fub/mc_bank_head_records.sv:241-255`; `macro/mc_axi4_rec_plane.sv:874-943`).
- **The row-hit lane** ranks column candidates only (`sch_col_ok_i`, the read gate); a gated record stays a head (a row candidate).
- **Record bits in `mc_head_rec_t`.** `gated`, `more`, `more2` and `gsoon` are post-edge values formed here (chapter 1, section 1.3.1), so the pick core reads no slot-indexed CAM lookup.
- **`ISS_FROM_BANK`.** The issuing record is derived from the pick core's winner bank (`iss_bank_i`, `mc_scheduler_plane` `cand_bank_o`, a flop) and this block's own records, by the core's candidate rule (the row-hit lane record when valid and the head is neither an ungated row hit nor age-exceeded, else the head), instead of decoding the issue slot. A simulation assertion checks the derived entry against the issued slot on every fire (`fub/mc_bank_head_records.sv:626-650`; the plane repeats the check for its own one-hot, `macro/mc_axi4_rec_plane.sv:841-870`).
- **`ISS_OH_REG` (`HR_ISS_OH`, MC-049, default 1).** The issuing entry is decoded from two registered per-entry flags loaded with the records, `r_hoh` ("my bank's head record") and `r_loh` ("my bank's row-hit lane record"), instead of an 8:1 record mux by the entry's bank and a slot compare per entry. Exact. The result leaves on `iss_oh_o` and is the read CAM's issue one-hot. Needs `RECORD` and `ISS_FROM_BANK` (`fub/mc_bank_head_records.sv:171-179`, `:977-1012`).
- **`GS_HIT_REG` (`HR_GS_REG`, MC-049, default 1).** The gate-soon hint's row-hit guard reads each predecessor's row hit registered (`r_hitd`) OR its row being opened (`sch_opening_i`, from the pick core's `rd_opening_i`), so the bank timers' open row leaves the hint's cone. The hint is a request hint only and the fire re-checks the gate, so a guard a cycle late can cost a cycle but never issue a wrong command (`fub/mc_bank_head_records.sv:180-188`, `:662-672`).

Routed at 75 MHz on the Nexys A7 with the three MC-049 stages, the commit message for ce4d6f1c4 records pumice at +0.047 / +0.365 / +0.330 ns and granite (then on the record store) at +0.076 / +0.107 / +0.085 ns across three implementation strategies, with 284 of 285 characterization cells cycle-identical in simulation on each.

**The insert hold (MC-043 B1).** `ins_hold_o[b]` is set, registered from flops only (the insert registers and the row image), when a request for bank b's open row is refused at the insert (the CAM full) while a streak-cap batch holds the store back (`sch_blk_act_i`). Only the offered record of each direction is checked, not `r_aw_rec1` behind it: this hold lifts the row's streak-cap block for a request the batch refused, and widening it to a queued record held rows for requests that were merely passing (`macro/mc_axi4_rec_plane.sv:1012-1041`). The scheduler plane consumes it (chapter 4).

## 12.8 The aggregation CAM (MC-044, `AGG_DEPTH`)

With `AGG_DEPTH > 0` a small CAM per direction sits between the host port and the intakes and gathers consecutive same-id sub-burst transactions to one DRAM burst into one record. It is off (`AGG_DEPTH = 0`) in every shipped build: pumice's default is 0 (granite tied it to 0 while it built the record store); the plane is then exactly the MC-043 plane (`macro/mc_axi4_rec_plane.sv:97-100`, `:385-411`).

- **`mc_agg_cam`** is the direction-agnostic slot core: `NUM_ENTRIES` slots (PRD range 2..8, starting point 4), each one DRAM burst of one AXI id, with the record CAMs' insert and age structure (a registered lowest free slot and an age matrix). A query answers, from flops, whether the transaction may join a live entry (same id, same burst, open, member room, and for reads contiguous ascending), whether a live unemitted entry of its id blocks it from passing (that entry is then closed), and whether a slot is free. An open entry is eligible when any exit holds (it is closed, its age has run out, its burst is complete, it holds the maximum members, `AGG.enable` is off, there is no backlog, or its host channel is idle) and no older open entry of its id exists; the oldest eligible entry is offered. The core never reorders same-id transactions (`fub/mc_agg_cam.sv:7-61`).
- **`mc_agg_wr`** gathers write members' data and strobes by byte, emits one AW plus one W burst over the beats the members touched, and repeats the B of that write once per member so every AW gets its own B in AW order (`fub/mc_agg_wr.sv:7-43`).
- **`mc_agg_rd`** gathers contiguous same-id ARs into one AR carrying a member mask (`m_ar_mlast_o`, a bit per beat at each member's last beat); the record store carries the mask to the return, which puts `RLAST` on every marked beat. R itself does not pass through it. With `AXI_BEATS_PER_BURST == 1` nothing is aggregable (`fub/mc_agg_rd.sv:7-37`).

Only a transaction that is INCR, full width or single-beat, inside one burst and not a whole burst (and, for reads, ending before the burst's last beat) waits, and only while `AGG.enable`, `AGG.age != 0` and its direction's store holds older work. The backlog is registered in the plane: the live records of the direction (write: valid or pending; read: valid) counted and compared against `AGG.bypass_thresh`. The compare runs at `BLW = max(CNTW, 5)` bits; an earlier 6-bit cast truncated a 64-record count (`CNTW` 7) to 0, so a full pool read as no backlog (pumice ISSUE-030 follow-up, fixed in bf0cfbf27) (`macro/mc_axi4_rec_plane.sv:307-328`).

In pumice the four controls are the `AGG` register at 0x07C, read by the build only when `AGG_DEPTH > 0` and false-pathed in the board XDCs as configuration:

| Field | Bits | Reset | Meaning |
|---|---|---|---|
| `enable` | [0] | 1 | gather sub-burst transactions |
| `age` | [6:1] | 16 | cycles an entry may wait for members from its allocation; 0 = never wait |
| `bypass_thresh` | [11:7] | 0 | an entry waits only while more than this many records of its direction are queued |
| `idle` | [15:12] | 2 | idle evict: an entry leaves once its host channel has carried no request for this many cycles; 0 = off |

: pumice AGG register (`research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl:1372-1386`; reset values as generated, `regs/generated/rtl/pumice_csr.sv:2896-2968`)

`agg_wr_merge_o` / `agg_rd_merge_o` pulse per member that joins an entry; pumice counts them into `stat_merge_o` / `stat_rd_merge_o` (`pumice_core.sv:813-826`). Granite, which does not build this plane, has no `AGG` register.

## 12.9 Parameters

| Parameter | Default | Description |
|---|---|---|
| `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH`, `AXI_DATA_WIDTH`, `AXI_USER_WIDTH` | 8, 32, 64, 1 | Host port widths (full-width INCR; FIXED / WRAP answer SLVERR) |
| `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH`, `COL_WIDTH`, `BYTE_OFFSET_WIDTH` | 1, 8, 14, 10, 3 | The address map, as `mc_addr_mapper` |
| `AXI_BEATS_PER_BURST` | 4 | AXI beats per DRAM burst (power of 2); pumice passes `BURST_WORDS` |
| `COL_STRIDE` | 8 | Column step per DRAM burst in mapper column units; pumice passes `(BURST_WORDS * DW/8) >> BYTE_OFFSET_WIDTH` |
| `NUM_ENTRIES` | 16 | Records per direction (power of 2); 16 in pumice |
| `N_SRAM_SLOTS` | 16 | Write data pool burst slots (power of 2); `NUM_ENTRIES` in pumice |
| `RD_RET_DEPTH` | 32 | Read bursts in flight, issue to R (the return FIFO) |
| `AGE_WIDTH` | 16 | CAM age counter width |
| `CAM_LOOKUP` | `MC_LU_ROW_HIT` set | Head-record lookup lanes |
| `BANK_CNT` | 1 | Per-bank allocated-record counts on `*_bank_cnt_o` |
| `ISS_FROM_BANK` | 0 | 1 = the head records and the read CAM take the issuing record from the pick core's winner bank; for a plane driven by `mc_cmd_arb_bank` `REC_LOCK`. Pumice sets 1 |
| `REC_MAX_BURSTS` | 255 | Longest record in DRAM bursts, 1..256 (section 12.2) |
| `FAIR_OLD_AGE` | 0 | The CAMs' "in the store >= this many cycles" flags (power of 2; 0 = off); pumice passes 2048 |
| `AGG_DEPTH` | 0 | Aggregation CAM entries per direction; 0 = not built (section 12.8) |
| `RD_ISS_PIPE` | 0 | MC-048 registered read issue (section 12.4.1) |
| `HR_ISS_OH` | 1 | MC-049: `mc_bank_head_records` `ISS_OH_REG` (needs `ISS_FROM_BANK`) |
| `HR_GS_REG` | 1 | MC-049: read `mc_bank_head_records` `GS_HIT_REG` |
| `HR_INS_TOT` | 1 | MC-049: `mc_rec_rd_cam` `TOT_SPLIT` |
| `IW`, `AW`, `DW`, `UW`, `SW`, `BKW`, `PTRW`, `CNTW`, `LW` | derived | Widths; `CNTW = $clog2(NUM_ENTRIES+1)`, `LW = $clog2(REC_MAX_BURSTS+1)` |

: mc_axi4_rec_plane parameters (`macro/mc_axi4_rec_plane.sv:66-139`)

## 12.10 Ports

| Group | Signals | Description |
|---|---|---|
| Clock, map | `aclk`, `aresetn`, `bank_lsb_i`, `hash_en_i`, `hash_seed_i` | As `mc_axi4_plane` |
| Host AXI4 | `s_axi_aw*`, `s_axi_w*`, `s_axi_b*`, `s_axi_ar*`, `s_axi_r*` | Whole host bursts; the full AXI4 slave set of `mc_axi4_plane` |
| Per-slot vectors | `wr_sch_valid_o`, `wr_sch_pend_o`, `{wr,rd}_sch_bank_o`, `_row_o`, `_col_o` (the next burst's column), `_older_o`, `_age_exceed_o`, `_old_o` (`FAIR_OLD_AGE`), `_qos_o`, `rd_sch_valid_o` (a row candidate); input `sched_age_thresh_i` | The registered per-slot scheduler image |
| Record facts | `rd_slot_x_o`, `wr_slot_x_o` (`[NUM_ENTRIES][MC_HX_W]`), `rd_push_id_o`, `wr_push_id_o` | The record-extension bits (the write side's `COLOK` is 1, `GSOON` and `OLDEST` 0); the id of the record offered to each CAM this cycle, which the streak cap loads into the slot visible the next cycle |
| Head records | inputs `bank_row_active_i`, `bank_open_row_i`; outputs `{wr,rd}_head_o`, `_head2_o`, `_lu_o`, `_bank_cnt_o` | The plane contract (chapter 1) |
| Streak block | inputs `wr_sch_blk_i`, `rd_sch_blk_i`, `sch_blk_act_i`, `sch_blk_chg_i`, `sch_blk_chg_rd_bank_i` / `sch_blk_chg_wr_bank_i` (default all ones), `rd_opening_i` (default 0), `iss_bank_i` (default 0); output `ins_hold_o` | The scheduler plane's MC-037 streak block applied by the exact records; the rows being opened; the winner bank; the insert hold |
| Commit / issue | `wr_commit_valid_i`, `wr_commit_slot_i`, `wr_commit_ready_o`, `wr_commit_ready_now_o`, `rd_issue_valid_i`, `rd_issue_slot_i`, `rd_issue_ready_o` | One burst per commit or issue; `rd_issue_ready_o` is the return FIFO's room |
| DFI data | `wr_cm_rd_*` (valid, ready, data, strb, last); `rd_dfi_ret_*` (valid, ready, data, resp, last) | Write drain in commit order; read return in issue order |
| Observability | `ev_aw_stall_o`, `ev_ar_stall_o` (a record waits for a CAM slot or B entry), `ev_ring_full_o` (no free return entry), `dbg_aw_slverr_o`, `dbg_ar_slverr_o`, `dbg_ret_orphan_o`, `busy_o` | Pulses for the Ocelus plane and the performance counters |
| Aggregation | inputs `agg_enable_i`, `agg_age_i` (6), `agg_bypass_thresh_i` (5), `agg_idle_i` (4), all default 0; outputs `agg_wr_merge_o`, `agg_rd_merge_o` | Section 12.8; unread when `AGG_DEPTH = 0` |

: mc_axi4_rec_plane ports (`macro/mc_axi4_rec_plane.sv:140-281`)

## 12.11 Not built here

Narrow transfers (the narrow pack replays R in AR order), snarf, per-burst read and write combining, the shared address mapper and the per-bank CAM store are not built by the record plane (design note section 8). Pumice elaborate-checks the conflicting knobs (section 12.3). The FR-FCFS pick core's per-entry lookup and oldest ports are not produced: a record store pairs with `mc_cmd_arb_bank` (chapter 4).

## 12.12 Verification

Formal units under `formal/mc_common/`: `mc_rec_page_split`, `mc_rec_rd_intake`, `mc_rec_wr_intake`, `mc_rec_rd_cam`, `mc_rec_wr_cam`, `mc_rec_rd_return`, `mc_rec_pick`, `mc_streak_rec`, `mc_axi4_rec_plane`, `mc_agg_rd`, `mc_agg_wr`. Simulation tests in `common-ip/dv/tests/`: `test_mc_rec_rd_intake.py`, `test_mc_rec_wr_intake.py`, `test_mc_rec_rd_cam.py`, `test_mc_rec_wr_cam.py`, `test_mc_rec_head_records.py`, `test_mc_rec_pick_lock.py`, `test_mc_agg_cam.py`. This book does not record pass status; the tracker items and commit messages do.

## Open questions

- The headers of `mc_rec_rd_intake` and `mc_rec_wr_intake` say `mc_axi4_narrow_pack` sits ahead of them "as before", but the record plane does not build it and pumice refuses `NARROW_EN = 1` (`fub/mc_rec_rd_intake.sv:10`, `fub/mc_rec_wr_intake.sv:10`). Narrow support on the record store is an open MC-043 point.
