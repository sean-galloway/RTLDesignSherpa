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

> **Status (2026-12-17): pumice builds the record write CAM.** Since memory-controllers MC-043 (2026-12-12) the write scheduling window and write-data store is `mc_rec_wr_cam` inside `mc_axi4_rec_plane`. The per-burst `mc_wr_data_cam` of `mc_storage_plane` (with snarf, write combining and the per-entry lookup ports) is not built by pumice; scoria keeps it, and granite and gabbro hold write data in the per-bank FIFO store's slot pool (`mc_bank_fifo_store`) instead (see [common_mas mc_storage_plane](../../../../../common-ip/docs/common_mas/ch03_storage_plane/01_mc_storage_plane.md)). The file name of this chapter is kept for link stability.

# Write Record CAM and Data Pool (`mc_rec_wr_cam`)

**Module:** `mc_rec_wr_cam.sv`
**Location:** `common-ip/rtl/fub/`
**Category:** FUB
**Parent:** `mc_axi4_rec_plane` (`u_wr_cam`, `common-ip/rtl/macro/mc_axi4_rec_plane.sv:564`)
**Status:** Implemented, built by pumice

---

## Purpose

`mc_rec_wr_cam` holds one entry per write **record**: the part of one AW
that falls in one page chunk (`mc_rec_pkg::mc_rec_wr_t`
`{bank, row, col, id, qos, left, skip, keep, first, last}`, from
`mc_rec_wr_intake`, see [ch02/02](02_axi4_slave.md)). The record's write data
lives in a pool of `N_SRAM_SLOTS` burst-sized slots, filled in AW order and
reclaimed out of order. The CAM also releases one B per AW, in AW order
(`mc_rec_wr_cam.sv:7-110`).

An entry keeps `{bank, row, qos, age, r_older}` for its life and steps two
fields at each commit: `col` (the next burst's column, `+= COL_STRIDE`) and
`left` (bursts not yet committed). It adds `wpos` (the W-stream position of
its next burst) and `bpos` (its AW's B release-queue entry).

## Parameters

| Parameter | Module default | Bound in pumice | Purpose |
|-----------|----------------|-----------------|---------|
| `NUM_ENTRIES` | 16 | 16 | records |
| `AXI_DATA_WIDTH` | 64 | core `DW` | pool word width |
| `AXI_BEATS_PER_BURST` | 4 | `BURST_WORDS` | beats per DRAM burst |
| `COL_STRIDE` | 8 | `REC_COL_STRIDE` (`rtl/top/pumice_core.sv:650`) | column step per burst |
| `MAX_BURSTS` | 256 | `REC_MAX_BURSTS` = 255 | longest record, bursts |
| `AGE_WIDTH` | 16 | 16 | |
| `OLD_AGE` | 0 | `FAIR_OLD_AGE` = 2048 | fairness age gate, as on the read CAM |
| `N_SRAM_SLOTS` | 16 | `N_SRAM_SLOTS` = `NUM_ENTRIES` = 16 | burst slots in the pool (power of 2, >= 2) |
| `WR_DRAIN_AHEAD` | 2 | module default | commits queued ahead of the drain |
| `B_Q_DEPTH` | `2 * NUM_ENTRIES` | module default (32) | B release-queue entries (BUG-036) |

: Table 2.5.1: `mc_rec_wr_cam` parameters (binding at `common-ip/rtl/macro/mc_axi4_rec_plane.sv:564-576`)

Elaboration guards (`mc_rec_wr_cam.sv:233-253`): `N_SRAM_SLOTS` and
`NUM_ENTRIES` powers of 2 and >= 2, `AXI_BEATS_PER_BURST` a power of 2, every
width within its `mc_rec_pkg` field, `WR_DRAIN_AHEAD` <= the drain-queue
depth (4).

## Structure

| Element | RTL | Role |
|---------|-----|------|
| Entry state | `r_valid`, `r_din`, `r_bank`, `r_row`, `r_col`, `r_qos`, `r_left` (+ flopped compares `r_lnz`, `r_lgt1..3`), `r_wpos`, `r_bpos`, `r_age`, `r_older`, `r_age_exceed`, `r_old` (`:270-290`) | the record |
| Stream positions | `r_walloc` (bursts admitted), `r_wfill` (bursts fully written) | order the W stream; eligibility |
| Free list | `r_sfree`, `r_fsv` / `r_fslot` (slot reserved for the burst being filled), `r_fprev`, `r_nslot[entry]`, `r_link[slot]` | out-of-order slot reclaim (c22) |
| Fill queue | `u_fill_q` (`gaxi_fifo_sync`, depth `NUM_ENTRIES`, `:342`) | each record's beat window, AW order |
| Drain queue | `u_drain_q` (`gaxi_fifo_sync`, depth 4, `:437`) | `{slot, rec_last, entry, bpos}` per committed burst |
| Write-data pool | `r_mem [N_SRAM_SLOTS * AXI_BEATS_PER_BURST]` of `{strb, data}` (`:532`) | block RAM, one write port (fill), one read port (drain) |
| Prefetch skid | `r_sk_*`, two deep | synchronous-read RAM to one beat per cycle |
| B release queue | `r_rq_*`, `r_b_outst` | one entry per AW |

: Table 2.5.2: `mc_rec_wr_cam` storage

## Behaviour

- **Insert.** `ins_ready_o = w_have_free && w_fq_wr_ready && (r_aw_open || w_b_room)`
  (`:331`): a free entry, room in the fill queue, and, for an AW's first
  record, a free B entry (the bound is applied at admission; the drain never
  waits for B). The free entry is a combinational lowest-free encode. The
  insert takes `wpos = r_walloc` and adds the record's `left` to `r_walloc`.
  Admission never waits for a data slot.
- **Fill.** Host W beats arrive in AW order (`wd_*`). The fill writes the
  burst at position `r_wfill` beat by beat into the reserved slot; the
  record's beat window makes the `skip` leading beats of its first burst and
  the beats after `keep` in its last zero-strobe, zero-data filler, so the
  intake passes W unpadded. `wd_ready_o = w_fq_rd_valid && w_room && !w_f_pad`
  (`:370`): W stalls only while no slot is reserved (every slot holds a
  filled, undrained burst) or while the fill writes filler. The slot is
  re-reserved, lowest free slot from flops, the cycle a burst's last beat
  lands.
- **Eligibility.** A record is schedulable (`sch_valid_o`) when its next
  burst's position is below the registered `r_wfill`: a burst counts from
  the cycle after its last beat lands. Otherwise it is pending (`sch_pend`),
  and the head records' `behind_same_row` still counts it (BUG-027). One
  record becomes schedulable per edge at most (lowest entry first), and
  eligibility, promotion and every event except pop / step are formed from
  flops. A pending record therefore becomes schedulable two cycles after its
  last W beat.
- **Commit.** The scheduler commits a schedulable entry's next burst
  (`commit_valid_i` only for an entry with `sch_valid_o` set; fires on
  `commit_valid_i && commit_ready_now_o`). The burst joins the drain queue;
  the record steps (`col`, `left`, `wpos`) and stays; on its last burst it
  leaves the schedulable set. The commit reads `r_nslot[commit_slot]` (a
  16:1 select, no list walk). Rate matching:
  `commit_ready_now_o = w_dq_wr_ready && (r_dq_occ < WR_DRAIN_AHEAD)`
  (`:418`); `commit_ready_o` is the same against next cycle's occupancy
  (`:425`).
- **Drain and reclaim.** The drain reads the slot's beats through the
  two-deep prefetch skid onto `cm_rd_*` (toward `mc_dfi_cdc`). A slot
  returns to the free list at its fetch-last
  (`w_fetch_last`, `:564`, `:797`), whatever is still pending ahead of it in
  the stream (Micro Architect ruling 2026-12-12). No deadlock: with every
  slot held, each holds a filled burst whose record's earlier bursts have
  issued, so the oldest record holding a slot is schedulable. The entry
  frees at the fetch-last of its last burst.
- **Drop.** A commit that leaves a record's next burst unfilled takes it out
  of the schedulable set; the head records see `sch_drop_o` (per entry, from
  flops) and drop it from the rank at the edge.

## B release

One B per AW, AW order, always on. The AW's first record takes a
release-queue entry `{id, k, cnt, closed}`; every record of the AW adds one
to `k` and to `cnt`; the AW's last record sets `closed`; a record's
completion (the last beat of its last burst consumed by the DFI side,
`w_rec_done`, `:568`) takes one from `cnt`. The head entry leaves when
closed and `cnt == 0` (`commit_done_valid_o`, `:585`), carrying `k` on
`commit_done_nrec_o`. `mc_rec_wr_intake` raises BVALID from it.

An entry lives from the AW's first insert until its B is taken, past the
record's free by the DFI write latency and the B channel, so it outlives the
record. pumice BUG-036: at `B_Q_DEPTH = NUM_ENTRIES` the queue filled on a
back-to-back single-burst write stream at `BURST_WORDS = 1` and refused
inserts; the default is now `2 * NUM_ENTRIES` (`:141`).

## Events

`ev_o` (`mc_rec_ev_t`) to `mc_bank_head_records`: `alloc` / `free` (insert,
fetch-last of the last burst); `pop` (commit of a record's last burst);
`step` (any other commit); `ins` (a record becomes schedulable and no
younger record of its bank is); `rsync` (the same when one is: a record that
went pending mid-stream comes back behind a younger one).

## Observability

`pool_fill_o`, `pool_alloc_o` (stream positions) and `pool_head_o` (fill
minus bursts held in slots) for formal, tests and the performance counters;
`busy_o`.

## Not built

Write combining, snarf, and the per-entry lookup and oldest ports of
`mc_wr_data_cam` (`mc_rec_wr_cam.sv:103-104`). `pumice_core` raises an
elaboration `$error` for the parameters that ask for them
(`rtl/top/pumice_core.sv:607-614`).

## Verification

`common-ip/dv/tests/fub/test_mc_rec_wr_cam.py`; formal in
`formal/mc_common/mc_rec_wr_cam`.
