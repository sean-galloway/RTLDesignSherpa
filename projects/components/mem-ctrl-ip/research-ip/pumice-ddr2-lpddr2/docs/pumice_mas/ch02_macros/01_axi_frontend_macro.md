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

# AXI front-end macro: `mc_axi4_rec_plane` instantiation

**Module:** `mc_axi4_rec_plane` (common IP)
**Location:** `projects/components/mem-ctrl-ip/common-ip/rtl/macro/mc_axi4_rec_plane.sv`
**Category:** Plane-1 macro in `pumice_core`
**Instance:** `u_rec_plane` (`rtl/top/pumice_core.sv:832-948`)
**Child FUBs:** `mc_rec_wr_intake` (with `mc_rec_page_split`, `mc_addr_mapper`), `mc_rec_rd_intake` (same), `mc_rec_wr_cam`, `mc_rec_rd_cam`, `mc_rec_rd_return`, two `mc_bank_head_records` (`u_wr_heads`, `u_rd_heads`), and `mc_agg_wr` / `mc_agg_rd` when `AGG_DEPTH > 0`

> **Status (2026-12-17).** Since memory-controllers MC-043 package 5 (2026-12-10) `pumice_core` builds `mc_axi4_rec_plane` in place of `mc_axi4_plane` + `mc_storage_plane`. The macro page for `mc_axi4_plane` described the pre-record core and is superseded here; granite, gabbro and scoria keep `mc_axi4_plane` (see [common_mas mc_axi4_plane](../../../../../common-ip/docs/common_mas/ch02_axi4_plane/01_mc_axi4_plane.md)).

## Purpose

The record plane is the whole host side of the controller: the AXI4 slave,
the page split and address map, both scheduling windows, the write-data
pool, the read return and the per-bank head records the BANK_PICK core
reads. It replaces two planes, so the storage seam between them is gone:
the scheduler plane talks to the record plane directly.

One CAM record per page chunk of an AR or AW (chunk = `2^min(bank_lsb,
COL_WIDTH)` device words), 16 records per direction; tickets for the read
return are taken at issue.

## Internal structure

| Instance | FUB | Lines (`mc_axi4_rec_plane.sv`) | Page |
|----------|-----|-------------------------------|------|
| `g_agg.u_agg_wr`, `g_agg.u_agg_rd` | `mc_agg_wr`, `mc_agg_rd` (only `AGG_DEPTH > 0`; `g_noagg` passes the port through) | 307-411 | [ch02/27](../ch02_blocks/27_agg_cam.md) |
| `u_wr_intake` | `mc_rec_wr_intake` | 434 | [ch02/02](../ch02_blocks/02_axi4_slave.md) |
| AW record register | `r_aw_rec`, `r_aw_rec1` (two deep) | 500-547 | ch02/02 |
| `u_wr_cam` | `mc_rec_wr_cam` | 564 | [ch02/05](../ch02_blocks/05_wr_cmd_cam.md) |
| AR record register | `r_ar_rec` (one deep) | 640-655 | ch02/02 |
| `u_rd_intake` | `mc_rec_rd_intake` | 657 | ch02/02 |
| `u_rd_cam` | `mc_rec_rd_cam` | 724 | [ch02/04](../ch02_blocks/04_rd_cmd_cam.md) |
| `u_rd_ret` | `mc_rec_rd_return` | 789 | [ch02/18](../ch02_blocks/18_rd_data_path.md) |
| per-slot facts | `rd_slot_x_o` / `wr_slot_x_o` (`MC_HX_*`) | 824-837 | ch02/04 |
| `u_wr_heads`, `u_rd_heads` | `mc_bank_head_records` | 874, 945 | [ch02/25](../ch02_blocks/25_head_rec_store.md) |
| events, status | `ev_*`, `busy_o`, `ins_hold_o` | 1004-1041 | below |

: Table M1.1: `mc_axi4_rec_plane` child instances

The AW/AR record registers put one cycle between an intake's record and the
CAM insert; the write side is two deep so a record register never stalls a
back-to-back record stream behind a CAM insert.

## Parameter map in `pumice_core`

| Parameter | Bound value in `pumice_core` | Notes |
|-----------|------------------------------|-------|
| `AXI_ID_WIDTH` / `AXI_ADDR_WIDTH` / `AXI_DATA_WIDTH` / `AXI_USER_WIDTH` | `IW` / `AW` / `DW` / `UW` | `DW = DFI_DATA_WIDTH`: one AXI beat is one DFI word; `UW = 1` (`pumice_core.sv:363-367`) |
| `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH`, `COL_WIDTH` | core geometry | |
| `BYTE_OFFSET_WIDTH` | `BYTE_OFFSET_WIDTH` | to the address mappers |
| `AXI_BEATS_PER_BURST` | `BURST_WORDS` | `BL_PUMICE / DFI_RATE` DFI words per burst (`:343`); sub-DFI-word bursts are expanded in the DFI plane |
| `COL_STRIDE` | `REC_COL_STRIDE` | `(BURST_WORDS * DW/8) >> BYTE_OFFSET_WIDTH` (`:642`) |
| `NUM_ENTRIES` | `CAM_N` = `NUM_ENTRIES` = 16 | records per direction (`:60`, `:593`) |
| `REC_MAX_BURSTS` | 255 | longest record in bursts (`:65`); `LW` = 8 |
| `FAIR_OLD_AGE` | `REC_FAIR_AGE` = 2048 | fairness age gate for the MC-037 streak cap (`:69`) |
| `N_SRAM_SLOTS` | `CAM_SRAM_N` = `N_SRAM_SLOTS` = `NUM_ENTRIES` | write-data pool slots (`:80`, `:594`) |
| `RD_RET_DEPTH` | 32 | read bursts in flight, issue to R (`:81`) |
| `AGE_WIDTH` | 16 | (`:310`) |
| `CAM_LOOKUP` | `HR_LOOKUP` = `CAM_LOOKUP` | head-record lookup lanes; default the row-hit lane (`:175`, `:626`) |
| `BANK_CNT` | 1 | per-bank allocated-record counts on `*_bank_cnt_o` |
| `ISS_FROM_BANK` | 1 | the read CAM's issue precomputes take the issuing entry from the pick core's winner bank (`iss_bank_i`) through the head records' flops (MC-043 timing round 4) |
| `AGG_DEPTH` | `AGG_DEPTH` = 0 | aggregation CAM depth; 0 builds no aggregation (`:74`) |
| `RD_ISS_PIPE` | `RD_ISS_PIPE` = 0 | MC-048 registered issue into the read CAM's same-id counters (`:79`) |

: Table M1.2: `mc_axi4_rec_plane` parameter map (`rtl/top/pumice_core.sv:832-857`)

Plane parameters that `pumice_core` leaves at their defaults:
`HR_ISS_OH = 1` and `HR_GS_REG = 1` (MC-049: the issuing one-hot from the
head records' registered state, the gate-soon hit registered),
`HR_INS_TOT = 1` (MC-049: the read CAM's `TOT_SPLIT`). The plane builds the
issue one-hot from the head records when `HR_ISS_OH && ISS_FROM_BANK`
(`mc_axi4_rec_plane.sv:850-859`), and a simulation assertion checks that
it equals the issue slot at every issue (`:862-868`).

## External boundaries

- **Upstream:** the host AXI4 slave (`s_axi_*`), the only SoC-facing
  interface; the address-map controls `bank_lsb_i`, `hash_en_i`,
  `hash_seed_i`; the AGG CSR fields `agg_enable_i`, `agg_age_i`,
  `agg_bypass_thresh_i`, `agg_idle_i`.
- **To and from `mc_scheduler_plane`:** the scheduling vectors
  (`*_sch_valid/bank/row/col/older/age_exceed/old/qos`, `wr_sch_pend_o`),
  the per-slot facts `*_slot_x_o`, the push ids `*_push_id_o`, the head
  records (`*_head_o`, `*_head2_o`, `*_lu_o`, `*_bank_cnt_o`), and back the
  commit / issue (`wr_commit_*`, `rd_issue_*`), the bank state
  (`bank_row_active_i`, `bank_open_row_i`), the MC-037 streak block
  (`*_sch_blk_i`, `sch_blk_*`), `rd_opening_i`, `iss_bank_i` and
  `ins_hold_o`.
- **To and from `mc_dfi_2p1_plane`:** write data `wr_cm_rd_*` toward the
  write-data CDC FIFO; read return `rd_dfi_ret_*` from the read CDC FIFO.
- **Status and events:** `busy_o` is left unconnected. `ev_aw_stall_o` (an
  AW record waiting on the write CAM), `ev_ar_stall_o` (the same for AR),
  `ev_ring_full_o` (the return FIFO refuses an issue; the name is kept from
  the ring), `dbg_aw_slverr_o` (an AW answered SLVERR, FIXED or WRAP; wired
  to the ragged-AW event), `dbg_ret_orphan_o` go to the performance
  counters and `mc_ocelus_plane`; `dbg_ar_slverr_o` is left unconnected.
  `agg_wr_merge_o` / `agg_rd_merge_o` count merges into `stat_merge_o` /
  `stat_rd_merge_o` when `AGG_DEPTH > 0` (`pumice_core.sv:814-830`).

## Push-id contract

`rd_push_id_o` / `wr_push_id_o` (`mc_axi4_rec_plane.sv:839`, `:869`) are
the AXI id of the record presented to each CAM by its record register
(`r_ar_rec` / `r_aw_rec`, flops), for the scheduler plane's per-id
bookkeeping. A record's id is constant for its life.

## Insert hold (MC-043 B1)

`ins_hold_o` (`mc_axi4_rec_plane.sv:1012-1041`) is per bank: set when a
record for that bank's open row is refused at the insert (the CAM full)
while a streak-cap batch holds the store's records back (`sch_blk_act_i`).
It lifts that row's streak-cap block so the request is not late only because
of the batch. It is formed from the record registers and the row image, all
flops, and registered once more. Only the offered write record (`r_aw_rec`)
is checked, not `r_aw_rec1` queued behind it: a record merely passing the
insert register must not hold the row.

## Tests

- `common-ip/dv/tests/fub/test_mc_rec_*.py` (intakes, CAMs, head records),
  `test_mc_agg_cam.py`; formal `formal/mc_common/mc_axi4_rec_plane` and the
  per-FUB `mc_rec_*` directories.
- Every pumice core and top test drives the plane through the AXI4 BFMs;
  `test_pumice_core_elab_guards.py` checks that each retired parameter
  value raises its elaboration `$error`.
