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

> **Status (2026-12-17): pumice builds the record read CAM.** Since memory-controllers MC-043 (2026-12-12) the read scheduling window is `mc_rec_rd_cam` inside `mc_axi4_rec_plane`. The per-burst `mc_rd_cmd_cam` of `mc_storage_plane` is not built by pumice (scoria keeps it; granite and gabbro use the per-bank FIFO store, `mc_bank_fifo_store`; see [common_mas mc_storage_plane](../../../../../common-ip/docs/common_mas/ch03_storage_plane/01_mc_storage_plane.md)). The file name of this chapter is kept for link stability.

# Read Record CAM (`mc_rec_rd_cam`)

**Module:** `mc_rec_rd_cam.sv`
**Location:** `common-ip/rtl/fub/`
**Category:** FUB
**Parent:** `mc_axi4_rec_plane` (`u_rd_cam`, `common-ip/rtl/macro/mc_axi4_rec_plane.sv:724-788`)
**Status:** Implemented, built by pumice

---

## Purpose

`mc_rec_rd_cam` is the read scheduling window of the record store. Each entry
is a **record**: the part of one AR that falls in one page chunk
(`mc_rec_pkg::mc_rec_rd_t`, from `mc_rec_rd_intake`, see
[ch02/02](02_axi4_slave.md)). A record never changes bank or row and issues its
`left` DRAM bursts in column order. The CAM holds no read data: a burst's
return metadata leaves at issue for the return FIFO `mc_rec_rd_return`
([ch02/18](18_rd_data_path.md)), which is a plain FIFO in issue order.

Life of a record (`mc_rec_rd_cam.sv:17-28`):

| Event | When | Effect |
|-------|------|--------|
| insert | the record register offers a record and a slot is free | lowest free slot; youngest in the age matrix; same-id state loaded |
| STEP | a burst issues and the record has more | `col += COL_STRIDE`, `left -= 1`, `skip -> 0`; the record stays (no pop; the head records do not move) |
| pop | the record's last burst issues (`left == 1`) | the slot frees at that edge |

: Table 2.4.1: Life of a read record

One issue per cycle. A record retires exactly when its last burst takes its
return-FIFO entry.

## Parameters

| Parameter | Module default | Bound in pumice | Purpose |
|-----------|----------------|-----------------|---------|
| `NUM_ENTRIES` | 16 | `CAM_N` = `NUM_ENTRIES` = 16 | records |
| `NUM_BANKS` / `ROW_WIDTH` / `COL_WIDTH` | 8 / 14 / 10 | core geometry | |
| `AXI_ID_WIDTH` | 8 | `IW` | |
| `AGE_WIDTH` | 16 | 16 | free-running age counter |
| `OLD_AGE` | 0 | `FAIR_OLD_AGE` = `REC_FAIR_AGE` = 2048 | fairness age gate: `sch_old_o` once a record has been in the store this many cycles (a power of 2; 0 = off) |
| `AXI_BEATS_PER_BURST` | 4 | `BURST_WORDS` | AXI beats per DRAM burst |
| `COL_STRIDE` | 8 | `REC_COL_STRIDE` = `(BURST_WORDS * DW/8) >> BYTE_OFFSET_WIDTH` (`rtl/top/pumice_core.sv:650`) | column step per burst |
| `LW` | `MC_REC_LEFT_W` (9) | `$clog2(REC_MAX_BURSTS + 1)` = 8 | width of `left` |
| `ISS_OH` | 0 | `ISS_FROM_BANK` = 1 | the issue precomputes read the issuing entry from `iss_oh_i` (from the head records' flops) |
| `HAS_MLAST` | 0 | `AGG_DEPTH > 0` (0 by default) | keep the aggregation CAM's member mask per record |
| `ISS_REG` | 0 | `RD_ISS_PIPE` = 0 | MC-048 registered issue into the same-id counters |
| `TOT_SPLIT` | 0 | `HR_INS_TOT` = 1 (plane default, not overridden by `pumice_core`) | MC-049: same-id total formed as `r_ahead + r_left`; no `r_tot` |

: Table 2.4.2: `mc_rec_rd_cam` parameters

## Interface

| Group | Signals | Notes |
|-------|---------|-------|
| Insert | `ins_valid_i`, `ins_ready_o`, `ins_rec_i`, `ins_mlast_i` | `ins_ready_o` is the registered free-slot flag |
| Scheduling vectors | `sch_valid_o`, `sch_bank_o`, `sch_row_o`, `sch_col_o` (next burst), `sch_left_o`, `sch_older_o`, `sch_age_exceed_o`, `sch_old_o`, `sch_qos_o`, `sch_id_o` | registered fields, per slot |
| Record-lock facts | `sch_col_ok_o`, `sch_sid_o`, `sch_gsoon_o`, `sch_more_o`, `sch_oldest_o` | see "Same-id gate" |
| Head-record precomputes | `sch_colok_nx_o`, `ins_gated_o`, `sch_colok_iss_o`, `ins_gated_iss_o`, `sch_gp1_nx_o` / `_iss_o`, `sch_gp2_*` (tied 0), `sch_pred_oh_o`, `sch_pred2_oh_o` (tied 0), `iss_oh_i` | the head records' next-state inputs, "no burst issues" and "the burst at the issue slot issues" versions |
| Issue | `issue_valid_i`, `issue_slot_i`, `issue_ready_o` | `issue_ready_o = iss_ready_i` (`:299`): return-FIFO room, never slot-qualified |
| Return metadata | `iss_valid_o`, `iss_ready_i`, `iss_id_o`, `iss_skip_o`, `iss_keep_o`, `iss_last_o`, `iss_mlast_o` | one return-FIFO entry per burst, same cycle as the issue |
| Events | `ev_o` (`mc_rec_ev_t`) | insert, STEP, pop for `mc_bank_head_records` |
| Status | `busy_o` | any record live |

: Table 2.4.3: `mc_rec_rd_cam` interface

`mc_axi4_rec_plane` turns `sch_left_o`, `sch_col_ok_o`, `sch_gsoon_o` and
`sch_oldest_o` into the per-slot record-lock facts `rd_slot_x_o`
(`MC_HX_MORE` = left > 1, `MC_HX_MORE2` = left > 2, `MC_HX_COLOK`,
`MC_HX_GSOON`, `MC_HX_OLDEST`; `mc_axi4_rec_plane.sv:824-831`) for the
scheduler plane's streak cap and the pick core.

## Per-record state

| State | Meaning |
|-------|---------|
| `r_valid` | the record is live |
| `r_bank`, `r_row` | constant for the record's life |
| `r_col`, `r_left`, `r_skip` | the next burst's column, bursts not yet issued, leading beats to drop (first burst only) |
| `r_keep`, `r_rlast`, `r_id`, `r_qos` | return metadata and priority |
| `r_older[i][j]` | age matrix: `i` inserted before `j` |
| `r_age`, `r_age_exceed`, `r_old` | insert time stamp; `age_thresh_i` exceeded; `OLD_AGE` reached (sticky while the record lives) |
| `r_ahead` | bursts of OLDER live records of the same AXI id not yet issued |
| `r_sm[i]` | one-hot row: the older live records of `i`'s id (loaded at insert, column cleared at each pop) |
| `r_sid`, `r_gsoon` | the same-id gate (`r_ahead != 0`) and the gate-soon hint, registered |
| `r_have_free`, `r_free` | the lowest free slot after the edge, registered |
| `r_mlast` | `HAS_MLAST` only: the member mask |

: Table 2.4.4: Read record state

## Same-id gate and early request

AXI requires same-id reads to return in AR order. The record store gets that
from issue order: a record may issue a column only when every older record of
its id has issued all its bursts. The return FIFO then answers in issue order,
which is AR order within an id, and R interleaves ids (AXI4-legal).

- **Bursts ahead.** At insert, `r_ahead` of the new record is the same-id total
  of the YOUNGEST live record of its id (that record's own bursts plus every
  burst ahead of it), picked by a one-hot AND-OR with no adder on the insert
  path. Each issue of an older same-id burst takes one off.
- **Gate.** `r_sid = (r_ahead != 0)`. A gated record is not a column candidate
  (`sch_col_ok_o = 0`, `:494`) but stays a row candidate (`sch_valid_o`): the
  row lane may open its row while the older same-id record streams.
- **Early request.** `sch_gp1_*` marks a gated record with one or two bursts
  ahead after this edge (`:468`). The head records AND it with "every older
  same-id record is a row hit" (`sch_pred_oh_o = r_sm`), so a hinted column
  never holds the pick against an ACT its predecessor waits for. It is a hint
  only; the fire still needs `COLOK`.
- **Oldest.** `sch_oldest_o` is the live record with no live record inserted
  before it (`:227`), the pick core's first-come tie-break among equals.

### MC-049: `TOT_SPLIT` (`HR_INS_TOT = 1`, built)

The same-id total a new record copies is `r_ahead + r_left` of the youngest
same-id record, formed per entry from flops (`g_tot_split`, `:379`), so the
insert only selects it; there is no stored `r_tot` (`g_tot_stored`, `:385`, is
the `TOT_SPLIT = 0` form). The counters are cycle-identical to the stored form.

### MC-048: `ISS_REG` (`RD_ISS_PIPE`, default 0, not built)

With `RD_ISS_PIPE = 1` the issue reaches the same-id counters one cycle after
the fire: `r_ahead` takes registered decrements (`r_dd`, `r_do`), and the
gate's "ahead == 0..3" compares become registers (`r_ae`) loaded at the fire.
Every other update takes the issuing entry from the plane's one-hot
(`iss_oh_i`, from flops) ANDed with the fire. The CAM's outputs are those of
the unregistered CAM cycle for cycle. pumice's default (0) is the c31
controller, wire for wire.

## Insert, issue and age

- **Free slot.** Registered (`r_free`, `r_have_free`; `:584`, `:613`): the
  insert's write enables start from a flop, not a priority encode. A slot
  popped at an edge is offered from the cycle after next.
- **Issue.** `issue_slot_i` names the record; `iss_skip_o` is the record's
  `skip` (zero after its first burst), `iss_keep_o` the record's `keep` on its
  last burst and `AXI_BEATS_PER_BURST - 1` otherwise, `iss_last_o` its `rlast`
  on its last burst. The issued burst is a pop on its last burst
  (`w_iss_lastb`, `:302`), else a STEP; every issue steps the slot's column
  (`:563`).
- **Age.** `r_age_exceed` sets once a record has waited
  `{age_thresh_i, 4'h0}` cycles (`age_thresh_i` 0 = off, `:590`); `r_old` once
  it has been in the store `OLD_AGE` cycles (`:593`). `sch_old_o` feeds the
  scheduler plane's streak-cap age gate.

## Events

`ev_o` (`mc_rec_pkg::mc_rec_ev_t`) tells `mc_bank_head_records` what the next
edge does: `base.ins` / `base.alloc` at insert, `base.pop` / `base.free` at a
record's last burst, `step` / `step_slot` on any other burst. A burst issue is
exactly one of `step` and `base.pop`. The read side never goes pending, so it
never raises `rsync`.

## Not built

Read combining (`MERGE_EN`), the per-bank CAM store, the FR-FCFS lookup and
oldest ports, and the snarf probe of `mc_rd_cmd_cam` have no counterpart here
(`mc_rec_rd_cam.sv:55-57`); `pumice_core` raises an elaboration `$error` for
any parameter that asks for them (`rtl/top/pumice_core.sv:607-621`).

## Verification

`common-ip/dv/tests/fub/test_mc_rec_rd_cam.py`; formal in
`formal/mc_common/mc_rec_rd_cam`.
