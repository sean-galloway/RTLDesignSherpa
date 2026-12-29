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


# `mc_store_cam` as scoria builds it

scoria builds the family's record CAM store, `mc_store_cam`, as `u_store`
in `scoria_core`
(`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:799-901`). The
module, its record CAMs, its write-data pool and its head-record stage are
described once in the shared chapter that follows this one, "The
storage-plane: `mc_store_cam`". This chapter says what scoria passes to it.

### Figure 8.1: scoria_core: the storage-plane mc_store_cam (u_store) between the axi4-plane, the scheduler plane and the DFI plane

![scoria_core: the storage-plane mc_store_cam (u_store) between the axi4-plane, the scheduler plane and the DFI plane](../assets/graphviz/54_scoria_store_cam_instance.png)

**Source:** [54_scoria_store_cam_instance.dot](../assets/graphviz/54_scoria_store_cam_instance.dot)

Figure 8.1 shows the store between its three neighbours. Records and padded
write beats arrive from the axi4-plane. Head records, lookup records and
per-slot facts go to the scheduler plane; commits, issues, the row image,
the block masks and the winner bank come back. Committed write data goes to
the DFI plane.

## Parameters scoria passes

The parameter list is at `:800-817`.

| Parameter | Value | Why |
|---|---|---|
| `COL_STRIDE` | `REC_COL_STRIDE` (`:533`, `:809`) | columns per DRAM burst, for stepping a record |
| `NUM_ENTRIES` | the core's `NUM_ENTRIES`, default 16 from `CFG_NUM_ENTRIES` in `scoria_sched_cfg.svh` (8 until 2026-12-28; the board point passes 16) (`:843`) | records per direction |
| `REC_MAX_BURSTS` | 255 (`:811`) | longest record |
| `FAIR_OLD_AGE` | `REC_FAIR_AGE` = 2048, from `CFG_REC_FAIR_AGE` (`:125`, `:812`) | a record older than this many cycles raises its "old" flag (`common-ip/rtl/fub/mc_rec_rd_cam.sv:80-84`, `:596-598`), which the streak cap uses under the record lock. The module default is 0 (`common-ip/rtl/macro/mc_store_cam.sv:68`) |
| `N_SRAM_SLOTS` | the core's `N_SRAM_SLOTS` = `NUM_ENTRIES` (`:813`) | write-data slots |
| `AGE_WIDTH` | 16 (`:814`) | record age counter width |
| `CAM_LOOKUP` | `HR_LOOKUP` = `CFG_CAM_LOOKUP` = 1, the `MC_LU_ROW_HIT` bit (`:530`, `:815`) | one lookup lane: the row-hit lane |
| `BANK_CNT` | 1 (`:816`) | build the per-bank record counts for the `SCHED_BANK_CNT_*` registers |
| `ISS_FROM_BANK` | 1 (`:817`) | the head-record stage selects by the pick core's winner bank, `iss_bank_i` = `w_cand_bank` (`:885`). The module default is 0 (`mc_store_cam.sv:56`) |

: Table 8.1: mc_store_cam parameters in scoria_core

## Connections particular to scoria

| Port | Connection | Line |
|---|---|---|
| `sched_age_thresh_i` | `SCHED_POLICY.age_thresh`; a record older than this raises `age_exceed` in its head record (`mc_store_cam.sv:144`) | `:839` |
| `bank_row_active_i`, `bank_open_row_i` | the scheduler plane's row image, rank 0 | `:867-868` |
| `wr_bank_cnt_o`, `rd_bank_cnt_o` | to `stat_bank_cnt_wr_o`, `stat_bank_cnt_rd_o` (`:605-609`) | `:875-876` |
| block masks | the streak cap's block masks from the scheduler plane | `:877-883` |
| `ins_hold_o` | to the scheduler plane | `:884` |
| `iss_bank_i` | `w_cand_bank` | `:885` |
| commit and issue | `w_wr_commit_*`, `w_rd_issue_*` | `:886-892` |
| `wr_cm_rd_*` | committed write data to the DFI plane | `:893-897` |
| `ev_aw_stall_o`, `ev_ar_stall_o` | write store full, read store full, to the Ocelus plane | `:898-899` |
| `busy_o` | open | `:900` |

: Table 8.2: mc_store_cam connections in scoria_core

## What scoria does not build

There is no merge: `WR_MERGE_EN` and `RD_MERGE_EN` stop elaboration, and
the merge counters read 0 (`:506-508`, `:612-613`). The other stores scoria
used before are archived.

## Open questions

- The shared chapter still has one sentence that describes scoria's move
  onto this store as future work.
- `REC_FAIR_AGE` and `REC_MAX_BURSTS` cannot be set through `scoria_top`.
