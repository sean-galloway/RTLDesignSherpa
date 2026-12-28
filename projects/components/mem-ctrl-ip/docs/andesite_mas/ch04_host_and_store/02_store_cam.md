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


# `mc_store_cam` as andesite builds it

andesite builds the storage-plane `mc_store_cam` as `u_store` in
`andesite_core`
(`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:594-698`). The
module, its two record CAMs, the head-record stage and the head-record
contract are described once in the shared chapter that follows this one,
"The storage-plane: `mc_store_cam`". This chapter says what andesite passes
to it.

### Figure 7.1: andesite_core: the storage-plane mc_store_cam between the axi4-plane, the scheduler plane and the DFI plane

![andesite_core: the storage-plane mc_store_cam between the axi4-plane, the scheduler plane and the DFI plane](../assets/graphviz/54_andesite_store_cam_instance.png)

**Source:** [54_andesite_store_cam_instance.dot](../assets/graphviz/54_andesite_store_cam_instance.dot)

Figure 7.1 shows the store's three neighbours. Records and padded W beats
arrive from the axi4-plane; one write-done per AW and one return entry per
issued read burst go back. The scheduler plane reads the head records and
drives the write commit and the read issue. The committed write data leaves
the store as a stream to the DFI plane (`wr_cm_rd_*`, `:690-694`).

## Parameters andesite passes

| Parameter | Value | Why |
|---|---|---|
| `AXI_ID_WIDTH`, `AXI_DATA_WIDTH` | `IW`, `DW` (`:595-596`) | As the axi4-plane |
| `NUM_BANKS`, `ROW_WIDTH`, `COL_WIDTH` | the core's parameters (`:597-599`) | One head record per bank and direction |
| `AXI_BEATS_PER_BURST` | `BURST_WORDS`; 4 at the defaults (`:600`) | Beats in one DRAM burst |
| `COL_STRIDE` | `REC_COL_STRIDE` = `(BURST_WORDS * (DW / 8)) >> BYTE_OFFSET_WIDTH`; 8 at the defaults (`:324`, `:601`) | The column step of a record from one DRAM burst to the next |
| `NUM_ENTRIES` | the core's `NUM_ENTRIES`, default 16 from `andesite_sched_cfg.svh` (8 until 2026-12-28) (`:602`) | Records per direction |
| `REC_MAX_BURSTS` | default 255 (`:603`) | The longest record |
| `FAIR_OLD_AGE` | `REC_FAIR_AGE`, default 2048 from `andesite_sched_cfg.svh` (`:604`) | The age at which a record counts as old for the record lock |
| `N_SRAM_SLOTS` | `N_SRAM_SLOTS` = `NUM_ENTRIES` by default, 16 (`:605`) | Write-data slots |
| `AGE_WIDTH` | default 16 (`:606`) | Age counter width |
| `CAM_LOOKUP` | `HR_LOOKUP`: only the row-hit lookup, `MC_LU_ROW_HIT` (`:326`, `:607`) | First-ready first-come inside a bank: the lookup lane offers the oldest record that hits the open row |
| `BANK_CNT` | 0 (`:608`) | No per-bank occupancy count; `wr_bank_cnt_o` and `rd_bank_cnt_o` are open (`:670-671`) |
| `ISS_FROM_BANK` | 1 (`:609`) | The pick core names the winner bank (`iss_bank_i` = `w_cand_bank`, `:680`) |
| `AGG_DEPTH` | 0 (`:610`) | No aggregation CAM |

: Table 7.1: `u_store` parameters in andesite_core (`andesite_core.sv:595-610`)


## Inputs that come from ports of the core

| Port of the store | Source | Lines |
|---|---|---|
| `sched_age_thresh_i` | the core's `sched_age_thresh_i` | `:639` |
| `bank_row_active_i`, `bank_open_row_i` | the scheduler plane's row image, rank 0 only | `:662-663` |

: Table 7.2: Store inputs from outside the record interface

The row image is taken for rank 0 only. With `NUM_RANKS` above 1 the
lookup lane would compare every rank's records against rank 0's open rows;
andesite's default is one rank.

## Outputs andesite leaves open

`ev_aw_stall_o`, `ev_ar_stall_o` and `busy_o` are open (`:695-697`), as are
the two per-bank counts. andesite has no counter block to carry them.

## Open questions

- The row image is rank 0 only (above).
- The shared chapter's per-controller notes do not list andesite; this
  chapter's Table 7.1 is andesite's column.
