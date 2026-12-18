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

# Write and Read Data Paths

Since memory-controllers MC-043 (2026-12-10) the controller-side data path is part of the record plane, `mc_axi4_rec_plane` (Ch 3.1). There is no separate storage plane on pumice. The record plane holds the write data and the read return, and the DFI plane moves the beats to and from the PHY. The record store design is in [mc_record_store.md](../../../../../common-ip/docs/mc_record_store.md).

History: until 2026-10-09 the CAMs were `pumice_wr_data_cam` / `pumice_rd_cmd_cam` inside `pumice_axi4_plane`; from then until MC-043 they were `mc_wr_data_cam` / `mc_rd_cmd_cam` in the common `mc_storage_plane`, with one CAM entry per DRAM burst, read-your-write snarf and optional write / read combining. None of that is in the current pumice build.

## Write data

1. W beats are written into burst slots of the write CAM's pool (`N_SRAM_SLOTS` slots, default `NUM_ENTRIES` = 16; one slot is one DRAM burst of `BURST_WORDS` DFI words). Slots are taken from a free list.
2. A record's bursts become schedulable as they fill. The scheduler commits one burst at a time (`wr_commit_*`).
3. The DFI write serializer drains the committed burst from its slot (`wr_cm_rd_*`, in commit order) and drives `dfi_wrdata` / `dfi_wrdata_en` / `dfi_wrdata_mask` at the PHY write latency. The slot is returned to the free list when it has drained, so slots are reclaimed out of order.
4. The AW's single B is released, in AW order, once its last record has drained.

## Read data

1. The scheduler issues a read burst (`rd_issue_*`). The issue pushes the burst's framing (ID, first and last beat, last-burst flag) into `mc_rec_rd_return`.
2. The DFI read aligner returns the burst's beats (`rd_dfi_ret_*`) in issue order into the return FIFO (`RD_RET_DEPTH` bursts, default 32).
3. The plane drops the beats outside the AR's window, sets RID and RLAST, and drives R. A same-ID issue gate keeps reads of one ID in AR order; reads of different IDs may interleave at DRAM-burst granularity.

## What remains pumice-specific

### Observed status registers

`pumice_top` captures data-path telemetry from the scheduler and training plane into the CSR. Observable registers relevant to the data path include:

- `PAGE_STATS_HIT` — every column command issued (READ/WRITE, with or without AP); this is a lower-bound hit count, not a true hit count (do not derive hits as `PAGE_STATS_HIT - SCHED_STATS_ACT`; see pumice ISSUE-014);
- `PAGE_STATS_MISS`, `PAGE_STATS_EMPTY` — page-state counters;
- `OBS_ROW_HIT[0..7]` — per-bank row-hit counts (the only sound row-hit count; pumice BUG-020);
- `SCHED_STATS_ACT`, `SCHED_STATS_PRE` — activate/precharge counts;
- `REF_STATS_REF`, `REF_STATS_REF_BUSY` — refresh commands issued and refresh commands that deferred useful work (TASK-012);
- `STALL_BP`, `STALL_REFRESH`, `STALL_TURNAROUND`, `STALL_TCCD`, `STALL_ACTLIMIT`, `STALL_BANKTIMER`, `STALL_NOREQ` — scheduler stall attribution.

- `STORE_STATS_MERGE`, `STORE_STATS_RD_MERGE`: aggregation-CAM joins when `AGG_DEPTH > 0`; 0 otherwise.

These counters are free-running and clear only on `aresetn`; software brackets a workload and reads deltas. The optional PERF_* block (`PUMICE_PERF_CNT = 1`) instead snapshots and clears all its counters together on `PERF_CTRL.snap` (Ch 6.3).

### DFI-side data movement

The controller-side CAMs are only half of the end-to-end data path. The DFI-side write serialization and read alignment are delegated to the common `mc_dfi_2p1_plane` ([`common_mas` chapter 7](../../../../../common-ip/docs/common_mas/ch07_dfi_2p1_plane/01_mc_dfi_2p1_plane.md)), which holds `mc_dfi_wr_serializer` and `mc_dfi_rd_aligner`. `pumice_core` sizes its read FIFO for `RD_RET_DEPTH` bursts in flight (`RD_MAX_OUTSTANDING = RD_RET_DEPTH`, `RD_FIFO_DEPTH = RD_RET_DEPTH x BURST_WORDS`) and its write-data FIFO at 32. Pumice passes runtime PHY timing offsets (`t_phy_wrlat`, `t_rddata_en`) and DFI phase selects (`rd_phase`, `wr_phase`) from the `PHY_TIMING` and `DFI_PHASE` CSRs into that plane.
