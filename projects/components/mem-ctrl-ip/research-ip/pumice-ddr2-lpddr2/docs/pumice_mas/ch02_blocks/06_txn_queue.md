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

# Transaction Queue (retired — replaced by the two command CAMs)

> ## RETIRED — no standalone FUB
>
> The unified transaction queue (`txn_queue_fub`) described by the SWAG was
> **never built as a separate block**. The scheduling-view function it was meant
> to provide is delivered directly by the two command CAMs:
>
> - **Pending writes** live in the write record CAM
>   [`mc_rec_wr_cam`](05_wr_cmd_cam.md): one entry per page-chunk record of
>   an AW, `{bank, row, col}` stepping per burst, a free-running age, and the
>   burst data in a pool of `N_SRAM_SLOTS` slots.
> - **Pending reads** live in the read record CAM
>   [`mc_rec_rd_cam`](04_rd_cmd_cam.md): one entry per page-chunk record of
>   an AR; a burst's return metadata leaves at issue for the return FIFO
>   `mc_rec_rd_return` ([ch02/18](18_rd_data_path.md)).
> - **Per-direction completion**: B from the write CAM's AW-order release
>   queue, R from the return FIFO, both framed by the record intakes
>   ([`mc_rec_wr_intake` / `mc_rec_rd_intake`](02_axi4_slave.md)).
>
> Since memory-controllers MC-043 (2026-12-12) these are the record store
> (`mc_axi4_rec_plane`). The sections below were written against the
> per-burst CAMs of `mc_storage_plane` (`mc_wr_data_cam`, `mc_rd_cmd_cam`),
> which pumice no longer builds; read them as the history of where the
> queue's responsibilities went. The scheduler-visibility, lifecycle, age and
> backpressure points hold for the record CAMs with "entry" read as
> "record", except that a record stays live across its bursts (it steps
> rather than pops) and a read record frees at its last burst's issue.
>
> This chapter is retained to document *where the queue's responsibilities went*
> and *why*. The SWAG's entry-format, four-state lifecycle, `cam_slot_idx`
> reverse pointer, and `row_hit_cached` broadcast are all superseded and should
> not be treated as the current architecture.

**Status:** Retired

---

## What the CAMs do instead

The SWAG separated a narrow "scheduling view" (the queue) from a wide "metadata
view" (the CAMs) to keep the scheduler's per-cycle comparator fan-in small. The
live design collapses the two: each CAM entry carries **both** the scheduling key
and the metadata, and the scheduler reads the CAMs' per-entry schedulable
vectors directly.

### Scheduler visibility (replaces the parallel `q_entries` bus)

Each CAM exposes, through `mc_storage_plane`, per-slot registered fields: `*_sch_valid` (schedulable), `*_sch_bank/row/col`,
`*_sch_older` (the `NUM_ENTRIES x NUM_ENTRIES` age-order matrix),
`*_sch_age_exceed` (aged past `SCHED_POLICY.age_thresh`) and `*_sch_qos`,
plus `wr_sch_pend` (allocated, data not landed) and one `*_sch_head_rel` per
CAM (the oldest entry's relative age). The arbiter
(`mc_cmd_arb_frfcfs`) classifies every entry of both CAMs as column, ACT or PRE
candidate and picks FR-FCFS: row hits first, then oldest by the age matrix,
with read priority from its `FR_RD_PRIO` direction register. The row hit is
not a CAM query: with `ROW_HIT_HELD` (pumice's build) it is one held bit per
slot from `mc_row_hit_track` in `mc_scheduler_plane` (`rd_sch_hit_i` /
`wr_sch_hit_i`), otherwise a compare against the registered bank image. That
held bit is the role the SWAG's `row_hit_cached` field played, kept coherent by
the tracker rather than a broadcast.

History: the first common arbiter drove `N_SCHED_LU` per-bank lookup ports
(`N_LU = NUM_BANKS`) with `{bank, open row}` and took an `oldest` port. The
CAMs still carry those ports, but `mc_storage_plane` ties them off.

### Entry lifecycle (replaces FREE/PENDING/ISSUED/COMPLETING)

The four-state queue lifecycle is replaced by per-entry flags in each CAM:

| SWAG queue state | Live equivalent (write CAM)         | Live equivalent (read CAM)          |
|------------------|-------------------------------------|-------------------------------------|
| FREE             | `!r_valid`                          | `!r_valid`                          |
| PENDING          | `r_valid && r_fdone && !r_sched`    | `r_valid`                           |
| ISSUED           | `r_sched` (enqueued to drain FIFO)  | entry freed; ticket to the ring's issue-order FIFO |
| COMPLETING       | commit-drain streaming, then evict  | owned by `mc_rd_return_ring`        |

A committed or issued entry drops out of `*_sch_valid` (`r_sched` on the write
side; the read entry is freed), and the arbiter's per-entry in-flight guards
cover the cycles before that drop reaches its pick pipeline. Together they
guarantee the arbiter never picks the same slot twice — the role the
`pick_valid_mask` played in the SWAG.

### Age (replaces the saturating `age` counter)

Both CAMs use a free-running `AGE_WIDTH` counter and wrap-safe relative age
(`rel = age_ctr - entry_age`). Oldest = max `rel`. There is no saturation, no
`AGE_MAX` parameter, and no `age_max_runtime` CSR clip; wrap-safety makes
saturation unnecessary.

### Backpressure (replaces `q_high_water` / `q_full`)

There is no queue occupancy watermark. Backpressure is structural: the write path
stalls when the wr-data CAM has no free entry or its fill FIFO is full; the read
path stalls when the rd-cmd CAM is full or the intake's order FIFO is full. The
AXI channels back-pressure through the intake FIFOs.

## Why the split disappeared

The queue existed to make a *single* wide scheduling snapshot cheap. The CAM
entries already hold the scheduling key, so the CAMs' own per-entry vectors are
the scheduling view. Keeping a second copy of
`{rank, bank, row}` in a queue, plus the `cam_slot_idx` reverse pointer and the
`row_hit_cached` broadcast coherency machinery, would have been pure overhead.

See [ch02/07](07_scheduler.md) for the arbiter that consumes the CAM lookup
ports and [ch02/04](04_rd_cmd_cam.md) / [ch02/05](05_wr_cmd_cam.md) for the CAM
internals.
