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

# Performance Pathologies

A specification made only of ideals cannot be used to recognise a bad capture.
These are the shapes that mean something is wrong, each one measured on this
board and captioned with the number it produced, so an ILA trace can be matched
against it by eye.

They divide into two kinds, and the distinction matters more than it sounds.
**Bad performance is correct**: every byte is right, every transaction
completes, and the only symptom is the shape. That is the class that ships,
because nothing fails. **Pathological** shapes are the ones where the design is
wedged or about to be.

> **Vintage.** These shapes were captured 2026-09, before the sdpram
> burst-boundary fix (`amba 71d48b6f7`, 2026-10-02). The fix is on the harness
> UART/debug SRAM, off this datapath, and the 2026-10-03 post-fix board re-run
> reproduces the healthy endpoints these shapes are measured against (writes
> 570.3, row_major read 572.3 MB/s — `char-perf/reports/char_postfix_2026-10-03.csv`,
> FINDINGS_litedram_ab_2026-10-03.md). Captions below keep their capture-date
> numbers; where a post-fix re-measure exists it is noted inline. They were
> also captured before the record store (memory-controllers MC-043,
> 2026-12-10) replaced the per-burst CAMs and the return ring, and before
> BANK_PICK became pumice's only pick core; each caption says where that
> changes the mechanism.

## Bad performance -- correct, just slow

#### Waveform 7.11: Admit gate at half rate

![Admit gate at half rate](../assets/waves/13_bad_admit_gate_half_rate.png)

BAD PERF -- read admit at HALF rate. The arm bit was cleared by its own admit and could only re-set the next cycle, so one sub-command (= one DRAM burst = one column here) admitted every TWO cycles. Ceiling 0.5 x 8 B x 75 MHz = 300 MB/s; measured 291.7 against 570 for writes. Integrity was perfect throughout -- this shape is the ONLY symptom. (The per-burst intake this was measured on is gone; the shape is how any half-rate intake presents.)

#### Waveform 7.12: Reads bounded by the read-return depth

![Reads bounded by the read-return depth](../assets/waves/14_bad_ring_depth_bound.png)

BAD PERF -- reads bounded by `RD_RET_DEPTH`, not by tCCD. An entry is held from allocation until its beat drains to R ~49 cycles later, so the sustained rate is depth / latency: 32/49 = 0.78 col/cycle = 470.9 MB/s, exactly what the board measured at depth 32 on the 2026-09 return ring (entries taken at admit). Issue goes idle in bursts (no free entry) even though every DRAM timer is clear. Depth 64 -> 571.3 MB/s (572.3 re-measured on the post-fix image, 2026-10-03), which is why the board builds 64. The record store's return FIFO takes its entry at issue rather than admit, which shortens the hold by the queueing time but leaves the bound depth / round trip.

#### Waveform 7.13: Page thrash

![Page thrash](../assets/waves/15_bad_page_thrash_col_major.png)

BAD PERF -- page thrash (col_major). Every access is a different row in the SAME bank, so each column costs PRE + tRP + ACT + tRCD before it can issue: ~8 cycles of overhead per 8 bytes. Board: 102.4 MB/s read at AxLEN 4 on the 2026-09-10 image (114.7 re-measured 2026-10-03, open_page col_major bl4) against 572.3 for row_major -- a 5x penalty with identical DRAM and identical controller settings. The fix is the ADDRESS MAP, not the controller.

#### Waveform 7.14: Read/write turnaround thrash

![Read/write turnaround thrash](../assets/waves/16_bad_rw_turnaround_thrash.png)

BAD PERF -- read/write turnaround thrash. Switching direction every column pays tWTR or tRTW each time and the DQ bus idles in the gap. This is the workload a global reorder window exists to fix: pumice batches same-direction columns and sustains 571.1 MB/s with both directions live (2026-10-04 post-fix re-verification, 570.1 on 2026-09-10), where LiteDRAM's per-bank round-robin pays the turnaround and reaches 285.8 (285.6 on 2026-09-10).

#### Waveform 7.15: Refresh storm

![Refresh storm](../assets/waves/17_bad_refresh_storm.png)

BAD PERF -- refresh storm. With tREFI cranked down, every refresh costs PREA + REF + tRFC and closes every open row, so the next access is a guaranteed page miss too. w_rfc_busy blocks ACT and REF alike. Board sweep: fast_refresh vs slow_refresh is the axis that isolates this; the cost is roughly tRFC/tREFI of the bus plus the re-activation of every row it closed.

## Pathological

#### Waveform 7.16: Row ping-pong between masters

![Row ping-pong between masters](../assets/waves/18_patho_row_pingpong_masters.png)

PATHOLOGICAL -- row ping-pong between masters. Two generators on different ROWS of the same banks force a PRE+ACT pair between every pair of columns; the row buffer never survives a grant. Measured accidentally 2026-09-10: spacing two readers a device/4 region apart put them in the same banks and collapsed row_major from 570 to 224 MB/s. Place concurrent masters in NEIGHBOURING banks, not distant rows.

#### Waveform 7.17: In-order serialization

![In-order serialization](../assets/waves/19_patho_inorder_serialization.png)

PATHOLOGICAL -- in_order (SCHED_POLICY.order_mode=1, a mode of the retired per-entry FR-FCFS core; BANK_PICK ignores order_mode, so pumice can no longer select it). Every entry is eligible and several are page hits, but only the HEAD may issue, so a row-interleaved stream pays PRE+ACT between consecutive columns while the hit sits two entries back. This is the cost of the mode, not a defect: it exists to make ordering observable. Roughly 13x on the board (2026-10-03 post-fix image: 45.0 MB/s vs 572.3 open_page, row_major bl8; was ~17x against the 2026-09 close-page baseline) -- it was used to prove reordering is what buys the bandwidth. The shape remains the signature of any head-of-line serialisation.

#### Waveform 7.18: Stale bank image (closed)

![Stale bank image (closed)](../assets/waves/09_failure_stale_image_wedge.png)

CLOSED FAILURE (2026-09, mask relaxed, no forward state): the 2nd same-bank RD classified on a STALE row image -> lands on a closing row -> never returns -> the in-order AR drain wedges -> the stuck RD head-of-line-blocks WRs in the shared command FIFO -> the write path 'wedges first'. Reference only.

#### Waveform 7.19: Write drain wedge (closed)

![Write drain wedge (closed)](../assets/waves/11_write_same_bank_wedge_ref.png)

CLOSED WEDGE (2026-09 hypothesis, kept as reference): same-bank WR pipelining fills the drain FIFO (8); cm_rd_ready (DFI accepting writes) stalls -> commit_ready=0 -> the arbiter's WRs stop -> gen_wr_done never asserts. The signal names are the pre-record-store write CAM's.

## How to use these

Take the board's own numbers first (`build-perf/host/pumice_master.py --char`),
then match the shape. The bandwidth alone rarely says which of these you have:
the admit gate, the return-depth bound and a refresh storm all present as
"reads are slow and the data is fine", and they are told apart by *where* the
idle cycles sit -- at the intake, at the return FIFO, or behind a tRFC
counter. On a `PUMICE_PERF_CNT` build, `PERF_AR_STALL` (AR held at the
port) and the mean AR-to-R latency (`PERF_RD_LAT_SUM / PERF_RD_LAT_CNT`)
narrow it down before an ILA is needed.

The last two diagrams are historical. They are the failure chains this design
closed, kept because recognising them is still the fastest way to rule them out.
