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

> **Status (2026-12-17): NOT BUILT in pumice.** Since memory-controllers MC-043 (2026-12-12) pumice returns read data through `mc_rec_rd_return`, a plain FIFO in issue order with one entry per DRAM burst taken at issue ([ch02/18](18_rd_data_path.md)). `mc_rd_return_ring` and `mc_rd_return_ring_id` belong to `mc_axi4_plane`, which pumice no longer builds; granite, gabbro and scoria keep them (see [common_mas mc_axi4_plane](../../../../../common-ip/docs/common_mas/ch02_axi4_plane/01_mc_axi4_plane.md)). `pumice_core` requires `RD_PER_ID = 1`, `RD_RET_BYPASS = 0` and `RD_RET_FALLTHRU = 0` so older instantiations elaborate, and raises an elaboration `$error` otherwise (`g_bad_ret`, `rtl/top/pumice_core.sv:619-621`).

# Read Return Ring (`mc_rd_return_ring`, not built)

**Module:** `mc_rd_return_ring.sv`, `mc_rd_return_ring_id.sv`
**Location:** `common-ip/rtl/fub/`
**Category:** FUB
**Parent:** `mc_axi4_plane` (not built by pumice)
**Status:** Not built in pumice; replaced by `mc_rec_rd_return`

---

## Why the ring is gone from pumice

The ring existed to give every read a ticket in AR order at admission, so a
read could leave the scheduling CAM at issue while the ring held it for the
DRAM round trip, and to release reads in AR order (later: per AXI id) even
though DRAM returned them in issue order.

On the record store the ticket is taken **at issue**, not at admission
(Micro Architect ruling 2026-12-10). DRAM returns bursts in issue order, so
the tickets arrive in the order they were taken and a ring never reorders
anything. Same-id order moves to the read CAM's same-id issue gate
(`mc_rec_rd_cam`, [ch02/04](04_rd_cmd_cam.md)): a read record issues only
after every older same-id record finished issuing, so issue order is
already AR order within an id. What is left is a FIFO, `mc_rec_rd_return`.
The R contract is unchanged: same-id reads in AR order, different ids may
interleave at DRAM-burst granularity.

The capacity point that created the ring (2026-09-08: an entry held from
insert to R-drain made the CAM depth the in-flight read limit) still holds
on the record store: the read record frees at its last burst's issue, and
`RD_RET_DEPTH` bursts can be in flight from issue to R independently of the
16 records.

## History: the per-AXI-ID return ring (TASK-063 round 7 to MC-043)

Before MC-043, with `mc_rd_return_ring` `PER_ID = 1` (the plane's `RD_PER_ID`, which `pumice_core` then defaulted to `!HAS_SNARF`) the ring instantiates `mc_rd_return_ring_id` as `u_rd_ring.g_per_id.u_id` and ties its own AR-order logic off: `u_rd_ring.r_head` and the other AR-order fields read 0, and a debug probe must read the per-ID core instead. Allocation (AR order, at the tail), the issue-order fill, the BRAM and the prefetch skid are unchanged. The release changes: **a read leaves as soon as its data is complete and every older read of its own AXI ID has left.**

### Figure 2.5: The per-AXI-ID return ring (`mc_rd_return_ring_id`)

![The per-AXI-ID return ring](../assets/graphviz/19_rd_return_ring_id.png)

**Source:** [19_rd_return_ring_id.dot](../assets/graphviz/19_rd_return_ring_id.dot) (derived from the common MAS figure, kept in step)

- **Per slot**: pending (`r_pend`), the youngest older same-ID slot still pending at allocation (`r_pred`, found the cycle after allocation from the one-hot "youngest pending of its ID" bits `r_yng`, so the search is an ID compare and an OR encode), a not-yet-eligible bit for that cycle (`r_pnew`), done (`r_done`) and the read's metadata word `{agg, last, src, AxLEN, id}` (`r_meta`).
- **Choice**: the oldest slot from the head that is pending, data complete and has no pending predecessor; the chosen slot's successors are released by a registered broadcast the next cycle.
- **Data complete a cycle sooner**: from the cycle the last beat is being written, so a slot is chosen at the edge its data lands and fetched the cycle after; the head also advances in the very cycle its last beat drains (round 7). Without these the per-ID ring held slots two cycles longer than the AR-order ring and `test_pumice_core_perf_read_inflight` read 0.84 beats/cycle against its 0.85 floor.
- **R framing**: `mc_rd_intake` `RD_PER_ID` frames R from the metadata drained with each beat; its AR-order FIFO is not built. Needs `HAS_SNARF = 0`; `RD_RET_BYPASS` / `RD_RET_FALLTHRU` are not built in this mode.
- **Read combining**: the shadow ticket and the pinned source slot are carried over.

**The R contract.** Sub-reads (DRAM bursts) of reads with different AXI IDs may interleave on R; one sub-read's beats stay contiguous; all reads of one ID and the sub-reads of one burst keep AR order, with `RLAST` on the burst's last sub-read. AXI4 allows read data of different IDs to interleave, and the Micro Architect ruled it the pumice contract (2026-12-07). Anything that assumes AR-order, uninterleaved R from pumice is wrong at the default; the characterization harness matches R beats to their AR by RID (hash mode).

#### Waveform 2.3: Read return, per-AXI-ID release against AR order (same stimulus, simulated)

![Read return: per-AXI-ID release vs AR order](../assets/waves/20_rd_ring_per_id_vs_ar_order.png)

**Source:** `design/waves/20_rd_ring_per_id_vs_ar_order.json` (Verilator run of `mc_rd_return_ring`, `PER_ID` 1 and 0, `DEPTH` 8, two beats per sub-read). Bursts A (ID A, tickets 0-1), B (ID B, tickets 2-3) and C (ticket 4) are allocated in AR order and issued 3, 2, 0, 4, 1. On the per-ID ring ticket 3 waits for its predecessor ticket 2; burst B leaves on R at cycles 18-21, ahead of the older burst A; A0 leaves at 22-23, C4 at 24-25 and A1 at 27-28, so ID C's sub-read sits between burst A's two sub-reads. The AR-order ring releases nothing before ticket 0 and finishes at cycle 34 instead of 28.

**Measured.** Proxy at the board's ring depth (64), the per-entry arbiter: return-to-R median / p95 on windows random 9 / 10 with the AR-order ring, 5 / 6 with the final per-ID ring; mixed 5 / 13 against 5 / 6; bandwidth 1.000 on every cell, 0 mismatched. On BANK_PICK (round 6 form) windows random went from 23 / 34 to 6 / 8. Board (Nexys A7, 75 MHz), the default bitstream `ddr2_char_pumice_sku75_fr38r7c`: all 189 cells 1.000 against the AR-order replay, 189 / 189 integrity clean; 75 MHz closed at +0.111 ns (47,432 LUT / 39,388 FF; +3,040 LUT / +4,674 FF over fr38 for the per-ID ring and `DEMAND_PIPE`).

**Verification.** `test_pumice_top_rd_per_id` (4 traffic types x 4 cores, including an `ar_order` variant with `RD_PER_ID = 0`, both geometries); every other pumice test ran the per-ID ring. Formal `formal/mc_common/mc_rd_return_ring_id`: cover passes at step 8, BMC holds through step 20, and the same-ID release mutant fails at step 8. The release decision (`w_rdy`, `w_elig`, `w_take`, `w_head_adv`) is mapped in `pumice_signal_contracts.xlsx` ("K-maps rd ring id"); its one 0 cell is the per-ID order guarantee, and no term names another ID.

