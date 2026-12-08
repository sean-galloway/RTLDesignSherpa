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

> **Status (2026-10-10): this block lives in common-ip now.** The RTL is `mc_axi4_plane`; its microarchitecture is owned by [common_mas mc_axi4_plane — AXI4 host interface and read-return ring](../../../../../common-ip/docs/common_mas/ch02_axi4_plane/01_mc_axi4_plane.md). This chapter keeps the pumice provenance and measured history; for current interfaces and parameters, read the common chapter.

# Read Return Ring (`mc_rd_return_ring`)

**Module:** `mc_rd_return_ring.sv`
**Location:** `common-ip/rtl/fub/`
**Category:** FUB
**Parent:** `mc_axi4_plane`
**Status:** Implemented

> **New block (2026-09-08).** Before it, `mc_rd_cmd_cam` held a read from
> insert all the way to R-drain and buffered the returned data per entry. That
> made the CAM's entry count the in-flight read limit, and Little's law then
> bounds read bandwidth: eight entries over a ~27-cycle DRAM round trip is
> 8 x 8 B / 27 cyc, about 180 MB/s on the board (pre-ring-fix state, 2026-09; the return-ring fix took board reads to ~572 MB/s), no matter how good the
> scheduler is.
>
> The ring splits the two jobs. The CAM entry now lives **insert -> issue
> only** and is purely a scheduling window; the ring holds the read for its
> whole DRAM round trip. In-flight capacity is `DEPTH` (32), decoupled from the
> CAM depth, which only has to be as deep as the scheduling window.

---

## Purpose

A read is given a **ticket** — a ring slot — when it is admitted, in AR order.
The CAM entry that schedules it is freed the cycle its column **issues**, and
the ticket alone follows the read through DRAM. Returns arrive in **issue**
order, because the DFI path is in order; each lands in its ticket's slot. The
ring drains from its **head in AR order** once the head's data is complete. (That is the AR-order ring, `RD_PER_ID = 0`. Pumice's default, `RD_PER_ID = 1`, releases per AXI ID instead: see "Per-AXI-ID release" below.)

That gives the ordering guarantee AXI needs (per-ID reads return in request
order) without an age matrix and without an oldest-entry pick: **AR order is
the ring order**, structurally.

## Structure

FSM-free. The state is:

| Element | Role |
|---|---|
| head / tail pointers | tail allocates a ticket, head drains in AR order |
| per-slot `ready` + `resp` | is this slot's burst complete, and its RRESP |
| issue-order ticket FIFO | maps the next DFI return to the slot that issued |
| BRAM | the burst data, one slot per in-flight read |
| fetch pointer + 2-deep skid | runs ahead of head across the synchronous-read BRAM |
| per-slot `shadow` + `src` | read combining: a shadow slot drains its source slot's beats |

The prefetch skid is the same one `mc_rd_cmd_cam` uses, under the same
1-cycle BRAM read-latency contract.

## Interfaces

| Group | Direction | Purpose |
|---|---|---|
| `alloc_*` | in / out | with the CAM insert, in AR order; returns `alloc_ticket_o` (= ring tail). `alloc_ready_o` is the ring-not-full backpressure that gates AR acceptance. `alloc_merge_i` / `alloc_src_i`: this ticket is a shadow of `alloc_src_i` (read combining) |
| `issue_*` | in | from the CAM when the column issues: pushes the ticket into the issue-order FIFO |
| `dfi_ret_*` | in | the in-order DFI return stream: data, last, resp |
| `drain_*` | out | AR-order drain to `mc_rd_intake` |
| `occ_o` / `busy_o` | out | occupancy and any-in-flight, for observation |

## Per-AXI-ID release (`RD_PER_ID`, pumice default since TASK-063 round 7)

The sections above describe the AR-order ring (`PER_ID = 0`). With `mc_rd_return_ring` `PER_ID = 1` (the plane's `RD_PER_ID`, which `pumice_core` defaults to `!HAS_SNARF`, so 1 on the FPGA SKU) the ring instantiates `mc_rd_return_ring_id` as `u_rd_ring.g_per_id.u_id` and ties its own AR-order logic off: `u_rd_ring.r_head` and the other AR-order fields read 0, and a debug probe must read the per-ID core instead. Allocation (AR order, at the tail), the issue-order fill, the BRAM and the prefetch skid are unchanged. The release changes: **a read leaves as soon as its data is complete and every older read of its own AXI ID has left.**

### Figure 2.1: The per-AXI-ID return ring (`mc_rd_return_ring_id`)

![The per-AXI-ID return ring](../assets/graphviz/19_rd_return_ring_id.png)

**Source:** [19_rd_return_ring_id.dot](../assets/graphviz/19_rd_return_ring_id.dot) (derived from the common MAS figure, kept in step)

- **Per slot**: pending (`r_pend`), the youngest older same-ID slot still pending at allocation (`r_pred`, found the cycle after allocation from the one-hot "youngest pending of its ID" bits `r_yng`, so the search is an ID compare and an OR encode), a not-yet-eligible bit for that cycle (`r_pnew`), done (`r_done`) and the read's metadata word `{agg, last, src, AxLEN, id}` (`r_meta`).
- **Choice**: the oldest slot from the head that is pending, data complete and has no pending predecessor; the chosen slot's successors are released by a registered broadcast the next cycle.
- **Data complete a cycle sooner**: from the cycle the last beat is being written, so a slot is chosen at the edge its data lands and fetched the cycle after; the head also advances in the very cycle its last beat drains (round 7). Without these the per-ID ring held slots two cycles longer than the AR-order ring and `test_pumice_core_perf_read_inflight` read 0.84 beats/cycle against its 0.85 floor.
- **R framing**: `mc_rd_intake` `RD_PER_ID` frames R from the metadata drained with each beat; its AR-order FIFO is not built. Needs `HAS_SNARF = 0`; `RD_RET_BYPASS` / `RD_RET_FALLTHRU` are not built in this mode.
- **Read combining**: the shadow ticket and the pinned source slot are carried over.

**The R contract.** Sub-reads (DRAM bursts) of reads with different AXI IDs may interleave on R; one sub-read's beats stay contiguous; all reads of one ID and the sub-reads of one burst keep AR order, with `RLAST` on the burst's last sub-read. AXI4 allows read data of different IDs to interleave, and the Micro Architect ruled it the pumice contract (2026-12-07). Anything that assumes AR-order, uninterleaved R from pumice is wrong at the default; the characterization harness matches R beats to their AR by RID (hash mode).

#### Waveform 2.1: Read return, per-AXI-ID release against AR order (same stimulus, simulated)

![Read return: per-AXI-ID release vs AR order](../assets/waves/20_rd_ring_per_id_vs_ar_order.png)

**Source:** `design/waves/20_rd_ring_per_id_vs_ar_order.json` (Verilator run of `mc_rd_return_ring`, `PER_ID` 1 and 0, `DEPTH` 8, two beats per sub-read). Bursts A (ID A, tickets 0-1), B (ID B, tickets 2-3) and C (ticket 4) are allocated in AR order and issued 3, 2, 0, 4, 1. On the per-ID ring ticket 3 waits for its predecessor ticket 2; burst B leaves on R at cycles 18-21, ahead of the older burst A; A0 leaves at 22-23, C4 at 24-25 and A1 at 27-28, so ID C's sub-read sits between burst A's two sub-reads. The AR-order ring releases nothing before ticket 0 and finishes at cycle 34 instead of 28.

**Measured.** Proxy at the board's ring depth (64), the per-entry arbiter: return-to-R median / p95 on windows random 9 / 10 with the AR-order ring, 5 / 6 with the final per-ID ring; mixed 5 / 13 against 5 / 6; bandwidth 1.000 on every cell, 0 mismatched. On BANK_PICK (round 6 form) windows random went from 23 / 34 to 6 / 8. Board (Nexys A7, 75 MHz), the default bitstream `ddr2_char_pumice_sku75_fr38r7c`: all 189 cells 1.000 against the AR-order replay, 189 / 189 integrity clean; 75 MHz closed at +0.111 ns (47,432 LUT / 39,388 FF; +3,040 LUT / +4,674 FF over fr38 for the per-ID ring and `DEMAND_PIPE`).

**Verification.** `test_pumice_top_rd_per_id` (4 traffic types x 4 cores, including an `ar_order` variant with `RD_PER_ID = 0`, both geometries); every other pumice test runs the per-ID ring. Formal `formal/mc_common/mc_rd_return_ring_id`: cover passes at step 8, BMC holds through step 20, and the same-ID release mutant fails at step 8. The release decision (`w_rdy`, `w_elig`, `w_take`, `w_head_adv`) is mapped in `pumice_signal_contracts.xlsx` ("K-maps rd ring id"); its one 0 cell is the per-ID order guarantee, and no term names another ID.

## Read combining (pumice TASK-060)

A ticket allocated with `alloc_merge_i` is a **shadow** of an older ticket
whose read has not issued: the CAM found the same `{bank,row,col}` and took no
entry. A shadow is never pushed to the issue FIFO and never filled. It becomes
ready in the cycle its *source's* last return beat lands, and the fetch reads
its beats from the source's slot (`r_src`), so the drain hands the same burst
out twice -- source first, shadow later, both in AR order, since the shadow is
younger. The intake frames each read's own AxLEN from the beats it is given.

The source slot's data has to outlive the source's own drain, so the source is
**pinned**: the tail refuses to re-allocate a slot that an unfetched shadow
still points at (`alloc_ready_o` drops for that one slot). The pin releases
when the shadow's last beat is fetched. No deadlock: a shadow's fetch waits on
its source's return and on the R drain, neither of which waits on an
allocation. Any number of shadows may point at one source.

## Sizing

`RD_RET_DEPTH` (default 32) is the in-flight read count and therefore the read
bandwidth ceiling: sustaining 8 B/cycle across a 27-cycle round trip needs 32
in flight. It is plumbed from `pumice_core` and sizes the DFI plane's read
FIFO alongside it (`RD_FIFO_DEPTH = RD_RET_DEPTH * BURST_WORDS`). Raising the
CAM depth without raising this does nothing for read bandwidth; that is the
whole point of the split.

## Latency

Measured from the elaborated netlist (see ch01 "Pipeline Latency and Mux-Level
Schematics"):

| Path | Flops |
|---|---|
| `dfi_ret_data_i` -> `drain_data_o` | 3 |

Slot write, then the BRAM, then the skid. `alloc_ready_o`, `issue_ready_o` and
`dfi_ret_ready_o` are combinational from their respective valids — those are
timing paths, not latency.

## Verification

Directed unit test: `common-ip/dv/tests/fub/test_mc_rd_return_ring.py`
(depth 8, at 1 and 4 beats per burst). Its `pin` cell is the read-combining
hazard -- a shadow whose last beats are still unfetched in its source's slot
while the tail wants that slot; `alloc_ready_o` must stay low through the
drain stall -- and its `random` cell is a model-driven walk (shadows of
random unissued sources, issues out of order, returns in issue order, a
drain that stalls at random) checked beat by beat in AR order. Mutation
(2026-10-27): with the pin removed the walk returns the ninth read's beats
on a shadow and the directed cell sees the early allocation; both fail, so
the pin is load-bearing and the checks are live. The ring is also exercised
through `pumice_core` and `pumice_top`. The block asserts on a return with
no outstanding ticket, on an issue notify when the issue FIFO is empty, and
on a shadow whose source is not a live, unreturned, non-shadow slot — ticket
accounting breaks, caught structurally rather than by a data mismatch
downstream.
