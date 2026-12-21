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

# Block Diagram

## Top-Level Block Diagram

The figure below shows the controller's top-level data and control flow as of
2026-12-17 (the record store, memory-controllers MC-043, and its follow-ons
MC-044, MC-048 and MC-049). `pumice_core` holds no pumice-specific logic
blocks. It is a composition of common-ip planes plus the parameter guards
and the restart-quiesce counters. In instantiation order
(`rtl/top/pumice_core.sv`):

| # | Instance | Module | Line | Role |
|---|---|---|---|---|
| 1 | `u_rec_plane` | `mc_axi4_rec_plane` | 824 | AXI4 slave, page split, address map, record CAMs, head records, write-data slot pool, read return, optional aggregation CAM |
| 2 | `u_init_plane` | `mc_init_plane` | 991 | JEDEC init sequencer, mode-register shadow, DFI init handshake |
| 3 | `u_sched_plane` | `mc_scheduler_plane` | 1033 | BANK_PICK pick core (`mc_cmd_arb_bank`), bank and global timers, refresh control, page policy |
| 4 | `u_train_plane` | `mc_training_plane` | 1288 | LPDDR2 ZQ calibration (slot 0) and MRR DQ calibration (slot 1) |
| 5 | `u_dfi_plane` | `mc_dfi_2p1_plane` | 1336 | the `aclk` to `dfi_clk` crossing, command formatting, write serializer, read aligner |
| 6 | `u_perf` | `mc_perf_counters` | 1433 | PERF_* counters; built only when `PUMICE_PERF_CNT = 1` |
| 7 | `u_ocelus_plane` | `mc_ocelus_plane` | 1488 | Ocelus monitor bus; the monitors are built only when `HAS_MON = 1` |

AXI4 traffic enters `mc_axi4_rec_plane`. Each AR and AW becomes one record
per DRAM page chunk it touches. There is no burst splitter or chopper: a
record holds a whole page chunk of the transaction and carries a count of
the DRAM bursts left. The two per-bank head-record blocks present each
bank's oldest record, plus the next one, to the scheduler. `pumice_core`
builds `mc_scheduler_plane` with the BANK_PICK core (`mc_cmd_arb_bank`).
That core picks one bank's head record and, with the record lock
(`REC_LOCK`), keeps issuing that record's column bursts until one of these
ends the lock: the record drains, a batch or streak cap fires, the record
ages out, or maintenance takes the bus. Init and the mode registers live
in their own plane, `mc_init_plane`, which injects its commands through the
scheduler plane's init port. `mc_training_plane` is built with both LPDDR2
clients. `mc_dfi_2p1_plane` crosses the controller-to-PHY clock boundary
and formats each command onto the DFI v2.1 bus. Its write serializer
drains write beats from the record plane's slot pool. Its read aligner
returns read beats to the record plane's return FIFO, and the record plane
frames them on the AXI R channel.

`pumice_top` instantiates `pumice_core` plus the PeakRDL `pumice_csr` block,
which drives all configuration by name.

The family architecture (plane contract, descriptor seam and doctrines) is
documented in
[common_has](../../../../../common-ip/docs/common_has/ch02_architecture/01_plane_stack.md).
The record store itself is described in
[mc_record_store.md](../../../../../common-ip/docs/mc_record_store.md), and the
aggregation CAM in [mc_agg_cam.md](../../../../../common-ip/docs/mc_agg_cam.md).
Per-block microarchitecture for the common-ip planes is in
[common_mas](../../../../../common-ip/docs/common_mas/common_mas_index.md).

![PUMICE DDR2 / LPDDR2 controller whole-unit block diagram](../assets/graphviz/01_block_diagram.png)

## Data Flow Summary

**Write path:**

1. The AXI master issues AW and W. `mc_rec_wr_intake` accepts the AW and
   rejects a FIXED or WRAP burst: that AW gets no record, its W beats are
   drained, and its B returns SLVERR. For an INCR burst, the intake splits
   the AW at DRAM page boundaries (`mc_rec_page_split`) and maps each chunk
   to (bank, row, col) (`mc_addr_mapper`).
2. `mc_rec_wr_cam` records the chunk. Its write beats fill burst slots from
   a pool of `N_SRAM_SLOTS` slots, taken from a free list and reclaimed out
   of order. A record becomes schedulable as its bursts fill.
3. The scheduler picks the record through the write head records and
   commits its bursts one at a time (`wr_commit_*`).
4. In `mc_dfi_2p1_plane`, the command crosses the CDC and the formatter
   encodes it as DDR2 cs_n / ras_n / cas_n / we_n / address / bank wires, or
   as the packed LPDDR2 CA bus. A close-page decision issues WRA (write with
   auto-precharge).
5. The write serializer drains the committed burst from its slot
   (`wr_cm_rd_*`) and drives `dfi_wrdata`, `dfi_wrdata_en` and
   `dfi_wrdata_mask` with the PHY's write latency.
6. One B is returned per AW, in AW order, from a release queue
   (`B_Q_DEPTH = 2 x NUM_ENTRIES`). The B leaves once the AW's last record
   has drained to the DFI plane.

**Read path:**

1. The AXI master issues AR. `mc_rec_rd_intake` splits it at page
   boundaries and maps it. A FIXED or WRAP AR gets no record. It is
   answered with `ARLEN + 1` SLVERR beats once every earlier read has
   returned.
2. `mc_rec_rd_cam` records the chunk. A same-id issue gate holds a record
   until every older record of its AXI ID has issued, which gives AR order
   per ID.
3. The scheduler issues ACT if needed, then RD or RDA, one DRAM burst at a
   time. Each issue takes a place in the return FIFO.
4. The DFI read aligner drives `dfi_rddata_en` `t_rddata_en` cycles after the
   RD and captures the `dfi_rddata` beats for the burst.
5. `mc_rec_rd_return` is a plain FIFO in issue order. The record plane frames
   each burst to its AR's ID, beat window and RLAST. Reads of different IDs
   can interleave on R at DRAM-burst granularity, which AXI4 allows. Reads
   of one ID stay in AR order.

**Refresh path:**

1. The tREFI counter in `mc_xddr2_refresh_ctrl` adds one to the pending
   count on each interval; the JEDEC ceiling is 8 postponed refreshes.
2. `REF_CTRL.postpone_limit` lets refresh wait behind demand until the
   backlog exceeds the limit. `REF_CTRL.pullin_limit` lets refresh run
   ahead of tREFI while the controller is idle. `PHY_TIMING.refresh_burst`
   sets how many REFs issue back to back once a drain starts.
3. In the pick core, refresh outranks ZQ, training maintenance and demand.
   The core precharges the open banks and then issues REF.
4. On LPDDR2 with `REF_CTRL.mode = 2`, refresh is per bank (REFpb), rotating
   over the banks at `REF_TIMING_PB.trefi_pb`.

**Init path:**

1. On cold reset, `init_done_o` is low and no demand command issues.
2. The `mc_xddr2_init_sequencer` in `mc_init_plane` runs the DFI init
   handshake, then the memtype-specific JEDEC sequence, from the MR0..MR3
   (DDR2) or LP_MR1..3_OP (LPDDR2) CSR values. `mc_xddr2_mode_register`
   shadows the values written and decodes CL, CWL, BL and AL.
3. On completion, `init_done_o` asserts and the pick core takes demand.
4. Power-down, self-refresh and deep power-down are not implemented (Ch 3.5).

**History.** The first common-IP composition (2026-10-09) used
`mc_axi4_plane` (splitter, chopper, intakes, return rings) and
`mc_storage_plane` (write-data and read-command CAMs), with the per-entry
FR-FCFS pick `mc_cmd_arb_frfcfs` as the default. MC-043 (2026-12-10 to
2026-12-15) replaced both planes on pumice with `mc_axi4_rec_plane` and
retired the per-entry pick (`SCHED_CORE = 0` now stops elaboration). Granite
moved to the record store in MC-045 (closed 2026-12-16) and back to the
per-bank FIFO store on 2026-12-18 (959490acf); the Micro Architect ruled
that granite stays there. Gabbro stays on the per-bank FIFO store (ruled
2026-12-20, MC-046 not taken); scoria still uses the older planes (MC-047).

Detailed per-module behavior follows in Chapter 3.
