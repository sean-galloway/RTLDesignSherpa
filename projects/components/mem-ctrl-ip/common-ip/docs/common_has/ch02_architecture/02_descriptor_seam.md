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

# The Descriptor Seam

The seam is the interface between planes, and the load-bearing idea of this
architecture: **whatever holds the entries presents the scheduler the same
kind of descriptor interface.** One shape, several providers: the pooled and
head-record CAM stores (`mc_storage_plane`), the per-bank FIFO store
(`mc_bank_fifo_store`), and the record store (`mc_axi4_rec_plane`). This
chapter states the contract and its invariants.

## The contract

A store upstream of the scheduler exposes a pool of schedulable entries:

- **N entry slots per direction** (`NUM_ENTRIES`: 16 on pumice, granite and
  gabbro, and on scoria's Genesys2 build; the planes' own default is 8).
  More entries are not a different protocol; they are the same vectors
  with more entries behind them. On the record store an entry is a
  **record**: the part of one AR or AW that falls in one page chunk, which
  issues several DRAM bursts.
- **Per-entry vectors:** for each entry, its validity, decoded address
  (bank / row / next column), relative age (the N x N older matrix), age
  threshold flag and QoS. The vectors are the contract; the storage behind
  them (CAM, FIFO, record) is an implementation freedom of the providing
  plane.
- **Per-bank head records** (`mc_head_rec_t`, built by
  `mc_bank_head_records` or read off the FIFO fronts): for each bank and
  direction the oldest candidate (head), the next (head2), the lookup lanes
  (`CAM_LOOKUP`, today the oldest row hit, `MC_LU_ROW_HIT`) and, where
  built, the per-bank entry counts. BANK_PICK picks over these; the
  per-entry arbiter picks over the vectors.
- **Per-slot record-lock facts** (record store only, `mc_common_pkg`
  `MC_HX_*`): whether a record has more than one or two bursts left, and
  the read same-id gate and its gate-soon hint, all from flops, for the scheduler's record lock.
- **Commit / issue removal:** when the scheduler fires a command built from
  an entry, it returns the slot (write commit slot, read issue slot) through
  the same interface. Partial consumption is the provider's bookkeeping,
  invisible downstream: a record steps its column and its count of bursts
  left at each issue and leaves the CAM only at its last burst.

Because a host plane could emit the same information for a single in-order
item, a controller could be assembled with a one-entry store and the
scheduler could not tell the difference from the vectors alone. No family
build uses that configuration today (Ch 5.2).

## The invariants

These hold at every seam in the family. They are recorded here so a
performance-feature drop-in cannot break one silently.

1. **Read snooping sees un-coalesced writes.** Where a read path snoops the
   write stream (the snarf, `HAS_SNARF`, built on the CAM store; scoria
   builds it), it snoops at write-data-CAM granularity, before any write
   coalescing. A merged descriptor would hide write data a later read must
   see; so snooping is defined against the un-coalesced view and coalescing
   happens after. The record store builds neither snarf nor combining
   ([mc_record_store.md](../../mc_record_store.md) section 8).
2. **Merged descriptors inherit the oldest age.** When a store coalesces
   entries (`WR_MERGE_EN` / `RD_MERGE_EN` on the CAM store, research only,
   off in every shipped build), the result carries the age of its oldest
   constituent. Age drives the scheduler's starvation avoidance; inheriting
   anything newer would let a coalesced burst jump the queue.
3. **The advisory snapshot is the boundary.** What the scheduler sees is a
   registered snapshot of the pool. The scheduler does not reach back
   upstream after a pick commits; the snapshot is the consistency point.
   Anything stronger (live querying of the pool) couples the planes in a way
   the drop-in goal forbids.

## What the seam is not

- **The return path is not on the seam.** Read data flows back to the host
  through its own block under its own ordering contract: the return ring
  (`mc_rd_return_ring`, AR order, or `mc_rd_return_ring_id`, per AXI ID) on
  the per-burst path, the return FIFO (`mc_rec_rd_return`, issue order) on
  the record store (Ch 2.1, "The R contract"). It cannot ride the descriptor
  seam, and the symmetry goal must not absorb it: *never let the perfect
  get in the way of the good.* The descriptor seam is command-direction
  only. The record store moved the ordering work to the seam's command
  side (the read CAM's same-id issue gate) so that its return could be a
  plain FIFO; the return is still a separate contract.
- **The open-row image is not a seam payload.** The per-bank open-row image
  belongs to the scheduler (its bank timers); the record store and the FIFO store read
  it back (`bank_row_active_i`, `bank_open_row_i`) to classify row hits in its head
  records. It does not cross the seam as an independent interface; that
  would let two planes believe two different things about which row is
  open.
- **The seam is not a bus.** No arbitration crosses it; the upstream plane
  owns its entries until the scheduler consumes them.

## Where this stands in the controllers

| Controller | Host plane → store → scheduler |
|---|---|
| pumice | `mc_axi4_rec_plane` (host plane and record store in one) → `mc_scheduler_plane` |
| granite, gabbro | `mc_axi4_plane` → `mc_bank_fifo_store` (per-bank FIFO store) → `mc_scheduler_plane` |
| scoria | `mc_axi4_plane` → `mc_storage_plane` (head-record CAM store) → `mc_scheduler_plane` |
| andesite | `mc_axi4_plane` → `mc_storage_plane` → `andesite_scheduler_plane` (a rock wrapper around `mc_scheduler_plane`) |

: How each controller wires the seam

pumice is the reference integration, measured on the Nexys A7 board. The
contract in this chapter is what every store above implements; when a
controller's documentation and this contract disagree, this contract wins
and the controller's book is the defect.
