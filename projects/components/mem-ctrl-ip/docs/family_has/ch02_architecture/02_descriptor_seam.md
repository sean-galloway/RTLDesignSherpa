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

# The Record Seam

## Overview

The seam is the pair of interfaces in the middle of the stack: from the
axi4-plane to a storage-plane, and from a storage-plane to the scheduler.
It is the load-bearing idea of the architecture. **The upper interface
carries records and is the same on both storage-planes; the lower
interface carries per-bank head records and is what BANK_PICK picks
from.** Because both stores keep to it, the axi4-plane has no per-store
mode and the scheduler plane is one module.

This chapter was "the descriptor seam" in the family HAS 0.4. The
per-burst descriptors of that book no longer cross any interface: the
axi4-plane emits records.

### Figure 5.1: The record seam

![The record seam: records and whole write bursts from the axi4-plane into the storage-plane, head records from the storage-plane to the scheduler](../assets/graphviz/03_record_seam.png)

**Source:** [03_record_seam.dot](../assets/graphviz/03_record_seam.dot)

## The record

A record is the part of one AW or one AR that falls in one page chunk: one
bank, one row, a first column, and a count of DRAM bursts. The two record
types are `mc_rec_wr_t` and `mc_rec_rd_t`
(`common-ip/rtl/includes/mc_rec_pkg.sv:59-69`, `:122-133`).

| Field | Meaning |
|---|---|
| bank, row | Where the record lies; constant for its life |
| col | The column of the record's first DRAM burst |
| id, qos | The AXI ID and QoS of the AW or AR |
| left | DRAM bursts the record covers, 1 to 256 |
| skip, keep | The beats of the first and last burst that lie outside the request: padded with zero strobes on a write, dropped on a read |
| rlast (read) | The record holds the AR's last beat |
| first, last (write) | The record is the first, or the last, of its AW |

: Table 5.1: The fields of a record (`mc_rec_pkg.sv:44-58`, `:94-104`)

The records of one AW or AR are sent back to back in address order, and
every record of an earlier AW or AR before any of a later one
(`mc_rec_pkg.sv:42-43`, `:90-93`). The longest record is a build
parameter, `REC_MAX_BURSTS`; a longer transfer is cut into more records
(`common-ip/rtl/macro/mc_axi4_plane.sv:44`).

## The upper interface: axi4-plane to storage-plane

The port group is declared once on the axi4-plane and mirrored on both
stores (`mc_axi4_plane.sv:132-165`,
`common-ip/rtl/macro/mc_store_cam.sv:112-139`,
`common-ip/rtl/macro/mc_store_bank_fifo.sv:75-102`).

| Group | Direction | Carries |
|---|---|---|
| write record | plane to store, valid and ready | One `mc_rec_wr_t` |
| write data | plane to store, valid and ready | W beats in whole DRAM bursts, already padded, with a last-beat-of-burst mark |
| write done | store to plane, valid and ready | One per AW, in AW order, with the ID: the plane turns it into B |
| read record | plane to store, valid and ready | One `mc_rec_rd_t` |
| return entry | store to plane, valid and ready | One per DRAM burst: the ID, the first and last kept beat, whether RLAST rides it. The ring gives a ticket back |
| issue notify | store to plane | Ring only: the ticket of a burst whose read command has issued |
| live counts | store to plane | Records alive per direction, read only by the aggregation CAM |

: Table 5.2: The record interface (`mc_axi4_plane.sv:132-165`)

The one point where the two stores use the interface differently is the
return entry. `mc_store_bank_fifo` takes it when the burst is admitted, in
AR order, and later reports the issue; `mc_store_cam` takes it at issue
and never drives the issue notify (`mc_store_bank_fifo.sv:91-102`,
`mc_store_cam.sv:129-136`, `:28-30`). That difference is the read-return
parameter of Chapter 4; it is why the parameter follows the store.

## The lower interface: storage-plane to scheduler

A storage-plane shows the scheduler, for each bank and each direction, a
**head record** and a second one, **head2**, of type `mc_head_rec_t`
(`common-ip/rtl/includes/mc_common_pkg.sv:142-184`). BANK_PICK picks among
them. The scheduler answers with the slot it committed (write) or issued
(read), and gives the store its open-row image so the store can mark a
head as a row hit.

| Group | Direction | `mc_store_cam` | `mc_store_bank_fifo` |
|---|---|---|---|
| head and head2 per bank and direction | store to scheduler | yes (`mc_store_cam.sv:174-177`) | yes (`mc_store_bank_fifo.sv:121-124`) |
| open-row image | scheduler to store | yes (`:172-173`) | yes (`:119-120`) |
| commit slot, issue slot | scheduler to store | yes (`:203-209`) | yes (`:108-114`) |
| write data to the DFI plane | store to DFI plane | yes (`:213-217`) | yes (`:133-137`) |
| lookup lanes and per-bank counts | store to scheduler | yes (`:178-181`) | no |
| per-slot vectors and record-lock facts | store to scheduler | yes (`:142-164`) | row and column per slot only (`:125-128`) |

: Table 5.3: The scheduler contract of the two storage-planes

The head records are the contract; the rows of the table below them are
what the record CAM store adds for the record lock. A storage-plane that
supplies head records and takes back a slot can sit under BANK_PICK.

## The invariants

These hold on every build. A feature that would break one is a change to
this book first.

1. **Records are whole.** Every record of an earlier AW or AR crosses the
   upper interface before any record of a later one, and a record names
   one bank and one row.
2. **Write data crosses in whole DRAM bursts.** The padding is done above
   the seam; a store never pads (`mc_store_cam.sv:28`,
   `mc_store_bank_fifo.sv:33`).
3. **One write done per AW, in AW order.** The store owns when the last
   burst of an AW has committed; the axi4-plane owns B.
4. **One return entry per DRAM burst.** The store names what R keeps of
   each burst; the axi4-plane owns the order on R.
5. **Only what the store exposes issues.** The scheduler issues from the
   candidates the store exposes (head and head2, and on the record CAM
   store the lookup lanes), and the store removes or steps an entry only
   on the slot the scheduler returns.
6. **One open-row image.** It belongs to the scheduler's bank timers and
   is read back by the store. Two planes never hold two beliefs about
   which row is open.
7. **Nothing is merged across AXI IDs.** No block on either side of the
   seam combines requests of different IDs (the aggregation CAM matches
   the ID too).

## What the seam is not

- **The read data path is not on the seam.** Read data goes from the DFI
  plane straight to the read return in the axi4-plane
  (`mc_axi4_plane.sv:168-174`). Only the return entry, which says what to
  keep, crosses the seam.
- **The seam is not a bus.** Nothing arbitrates across it; each interface
  has one driver.
- **The seam carries no per-store mode.** There is no signal by which the
  axi4-plane learns which store is below it. The read-return parameter is
  set by the core that chooses the store.

## Where this stands in the controllers

| Controller | axi4-plane | storage-plane | scheduler |
|---|---|---|---|
| pumice, scoria | `mc_axi4_plane`, return FIFO | `mc_store_cam` | `mc_scheduler_plane` |
| andesite | `mc_axi4_plane`, return FIFO | `mc_store_cam` | `andesite_scheduler_plane` around `mc_scheduler_plane` |
| granite, gabbro, diorite | `mc_axi4_plane`, return ring | `mc_store_bank_fifo` | `mc_scheduler_plane` |

: Table 5.4: How each controller wires the seam (citations in Table 4.5)

The record-interface detail (handshake timing, the padder's window queue,
the ticket width) is in the common MAS:
[the axi4-plane](../../shared_mas/ch_axi4_plane/01_axi4_plane.md),
[`mc_store_cam`](../../shared_mas/ch_store_cam/01_store_cam.md) and
[`mc_store_bank_fifo`](../../shared_mas/ch_store_bank_fifo/01_store.md).
