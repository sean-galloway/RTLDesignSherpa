---
title: Memory-controller store names
summary: Name a mem-ctrl storage backend by its shape, never "the store" -- per-bank CAM store (pumice from MC-034 on), per-bank FIFO store (granite, gabbro), pooled CAM store (pumice before MC-034), entry store (granite's retired backend). Micro Architect, 2026-12-04.
---

# Memory-controller store names

**Rule:** in reports, tracker items, briefs, code comments and docs, name a
memory controller's descriptor storage by its shape. Each name says what is
per bank and what orders the entries. Never write "the store" or "bank CAMs"
when you mean a whole backend.

| Name | Shape | RTL | Used by |
|---|---|---|---|
| **per-bank CAM store** | one command CAM per bank and direction. The scheduler can pick any entry in a bank, not only the head. | memory-controllers MC-034 (in progress) | pumice from MC-034 on; any later controller that adopts it |
| **per-bank FIFO store** | a pool of slots, with one arrival-ordered FIFO of slots per (direction, bank). The scheduler sees each bank's head records. | `mc_bank_fifo_store` over `gaxi_age_fifo_sync`, or `mc_bank_queue` when `HAS_AGE = 0` (the board) | granite (`STORE_BACKEND = 1`), gabbro |
| **pooled CAM store** | two shared CAMs, read and write, of 16 entries each, holding every bank's commands | `mc_storage_plane` (`mc_rd_cmd_cam`, `mc_wr_data_cam`) | pumice before MC-034 |
| **head-record CAM store** | the pooled CAM store plus, per bank and direction, the oldest and second-oldest entry (and the oldest row hit) registered EXACTLY -- no one-cycle lag -- with a valid bit, and a per-bank allocated-entry count. The CAM stays authoritative for every other lookup. | `mc_storage_plane` `HEAD_EXACT` / `HEAD_HIT_REC` / `BANK_CNT` (`mc_bank_head_records`) | scoria from TASK-013 (2026-12-06) |
| **entry store** | a flat entry store with an N x N age matrix | `mc_xddr2_entry_store` | granite `STORE_BACKEND = 0`; not on the board |

The name says FIFO, not age-FIFO (Micro Architect, 2026-12-05; it was "per-bank
age-FIFO store" from 12-04). Age is an option of the queue, not its shape:
with `HAS_AGE = 0`, which is the board build, granite's per-bank queues are
`mc_bank_queue` and carry no age column at all. Either way each queue holds
its entries in arrival order, which is what "FIFO" names. Older tracker items
say "age-FIFO store" for the same backend.

## Why

By 2026-12-04, three controllers and four backends were all being called
"the store". "Pumice's store" meant the pooled CAM store before MC-034 and
the per-bank CAM store after it. "BANK_PICK" (a scheduler) was being used as
shorthand for granite (a store plus a scheduler). That led to a wrong
statement to the Micro Architect: "there is no BANK_PICK board build". Granite is the
BANK_PICK build on the board; what did not exist was pumice with the
BANK_PICK scheduler on its pooled CAM store.

Name the store and the scheduler separately when comparing. A cell
difference can come from either:

- **The scheduler.** FR-FCFS and BANK_PICK on the same pooled CAM store
  isolates the pick.
- **The store.** Granite's per-bank FIFO store and pumice's pooled CAM
  store differ in window depth. MC-035 found the 16-entry pooled window, not
  the scheduler, limits pumice's multi-generator col_major cells.

Related: [[per-bank-queues-admit-from-the-pool]] (the admission rule every
per-bank store has to answer), [[dependent-hops-forward-the-pick]].
