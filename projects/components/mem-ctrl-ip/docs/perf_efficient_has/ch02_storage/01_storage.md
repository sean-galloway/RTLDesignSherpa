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

# The Storage Idea: Per-Bank FIFO Queues

## The idea

A DRAM serves one row per bank at a time, and the best next command for a
bank is almost always decided by the oldest request waiting for that bank.
The class builds its store around that fact. Requests are sorted by bank as
they arrive, each bank keeps them in arrival order, and the scheduler is
shown only the front of each bank's queue.

The storage-plane is one block, `mc_store_bank_fifo`, shared by every
member (`common-ip/rtl/macro/mc_store_bank_fifo.sv`, short name SB in this
chapter). It is one of the two storage-planes the family builds; the other,
`mc_store_cam`, is the research class's. It has two layers:

- **Two record expanders**, one per direction, at the intake. The
  axi4-plane hands the storage-plane records: one per page chunk of a host
  burst, each covering one or more DRAM bursts. An expander holds one record
  and pushes its DRAM bursts into the queues one per cycle, stepping the
  column by one burst and counting the bursts left down to 1 (SB:163-186
  for writes, SB:202-229 for reads). It takes the next record in the cycle
  the last burst leaves (SB:165, SB:204).
- **The queues**, `mc_bank_fifo_store` (instance `u_store`, SB:243-265),
  unchanged behind the expanders.

So a queue entry is still one DRAM burst, and the per-bank cap, the bound on
reads in flight and the age all count bursts (SB:23-26). The rules of the
queues are the class's rules:

- **One write queue and one read queue per bank.** A request is pushed into
  the queue of its bank and direction when it is admitted, and popped when
  the scheduler commits the write or issues the read.
- **The queues hold records, one per DRAM burst.** A queue entry is small: a slot number, one
  bit that says "same row as the entry in front of me", and the entry's age
  (Chapter 5). The bulky fields (bank, row, column, AXI id, the ring ticket,
  the write data) stay in a slot table indexed by the slot number.
- **The front is exposed and only the front issues.** Each queue shows its
  head and the entry behind it (head2) as issue candidates. A third entry is
  read out only to tell the scheduler what sits behind head2. Nothing deeper
  in a queue can issue.
- **No CAM store.** The class does not search its store. The
  store refuses to elaborate if a CAM lookup is asked of it (ST:498). This is
  a standing ruling for the class: queues hold records, the front is exposed,
  only the front issues. granite returned to this store on 2026-12-18
  (commit 959490acf) and gabbro was ruled to stay on it on 2026-12-20
  (memory-controllers MC-046, `TRK/memory-controllers/task/dropped/MC-046.md`).
  The CAM store (`mc_store_cam`) is built only by pumice, in the research
  class.
- **The store never pads and never combines.** Write beats arrive as whole
  DRAM bursts, padded by the axi4-plane, and the store takes every beat as
  it comes. Combining and snarf are not built: the core is instantiated with
  `MERGE_EN` 0 and its snarf probe tied off (SB:250, SB:285-296), and both
  member cores stop elaboration if `STORE_MERGE_EN`, `HAS_SNARF` or
  `SHARED_ADDR_MAP` is set (GC:487-489, BC:581-583).

What the class gives up is the research class's freedom to pick any waiting
request. What it keeps is the freedom that matters most: the pick ranges
over every bank, both directions, so a bank whose row is open is served while
another bank's row opens.

## Block diagram

### Figure 4.1: The per-bank FIFO storage-plane, one bank of N drawn: the record expanders, a write queue and a read queue of slot numbers, the slot tables beside them, and the head records the scheduler reads

![The per-bank FIFO storage-plane, one bank drawn](../assets/graphviz/02_store_bank_queues.png)

**Source:** [02_store_bank_queues.dot](../assets/graphviz/02_store_bank_queues.dot)

The figure draws one bank; every bank has the same two queues, and the two
slot tables and the two expanders are one per store, shared by all banks.
Write traffic is the left half and read traffic the right half. Follow
either half downward: a record arrives from the axi4-plane and is held in
the expander, which offers its DRAM bursts one at a time; for each burst the
admit logic takes the lowest free
slot and compares the new row with the row at the queue's tail, the slot's
fields go into the slot table and a short entry goes into the bank queue.
A read burst also takes its ring ticket here: the expander asks the
axi4-plane for one ticket per burst, with the burst's window (the beats of
it the host asked for), and the burst is admitted in the cycle the ring
grants (SB:231-237).
The queue reads out its head, head2 and one more entry, with an age-0 flag
for each; the store uses the flags of the head and head2. Those, together with the head slot's row from the slot table, load
the head-record registers every cycle. The bar at the bottom is what the
scheduler sees: two registered records per bank and direction.

The dashed arrows from the top centre are the only way an entry leaves: the
scheduler's fire names a slot, and the queue that holds it pops. A write
commit and a read issue are the same event seen from the two halves.

The store does not hold a read's data. A read slot carries the ring ticket
taken when the burst is admitted (ST:1230) and hands it back at issue (ST:1186-1189);
the data returns through the read return ring (Chapter 7).

## What a queue is made of

Each queue is one `gaxi_age_fifo_sync` (ST:54-56, ST:1327-1377): a
synchronous FIFO that keeps an age beside every entry and reads out the head
plus a parameterised number of entries behind it (AF:24-75, AF:326-331). The
class builds it with two entries behind the head readable (ST:519, with
`POP_REG` 0 in both members: `granite_pkg.sv:109`, `gabbro_pkg.sv:93`). The entry
width is the slot number plus the same-row bit (ST:518), and the age width is
set by the pool size (ST:517).

The slot table is register arrays indexed by slot. The number of slots per
direction is the store's one sizing knob that matters, `NUM_ENTRIES`
(ST:127); it is also the size of the write-data buffer. A bank queue is as
deep as the pool by default (`BANK_FIFO_DEPTH` 0, ST:128), so a single bank
can hold every slot when one stream owns the controller.

## The head record

The scheduler never sees a queue. It sees `mc_head_rec_t` (PK:142-184), one
per queue position exposed. The record says, for the request at that
position: whether it is valid, which slot it is, whether its row is the row
open in its bank (hit), whether the entry behind it is for the same row,
whether nothing is behind it, and whether it has aged (Chapter 5). Four more
fields of the record serve the research class's CAM store and are
constant 0 in this class (PK:160-183). The store builds the records at
ST:1619-1766 and registers them, so the scheduler's first stage starts from
flops.

Because the same-row bit is computed once at the push and travels with the
entry, the scheduler learns "the next request in this bank wants the same
row" without comparing rows. That bit drives the auto-precharge decision and
the page policy (Chapter 6).

## One cap that depends on the traffic mix

A stream that writes alone, or reads alone, may fill a bank queue to the
pool depth. When both directions hold entries, a bank queue is capped at a
smaller depth, `BANK_CAP_MIXED` (ST:134, applied at ST:1265-1266), so that
one bank cannot take the whole pool from the other direction. The comment at
ST:129-133 records the measurement behind the cap. Both members build the
cap at 6 (Chapter 12).

## diorite

diorite builds the same store on a 16-bank device: 16 bank queues per
direction, the flat index of 4 bank groups of 4 banks, on a pool of 16 with
queues 8 deep, two head records per bank and the pool age on (DC:678-698,
DC:110-111, DC:122, `diorite_sched_cfg.svh:18`). The pool and queue depth
are gabbro's and are not measured on DDR4: twice gabbro's queues share the
same pool, and the settings file says a 16-bank device may need 32
(memory-controllers MC-065). Where this chapter says "both members" it
means granite and gabbro, the two with board results; diorite's latency
knobs carry gabbro's values (`diorite_pkg.sv:80-84`).

## What this chapter does not cover

The admission holds, the head bypass, the write-data path through the slots
and the full parameter list are in the shared MAS chapter on
`mc_store_bank_fifo`
([the store](../../shared_mas/ch_store_bank_fifo/01_store.md)).
