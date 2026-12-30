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

# The Read Return Ring

## What it does

AXI4 requires that reads with the same id return in the order their
addresses were accepted. The scheduler wants to issue reads in whatever
order the DRAM can serve fastest. The read return ring (`mc_rd_return_ring`,
inside the axi4-plane) lets both hold. The ring is a parameter of the one
axi4-plane, `RD_RETURN_RING`
(`common-ip/rtl/macro/mc_axi4_plane.sv:28-37`, `:604-669`); this class
builds it at 1 (GC:504, BC:598), because the per-bank queues issue reads of
one id out of AR order across banks. The unit the ring works in is one DRAM
burst of a read:

- a read burst takes a **ticket** when the storage-plane admits it: the
  ring's tail slot. The store's read expander admits the bursts of each read
  record one after another, and the records arrive in AR order, so tickets
  are handed out in AR order
  (`common-ip/rtl/macro/mc_store_bank_fifo.sv:231-237`);
- with the ticket request the store gives the burst's **window**: the AXI
  id, the first and the last beat of the burst the host asked for, and
  whether RLAST rides the last one. The plane queues the window beside the
  ring, one entry per ticket (`u_win_q`, `mc_axi4_plane.sv:654-664`);
- the ticket rides with the read burst through the store;
- the scheduler issues read columns in any order, and each issue tells the
  ring which ticket was issued;
- returned data fills the ring slot of the ticket it belongs to;
- R **drains from the ring's head**, so it leaves in AR order. The head
  window names the id and the beats to keep; the read intake drops the
  others (`mc_axi4_plane.sv:665-668`). This is how a read that does not
  start or end on a DRAM-burst boundary is trimmed: the padding is done in
  the axi4-plane, for every storage-plane.

## Block diagram

### Figure 7.1: The read return ring: a ticket per read burst in AR order, columns issued in any order, data filled in issue order, R drained in AR order

![The read return ring](../assets/graphviz/05_read_return_ring.png)

**Source:** [05_read_return_ring.dot](../assets/graphviz/05_read_return_ring.dot)

The left column goes down: a read burst admitted by the storage-plane takes
the tail slot as its ticket, the ticket goes back to the store to ride in
the burst's slot, and the burst's window goes into the window queue. The bar
at the bottom stands for the storage-plane, the scheduler and the DFI plane. Two things
come back up from it. The first is the ticket of each read as its column
issues; those go into the issue-order queue (`u_issue_q`, RR:191). The second,
in green, is the read data, which the DRAM returns in issue order. The
issue-order queue's head names the ring slot the next returned burst fills
(the dashed arrow). The right column, green, is the way out: the head slot's
beats leave once its data is complete, the head of the window queue says
which of them the host asked for, and those go to the host as R.

The ring's depth is the number of reads in flight the controller accepts. It
must be a power of two (RR:48). The class builds the AR-order drain
(`g_ar_order`, RR:466) with the bypass and fall-through paths on
(`granite_pkg.sv:79`, `:87`; `gabbro_pkg.sv:84-85`), so a read that returns
to an empty ring is not delayed by it.

## Why the ring is needed

Within one bank, reads of one id are already issued in order: the bank queue
is a FIFO. The ring is not there for that case. It is there for reads of one
id that go to **different banks**. Those sit in different queues, and the
scheduler will serve the bank whose row is open first.

Without the ring the controller would return R in issue order, and to stay
legal the scheduler would have to issue same-id reads in AR order across
banks. That is a gate on the pick: a read whose older same-id sibling in
another bank has not issued must wait, even though its own row is open.

Removing the ring was modelled and not taken. The model is the Ramulator2
model of granite at 75 MHz; "without the ring" is the issue-order return FIFO
with the best same-id gate found. All figures are read throughput in MB/s
from the model, 2026-12-27 (tracker item memory-controllers MC-059,
`TRK/memory-controllers/task/dropped/MC-059.md`). The model run predates the
single axi4-plane; it is the basis of the ruling and is shown as recorded:

| Case | With the ring | Without the ring |
|---|---|---|
| Default address map, mean of 28 cells | 462.8 | 466.3 |
| Bank-interleave address map, mean of 28 cells | 462.9 | 439.5 |
| `col_major_bl16`, bank interleave (one id, rotating banks) | 574.8 | 377.8 |
| `col_ilv_s2_bl8`, bank interleave | 574.8 | 459.9 |
| `rw30_bl8`, bank interleave (mixed read and write) | 324.7 | 297.2 |

: Table 7.1: Read throughput in MB/s with and without the read return ring, Ramulator2 model of granite at 75 MHz, 2026-12-27

On the default address map consecutive addresses stay in one bank, the bank
queue already keeps them in order, and the ring buys nothing: 462.8 against
466.3. On the bank-interleave map consecutive addresses rotate through the
banks. A single-id stream then has its next read in a different bank every
time, the gate holds each one behind the one before, and the scheduler loses
the overlap between banks that is the whole point of having several:
`col_major_bl16` reads at 574.8 MB/s with the ring and 377.8 without.

The ring has a cost, and the same model run shows it. Mean read latency in
controller cycles is higher with the ring: 32.6 against 27.3 on the default
map and 50.3 against 34.6 on the bank-interleave map. A read that returns
early waits in the ring for its older siblings.

The ruling, after the model result: "ok, keep the ring." (the Micro
Architect, 2026-12-27). The item is dropped, no RTL was written, and the
model's knobs for the no-ring form stay in the model, off by default. Both
members keep the ring; its removal is not under consideration.

## What follows for the class

- The scheduler has **no same-id gate**. Read order is repaired at the
  return, not constrained at the issue.
- The ring depth is a sizing knob of the class (Chapter 12).
- diorite builds the ring as well (`RD_RETURN_RING` 1, DC:567, with 32
  slots, DC:97), in simulation only; "both members" above means granite
  and gabbro.
