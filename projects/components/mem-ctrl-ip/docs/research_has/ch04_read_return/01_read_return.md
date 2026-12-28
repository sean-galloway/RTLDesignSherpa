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

# The Read Return and the Ordering Rules

This chapter describes how read data gets back to the host and what order
it arrives in. It is read from `common-ip/rtl/fub/mc_rec_rd_return.sv`,
`common-ip/rtl/fub/mc_rec_rd_cam.sv` and
`common-ip/rtl/fub/mc_rd_return_ring.sv` and the read-return section of
`common-ip/rtl/macro/mc_axi4_plane.sv`, at commit ae51a748f with the
fixes of 2026-12-27 and the single axi4-plane of the same date applied, and
from
`common-ip/docs/mc_record_store.md` section 6. Paths are relative to
`projects/components/mem-ctrl-ip/`.

## The contract first

The return path has its own contract, separate from the scheduler's
(family doctrine 10,
`common-ip/docs/common_has/ch04_doctrine/01_new_doctrines.md`). On the
record store the contract toward the host is
(`common-ip/docs/mc_record_store.md` section 6, "The R contract"):

- the beats of one DRAM burst stay contiguous on R;
- reads of different AXI ids may interleave, burst by burst;
- the bursts of one record, the records of one AR, and all reads of one
  AXI id keep AR order;
- RLAST rides the last requested beat of the AR's last record.

This is what AXI4 requires: order within an id, no order between ids.

## Where the order is decided

A DRAM returns read data in the order the read commands were issued. So
there are only two places a controller can put reads back in host order:
before the issue, or after the return. The family has built both, and
since 2026-12-27 both are one parameter of the single axi4-plane,
`RD_RETURN_RING`: 1 builds the ring, 0 builds the FIFO
(`common-ip/rtl/macro/mc_axi4_plane.sv:27-37`, `:604-709`). The parameter
follows the store. The record store issues reads of one id in AR
order, so pumice, scoria and andesite build the FIFO
(`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:834-837`, `:866`;
`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:718`;
`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:483`).
The perf-efficient class's per-bank FIFO store issues them out of AR order
across banks, so granite and gabbro build the ring. Until 2026-12-27
scoria and andesite built the ring too, in the per-burst plane, now
archived.

| | Ring (the perf-efficient class, and the archived per-burst path; `RD_RETURN_RING` 1) | FIFO (the record store: pumice, scoria, andesite; `RD_RETURN_RING` 0) |
|---|---|---|
| Return structure | `mc_rd_return_ring`, a ring of tickets | `mc_rec_rd_return`, a FIFO |
| When a read takes its place | At admission, in AR order | At issue, in issue order |
| What the scheduler may do | Issue any admitted read in any order | Issue same-id reads only in AR order |
| Where order is restored | After the return: data lands in its ticket's slot and the ring drains from its head | Before the issue: the same-id gate in the read CAM |
| R order between ids | AR order (the default ring mode) | Issue order |

: Table 6.1: The two read-return forms the class has built (`common-ip/rtl/fub/mc_rd_return_ring.sv:8-26`; `common-ip/rtl/fub/mc_rec_rd_return.sv:8-17`; `common-ip/rtl/macro/mc_axi4_plane.sv:27-37`; for the per-burst path, `common-ip/rtl/macro/archive/mc_axi4_plane.sv:58-62`)

A small example shows the difference. Two reads arrive, first AR 1 and
then AR 2. AR 1 goes to a bank whose row has to be changed; AR 2 hits an
open row on another bank. Their data is D1 and D2.

| AR 1 id | AR 2 id | Store | Issue order | DRAM returns | Host sees on R |
|---|---|---|---|---|---|
| A | B | Per-burst, ring | AR 2, AR 1 | D2, D1 | D1, D2 (D2 waits in its slot) |
| A | B | Records, FIFO | AR 2, AR 1 | D2, D1 | D2, D1 |
| A | A | Per-burst, ring | AR 2, AR 1 | D2, D1 | D1, D2 (D2 waits in its slot) |
| A | A | Records, FIFO | AR 1, AR 2 (the gate holds AR 2's column) | D1, D2 | D1, D2 |

: Table 6.2: Read data order for two reads, ring against FIFO (an illustration of the rules in Table 6.1, not a measurement)

Read the first two rows: with different ids both answers are legal, and
the FIFO gives the host D2 sooner. Read the last two: with one id the host
must see D1 first. The ring allows the early issue and puts the data back
in order afterwards; the record store holds AR 2's column until AR 1 has
issued, and then nothing needs reordering.

So the ring is needed wherever the scheduler is free to issue reads of one
id out of AR order. That is why the per-burst path had it, and why the
perf-efficient class keeps it. The record
store removed that freedom with the gate, and the Micro Architect ruled
the return there a plain FIFO (2026-12-10: "fifo only please. this is the
proper uarch.", `common-ip/docs/mc_record_store.md` section 6;
`mc_rec_rd_return.sv:11-17`).

## The read return on the record store

### Figure 6.1: The read return

![The read return](../assets/graphviz/06_read_return.png)

**Source:** [06_read_return.dot](../assets/graphviz/06_read_return.dot)

Read the figure as a loop. The request goes down the left: host AR, read
record CAM, scheduler, DFI. The data comes back up the right, in green:
DFI return, beat store, beat window, skid, host R. The dashed arrow across
the middle is the one thing that ties the two halves together: at each
issue the CAM pushes one entry describing that burst, and the beat window
reads it when the burst's data arrives. The read record CAM is in the
record store (`mc_store_cam`); the return FIFO is in the axi4-plane
(`u_rd_ret`, `mc_axi4_plane.sv:670-703`), and the entry crosses between them
on the plane's `rd_alloc_*` ports (`common-ip/rtl/macro/mc_store_cam.sv:20-22`,
`:444-450`).

Three FIFOs make the return (`mc_rec_rd_return.sv:35-47`):

- **The burst entries** (`u_meta`): one per DRAM burst in flight, holding
  the id, the beat window and the RLAST flag. An entry is pushed at issue
  and popped when the burst's last beat leaves.
- **The beats** (`u_data`): block RAM, one burst of beats per burst entry.
- **The skid** (`u_skid`): 4 beats, credited, so that R streams one beat
  per cycle with no combinational path from RREADY back into the block RAM
  read.

There is no state machine: one beat counter, reset by each burst's last
beat (`mc_rec_rd_return.sv:47`).

### Credit at issue

A read may issue only while the burst FIFO has a free entry. That is the
whole flow control: because every issued burst already owns an entry and
the beat store holds a full burst per entry, the DFI return is never
stalled (`mc_rec_rd_return.sv:19-26`). The depth, `RD_RET_DEPTH`, bounds
the read bursts in flight between issue and R. It does not bound the
length of a record.

The depth is a measured knob. On the pumice board, a sweep of row-major
BL8 reads gave 470.9 MB/s at 32 and 571.3 MB/s at 64, and the board build
sets 64
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/ddr2_char_top.sv:304-324`).
The sweep was taken with the earlier ring return (the comment there still
names the ring); the depth plays the same part in the FIFO.

### The beat window

The DRAM returns whole bursts. The window drops the beats the host did not
ask for: beats before `skip` on a record's first burst, beats after `keep`
on its last. A burst always keeps at least one beat, so R ends on RLAST
exactly once per AR (`mc_rec_rd_return.sv:27-32`).

## The same-id issue gate

The gate lives in the read CAM. Each read record holds a counter: the
bursts of older live read records of its AXI id that have not yet issued.
While the counter is not zero the record is gated
(`common-ip/rtl/fub/mc_rec_rd_cam.sv:30-48`).

A gated record is not a column candidate. It is still a row candidate, so
the row lane can open its row while the older same-id record streams. The
gate therefore costs nothing while the older record is streaming; it costs
when the older record stalls (a row conflict, a refresh, a direction turn)
and the younger one could have issued from an open row on another bank
(`common-ip/docs/mc_record_store.md` section 6, "Perf cost of (A)").

One refinement was measured into the design. A gated read may ask for its
column a cycle or two early, so that it fires in the cycle its gate opens
(the gate-soon hint, `mc_rec_rd_cam.sv:42-43`). The early request is
allowed only when the row the older record waits on is already open or its
activate has fired. An earlier form keyed on "requested" and produced
550-cycle stalls that only a refresh broke; a liveness test cell now
guards it (`common-ip/docs/mc_record_store.md` section 6, "Gate-soon").

The pattern the gate hurts is a single-id host that spreads its reads over
banks. The remaining cost on that pattern is recorded as open in the
design note and listed in Chapter 13.

## The write side's ordering rules

The write side has two rules of the same kind (Chapter 4):

- W data is taken in AW order (AXI4 has no W interleave), so stream
  position alone ties each W burst to its record.
- B is one per AW, in AW order, from the release queue.

Two writes of different ids to the same address may land in either order.
No merge or combine in the family crosses AXI ids
(`common-ip/rtl/fub/mc_agg_cam.sv:7-52`).
