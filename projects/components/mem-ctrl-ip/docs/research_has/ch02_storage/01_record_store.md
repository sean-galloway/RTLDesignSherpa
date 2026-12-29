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

# The Storage Idea: Records and the Record Store

This chapter describes the first defining idea of the research class: what
the controller holds between the host and the scheduler, and in what form.
It is read from `common-ip/rtl/macro/mc_store_cam.sv` (the store),
`common-ip/rtl/macro/mc_axi4_plane.sv` (the axi4-plane that feeds it) and
the FUBs they instantiate, at commit ae51a748f with the fixes of 2026-12-27
and the single axi4-plane of the same date applied,
and from the design note
`common-ip/docs/mc_record_store.md`. Paths are relative to
`projects/components/mem-ctrl-ip/`.

All three members build the record store. pumice was first
(memory-controllers MC-043); scoria and andesite were moved onto it on
2026-12-27 (memory-controllers MC-060), after the Micro Architect's
ruling of the same day that the other IP would be taken one at a time.
Chapters 9 and 10 say what the move means for each. This chapter
describes the class idea with pumice's citations; scoria and andesite
instantiate the same two modules
(`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:712`, `:799`;
`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:468`, `:594`).

Two names are used with care below. The **record** is the unit the
axi4-plane cuts a host burst into. Since 2026-12-27 every controller's
axi4-plane produces records, whatever store follows (rulings of the Micro
Architect, 2026-12-27; `mc_axi4_plane.sv:8-12`). The **record store** is
the research class's storage-plane, `mc_store_cam`: it keeps each record
whole, in a CAM. The perf-efficient class takes the same records and
expands them into one queue entry per DRAM burst (`mc_store_bank_fifo`);
that store is not described here.

## The problem the record answers

A DRAM controller has to turn AXI bursts into DRAM column commands. The
obvious unit to store is the DRAM burst: cut every AXI burst into
burst-sized pieces at the door, and hold one entry per piece. The research
class did that first (the per-burst path, archived on 2026-12-27; no
controller builds it).

It has two costs. A 16-entry store then sees about two AXI transfers, not
16. And the scheduler hands out columns one at a time, alternating between
bank and direction pairs, where it should stream a transfer. The record
store design note measured that on pumice: about 6,500 single-column runs
where the per-entry arbiter made 1,240 eight-column runs
(`common-ip/docs/mc_record_store.md` section 0; the same figures in the
pick core's header, `common-ip/rtl/fub/mc_cmd_arb_bank.sv:132-141`).

The record fixes both: the store holds whole transfers, and a transfer
issues its bursts back to back.

## The record

A **record** is one store entry that holds the part of one AR or AW that
falls in one **page chunk**. A page chunk is the address span over which
the address map gives one (bank, row). On the default row-major map the
page chunk is the DRAM page (`common-ip/rtl/includes/mc_rec_pkg.sv:9-10`;
`common-ip/rtl/fub/mc_rec_page_split.sv:11-15`).

Because a record never leaves its page chunk, it never changes bank or
row. That is the property everything else rests on: the scheduler can
treat a record as one row with several columns to issue.

### Figure 4.1: One AR, two page chunks, two records

![One AR, two page chunks, two records](../assets/graphviz/02_record_split.png)

**Source:** [02_record_split.dot](../assets/graphviz/02_record_split.dot)

Read the figure left to right along the address strip. The AR starts
inside DRAM burst 5 of page chunk A and ends inside burst 2 of page chunk
B. The intake cuts it at the chunk boundary and nowhere else, so it
becomes two records. The geometry is an illustration (8 bursts per chunk,
4 AXI beats per burst); the real figures per member are in Chapter 11.

Each record carries the column of its next burst (`col`), the number of
bursts still to issue (`left`), and a beat window: `skip` beats of its
first burst lie before the request, and `keep` is the index of the last
requested beat of its last burst. The DRAM always transfers whole bursts;
the window says which beats the host asked for.

| Field | Read | Write | Meaning |
|---|---|---|---|
| `bank`, `row` | yes | yes | The chunk's bank and row; constant for the record's life |
| `col` | yes | yes | The column of the next burst; steps by one burst's columns at each issue |
| `id`, `qos` | yes | yes | The AXI id and AxQOS of the AR / AW |
| `left` | yes | yes | DRAM bursts not yet issued, 1 to 256 |
| `skip`, `keep` | yes | yes | The beat window of the first and last burst |
| `rlast` | yes | no | This record holds the AR's last beat; RLAST rides its last kept beat |
| `first`, `last` | no | yes | The AW's first record takes the AW's B entry; its last record closes the count |

: Table 4.1: The fields of a record as the intake presents it (`common-ip/rtl/includes/mc_rec_pkg.sv:41-69`, `:87-133`)

A record has three events in its life. It is **inserted** into a free
slot as the youngest entry. Each burst that issues while more remain is a
**step**: `col` moves on, `left` drops by one, and the record stays where
it is. Its last burst is a **pop**: the slot frees
(`common-ip/rtl/fub/mc_rec_rd_cam.sv:18-29`).

### How long a record can be

There is no burst cap in the split rule: a record runs to the end of its
page chunk. One build parameter, `REC_MAX_BURSTS`, cuts a record that
would be longer; it only sizes counters, because the intake cuts a longer
transfer into more records and any legal AXI burst still works
(`common-ip/rtl/macro/mc_store_cam.sv:58-65`;
`common-ip/rtl/fub/mc_rec_page_split.sv:41-45`). pumice sets 255
(`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:67`).

An AXI burst is at most 256 beats and may not cross 4 KB. On a 2 KB DDR2
page that is at most three records per AR or AW on the row-major map
(`common-ip/docs/mc_record_store.md` section 1).

### What the split costs on an interleaved map

The address map is one runtime setting, `ADDR_MAP.bank_lsb`: the number of
low column bits kept below the bank field
(`research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl:422-459`). With
`bank_lsb` equal to the column width the map is row-major and a chunk is a
page. With a smaller `bank_lsb` the bank field moves down into the column
and a chunk shrinks; at the minimum every record is one burst, and the
store is back to holding 16 bursts
(`common-ip/docs/mc_record_store.md` section 7). The class idea pays on a
row-major map. Every build of record ships `bank_lsb` 10, row-major
(`pumice_csr.rdl:446-448`).

## The record store

### Figure 4.2: The record store

![The record store](../assets/graphviz/03_record_store.png)

**Source:** [03_record_store.dot](../assets/graphviz/03_record_store.dot)

Read the figure as four columns, each one AXI channel. Write address (AW)
and read address (AR) come down their own columns: intake, CAM, head
records, scheduler edge. Write data (W) comes down the left through the
write padder into the write data pool and leaves at the bottom when the
scheduler commits its burst. The write response (B) climbs the far left, in
green, out of the release queue. The row under the host channels (the two
record intakes and the write padder) is in the axi4-plane; everything below
that row is the record store.

Nothing in the figure joins the write side to the read side. That is
deliberate: reads and writes are stored the same way, in two CAMs of the
same shape, and they meet only in the scheduler.

The store is `mc_store_cam`, one of the two storage-planes the family
builds (`common-ip/rtl/macro/mc_store_cam.sv:8-13`). The intakes above it
are in the axi4-plane, `mc_axi4_plane`, which pumice builds with the
issue-order return FIFO (`RD_RETURN_RING` 0) and without the narrow pack
(`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:773-790`, `:860-881`).
Until 2026-12-27 the two halves were one module, `mc_axi4_rec_plane`; it is
archived, and the store half was cut out of it unchanged
(`mc_store_cam.sv:11-13`).

### One CAM per direction, not one per bank

The records of every bank sit in one CAM per direction: `mc_rec_wr_cam`
for writes and `mc_rec_rd_cam` for reads, `NUM_ENTRIES` records each
(`mc_store_cam.sv:308-321`, `:390-405`). The RTL calls this the pooled CAM
store. A bank that is busy can use every slot; an idle bank uses none.

The per-bank view is derived, not stored. `mc_bank_head_records` (one
instance per direction, `mc_store_cam.sv:508-520`, `:579-591`) finds, for
each bank, the oldest schedulable record (the head) and the one behind it
(head2), and registers both. Chapter 5 describes them.

An earlier pumice build did split each direction's CAM into one CAM per
bank (`BANK_CAM_DEPTH`). The record store does not build that form, and
pumice refuses the parameter
(`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:533-535`).

### Age

Each CAM keeps an age matrix: for every pair of entries, which one was
inserted first. It is set at insert and never recomputed. The records of
one AR take consecutive ages in address order. Every "oldest" in this book
comes from that matrix (`common-ip/rtl/fub/mc_bank_head_records.sv:22-26`;
`common-ip/docs/mc_record_store.md` section 1, "Age").

### Write data

Write data does not sit in the record. It sits in a pool of burst-sized
slots inside the write CAM, `N_SRAM_SLOTS` of them
(`common-ip/rtl/fub/mc_rec_wr_cam.sv:26-66`):

- **Positions order the stream.** The CAM counts every burst it admits. A
  record's burst k is stream position "first position plus k". AXI4 has no
  W interleave, so W beats arrive in AW order and fill positions in order.
  The beats arrive as whole DRAM bursts: the axi4-plane has already padded
  a partial burst, and the store does not read a record's beat window
  (`mc_rec_wr_cam.sv:33-37`).
- **Slots hold the data.** Each burst is written into a slot taken from a
  free list. W is held back only when every slot holds a filled burst that
  has not drained. Admission of a record never waits for a slot.
- **A record is schedulable when its next burst is filled.** Until then it
  is pending. A pending record still counts as "more to come on this row",
  so the scheduler does not close the row under it.
- **Slots free out of order.** A slot returns to the free list when its
  burst's last beat is fetched for the DFI, whatever is still waiting ahead
  of it in the stream.

The out-of-order free was a measured change. With in-order reclaim, 731
of 1,145 W-stall cycles on one cell (windows close_page random_bl8) were
spent holding slots that had already drained
(`mc_rec_wr_cam.sv:57-66`).

### The write response

One B per AW, in AW order. The AW's first record takes an entry in a
release queue; every record of the AW adds to its count; a record's
completion takes one off; the entry leaves, as one B, when the AW's last
record has closed it and the count is zero
(`mc_rec_wr_cam.sv:75-88`). The queue holds `2 x NUM_ENTRIES` entries,
because an entry lives past its record, until the B is taken
(`mc_rec_wr_cam.sv:143`).

### The intakes

The intakes are part of the axi4-plane, not of the store
(`common-ip/rtl/macro/mc_axi4_plane.sv:425-441`, `:534-552`).
`mc_rec_wr_intake` and `mc_rec_rd_intake` take whole AXI bursts, run the
address map, and present one record per page chunk, one per cycle, holding
AWREADY / ARREADY low until the last record of the transfer is pushed
(`common-ip/docs/mc_record_store.md` section 2.4). The split arithmetic is
`mc_rec_page_split`, combinational
(`common-ip/rtl/fub/mc_rec_page_split.sv:7-35`).

Short and unaligned transfers work, and the padding is done in the
axi4-plane for every store (ruling of the Micro Architect, 2026-12-27). A
write shorter than a burst is padded with zero-strobe beats, which the DRAM
clocks and does not store: the plane's write padder, `mc_rec_wr_pad`, adds
them ahead of a record's first requested beat and after its last, so the
store receives whole DRAM bursts and never pads
(`common-ip/rtl/fub/mc_rec_wr_pad.sv:8-15`; `mc_axi4_plane.sv:500-522`;
`mc_store_cam.sv:27`). A read shorter than a burst returns only the
requested beats: the read return drops the beats outside the window
(Chapter 6). FIXED and WRAP bursts answer SLVERR (`mc_axi4_plane.sv:38`).

## Aggregation of small transfers

The record helps a long transfer. It does nothing for a host that sends
many transfers each smaller than one DRAM burst: every one of them still
costs a full DRAM burst. The aggregation CAM is the class's answer to
that, and it is optional.

### Figure 4.3: The aggregation CAM

![The aggregation CAM](../assets/graphviz/07_aggregation.png)

**Source:** [07_aggregation.dot](../assets/graphviz/07_aggregation.dot)

Read the figure as two columns, write on the left and read on the right.
Small host transfers enter at the top. Each aggregation block holds a few
entries; an entry is one DRAM burst of one AXI id and gathers consecutive
same-id transfers that fall in that burst. When an entry leaves, the
intake below sees one merged transfer. The dashed outline says the blocks
are built only with `AGG_DEPTH` above 0. Both blocks are inside the
axi4-plane, ahead of its record intakes
(`common-ip/rtl/macro/mc_axi4_plane.sv:310-414`). The plane builds them
only with the issue-order return FIFO, because the ring's window carries
no member mask (`mc_axi4_plane.sv:203-205`); the record store only takes
the mask on its read records (`common-ip/rtl/macro/mc_store_cam.sv:25-26`).

The host still sees its own transfers: each AW gets its own B, and each
AR gets its own RLAST, cut from the merged burst by the member boundaries
the read side keeps.

Three rules bound it (`common-ip/rtl/fub/mc_agg_cam.sv:7-52`):

- **Never across AXI ids.** An entry belongs to one id. A transfer of
  another id never joins it. This is a family rule for every merge or
  combine, not an option.
- **Never out of order within an id.** Only the youngest open entry of an
  id can be joined; same-id entries leave oldest first; a same-id transfer
  that cannot join waits until the older entries have left.
- **Exact exits, no prediction.** An entry leaves when it is full, when
  its age runs out, when its direction has no backlog to hide the wait
  behind, or when its host channel has been idle for a set number of
  cycles.

The settings are runtime fields of the `AGG` register (enable, age,
backlog threshold, idle evict;
`research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl:1258-1270`). The
depth is a build parameter with a stated range of 2 to 8 entries per
direction, 0 meaning not built
(`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:72-76`).

The aggregation CAM is in the tree and simulated. It is not part of the
board results in this book: the core default is `AGG_DEPTH` 0, and
Chapter 8 records what the board build sets. Its tracker item is
memory-controllers MC-044; Chapter 13 lists its state.

## What the record store does not build

Four features of the per-burst path were not carried into the record
store or the single axi4-plane (`mc_axi4_plane.sv:50`), and pumice refuses
to elaborate with any of them on
(`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:529-548`), as does
scoria (`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:499-518`).
scoria built narrow transfers, combining and snarf before 2026-12-27 and
lost them with the move (Chapter 9). The
pumice board build offers none of them: its top binds the pick core to
BANK_PICK and passes nothing for these parameters
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/ddr2_char_top.sv:362-374`),
and its project script stops with an error that names the option when one
is asked for
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/fpga/tcl/create_project.tcl:206-220`):

| Feature | Parameter | Why it is out |
|---|---|---|
| Write and read combining | `WR_MERGE_EN`, `RD_MERGE_EN` | On records a match is a range overlap between multi-burst records, a new design and not a port. Since 2026-12-27 no controller of the family builds it |
| Snarf (a read forwarded from a queued write) | `HAS_SNARF` | Needs a span compare of a read record against every write record. Since 2026-12-27 no controller of the family builds it |
| Narrow transfers | `NARROW_EN` | The narrow pack replays R in AR order; the record store's return interleaves ids. The axi4-plane itself refuses the narrow pack without the return ring (`mc_axi4_plane.sv:197-199`) |
| The per-bank CAM store | `BANK_CAM_DEPTH` | The record store is the pooled form |

: Table 4.2: Features the record store does not build (`common-ip/docs/mc_record_store.md` section 8)

## Address hashing

The address mapper can fold row bits and a seed into the bank number, so
that a workload that walks one bank is spread over all of them
(`common-ip/rtl/fub/mc_addr_mapper.sv:160-166`). It is a runtime setting,
`ADDR_MAP.hash_en` with `ADDR_MAP.hash_seed`, and it resets off
(`research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl:464-473`). The
axi4-plane carries it to both intakes (`mc_axi4_plane.sv:98-100`, `:444-446`).
