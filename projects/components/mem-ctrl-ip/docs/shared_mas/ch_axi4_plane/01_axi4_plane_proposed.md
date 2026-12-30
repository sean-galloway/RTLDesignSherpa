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


# Proposed: One `mc_axi4_plane` for Every Controller

> **Built 2026-12-27; the built plane is described in [01_axi4_plane.md](01_axi4_plane.md); this file is the proposal as ruled, kept for the record.** It is no longer a chapter of any book.

**Status: PROPOSED on 2026-12-27. Nothing in this chapter is built.** It is
the same chapter in the granite, gabbro and pumice MAS books and in both class
HAS books, so the five books cannot drift apart on it. The chapters that
describe today's AXI4 planes still describe the RTL as built.

The Micro Architect's requirement (2026-12-27): there is one axi4-plane, and it
works with every storage-plane and every scheduler-plane. The DFI plane and
the scheduler plane are already shared in this way. The AXI4 plane is not.

## What exists today

### Table AX.1: The AXI4 front end each controller builds today

| Controller | AXI4 plane today | Store today | Read return today |
|---|---|---|---|
| granite (DDR2) | `mc_axi4_plane` | `mc_bank_fifo_store` | ring, AR order |
| gabbro (DDR3) | `mc_axi4_plane` | `mc_bank_fifo_store` | ring, AR order |
| pumice (DDR2) | `mc_axi4_rec_plane` | record CAMs, inside the plane | FIFO, issue order |
| scoria (DDR3), andesite (DDR4) | `mc_axi4_plane` | the archived pooled CAM store | ring, AR order |
| diorite (DDR4), added 2026-12-29 | `mc_axi4_plane` (`diorite_core.sv:553`) | `mc_store_bank_fifo` (`diorite_core.sv:678`) | ring, AR order (`RD_RETURN_RING` 1) |

Table AX.1 is the state of 2026-12-27 when this proposal was written, kept for the record, with diorite added as the one row of a later date. The state as built is Table AX.9 of [the shared axi4-plane chapter](01_axi4_plane.md): pumice, scoria and andesite have since moved to `mc_axi4_plane` on `mc_store_cam` with the ring off (`RD_RETURN_RING` 0; andesite `andesite_core.sv:580`).

`mc_axi4_rec_plane` is two things in one module: pumice's AXI4 side (the write
and read intakes, the page split and the read return) and pumice's store (the
write and read record CAMs and the head records). The proposal cuts it at that
line.

## The proposal

### Figure AX.1: The proposed `mc_axi4_plane`: the write and read intakes, the optional narrow pack, the read return with the ring as a parameter, and the record interface at the boundary

![The proposed mc_axi4_plane: the write and read intakes, the optional narrow pack, the read return with the ring as a parameter, and the record interface at the boundary](../assets/graphviz/axi4_plane_proposed.png)

### Figure AX.2: One axi4-plane in front of either storage-plane; both storage-planes present head records to the one scheduler plane

![One axi4-plane in front of either storage-plane; both storage-planes present head records to the one scheduler plane](../assets/graphviz/axi4_plane_proposed_family.png)

1. **One module, `mc_axi4_plane`, in every controller.** Its base is pumice's
   AXI4 side: `mc_rec_wr_intake`, `mc_rec_rd_intake`, `mc_rec_page_split` and
   `mc_rec_rd_return`. It gains what only today's `mc_axi4_plane` has: the
   read return ring, the narrow pack and the DDR4 bank-group fields.
2. **The store leaves the axi4-plane.** Pumice's record CAMs and head records
   become a storage-plane of their own.
3. **Storage-planes are named `mc_store_<kind>`** (Table AX.2).
4. **One interface from the axi4-plane to any storage-plane**, in records
   (Table AX.3). The axi4-plane has no per-store mode.
5. **The read return ring is a parameter of the axi4-plane**,
   `RD_RETURN_RING` (Table AX.4).

### Table AX.2: Storage-plane names

| Proposed name | Today | Built by | Keeps reads of one AXI id in AR order |
|---|---|---|---|
| `mc_store_bank_fifo` | `mc_bank_fifo_store` | granite, gabbro, diorite; the budget build with `NUM_QUEUES` 1 to 3 | no (bank queues, no id term) |
| `mc_store_cam` | `mc_rec_wr_cam`, `mc_rec_rd_cam`, `mc_bank_head_records` | pumice; scoria and andesite since MC-060 (2026-12-27) | yes (the same-id issue gate) |

The older pooled CAM store (`mc_storage_plane`, `mc_wr_data_cam`,
`mc_rd_cmd_cam`) was moved to the `archive/` directories of `common-ip/rtl`
on 2026-12-27. Scoria and andesite compiled it from there until MC-060 moved them to `mc_store_cam` the same day.
The entry store (`mc_xddr2_entry_store`), the direction store
(`mc_dir_fifo_store`), the tag-queue wrapper (`mc_tagq_fifo_store`) and the
plain return FIFO (`mc_rd_return_fifo`) were archived the same day; the
queue count is now the `NUM_QUEUES` parameter of `mc_bank_fifo_store`.

### Table AX.3: The record interface between the axi4-plane and a storage-plane

| Group | Direction | Carries | Notes |
|---|---|---|---|
| Write record | plane to store | valid / ready; bank, row, col, id, qos, `left`, `skip`, `keep`, `first`, `last` | one record per page chunk of an AW; `left` is the number of DRAM bursts it covers (`mc_rec_wr_t`) |
| Write data | plane to store | valid / ready; data, strb | beats in AW order; no last flag, the record gives the count |
| Write done | store to plane | valid / ready; id | one per AW, in AW order; becomes B |
| Read record | plane to store | valid / ready; bank, row, col, id, qos, `left`, `skip`, `keep`, `rlast` | one record per page chunk of an AR (`mc_rec_rd_t`) |
| Read issue | store to plane | valid / ready; id, the beat window, last; the ticket when the ring is built | one per DRAM burst issued |
| DFI read data | DFI plane to axi4-plane | data, valid | does not pass through the store |

### Table AX.4: The `RD_RETURN_RING` parameter

| Value | What is built | R order | Legal with | Controllers |
|---|---|---|---|---|
| 1 | the ring: a ticket per burst, data lands by ticket | global AR order | any storage-plane | granite, gabbro |
| 0 | no ring: a FIFO written at issue | issue order | only a storage-plane that keeps reads of one id in AR order | pumice |

Each storage-plane states whether it keeps same-id order. Pairing
`RD_RETURN_RING = 0` with a store that does not is an elaboration error. The
ring stays in granite and gabbro by the Micro Architect's ruling of
2026-12-27.

## What each controller gains and what must be added

### Table AX.5: Function by function, today's two planes

| Function | `mc_axi4_plane` today | pumice's AXI4 side today | In the proposed plane |
|---|---|---|---|
| FIXED / WRAP bursts | run as INCR, no error | SLVERR on B and on R | SLVERR, as pumice |
| Unit handed to the store | one entry per DRAM burst (splitter and chopper) | one record per page chunk | record |
| B path | B FIFO, then the skid | straight to the skid | as pumice |
| Narrow transfers | narrow pack (`NARROW_EN`); on in gabbro's board build | none; `pumice_core` refuses `NARROW_EN` | narrow pack carried over |
| Read return | ring, with bypass and fall-through on granite | FIFO in issue order | both, by `RD_RETURN_RING` |
| Zero-strobe padding of a partial burst | done by the plane | done by the store | done by the axi4-plane, for every store (ruled 2026-12-27, choice 4) |
| DDR4 bank groups | wired at the plane | on the intakes, not wired at the plane | wired |
| 256-bit data (gabbro) | runs on the board | never built or tested | must be proven |

## What the model and the existing builds say

### Table AX.6: Routed area of today's AXI4 sides, Nexys A7, 75 MHz

| Build | Block | LUT |
|---|---|---|
| granite, commit d553caf7a | `mc_axi4_plane`, whole | 1,032 |
| | of which the read return ring | 471 |
| | read intake / write intake / write splitter | 252 / 187 / 74 |
| pumice, commit b1a0f1b84, 2026-12-18 | write intake + read intake + read return | 960 |

Per-block flop counts do not exist for pumice. Neither number includes the
other plane's missing features (no narrow pack in either build; no ring in
pumice's).

For `mc_store_bank_fifo` to take records, a queue entry becomes a record whose
head issues its bursts one after another. This was run in the Ramulator2 model
on 2026-12-27: granite at 75 MHz, 28 cells, ring kept, the age-0 wait
restarting at each burst as it does today.

### Table AX.7: Model, granite at 75 MHz, queue entries per burst (old) against per record (new); means over 28 cells

| Preset | Write MB/s | Read MB/s | Mean read latency, MC cycles | Largest read latency |
|---|---|---|---|---|
| defaults | 448.34 to 458.74 | 462.78 to 474.32 | 32.56 to 74.05 | 496.5 to 551.5 |
| bank interleave | 452.70 to 452.70 | 462.93 to 462.93 | 50.26 to 50.26 | 1040.5 to 1040.5 |
| close page | 452.89 to 461.11 | 468.34 to 475.00 | 32.51 to 74.66 | 496.5 to 551.5 |
| open page | 452.89 to 461.11 | 468.34 to 475.00 | 32.51 to 74.66 | 496.5 to 551.5 |

Source: `model_axi4_plane_rec_entries_sku75_means_2026-12-27.csv` and
`model_axi4_plane_rec_entries_sku75_cells_2026-12-27.csv` in the DDR2
characterization `char_results/csv` directory (variant `recW`).

- **Bank interleave: all 28 cells bit-identical.** Every page chunk there is
  one burst, so a record is an entry.
- **One cell loses more than 2 percent of bandwidth**:
  `col_major_interleaved_bl8` read on defaults, 574.85 to 546.19 MB/s.
- **Most of the gain is the bank cap going slack, not the record form.** The
  cap of 6 per bank now counts records, up to 96 bursts, and never binds
  (`mixed_bl8_t8` write 204.39 to 267.72 MB/s; cap refusals 7,927,486 to 0).
- **Read latency rises in every cell off bank interleave.** Reads are admitted
  until the 64-ticket ring fills, where before they stopped at the 16-entry
  pool. The wait moves from the AXI side into the controller; the column
  starts at acceptance, so the AXI-side stall it replaces is not in it.
- **If the age-0 wait runs across a whole record**, eleven sequential cells
  lose about 60 MB/s (`row_thrash_bl8` write 577.20 to 514.66 MB/s).

Not modelled: area, timing, write-data storage, 100 MHz, gabbro. The pool
size, the cap and the age rule for records were assumptions of the run.

## The five choices, as ruled

Ruled by the Micro Architect on 2026-12-27. `mc_store_bank_fifo` keeps one
queue entry per DRAM burst, as granite and gabbro build it today. The
axi4-plane hands every storage-plane records and pads every partial burst
itself; `mc_store_bank_fifo` expands each record into bursts at its own
intake (the work `mc_wr_splitter` and `mc_axi_burst_chopper` do today, less
the padding). `mc_store_cam` takes the record whole. Choices 1, 2, 3 and 5
keep today's behaviour and today's numbers (the "old" side of Table AX.7),
and nothing in the granite store that was simplified on 2026-12-25 and
2026-12-26 changes.

### Table AX.9: The five choices

| # | Choice | Ruling | Why |
|---|---|---|---|
| 1 | What the per-bank cap (`BANK_CAP_MIXED`, 6) counts | Bursts, as today | Counted in records the cap never binds (cap refusals 7,927,486 to 0), and most of the modelled gain is that side effect, not the record form |
| 2 | What bounds reads in flight on granite and gabbro | The pool, as today (16 entries when this was modelled; since 2026-12-29, memory-controllers MC-065, 8 on granite and 16 on gabbro) | With the ring as the bound, mean read latency goes 32.56 to 74.05 MC cycles for 462.78 to 474.32 MB/s of read |
| 3 | The age rule | Per burst, as today | It is the rule built on 2026-12-25: the age is in the FIFO, one step per retirement. A per-record age that waits across the record loses about 60 MB/s on eleven cells (`row_thrash_bl8` write 577.20 to 514.66) |
| 4 | Where a partial burst is padded | The axi4-plane, for every storage-plane | One place whatever store follows, and one complication fewer in the store. granite and gabbro already pad there; pumice's padding moves out of its store into the axi4-plane |
| 5 | Write-data storage in `mc_store_bank_fifo` | One RAM word per (slot, beat), as today | Entries stay one burst, so the write-beat RAM does not change. A long record waits in the store's intake and W is held off until a slot frees, as today |

What the ruling costs: the record-to-burst expansion sits in
`mc_store_bank_fifo` and not in the shared plane, so granite and gabbro keep
about the logic of today's splitter (74 LUT on granite) and chopper. It gives
up the modelled 10.40 MB/s of write and 11.54 MB/s of read on the defaults
preset, which came with the latency above.

What choice 4 changes on pumice: every record a store receives covers whole
DRAM bursts, with zero strobes on the padded beats. `mc_store_cam` loses its
padding logic. Not measured: the area moved, and whether pumice stays
bit-identical once the padding is done ahead of the store.

Not yet shown: that this form is bit-identical to today's granite in the
model and in simulation. That is the first step of the order of work.

## Risks, none measured

- Granite's 100 MHz margin is +0.006 ns. The record intake's path through the
  page split and address map needed a register slice on pumice.
- Both boards run one AXI beat per DRAM burst, so a padding mistake would show
  only in simulation at the default geometry of four.
- The record intakes have never been built at gabbro's 256-bit width.
- The splitter and chopper proofs (`formal/mc_common/mc_burst_split`) retire
  with those blocks; the record intakes have their own proofs.

## Order of work, once ruled

1. Model the ruled form (Table AX.9): it must match today's granite; then
   gabbro and 100 MHz.
2. Cut `mc_axi4_rec_plane` into `mc_axi4_plane` and `mc_store_cam`; pumice
   first, where the result must be bit-identical.
3. Add the ring parameter, the narrow pack and the bank groups.
4. Move `mc_store_bank_fifo` to records; granite, then gabbro.
5. Simulation, then both boards with timing, then formal last.

## Shared documentation layout

Each plane that is or will be shared has one directory under
`docs/shared_mas/`, so every book that includes it reads the same text and
figures.

### Table AX.8: Shared-plane directories

| Directory | Plane | Included by | State |
|---|---|---|---|
| `ch_axi4_plane/` | `mc_axi4_plane` | all five books | this proposal; the as-built chapters move here when the plane is one |
| `ch_store_bank_fifo/` | `mc_store_bank_fifo` | granite, gabbro | shared today |
| `ch_store_cam/` | `mc_store_cam` | pumice | to be moved from the pumice book |
| `ch_scheduler_plane/` | `mc_scheduler_plane` | granite, gabbro, pumice | to be split: shared body, per-controller parameter table |
| `ch_init_plane/` | `mc_init_plane` | granite, pumice | to be split the same way |
| `ch_dfi_2p1_plane/` | `mc_dfi_2p1_plane` | granite, pumice | to be split the same way |
| `ch_training_plane_ddr2/` | `mc_training_plane` | granite, pumice | shared today |
| `ch_perf_counters/` | `mc_perf_counters` | granite, gabbro | shared today |
| `ch_ocelus_plane/` | `mc_ocelus_plane` | granite, gabbro, pumice | shared today |
