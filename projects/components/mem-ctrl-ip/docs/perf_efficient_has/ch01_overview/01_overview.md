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

# Overview

## What the class is for

`mem-ctrl-ip` builds its controllers in four classes, one controller per
DRAM technology in each class
([common HAS, the lineup](../../../common-ip/docs/common_has/ch05_lineup/02_products_and_research.md)):

| Class | Aim | DDR2 / LPDDR2 | DDR3 / LPDDR3 | DDR4 / LPDDR4 |
|---|---|---|---|---|
| budget | least area for one or two active banks | aplite (planned) | none named | none named |
| pare-ms | the PARE multi-stream scheduler | rhyolite (planned) | none named | none named |
| **perf-efficient** | **high performance at modest area** | **granite** | **gabbro** | **diorite (planned)** |
| research | highest performance; where new ideas are proven | pumice | scoria | andesite |

: Table 3.1: The four classes and where perf-efficient sits

The rows are read from the family `README.md` (lines 67-70) and from the
directory tree; this book does not describe the other three classes.

The perf-efficient class takes the scheduling quality of the research class
and removes the structure that makes the research class large. A research
controller holds every request in a content-addressable store and lets the
scheduler look at all of them. A perf-efficient controller holds requests in
plain per-bank queues and lets the scheduler look at the front of each queue
only. The claim of the class is that this costs little throughput and saves
most of the area.

The measured basis for that claim, DDR2 on one Nexys A7 board at 75 MHz
(board figures of 2026-12-20, written up 2026-12-22 in
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/compare_three_way_2026-12-22.md`):

| Controller | Class | Routed LUT | Routed FF | ASAP7 core area | `incremental_bl4` write / read |
|---|---|---|---|---|---|
| LiteDRAM (reference) | - | about 2,260 | about 1,580 | - | 554 / 564 MB/s |
| granite | perf-efficient | 7,982 | 5,715 | 16,479 um2 | 580 / 580 MB/s |
| pumice | research | 26,836 | 10,155 | 38,179 um2 | 579 / 579 MB/s |

: Table 3.2: One class member against the research member and a reference, DDR2, 75 MHz, 2026-12-20

Every cell of that comparison returned 0 mismatched beats. The granite
figures predate the pool age (Chapter 5); granite with the pool age is
larger, and its numbers are in [Chapter 9](../ch07_ddr2/01_ddr2_lpddr2.md).
All three rows also predate the single axi4-plane of 2026-12-27 (idea 5
below): they were measured on the per-burst plane that granite built then
and on pumice's former record plane.

## The defining ideas

Seven ideas define the class. Each has its own chapter.

1. **The store is per-bank FIFO queues.** One write queue and one read queue
   per bank. The queues hold records, one entry per DRAM burst. The front of
   each queue is exposed; nothing else can issue. The storage-plane is
   `mc_store_bank_fifo`, one of the two the family builds (the other is
   `mc_store_cam`, the research class's). The class does not use a CAM store:
   granite returned to the per-bank FIFO store on 2026-12-18 (commit
   959490acf) and gabbro was ruled to stay on it on 2026-12-20
   (memory-controllers MC-046). The CAM store is built only by pumice, in
   the research class. [Chapter 4](../ch02_storage/01_storage.md).
2. **Age comes out of the FIFO.** Each queue entry carries an age that the
   FIFO itself holds and steps. There is no stamp table and no
   retirement-count structure beside the queues (ruling of 2026-12-25,
   memory-controllers MC-058).
   [Chapter 5](../ch03_pool_age/01_pool_age.md).
3. **One FR-FCFS scheduler reads per-bank head records.** Every scheduler in
   the family is FR-FCFS; the classes differ in how the pick is implemented.
   This class builds BANK_PICK. [Chapter 6](../ch04_scheduling/01_scheduling.md).
4. **The read return ring stays.** Reads issue in whatever order is fastest
   and R leaves in AR order. The ring is kept (ruling of 2026-12-27,
   memory-controllers MC-059). [Chapter 7](../ch05_read_return/01_read_return_ring.md).
5. **The axi4-plane and the DFI plane are settled.** There is one
   axi4-plane, `mc_axi4_plane`, for every controller of the family (ruling
   of the Micro Architect, 2026-12-27; built the same day). It hands the
   storage-plane records and pads a partial DRAM burst itself. A new idea
   changes the store or the scheduler, not the edges.
   [Chapter 8](../ch06_planes/01_planes_interfaces.md).
6. **Settings are runtime register fields wherever that is safe** (family
   doctrine 1, `common-ip/docs/02_family_doctrine.md`), and every mode resets
   to its recommended value.
   [Chapter 12](../ch10_sizing/01_sizing_configuration.md).
7. **A fixed method.** An idea is priced in the Ramulator2 model first, then
   built and simulated, then run on every affected board, with formal last. A
   newer technology is added without editing the working older controller.
   [Chapter 13](../ch11_method/01_method_verification.md).

## Block diagram of a class member

### Figure 3.1: The major parts of a perf-efficient controller, drawn for the class: host AXI4 at the top, the per-bank FIFO store and the one scheduler in the middle, DFI at the bottom

![The major parts of a perf-efficient controller](../assets/graphviz/01_class_overview.png)

**Source:** [01_class_overview.dot](../assets/graphviz/01_class_overview.dot)

Read the figure top to bottom. A host burst enters on AXI4 and the
axi4-plane turns it into records: one per page chunk of the burst (the part
of it over which the address map's bank and row do not change,
`common-ip/rtl/fub/mc_rec_page_split.sv:8-15`), each with its bank, row,
first column and its length in DRAM bursts. The records go to the per-bank FIFO
storage-plane, which expands each one into its DRAM bursts and queues one
entry per burst. The store shows
the scheduler plane the front of every queue as registered head records. The
scheduler picks one DRAM command per cycle from those records, checks it
against the JEDEC timers, and hands it to the DFI plane, which puts it on the
right DFI phase and moves the data. Write data travels down the write lane
beside the commands; it reaches the store as whole DRAM bursts, because the
axi4-plane's write padder has already added the zero-strobe beats of a
partial burst. Read data climbs the green return lane into the read
return ring, which gives it back to the host in AR order.

The blocks to the left are what a technology adds: the init sequencer that
owns the command bus until the DRAM is ready, and the maintenance clients
(refresh, ZQ, calibration) that ask the scheduler for the bus afterwards.
They request and never preempt (family doctrine 2,
`common-ip/docs/02_family_doctrine.md`). The register block on the upper
left holds every runtime setting. The dashed block is observability: counters
and the Ocelus monitor plane watch and change nothing.

The figure carries no widths or depths. Those are per member, and the range
the class supports with each board's value is in
[Chapter 12](../ch10_sizing/01_sizing_configuration.md).

## Where each part lives in the RTL

A member owns very little RTL: a composition core, a top that adds AXI width
gearing and the register block, a package and a register description.
Everything else is one shared copy in `common-ip/rtl/`.

| Part | Block | granite instance | gabbro instance |
|---|---|---|---|
| axi4-plane | `mc_axi4_plane` | GC:488-508 | BC:582-602 |
| Storage-plane | `mc_store_bank_fifo`; the queues are its core `mc_bank_fifo_store` (`u_store`, `common-ip/rtl/macro/mc_store_bank_fifo.sv:243-265`) | GC:615-635 | BC:707-727 |
| Scheduler plane | `mc_scheduler_plane` | GC:797 | BC:1007 |
| DFI plane | `mc_dfi_2p1_plane` / `mc_dfi_3p1_plane` | GC:1078 | BC:1281 |
| Performance counters | `mc_perf_counters`, `mc_age_perf_counters` | GC:1142, GC:1189 | BC:1414, BC:1461 |
| Monitor plane | `mc_ocelus_plane` | GC:1219 | BC:1491 |

: Table 3.3: The shared blocks and where each member builds them

Built with the per-bank FIFO store (`STORE_BACKEND` 1, the default of both
cores: GC:63, BC:90), both cores refuse to elaborate with any pick core other
than BANK_PICK (`g_bad_core`, GC:612-614, BC:703-706). Both cores build the
axi4-plane with the read return ring (`RD_RETURN_RING` 1, GC:501, BC:595)
and without the aggregation CAM (`AGG_DEPTH` 0, GC:504, BC:598).

## Member status in one table

| Technology | Member | Status | Evidence |
|---|---|---|---|
| DDR2 | granite | Board-proven, Nexys A7, 75 MHz and 100 MHz, 2026-12-26 | Chapter 9 |
| LPDDR2 | granite | Simulated only | Chapter 9 |
| DDR3 | gabbro | Board-proven, Genesys2, 100 MHz, 2026-12-26 | Chapter 10 |
| LPDDR3 | gabbro | Not built | Chapter 10 |
| DDR4 | diorite | Planned | Chapter 11 |
| LPDDR4 | diorite | Planned | Chapter 11 |

: Table 3.4: Status of the class by technology at commit ae51a748f with the fixes of 2026-12-27 applied

Two rulings of the Micro Architect (2026-12-27) fix the order of the
remaining work. DDR4 is not built in this class or in any other; each
controller is worked one at a time, and diorite has not been started. LPDDR
is worked only once there is a board for it: granite's LPDDR2 paths are
built and simulated, and board work on LPDDR2, LPDDR3 and LPDDR4 waits for
an LPDDR board.
