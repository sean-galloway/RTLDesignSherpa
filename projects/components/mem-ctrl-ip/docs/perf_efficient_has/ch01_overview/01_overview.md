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
([common HAS, the lineup](../../family_has/ch05_lineup/02_products_and_research.md)):

| Class | Aim | DDR2 / LPDDR2 | DDR3 / LPDDR3 | DDR4 / LPDDR4 |
|---|---|---|---|---|
| budget | least area for one or two active banks | aplite (planned) | none named | none named |
| pare-ms | the PARE multi-stream scheduler | rhyolite (planned) | none named | none named |
| **perf-efficient** | **high performance at modest area** | **granite** | **gabbro** | **diorite (simulation only)** |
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

| Part | Block | granite instance | gabbro instance | diorite instance |
|---|---|---|---|---|
| axi4-plane | `mc_axi4_plane` | GC:491-511 | BC:585-605 | DC:553-574 |
| Storage-plane | `mc_store_bank_fifo`; the queues are its core `mc_bank_fifo_store` (`u_store`, `common-ip/rtl/macro/mc_store_bank_fifo.sv:243-265`) | GC:618-638 | BC:710-730 | DC:678-698 |
| Scheduler plane | `mc_scheduler_plane` | GC:844 | BC:1055 | DC:978 |
| DFI plane | `mc_dfi_2p1_plane` / `mc_dfi_3p1_plane` / `mc_dfi_4p0_plane` | GC:1131 | BC:1334 | DC:1346 |
| Performance counters | `mc_perf_counters`, `mc_age_perf_counters` | GC:1195, GC:1242 | BC:1467, BC:1514 | DC:1457, DC:1502 |
| Monitor plane | `mc_ocelus_plane` | GC:1272 | BC:1544 | DC:1521 |

: Table 3.3: The shared blocks and where each member builds them

Built with the per-bank FIFO store (`STORE_BACKEND` 1, the default of both
cores: GC:65, BC:92), both cores refuse to elaborate with any pick core other
than BANK_PICK (`g_bad_core`, GC:615-617, BC:706-709). Both cores build the
axi4-plane with the read return ring (`RD_RETURN_RING` 1, GC:504, BC:598)
and without the aggregation CAM (`AGG_DEPTH` 0, GC:507, BC:601). diorite's
core, in the working tree of 2026-12-29, does the same on all four counts
(DC:104, DC:674-677, DC:567, DC:570).

## One settings file per member

Since 2026-12-28 every member has one scheduler settings file, and the
class has one rule for it.

- **One file per controller.**
  `perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_sched_cfg.svh`,
  `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_sched_cfg.svh`
  and `perf-efficient-ip/diorite-ddr4-lpddr4/rtl/includes/diorite_sched_cfg.svh`
  each declare the same 57 `CFG_*` constants in the same order (29 until
  memory-controllers MC-063). The file is included at the head of the
  parameter list of the member's core and of its geared top (GC:32,
  BC:60, DC:82). Every policy parameter `X` of `mc_scheduler_plane` has its line
  `CFG_X`, and the instance binds it `.X(CFG_X)`, or `.X(X)` where the
  core keeps a parameter `X` whose default is `CFG_X` for a test or a top
  to override; no literal, alias or expression is left in a binding
  (MC-063). The packages
  `granite_pkg` and `gabbro_pkg` no longer hold the fast release, direction,
  read-priority and sibling-hold values.
- **granite is the class reference.** It has the most history of the
  class. gabbro carries granite's values but two and diorite granite's but two (Table 3.5).
- **Drift only with a stated reason, in the file.** A value that differs
  from granite's carries a `DRIFT` comment that names granite's value and
  the reason. If a member must differ for a time, the difference is one
  line in one file and is brought back the same way.
- **A test holds it.**
  `common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` checks that
  every file declares the same names, that every value differing from
  the reference carries its reason, that every instance binds the
  settings, and that the register resets equal the file
  (`SCHED_POLICY.dual_issue`, `fast_rd_release`, `fast_rearm_span` and
  `dir_mode`, and `SCHED_DIR_RP`, on granite and gabbro).
- **One register block.** The scheduler registers are defined once
  (`common-ip/regs/mc_sched_csr.rdl`) and sit at the same offsets in
  every controller's map. The class builds six of them (`SCHED_POLICY`
  0x068, `SCHED_WR_WM` 0x06C, `PAGE_POLICY_CFG` 0x070, `PAGE_TIMEOUT_CFG`
  0x074, `TIMINGS_RP_AP` 0x078, `SCHED_DIR_RP` 0x194); the five
  research-class registers (0x1A0, 0x1A4, 0x1AC, 0x1D0, 0x1D4) are holes
  in granite's, gabbro's and diorite's maps, because the class does not build the
  knob latch, the adaptive direction switch or the streak cap. The block
  is described in
  `docs/shared_mas/ch_sched_registers/01_sched_registers.md`.

The drift that remains in the class is four values, two of gabbro's and two of diorite's:

| Member | Setting | Member's value | granite's value | Reason stated in the file |
|---|---|---|---|---|
| gabbro | `CFG_RESTART_QUIESCE` | 1 | 0 | A DDR3 restart drops RESET#: the banks must be closed first (`gabbro_sched_cfg.svh:34`) |
| gabbro | `CFG_NUM_ENTRIES` | 16 | 8 | The DDR3 write-to-reopen is 11 controller cycles against granite's 8; a pool of 8 leaves each bank queue one deep, the head sees no follower and every command closes its row (`gabbro_sched_cfg.svh:16`; the Micro Architect, 2026-12-29, "Pool 16, queues 8 deep", memory-controllers MC-065) |
| diorite | `CFG_NUM_ENTRIES` | 16 | 8 | DDR4 revisits a bank no faster than DDR3 in controller cycles, so diorite starts from gabbro's pool of 16 and gabbro's 8-deep queues (`BANK_FIFO_DEPTH` 8, DC:110); a 16-bank device may need 32; not measured, to be priced in the model first (`diorite_sched_cfg.svh:18`) |
| diorite | `CFG_DUAL_ISSUE` | 0 | 1 | `mc_dfi_4p0_plane` has no row-lane port and takes one command per DFI cycle, so a second command per cycle has nowhere to go (`diorite_sched_cfg.svh:25`; memory-controllers MC-066) |

: Table 3.5: The scheduler settings that differ from the class reference, 2026-12-29

One value was aligned on 2026-12-28. gabbro did not build the close-page
sibling hold (`CFG_BANK_AP_SIBLING_HOLD`) and granite did; gabbro now
builds it. On the gabbro board the mean total over 189 cells went from
2,611.0 to 3,501.4 MB/s and the mean read latency from 122.3 to 71.9
cycles, with 65 cells up by 2 percent or more and none down (Chapter 10).
No granite value changed.

The values themselves, per controller, are in the shared scheduler
chapter, `docs/shared_mas/ch_scheduler_plane/01_scheduler_plane.md`, section
"Which controller sets what" (Tables 8.2a, 8.2b, 8.2c and 8.2 of the common-ip MAS).

## Member status in one table

| Technology | Member | Status | Evidence |
|---|---|---|---|
| DDR2 | granite | Board-proven, Nexys A7, 75 MHz and 100 MHz, 2026-12-26 | Chapter 9 |
| LPDDR2 | granite | Simulated only | Chapter 9 |
| DDR3 | gabbro | Board-proven, Genesys2, 100 MHz, 2026-12-28, with the single axi4-plane and the scheduler settings aligned to granite | Chapter 10 |
| LPDDR3 | gabbro | Not built | Chapter 10 |
| DDR4 | diorite | Simulated only, 2026-12-29: macro suite 5 passed, top suite 11 passed (func level). No board target, no synthesis, no timing | Chapter 11 |
| LPDDR4 | diorite | Planned: the memory-type code is carried, no LPDDR4 branch is built | Chapter 11 |

: Table 3.4: Status of the class by technology at commit ae51a748f with the fixes of 2026-12-27 and the scheduler settings files of 2026-12-28 applied; diorite from the working tree of 2026-12-29

Two rulings of the Micro Architect (2026-12-27) fix the order of the
remaining work. DDR4 was not to be built in this class or in any other, each
controller being worked one at a time; the Micro Architect then asked for
diorite's RTL on 2026-12-29 (memory-controllers MC-066), and it exists in
simulation since that date (Chapter 11). LPDDR
is worked only once there is a board for it: granite's LPDDR2 paths are
built and simulated, and board work on LPDDR2, LPDDR3 and LPDDR4 waits for
an LPDDR board.
