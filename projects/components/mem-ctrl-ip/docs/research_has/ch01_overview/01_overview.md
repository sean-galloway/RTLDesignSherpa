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

## What the research class is for

The mem-ctrl-ip family builds DRAM controllers in four classes. Each class
answers a different question
(`README.md:65-70`):

| Class | What it is for | Members |
|---|---|---|
| Budget | Least area, for one or two active banks | aplite (DDR2, planned) |
| PARE-MS | The PARE multi-stream scheduler | rhyolite (DDR2, planned) |
| Perf-efficient | High performance at modest area: the products | granite (DDR2), gabbro (DDR3), diorite (DDR4, simulated since 2026-12-29, no board) |
| Research | The proving ground | pumice (DDR2), scoria (DDR3), andesite (DDR4) |

: Table 3.1: The four classes of the family (`README.md:65-70`)

The research class is where a new idea in storage, arbitration or
scheduling is built first. It is allowed to spend area to find out what
performance is reachable; the products then take what pays. On the DDR2
board, at the same clock, pumice occupies 26,836 LUT where the product
granite occupies 7,982, and both pass the same 285 cells with 0 mismatched
beats (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/compare_three_way_2026-12-22.md:142`, `:457`;
runs of 2026-12-18 and 2026-12-20). Chapter 8 gives the throughput
figures. Those builds predate the single axi4-plane of 2026-12-27; no
build has been made since.

Two things are deliberately not research. The host edge (AXI4 and a
register block) and the PHY edge (DFI) are settled: every class shares
them, and a research change does not touch them. Since 2026-12-27 the host
edge is one module for every controller of the family, the axi4-plane
`mc_axi4_plane` (ruling of the Micro Architect). Chapter 7 describes them.

## The class in one figure

### Figure 3.1: The research class

![The research class](../assets/graphviz/01_research_class.png)

**Source:** [01_research_class.dot](../assets/graphviz/01_research_class.dot)

Read the figure top to bottom down the centre column. A host burst enters
at the top, is cut into records by the axi4-plane, waits in the record
store (the storage-plane, `mc_store_cam`), is seen by
the scheduler through the per-bank head records, leaves as one DRAM
command per cycle, and crosses the DFI plane to the PHY at the bottom.
That column is the whole request path.

Read data returns up the right-hand side, in green, through the read
return FIFO, which is part of the axi4-plane. Write data leaves the store on its own lane at the moment its
column command fires. The left-hand side holds everything that is not the
data path: the register block, the init sequencer, training, and the
optional observability.

The figure is drawn from pumice (`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv`:
`mc_axi4_plane` at `:833`, `mc_store_cam` at `:920`, `mc_init_plane` at
`:1066`, `mc_scheduler_plane` at `:1108`, `mc_training_plane` at `:1369`,
`mc_dfi_2p1_plane` at `:1418`). The blocks named "generation" change with
the DRAM technology; the rest do not.

## The defining ideas

Five ideas define the class. Each has a chapter.

1. **Store transfers, not bursts.** The store holds one *record* per page
   chunk of an AR or AW: a span that stays in one bank and one row.
   Records of all banks sit in one CAM per direction. Reads and writes are
   stored the same way (Chapter 4).
2. **Show the scheduler two records per bank.** The store registers a head
   and a second record for every bank and direction. The scheduler reads
   only those registers (Chapter 5).
3. **One FR-FCFS pick, and a record streams.** One pick core, BANK_PICK,
   chooses one command per cycle. A record that wins issues its bursts
   back to back. A second lane puts a row command for another bank in the
   same command word (Chapter 5).
4. **Return reads in issue order.** Read data comes back through a FIFO.
   Same-id order is kept before the issue, by a gate in the read store
   (Chapter 6).
5. **Settings are registers.** Policy, thresholds and every JEDEC timing
   are runtime CSR fields wherever that is safe, and each resets to the
   recommended setting (Chapters 7 and 11).

Two further ideas are built as options and are off by default:
aggregation of small transfers, which never crosses AXI ids, and address
hashing of the bank number (Chapter 4).

## Where the members stand

The class ideas were proven on pumice first. The record store was filed
with the Micro Architect's words "this won't be a parameter. All IP will
move to this uarch once proven out"
(`vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/task/closed/MC-043.md:3-9`,
2026-12-09). scoria and andesite followed on 2026-12-27
(memory-controllers MC-060). The three members now build the same
storage and scheduling structure and differ in what surrounds it.

| | pumice (DDR2 / LPDDR2) | scoria (DDR3 / LPDDR3) | andesite (DDR4 / LPDDR4) |
|---|---|---|---|
| axi4-plane | The single `mc_axi4_plane`: records | The same | The same |
| Store | Record store (`mc_store_cam`) | Record store (`mc_store_cam`) | Record store (`mc_store_cam`) |
| Head records | Exact | Exact | Exact |
| Pick core | BANK_PICK with the record lock | BANK_PICK with the record lock | BANK_PICK with the record lock; one tCCD and one tRRD for every pair (no bank-group view, ruled: ISSUE-030); 16 flat banks {BG, BA} |
| Row lane | Built, DDR2 only | Built, DDR3 only | Not enabled: the DFI 4.0 plane has none (MC-066) |
| Records per direction | 16 | 16 | 16 |
| Scheduler settings | `pumice_sched_cfg.svh`, the class reference | pumice's values, except the restart quiesce | pumice's values, except the row lane; unmeasured |
| Read return | FIFO, issue order | FIFO, issue order | FIFO, issue order |
| Narrow transfers | Not built | Not built (lost with the ring on 2026-12-27) | Not built |
| Register block | Built | Built | Built since 2026-12-29 (`andesite_csr`, in `andesite_top`) |
| DDR status | Board-proven (Nexys A7, 75 MHz, 285 cells, 0 mismatched, 2026-12-28, on the uncommitted MC-063 tree, which has the single axi4-plane); mean bandwidth 623.1 MB/s, the same as the build before it, and no cell moved 2% or more (common-ip MAS, convergence chapter, "What was built and measured") | Board-proven (Genesys 2, 100 MHz, 189 cells, 0 mismatched, 2026-12-28, scheduler settings aligned to pumice); no cell below the old build in bandwidth; the read latency of four cells is not root-caused | Simulated, func level from clean, 2026-12-29: macro 8 passed, top 13 passed, fub 15 failed and 142 passed (ISSUE-037); lint 0 errors; no FULL level, formal, synthesis, timing or board |
| LPDDR status | Simulated, no board | RTL only at the top level; unit tests only | Does not initialise: no LPDDR4 command reaches the pins |

: Table 3.2: Where each member stands at commit ae51a748f with the fixes, the single axi4-plane and the scoria and andesite move of 2026-12-27 and the scheduler settings files of 2026-12-28 applied (evidence in Chapters 8, 9 and 10)

The record store is the class architecture by ruling. It stays in
common-ip "for pumice and all future research controllers"
(`docs/family_has/ch04_doctrine/01_new_doctrines.md`, doctrine 11,
ruled 2026-12-21).

Four rulings of the Micro Architect, all of 2026-12-27, fix what is built
now and what waits:

- **Only pumice builds the record store; the other IP is taken one at a
  time.** scoria's and andesite's turn was taken later the same day
  (memory-controllers MC-060): both now build it. The older item for the
  scoria move, memory-controllers MC-047, is still filed as deferred.
- **One axi4-plane for every controller.** pumice, scoria and andesite
  build it with the FIFO return. The former per-burst plane is archived.
- **DDR4 is not there in either class** (ruling of 2026-12-27, one IP at
  a time). It was followed on 2026-12-29 by the RTL of andesite (core,
  two tops, register block) and of diorite (the perf-efficient member),
  both simulation only: no board, no synthesis, no timing result.
  Bank groups were ruled on 2026-12-31 (ISSUE-030: as DDR2). The Micro Architect's ruling of
  2026-12-30 is "once the review is over we will work on
  andesite/diorite": the RTL exists, its review is pending.
- **LPDDR2 is simulated only**, on both DDR2 controllers. LPDDR work on
  any technology starts only once there is a board for it.

## One settings file per member

Since 2026-12-28 every member has one scheduler settings file, and the
class has one rule for it.

- **One file per controller.**
  `research-ip/pumice-ddr2-lpddr2/rtl/includes/pumice_sched_cfg.svh`,
  `research-ip/scoria-ddr3-lpddr3/rtl/includes/scoria_sched_cfg.svh` and
  `research-ip/andesite-ddr4-lpddr4/rtl/includes/andesite_sched_cfg.svh`
  each declare the same 57 `CFG_*` constants in the same order (29 until
  memory-controllers MC-063). The file is included at the head of the
  parameter list of the member's core and of each top wrapper (on
  andesite, of `andesite_core` and `andesite_scheduler_plane`).
- **One binding.** Every policy parameter `X` of `mc_scheduler_plane` has
  its line `CFG_X`, and every member's instance binds it `.X(CFG_X)`, or
  `.X(X)` where the core keeps a parameter `X` whose default is `CFG_X`
  for a test or a top to override. No literal, alias or expression is
  left in a binding (MC-063). 51 of the 57 settings are plane parameters;
  the other 6 are run-time ties (the adaptive switch thresholds, the
  streak cap value and the record store's age gate).
- **pumice is the class reference.** It has the most history of the
  three members. scoria and andesite carry
  pumice's values.
- **Drift only with a stated reason, in the file.** A value that differs
  from pumice's carries a `DRIFT` comment that names pumice's value and
  the reason. If a member must differ for a time, the difference is one
  line in one file and is brought back the same way.
- **A test holds it.**
  `common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` checks that
  every file declares the same names, that every value differing from
  the reference carries its reason, that every instance binds the
  settings, and that every field of the scheduler register block resets
  to the file's value in pumice's and scoria's maps (`SCHED_POLICY`,
  `SCHED_DIR_RP`, `SCHED_KNOBS`, `SCHED_FR_DIR`, `SCHED_FAIR_CFG`,
  `SCHED_DIR_ADAPT` and `SCHED_DIR_STARVE`). andesite has a register
  map since 2026-12-29 (`regs/andesite_csr.rdl`); the alignment test's
  coverage of it was not checked.
- **One register block.** The scheduler registers are defined once
  (`common-ip/regs/mc_sched_csr.rdl`) and sit at the same offsets in
  pumice's and scoria's maps and, for the registers the perf-efficient
  class builds, in granite's and gabbro's. A register a controller does
  not build leaves its offset empty. The block is described in
  `docs/shared_mas/ch_sched_registers/01_sched_registers.md`.

The drift that remains in the research class is four values, two of them
on settings a BANK_PICK build does not read:

| Member | Setting | Member's value | pumice's value | Reason stated in the file |
|---|---|---|---|---|
| scoria | `CFG_RUNTIME_PICK_MODES` | 1 | 0 | Not yet aligned (MC-063); read by the per-entry core only, inert at BANK_PICK (`scoria_sched_cfg.svh:65`) |
| scoria | `CFG_FR_FAST_CLASSIFY` | 1 | 0 | scoria TASK-010 set it for its 100 MHz build; not yet aligned (MC-063); read by the per-entry core only, inert at BANK_PICK (`scoria_sched_cfg.svh:75`) |
| scoria | `CFG_RESTART_QUIESCE` | 1 | 0 | A DDR3 restart drops RESET#: the banks must be closed first (`scoria_sched_cfg.svh:34`) |
| andesite | `CFG_DUAL_ISSUE` | 0 | 1 | `mc_dfi_4p0_plane` has no row lane (`andesite_sched_cfg.svh:23`) |

: Table 3.3: The scheduler settings that differ from the class reference, 2026-12-28

The values themselves, per controller, are in the shared scheduler
chapter, `docs/shared_mas/ch_scheduler_plane/01_scheduler_plane.md`,
section "Which controller sets what" (Tables 8.2a, 8.2b, 8.2c and
8.2 of the common-ip MAS). What the alignment changed on scoria, with the board pass, is in
Chapter 9; what it changed on andesite, unmeasured, is in Chapter 10.

## How to read the rest

Chapters 4, 5 and 6 are the research: storage, scheduling, return.
Chapter 7 is the settled frame around them. Read those four in order.
Then read the technology chapter you need. Chapters 11 and 12 are
reference: the knobs and the method.
