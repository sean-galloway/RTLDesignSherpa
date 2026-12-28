# granite against PARE / MS-PARE: a microarchitecture comparison

> Analysis requested by the Micro Architect, 2026-12-16. Read against `main`
> at 981b905ec.
>
> - **PARE paper:** A. Green, N. Chatterjee, M. O'Connor, B. Keller,
>   D. Nellans, B. Nikolic, "PARE: A Power and Area-Efficient Memory Controller
>   for High-Bandwidth DRAM", MICRO 2026, local copy
>   `references/PARE_Micro2026_Final.pdf` (untracked: a third-party paper, not
>   in the repository).
>   Section and figure numbers below are the paper's.
> - **granite:** `perf-efficient-ip/granite-ddr2-lpddr2/`, the common-ip blocks it
>   builds, and its tracker area
>   (`vault/tracking/projects/components/mem-ctrl-ip/perf-efficient-ip/granite-ddr2-lpddr2/`).
> - Paths are under `projects/components/mem-ctrl-ip/` unless they start with
>   `vault/` or `projects/fpga-systems/`.
> - This is an analysis, not a design. It changes no RTL and records no
>   decision.
> - Revised the same day after the Micro Architect's review: the design's
>   origin (section 1.2), the stage-1 framing (sections 2, 3.1, 4.1), the
>   head / second-head question (section 3.3), and an ASAP7 area comparison
>   with SRAM-priced memories (section 5.1).
> - Revised 2026-12-17: a full-hierarchy ASAP7 run of granite and pumice,
>   with every module instance reported separately (section 5.2).
>   Same date: bytes per DRAM burst on the DDR2 and DDR3 boards against
>   PARE's 32 B atom, with PARE's equation (2) applied to both (section 4.3).

> **Status 2026-12-20.** This analysis was written while granite ran the
> MC-045 record store (2026-12-15..18). Later on 2026-12-18 the Micro
> Architect reverted MC-045 on granite (959490acf): granite is back on
> `mc_axi4_plane` + `mc_bank_fifo_store` (the per-bank FIFO store,
> `STORE_BACKEND=1`) + `mc_bank_head_records` + `mc_xddr2_entry_store`. The
> ruling ("option A"): the queues hold records, head and head2 are exposed
> with a stored same-row-behind bit, only those two issue, and granite never
> takes a record store or CAM. `DIR_BATCH_MAX` is 255; the `DIR_ADAPT`,
> `SCHED_DIR_STARVE` and `SCHED_FAIR` CSRs are gone from granite (pumice
> keeps them). Since then: the close-page sibling hold
> (`GRANITE_AP_SIBLING_HOLD`=1, e6eec497f, 2026-12-19), and the read-priority
> direction register left at reset 0 with the characterization host
> programming each cell's best setting (`cell_tuning.py`, d553caf7a,
> 2026-12-20). Current figures: 7,982 LUT / 5,715 FF routed at 75 MHz
> (pumice 26,836 / 10,155); board geomean granite / pumice 0.995 over 285
> cells, 0 mismatched
> (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/compare_three_way_2026-12-22.md`).
> So the "FIFO-store era" below is granite today again, "granite today
> (record store)" and "record" mean the 12-15..18 build (now pumice's record
> plane only), and the record-store measurements below (+40.5 % sim, 3.40x
> LUT) are history: on the board the reverted FIFO-store granite, with the
> two changes above, lands within 0.5 % of the record-store pumice. The
> analysis and its measurements are otherwise left as written.

> **Status 2026-12-27.** The module names below are those of the trees the
> analysis was read against. Since memory-controllers MC-062 every
> controller builds one axi4-plane, `mc_axi4_plane` (record intakes, write
> padder), and one of two storage-planes. granite builds
> `mc_store_bank_fifo`: record expanders, one queue entry per DRAM burst,
> in front of the unchanged `mc_bank_fifo_store`, with the read return
> ring (`RD_RETURN_RING` 1). pumice builds `mc_store_cam`, the store half
> of what this document calls `mc_axi4_rec_plane` or "the record plane",
> with the issue-order return FIFO. `mc_axi4_rec_plane`, the per-burst
> plane with its splitter and chopper, `mc_xddr2_entry_store` and the
> store combiner path are archived; no controller builds them. The request
> unit that granite's queues hold is still one DRAM burst.

## Abbreviations

| Term | Meaning |
|---|---|
| ACT / PRE / REF | DRAM activate / precharge / refresh command |
| REFab / REFpb | all-bank refresh / per-bank refresh |
| AP | auto-precharge (RDA / WRA) |
| AR / AW / W / R / B | AXI read address / write address / write data / read data / write response channels |
| AxLEN | AXI burst length field |
| CDC | clock-domain crossing |
| ID | AXI transaction identifier (ARID / AWID) |
| BL | JEDEC DRAM burst length (BL4 / BL8); BC4 = DDR3 burst chop to 4 |
| CK / tCK | DRAM clock / its period |
| tRC / tCCD / tFAW | DRAM row-cycle time / column-to-column spacing / four-activate window |
| BpA | bytes per activate (PARE's locality metric) |
| BLP | bank-level parallelism |
| BANK_PICK | the per-bank pick core `mc_cmd_arb_bank` |
| CAM | content-addressable memory (associative search over entries) |
| CSR | control / status register |
| DFI | DDR PHY interface; DFI 1:2 = two DRAM clocks per controller clock |
| FF / LUT / LUTRAM | FPGA flip-flop / lookup table / LUT used as distributed RAM |
| FR-FCFS | first-ready, first-come-first-served scheduling (Rixner 2000) |
| HLS | high-level synthesis |
| HOL | head-of-line (blocking) |
| MS-PARE | Minimally-Sorting PARE |
| PARE | Power and Area-Efficient memory controller |
| RR | round robin |
| SEC-DED | single-error-correct, double-error-detect ECC |
| SKU | the shipped FPGA configuration of a product |
| ASAP7 | the 7 nm predictive academic PDK and standard-cell library (ASU / Arm) |
| FakeRAM | the abstract SRAM macro models ORFS ships for ASAP7 (`fakeram7_*`) |
| ORFS | OpenROAD-flow-scripts |
| RVT / TT | regular-threshold cells / typical-typical corner |
| SRAM | static RAM; here, a compiled memory macro rather than flops |
| SMC | Sorting Memory Controller (PARE's baseline) |
| TXS | transaction scheduler (PARE's term) |
| WNS | worst negative slack |

---

## 0. The short answer

**The resemblance is real, but it belongs to granite's per-bank FIFO-store
era (2026-10-24 to 2026-12-15, and again from 2026-12-18), not to the
record-store granite of 2026-12-15..18 that this analysis was written
against.**

- From 2026-10-24 the granite SKU ran `mc_bank_fifo_store` plus BANK_PICK.
  It had no row search inside a bank: each (direction, bank) queue issued
  strictly in arrival order. Bank-level parallelism came from a command
  arbiter over the sixteen bank heads. The row state the scheduler kept was
  one stored "same row as the entry ahead" bit per queue position. That is
  the PARE thesis: remove transaction-level row-hit mining, keep per-bank
  command arbitration. granite reached it on an FPGA for area and timing
  reasons; PARE reached it on 3 nm for area and energy reasons.
- On 2026-12-15 (MC-045) granite moved to the record store: a 16-record CAM
  per direction, an age matrix, exact per-bank "hit-first" head records, a
  record lock, and a row-hit streak cap. That is an SMC-class structure, and
  it was not a parameter: the FIFO store was retired. (Reverted 2026-12-18,
  959490acf: granite is back on the per-bank FIFO store; see the status note
  above.)
- **The two projects measured the same trade and got opposite answers.**

| | area ratio, sorting / non-sorting | performance of the sorting design over the non-sorting one |
|---|---|---|
| PARE paper (3 nm, GPU traces) | SMC / MS-PARE = 3.75x (SMC / PARE 4.28x) | +0.03 % geomean (+0.95 % against PARE) |
| granite (Artix-7, DDR2 char suite) | record store / FIFO store = 3.40x controller LUT | **+40.5 % geomean** (sim, 285 cells); 0 cells worse than -1 % |
| granite (ASAP7 cell area, SRAM-priced memories, section 5.1) | record / FIFO = 1.40x core, **2.25x scheduling machinery** (store + head records + pick) | same as above |

Section 7 explains why. In brief: PARE's argument rests on high natural
bytes per activate (128 B requests, 512 B rows, 512 B channel interleave).
The FIFO-era granite stored one entry per DRAM burst (8 B on the board). It
therefore lacked the one PARE ingredient that is not about sorting: large
access granularity. The record store restored that ingredient and added the
CAM in the same change. Its gain is best explained by granularity plus
streaming. Row-hit search explains less of it (MC-043's own diagnosis,
section 6.2).

**Bytes per burst sharpen this (section 4.3).** A PARE column command moves
a 32 B atom. On granite's DDR2 board a column command moves 8 B (x16, BL4),
so one 128 B PARE request is 16 granite bursts. PARE's own equation (2)
gives 113 B per activate as the minimum to keep its bus busy over 8 banks.
On granite's board the minimum is 4.5 B, under one burst. granite is
therefore limited by per-burst command slots and turnarounds, not by row
cycles, and grouping a request's bursts pays there whether or not it finds
extra row hits. gabbro's DDR3 board (x32, BL8) moves PARE's 32 B per
command and needs about 24-48 B per activate, between the two.

---

## 1. The two designs, one page each

### 1.1 The PARE family (paper sections IV to VI)

All three controllers share four hierarchical blocks: input queue,
transaction scheduler (TXS), command scheduler, and serviced-transactions
queue. They also share a Hsiao SEC-DED codec at the 32 B DRAM interface.
Each controller serves one channel of a projected 3D-stacked DRAM:
- 8 banks, no bank groups;
- 512 B rows, 32 B atoms;
- 625 MHz (tCK 1.6 ns), one atom per cycle;
- tRC 45 ns, tCCD 1.6 ns.

Requests are 128 B GPU cache lines, so one transaction is four column
commands.

**SMC (the baseline).**
- **Input queue.** 32 deep, FCFS.
- **TXS.** 8 read + 8 write bank-aligned queues, 16 deep each (128 entries).
  Each queue has a per-bank CAM. Ages are tracked with a linked list. A
  row-hit streak counter forces the oldest entry after 8 consecutive hits to
  one bank. FR-FCFS: the CAMs traverse the age order in parallel to find row
  hits.
- **Command scheduler.** 8 FCFS bank queues, 2 deep, each with a per-bank
  FSM: ACT, then RD / WR (or RDA / WRA), then PRE. FR-FCFS across banks
  every cycle. Separate row and column issue ports, so one row and one column
  command can issue per cycle. A transaction leaves its bank queue only after
  all four atoms are issued.
- **Refresh.** REFpb, round-robin over the 8 banks every tREFIpb. The other
  seven banks keep working.
- **Serviced-transactions queue.** FCFS. Returns a transaction to L2 once its
  CAS latency has elapsed.

**PARE (section V).**
- Replaces the TXS with one unified read queue and one unified write queue,
  32 entries each, down from 128.
- The queue CAM stores **only the bank ID**.
- A validity bitmap is scanned from a round-robin pointer to find an entry
  whose bank command queue has room and whose bank is not refreshing.
  The pointer moves only on a grant.
- There is no row comparison, no age tracking and no starvation counter.
- The command scheduler, bank FSMs and refresh are unchanged from SMC.
- Result: -0.95 % geomean against SMC; 11 of 16 HPC kernels within 1 %.
  Losses: AMG merge-sort -2.43 % and HPCG SPMV -7.25 %. In HPCG, 4.8 % of
  scheduler decisions put a same-bank row miss into the second command-queue
  entry while an open-row hit still waited in the transaction queue. That
  case accounts for essentially all of the lost locality ("premature row-miss
  commitment").

**MS-PARE (section VI).** PARE plus one guard:
- A row-miss transaction may enter a bank command queue only when that queue
  is **empty**; a row hit may take the second entry.
- It traverses the transaction queue for row hits with a round-robin pointer.
  A lightweight row comparator and bounded-starvation control are added
  (+14.2 % area over PARE).
- Result: -0.03 % geomean, worst -0.71 %, HPCG SPMV -0.11 %.

**Cost (Table IV, 3 nm, post-synthesis).**

| | area | energy | note |
|---|---|---|---|
| SMC | 15,450 um^2 | 0.120 pJ/bit | |
| PARE | 3,608 um^2 | 0.056 pJ/bit | -76.6 % area |
| MS-PARE | 4,119 um^2 | 0.054 pJ/bit | -73.3 % area |

- The TXS was 81.5 % of SMC's area and falls 93 %.
- Combinational area: 9,928 to 1,600 um^2.
- Non-combinational area: 4,912 to 1,397 um^2.

### 1.2 granite, and which granite

granite is the DDR2 / LPDDR2 product SKU. It is a configuration of the
common-ip planes, not a separate RTL tree. Board point:
- Nexys A7, one x16 DDR2 part, 8 banks;
- 75 MHz controller clock, DFI 1:2 (CK 150 MHz, 300 MT/s), BL4;
- a 64-bit DRAM word per controller cycle, so one BL4 burst (8 B) per cycle.

The host side is AXI4 with IDs. Its store and pick core changed several
times:

| date | store | pick core | note |
|---|---|---|---|
| 2026-10-11 | `mc_xddr2_entry_store`: in-order allocation, N x N age matrix, seam N = 1, then 8 (10-13) | the common FR-FCFS core | first build (TASK-001); 4,725 LUT / 806 FF on 10-17 |
| 2026-10-15 | same | per-bank in-order core (`mc_bank_sched`, BANK_FIFO) tried | parked on silicon blockers (MC-003) |
| 2026-10-19 | same | aged-matrix per-bank core | reverted the same day |
| 2026-10-22 | same | **BANK_PICK** (`mc_bank_pick`, now `mc_cmd_arb_bank`) on the registered head-record contract | ruling: granite carries BANK_PICK, pumice carries FR-FCFS |
| **2026-10-24** | **`mc_bank_fifo_store`**: 16 per-(direction, bank) FIFOs over a slot pool; records carry no row or column | BANK_PICK | the PARE-like era starts (pumice TASK-050..054) |
| 2026-10-25..29 | the queues become `gaxi_age_fifo_sync` with pool age (granite TASK-002) | | aged class = "oldest entry in the pool"; `HAS_AGE` = 0 on the board |
| 2026-10-29..11-08 | store combiner `STORE_MERGE_EN` (TASK-006) on, then off on the FPGA SKU | | |
| 2026-10-30..11-01 | | page mode 4 (hybrid), direction batch cap 255, direction ownership (`DIR_OWNS_ROWS`, `DIR_HOLD_IDLE` 8) | TASK-003 |
| 2026-11-12 | | DUAL_ISSUE row lane (MC-014) | |
| 2026-11-16 | pool 16 per direction becomes the SKU default | | MC-015 / MC-017 |
| 2026-11-24 | | read-priority direction register (MC-024), runtime, reset off | |
| **2026-12-15** | **`mc_axi4_rec_plane`: the record store** | BANK_PICK + `HEAD_EXACT` + `REC_LOCK` + streak cap + `DIR_ADAPT` | MC-045; the FIFO store, the combiner and the direction lock are retired |
| **2026-12-18** | **back to `mc_bank_fifo_store`** (959490acf, MC-045 reverted on granite) | BANK_PICK, head + head2 only ("option A"), `DIR_BATCH_MAX` 255; `DIR_ADAPT` / `SCHED_DIR_STARVE` / `SCHED_FAIR` removed | the record store stays on pumice only |
| 2026-12-19 | | close-page sibling hold (`GRANITE_AP_SIBLING_HOLD`=1, e6eec497f) | |
| 2026-12-20 | | read-priority direction register reset 0; host sets it per cell (`cell_tuning.py`, d553caf7a) | board 0.995x pumice geomean |
| 2026-12-27 | `mc_store_bank_fifo`: record expanders in front of the unchanged `mc_bank_fifo_store`, behind the single `mc_axi4_plane` (record intakes, write padder, return ring) | BANK_PICK, unchanged | MC-062; `mc_xddr2_entry_store` and the per-burst plane archived, the combiner no longer buildable |

The Micro Architect sketched the granite microarchitecture on paper and in
their head well before the MICRO 2026 turn-ins, and built it out in September.
The repo records only the later steps: the first granite commit is 2026-10-11
(`d3f75fc15`) and the FIFO store lands on 2026-10-24 (`fd24461ea`). The PARE
PDF's metadata says the paper was certified on 2026-09-12. None of the repo's
commits cite PARE. The overlap is independent convergence on the same idea.

**granite, FIFO-store era (the PARE-like design).** Detail is in
`common-ip/rtl/fub/mc_bank_fifo_store.sv` (header) and the 2026-11-05 FPGA
review
(`vault/tracking/projects/components/mem-ctrl-ip/assets/issue001_fpga_uarch/03_granite_store_pick.md`).

- **Slot pool.** 16 descriptor slots per direction (8 until 11-16).
  Admission is by free slot alone: `BANK_FIFO_DEPTH` 0 means every bank
  queue is as deep as the pool.
- **Bank queues.** One FIFO per (direction, bank), 16 in all. An entry is
  `{same_row_as_previous, slot}`, 4 bits. The queues issue in arrival order.
  `same_row_as_previous` is computed at push: one compare of the incoming row
  against the bank's tail row, per direction per cycle. The FIFO exposes its
  head and two peeks.
- **Head records.** Each bank's head and second head, registered at the
  store edge, form the scheduler's whole view of that bank. Each record holds
  `{vld, slot, hit, same-row-behind, empty-behind, age}`.
  - Row and column are **not** in the record. The pick looks them up by slot,
    once per direction.
  - The head's `hit` is the one live row compare per (direction, bank)
    against the scheduler's open-row image. The second record's `hit` is the
    stored bit.
- **Write data.** One BRAM. W beats arrive in AW order, so a fill-order FIFO
  names the slot each beat belongs to. A write head that is still filling has
  nothing schedulable behind it.
- **Pick (BANK_PICK).** 16 pairs (bank x direction), three registered stages:
  - *decode* classifies each pair's candidate as COL (row hit), PRE (wrong
    row open) or ACT (bank closed), with timer lookahead;
  - the *arbiter* is a RR rotor with an optional aged overlay,
    ACT/PRE-vs-column alternation, and a direction register with a batch cap;
  - *fire* is the JEDEC authority: it re-checks the live timers and holds a
    winner that is waiting on a timer.
  - The pop shadow serves the second record the cycle after a column fires,
    so one bank can take a column every cycle. A next-op hint lands dependent
    hops on the JEDEC floor.
- **Close-on-drain.** `CLOSE_ON_DRAIN` is exact: a column carries AP when no
  same-row entry sits behind it in its bank queue. The runtime page-policy
  engine (`mc_page_policy`, modes 0..4) adds a predictor arm, an idle timeout
  and the hybrid mode.
- **Refresh.** `mc_xddr2_refresh_ctrl` in its reduced option set: REFab only,
  strict tREFI, no postpone, pull-in or REFpb. The scheduler drains open rows
  with PREs, then issues the all-idle grant.
- **Read return.** `mc_rd_return_ring`: tickets in AR order, a reorder ring,
  RET_BYPASS and fall-through. B is released in AW order (granite BUG-001).
- **Removed planes.** The RAS plane is absent, and `HAS_LPDDR2` = 0 on the
  board build.

**granite 2026-12-15..18 (record store, reverted 2026-12-18; now pumice's
record plane only).** Design is in
[`common-ip/docs/mc_record_store.md`](../common-ip/docs/mc_record_store.md);
history is in MC-043 and MC-045.

- **Records.** One record per **page chunk of an AR or AW**: the span over
  which (bank, row) is constant. A record steps its column in place at each
  burst and pops at its last burst. The pool is 16 records per direction.
- **Order and search.** An age matrix per direction. Head records are
  **exact**: a bank's head is a row hit whenever any of its records is.
- **Reads.** A same-id issue gate. Tickets are taken at issue, so the read
  return is a plain FIFO.
- **Writes.** One B per AW, in AW order per id.
- **Scheduler.** BANK_PICK with:
  - `REC_LOCK`: a record streams one column per cycle to its end;
  - the MC-037 streak cap (`SCHED_FAIR_CFG`, reset on, 32);
  - `DIR_ADAPT`: the adaptive read/write switch, bounded by
    `SCHED_DIR_STARVE`;
  - the row-hit lookup lane, the row lane, and pumice's close-on-drain pair.

---

## 2. Mapping table

Each PARE-family block and the granite structure that does the same job.
"FIFO" is granite on 2026-12-14 (and again from 2026-12-18); "record" is
the record-store granite of 2026-12-15..18.

| PARE-family block | SMC | PARE | MS-PARE | granite, FIFO era | granite, record store |
|---|---|---|---|---|---|
| Request unit | 128 B line = 4 x 32 B atoms | same | same | **one DRAM burst** (8 B on the board; 16 B at BL8) after the AXI-plane splitter / chopper | **one page chunk of an AR / AW** (up to a page, 256 bursts at BL4) |
| Input queue | 32-deep FCFS | same | same | AXI intakes with meta FIFOs, then a one-entry admission hold per direction | record intakes plus the page split (`mc_rec_page_split`) |
| Transaction pool | 8 rd + 8 wr bank queues x 16 = 128 entries | unified rd + wr queues, 32 each | same as PARE | **unified** slot pool per direction (16), with a per-bank view: 16 pool-deep FIFOs of slot indices, filled at arrival | one record CAM per direction (16 records) |
| Where the pool lives | inside the TXS (Fig. 6) | inside the TXS: Fig. 8 draws the read/write queues, bank-ID CAMs and FR-FCFS in one "Transaction Scheduler" box | same as PARE | its own partition, the storage plane (`mc_bank_fifo_store`); the scheduler plane holds only the pick | storage plane (`mc_axi4_rec_plane`), as in the FIFO era |
| How "entries of bank b" is found | per-bank latch arrays (by construction) | search: bank-ID CAM over the unified queue | same | by construction: the bank's index FIFO, written at arrival | search: the record CAM |
| What the pool searches on | bank + row (per-bank CAM) | bank ID only | bank ID, plus a row compare for hits | nothing: arrival order per bank, and the bank is implied by the queue | bank + row + id (CAM), age matrix |
| Within-bank order | FR-FCFS (hit first, then age) with streak cap 8 | RR scan from a pointer (not age) | RR scan; hits may take the second bank-queue entry | **strict arrival order** | FR-FCFS (exact hit-first head), age, streak cap 32 |
| Age tracking | linked list per bank queue | none | none | linked list (10-24), then pool-age FIFOs (10-25); `HAS_AGE` 0 on the board | N x N age matrix per direction |
| Starvation control | row-hit streak counter (8) | none | "bounded-starvation control" | in-order per bank (no within-bank starvation), RR across pairs, direction batch cap | MC-037 streak cap, record-lock bounds, `DIR_ADAPT` starvation bound (proved: DA_STARVE) |
| Per-bank command view | 8 x 2-deep FCFS bank queues + FSM | same | same, with the miss-only-into-empty guard | head + second head record per (bank, direction): 16 x 2 registered records | exact head records per (bank, direction) |
| Row comparators | one per CAM entry per cycle | none | one "lightweight row comparator" | one per (direction, bank) head against the open-row image, plus one push-time tail compare per direction | one per record (the CAM), plus the head lookup lanes |
| Command arbitration across banks | FR-FCFS over 8 bank queues | same | same | BANK_PICK: RR rotor over 16 pairs, class alternation, direction register | BANK_PICK + record lock + lookup lanes |
| Issue width | one row + one column per cycle (two ports) | same | same | one command per cycle; from 11-12 a second row command beside a column (row lane) | same as FIFO era |
| Transaction retirement | after all 4 atoms are issued | same | same | per burst (one slot = one burst) | record steps in place, pops at its last burst |
| Read/write policy | write batching to a high-water mark (section II-B) | not described beyond unified queues | same | direction register, batch cap 255, `DIR_OWNS_ROWS`, `DIR_HOLD_IDLE` 8, optional read priority | `DIR_ADAPT` + `SCHED_DIR_STARVE`, batch cap 0 |
| Page policy | FSM with RDA / WRA states | same | same | runtime engine, modes 0..4; exact close-on-drain from the stored same-row bit | same engine; pumice's drain-close pair (`BANK_DRAIN_CLOSE_ARMED` + `PP_OPEN_DRAIN_ARM`) |
| Refresh | REFpb, RR over 8 banks | same | same | REFab, strict tREFI, drain-then-grant | same |
| Return path | serviced-transactions queue, FCFS by completion time | same | same | ticketed reorder ring in AR order (AXI same-id order) | FIFO in issue order + same-id issue gate |
| Ordering contract | none beyond L2 | same | same | AXI4: same-id R order, B in AW order | same |
| ECC | Hsiao SEC-DED at 32 B | same | same | none (RAS plane absent) | none |
| Clock / technology | 625 MHz, 3 nm | same | same | 75 MHz board point (closed 100 MHz in TASK-003), Artix-7 | 75 MHz, Artix-7 (WNS +0.022..+0.163 after ISSUE-018) |
| Area metric | 15,450 um^2 | 3,608 um^2 | 4,119 um^2 | 7,908 LUT / 5,715 FF (`granite_top_geared`) | 26,848 LUT / 9,167 FF |

---

## 3. Similarities

### 3.1 The same split: row-hit mining out, bank-level parallelism kept

PARE's core claim (sections II-B and V): a controller gets bandwidth from
two mechanisms that cost very different amounts.

1. Row-hit harvesting in the transaction scheduler: associative row compares,
   age tracking, deep queues.
2. Bank-level parallelism in the command scheduler: per-bank arbitration only.

PARE deletes the first and keeps the second.

The FIFO-era granite has exactly that shape, with one structural
difference in where the first stage sits (section 4.1):
- **Store.** `mc_bank_fifo_store` does no row search. A bank's entries
  leave in arrival order, so the store never asks which entry would hit.
  The store is its own logical partition (the storage plane); PARE folds
  its queue into the transaction scheduler.
- **Pick.** BANK_PICK interleaves banks: one bank's ACT or PRE runs while
  another bank's columns flow, under live JEDEC timers. That is PARE's
  command scheduler.

The MC-034 note states granite's position in PARE's terms. granite gives up:
- FR-FCFS among a bank's non-head entries;
- QoS;
- combining across a bank's queue.

### 3.2 Bank identity steers; the payload is looked up, not compared

- **PARE.** The unified queue's CAM "stores only the bank ID of each
  transaction, allowing the scheduler to determine whether an entry can
  advance ... without comparing every queued row address" (V-A).
- **granite.** The design goes one step further.
  - The bank is implied by which queue an entry is in. A queue entry is 4
    bits.
  - The head records carry no row and no column. The pick reads the payload
    by slot (`wr_sch_row_o` / `rd_sch_row_o`), one lookup per direction.
  - The header records why: materializing row + column in 32 records "was
    most of this module's LUTs on the board (3,894 at N = 8 with them)".

The motive is the same: storing and comparing row addresses is what costs
area.

### 3.3 A shallow per-bank view in front of the arbiter

- **PARE and SMC.** Each bank has a 2-deep command queue. The head is being
  serviced and the second entry is ready to go as soon as timing allows.
- **granite.** Each bank exposes a head record and a second-head record per
  direction.
  - The pop shadow fires the second record in the cycle after the head's
    column fired. That sustains one column per cycle on one bank, the same
    job as PARE's second queue entry.
  - With `HEAD2_EN` = 0 the pick idles a pair for the cycle after each column
    fire. The header calls that "a measured trade, not a recommendation".
- **Two entries in both, but neither is a choice in granite.** It is
  tempting to read granite's head / second head as a two-entry choice that
  PARE lacks, and to credit it with the benefit sorting still shows on
  granite. The RTL does not support that reading:
  - PARE's command scheduler also holds two entries per bank (Fig. 8), and
    only MS-PARE uses the second slot to choose anything (a hit may take it
    while a miss may not).
  - granite's BANK_PICK reads the second record only in the pop shadow,
    the cycle after the head's column fired. It never picks the second
    record over a head that is waiting. The second record is a throughput
    device (one column per cycle per bank), not a reordering window. Its
    stored `hit` bit feeds close-on-drain, not the pick.
  - Within one (direction, bank) granite therefore had no choice of entry at
    all. The only within-bank choice was read head against write head.
  - Where sorting shows its benefit (MC-045) is inside the bank: `HEAD_EXACT`
    makes any hit in the bank the head, and `REC_LOCK` streams a record to
    its end. MC-043 traced the FIFO-era loss to "6,500 single-column runs",
    which is the depth-of-search and granularity gap, not the two-entry
    window.
- **Difference in depth behind the view.** granite's two records are a
  window onto a pool-deep queue: every same-bank entry is behind them in
  order. PARE's two entries are all the bank holds; everything else waits in
  the unified queue, invisible to the command scheduler. Section 4.2 shows
  why that matters for the row-miss hazard.

### 3.4 One narrow row comparator instead of a CAM

| | MS-PARE | granite, FIFO era |
|---|---|---|
| what is compared | queued transactions against the open row | the incoming entry's row against the bank's tail row, at push |
| how many comparators | "a lightweight row comparator" | one per direction per cycle; the result rides the queue as a stored bit |
| what the result is for | admission: may a miss enter a non-empty bank queue? | close: is there a same-row entry behind this column? (exact close-on-drain, `AP_SIBLING_HOLD`) and the second record's `hit` |

Both designs found that one row compare per cycle, in the right place, buys
most of what a CAM would. They spend it on opposite ends of the row's life.
MS-PARE protects the **open** (do not commit a miss while a hit is coming).
granite protects the **close** (do not close while a same-row entry is
behind).

### 3.5 HOL blocking when per-bank queues are capped

- **PARE section IX.** An SMC with its 32-entry TXS split into 4-entry
  per-bank queues HOL-blocks: the fifth request to one bank cannot leave the
  input queue, and only a few banks have work. That is why PARE goes to a
  unified queue.
- **granite measured the same failure.** A per-(direction, bank) cap of 4 at
  the board geometry:
  - chopped one 8-beat AXI burst into 8 same-bank entries;
  - blocked the address channel halfway through every burst;
  - cost eight threads 23 % (429 against 557 MB/s);
  - deadlocked the mixed family.

  Source: 2026-10-23, report 5.10, quoted in the store header and in MC-034.
  The fix was to admit from the pool alone (`BANK_FIFO_DEPTH` 0, queues as
  deep as the pool).
- **The rule.** It is recorded in the handbook as
  `vault/handbook/design/per-bank-queues-admit-from-the-pool.md`.

PARE's unified queue and granite's pool-deep bank queues are two answers to
one rule: **admission must not be per bank.**

### 3.6 Row and column commands issued in the same cycle

- **SMC and PARE.** "Both a row and column command can be selected and issued
  to DRAM in the same cycle through separate issue ports" (IV-c).
- **granite.** It started single-issue. MC-013 measured the one command slot
  per cycle as its ceiling on the bank-parallel miss families: the plane
  fired in 97 % of cycles. The DUAL_ISSUE row lane (MC-014, `mc_row_lane`)
  adds a second winner, row commands only, fired beside a main-lane column
  to another bank.

This is the same feature, added for the same reason: the command scheduler
keeps BLP only if a row command does not cost a column slot.

### 3.7 A transaction that retires at its last column (the record store)

- **PARE.** A 128 B transaction "does not dequeue from the bank queues until
  all four 32 B atoms have been serviced" (IV-c). The command FSM issues
  those columns back to back after one ACT.
- **The record store.** It does the same at page-chunk scale. A record
  steps its column in place at each burst and pops at its last.
  - `REC_LOCK` makes the next search start at the record that keeps going,
    so one record issues one column per cycle to its end.
  - The lock ends at the record's last burst, the batch cap, an aged request,
    refresh, or the streak cap.
- **The FIFO-era store.** It had nothing like this. One slot was one burst,
  and the MC-043 diagnosis was that BANK_PICK handed out columns one at a
  time, alternating pairs (section 6.2).

### 3.8 Area went where the paper says it goes

PARE attributes 81.5 % of SMC's area to the TXS: deep bank queues,
associative compares, age tracking.

granite's measurements put area in the same place.

- **FIFO era (board, 10-29).** The 16 bank-queue FIFOs were 1,770 LUT /
  288 FF: 80 % of the store and 32 % of the core. Pool depth 8 against 16
  saved 931 LUT / 673 FF (13 % of the controller), and "the queue store is
  all of it" (`config/product_config.md`).
- **Record store.**

  | block | LUT |
  |---|---|
  | record plane (total) | 20,556 |
  | read CAM | 8,572 |
  | write CAM | 8,518 |
  | head records | 2,604 |
  | scheduler (2,648 before MC-045) | 5,076 |

  The CAMs alone are 64 % of the new controller. That is the same proportion
  the paper reports for SMC's TXS.

### 3.9 Identical request streams across every level of abstraction

- **PARE.** It replays one per-channel NVArchSim trace through:
  - the SystemC model;
  - the HLS RTL;
  - the gate-level netlist (for power).
  All comparisons run on identical streams (VII-C).
- **granite.** Its gates use one host program, byte-for-byte identical in
  cocotb simulation and on the board through the UART characterization
  harness (handbook: uart-harness, char-perf-at-component-speed). Every A/B
  is per cell on the same profiles:
  - MC-045: 285 sim cells and 289 board cells;
  - 0 mismatched transactions.

The discipline is the same, and it is why both projects can make per-cell
claims such as "worst -0.71 %" or "worst -0.87 %".

---

## 4. Differences

### 4.1 Stage 1: one unified queue in both, held in different places

Both designs hold waiting work in **one unified queue per direction**.
Fig. 8 draws PARE's as "Read/Write Queues" beside the bank-ID CAMs. granite's
is the 16-slot pool. Two things differ.

**Which partition owns the queue.** Fig. 8 puts the read/write queues, the
bank-ID CAMs and an FR-FCFS block inside one box labelled "Transaction
Scheduler": the queue is part of the scheduler. granite keeps the queue in its
own logical partition, the storage plane (`mc_bank_fifo_store`, later
`mc_axi4_rec_plane`). The scheduler plane (BANK_PICK, timers, page policy,
refresh, release) owns no transaction storage; it sees only the registered
head records at the plane seam. In granite, swapping the store does not touch
the scheduler, and MC-045 did exactly that: the store changed and BANK_PICK
stayed.

**How the per-bank view of the queue is formed.** Both need to know which
entries belong to bank b.

| design | per-bank view | how it is built | when an entry is tied to a bank |
|---|---|---|---|
| PARE | bank-ID CAM over the unified queue, then 8 x 2-deep bank queues in the command scheduler | search: a RR scan from a pointer over the validity bitmap picks an entry whose bank queue has room | late: an entry stays unsorted until the scan moves it |
| granite, FIFO era | one FIFO of slot indices per (direction, bank) over the unified pool | construction: the slot index is pushed onto its bank's FIFO at arrival | early: the cycle after admission; the payload stays in the pool |

granite's per-bank FIFOs are an index over the unified queue, not separate
queues: they hold 4-bit slot numbers, and the payload never moves. So
granite is "a unified queue, viewed per bank". The bank-ID CAM in PARE and
the index FIFOs in granite answer the same question, one by search and one
by construction.

**What remains different is the decision point.** PARE's stage 1 makes a
decision every cycle: which waiting entry enters a bank queue next. That
decision is where MS-PARE puts its guard (a miss may enter only an empty bank
queue). granite fixes each bank's order at arrival, so nothing between the
pool and the pick can be decided: the head of the index FIFO is the bank's
head record. In effect granite folds PARE's 2-deep bank queue into the
head / second-head window on the index FIFO, and has no stage at which an
MS-PARE-style guard could act.

Consequences:

- **Within-bank order.**
  - PARE's scan is RR from a pointer, not age-ordered. Entries of one bank
    can enter its command queue out of arrival order.
  - granite's per-bank order is strictly arrival order.
  - Neither looks for hits inside the bank (MS-PARE does, at one entry of
    depth).
- **Visibility.**
  - granite's scheduler can see, through the stored bits, whether more
    same-row work is queued behind the head. That is what makes its
    close-on-drain exact.
  - PARE's command scheduler sees two entries per bank and nothing else.
- **Storage shape.**
  - PARE: two flat queues of 32.
  - granite: sixteen logical queues sharing a 16-slot pool.
  - On an FPGA the sixteen FIFO controllers were the cost (section 3.8). The
    2026-11-05 review proposed one RAM64M region per direction behind
    3-entry head shift registers (an estimated ~1,300 LUT saving). That
    shape is closer to PARE's flat queue.

### 4.2 The row-miss hazard: same hazard, different exposure

PARE's remaining loss is premature row-miss commitment. A same-bank miss
takes the bank's second command-queue entry while a hit to the open row is
still upstream. The activation ends early, and the hit pays an extra ACT.

The FIFO-era granite has this hazard in a stronger form:
- A hit queued behind a miss in the same bank can never overtake it, because
  the bank queue is in arrival order.
- The same is true for a hit two or ten entries back.
- MS-PARE's guard has no granite counterpart. granite's queue is unified
  too, but its per-bank order is fixed at arrival, so there is no admission
  step between the pool and the bank's head where the guard could act
  (section 4.1).

**What granite does have.** Because the bank queue holds every entry of
that bank, granite never closes a row while a same-row entry is **next**.
- The stored same-row bit stops the auto-precharge.
- The hybrid page mode (4) auto-precharges only on a **known** conflict: a
  different-row entry already queued behind the column.

So granite manages the close well and the reordering not at all. MS-PARE
reorders at one entry of depth, and closes through the FSM's RDA / WRA
states.

**The record store's answer.** It is not MS-PARE's guard; it is SMC's search.
- `HEAD_EXACT` makes a bank's head a hit whenever any record in that bank is
  a hit.
- FR-FCFS with an age matrix and a streak cap sits behind it.

### 4.3 Request granularity

PARE names three sources of its savings (section I): **large-access-granularity
requests, shallow queues, and simpler scheduling logic.** granite's FIFO era
had the second and third but **not the first**:

- **AXI plane.** The splitter and burst chopper (`mc_wr_splitter`,
  `mc_axi_burst_chopper`) cut every AXI burst into one entry per DRAM burst.
  On the board that is 8 B (BL4 x16, one 64-bit DFI word per controller
  cycle).
- **Window.** A 16-slot pool therefore holds 128 B of work per direction,
  about two AXI bursts. PARE's 32-entry queue holds 4 KB.
- **Pick granularity.** Each entry is a separate pick. BANK_PICK's
  rotor search starts past the pair that just fired. A stream of same-row
  bursts in one bank was therefore served interleaved with other pairs, one
  column at a time.

The record store fixed granularity first:
- one record per page chunk;
- 16 records per direction, against "about 2" whole ARs / AWs before
  (`mc_record_store.md` section 0);
- `REC_LOCK` streams a record to its end.

In PARE's terms, MC-043 gave granite PARE's 128 B transaction scaled up to a
page, together with the CAM. Section 6.2 separates the two effects as far as
the data allows.

**Bytes per burst: DDR2 and DDR3 against PARE's atom.** One column command
moves very different amounts of data in the two projects. PARE's
evaluation channel moves a 32 B "atom" per column command, and a 128 B
transaction is four atoms (section VII-A, Table II). A DDR2 or DDR3 burst
moves the bus width times the burst length:

| configuration | bytes per column command | commands per 128 B | row (page) | commands per row |
|---|---|---|---|---|
| PARE F-3DMem channel | **32 B** (atom) | 4 | 512 B | 16 |
| DDR2 x16, BL4: **granite board** (Nexys A7) | **8 B** | 16 | 2 KB | 256 |
| DDR2 x16, BL8 | 16 B | 8 | 2 KB | 128 |
| DDR3 x16, BL8 (BC4: 8 B) | 16 B | 8 | 2 KB | 128 |
| DDR3 x32 (two x16 parts), BL8: **gabbro board** (Genesys2) | **32 B** | 4 | 4 KB | 128 |

What this means for the comparison:
- **Command count.** The FIFO-era granite entry was a quarter of a PARE
  atom. To move one 128 B PARE transaction it made 16 entries, 16 picks
  and 16 column commands. "One entry, one pick" therefore meant 16 times
  the per-byte pick and command overhead of PARE's non-sorting design.
- **Locality.** A 128 B transaction is a quarter of PARE's 512 B row. It
  is 1/16 of granite's 2 KB page and 1/32 of gabbro's 4 KB page. The DRAM
  pages are four to eight times PARE's row, so the same request stream
  leaves much more of each opened row unused unless something groups it.
- **gabbro matches PARE's atom.** gabbro's DDR3 board point moves PARE's
  32 B per column command, with one burst per 100 MHz controller cycle.
  It is the closest board point to PARE's channel in data per command.

**PARE's equation (2) on the two boards.** PARE defines
BpA_min(b) = (tRC / tCCD) x atom / b: the bytes each activate must supply
so that b banks keep the bus busy over one row cycle. tFAW adds a second
floor: at most four activates per tFAW window.

| | PARE F-3DMem | granite DDR2 board | gabbro DDR3 board |
|---|---|---|---|
| clock, rate | 625 MHz controller | CK 150 MHz (DDR2-300), controller 75 MHz | CK 400 MHz (DDR3-800), controller 100 MHz |
| tCCD = one burst on the bus | 1.6 ns | 2 CK = 13.3 ns | 4 CK = 10 ns |
| tRC | 45 ns | 60 ns (MT47H64M16) | 60 ns (`T_RC` 6 as built) |
| bursts per tRC | 28 | 4.5 | 6 |
| BpA_min(1) / (2) / (8) | 900 / 450 / 113 B | 36 / 18 / 4.5 B | 192 / 96 / 24 B |
| tFAW floor per activate | 16 ns / 4 -> 2.5 atoms = 80 B | 45 ns / 4 -> 0.84 bursts: none | 50 ns / 4 -> 1.25 bursts = 40 B |
| command-bus slots per burst | separate row and column paths, one of each per cycle | 2 (shared bus, 2 CK) | 4 (shared bus, 4 CK) |

- **PARE needs about 113 B per activate** across 8 banks. Its natural
  128 B transaction already gives that, which is why MS-PARE gives up so
  little performance.
- **granite's DDR2 board needs under one 8 B burst per activate** for the
  row cycle, and tFAW does not bind. The limit is elsewhere. A closed-row
  access needs at least ACT plus a column command with auto-precharge.
  That fills both command slots a BL4 burst provides, and an explicit PRE,
  a refresh or a read/write turnaround overflows them. Section 4.9 reaches
  the same conclusion from the cycle counts.
- **gabbro's DDR3 board sits in between.** With four or more busy banks
  the row cycle needs at most 48 B per activate, and tFAW needs 40 B. One
  32 B burst per activate falls just short, and two clear both. BL8's four
  command slots per burst also leave room for ACT, PRE and the column
  command together.
- **At rated speed the DDR2 part moves toward PARE but does not reach it.**
  At DDR2-800 (tCK 2.5 ns, BL4 = 5 ns) the part needs 12 B per activate
  across 8 banks and 18 B for tFAW, two to three bursts.
  - The gap to PARE comes from the ratio of row time to burst time: 28
    bursts per tRC in PARE, 4.5 to 12 on DDR2.
  - Burst size alone does not explain it.

**Is it relevant? Yes, for the reason the two projects disagree.**
- PARE's case against sorting assumes each column command moves enough
  data that per-command overhead is minor. On its channel only tRC is
  left to hide, and bank parallelism hides it.
- On granite's DDR2 board each command moves 8 B and gets two command
  slots. Overhead is paid per burst, not per byte. Grouping a host burst's
  columns into one record and streaming them under `REC_LOCK` cuts that
  overhead whether or not any extra row hit is found.
- This supports section 7's reading of the +40.5 %: granularity explains
  more of it than row-hit search does.
- The fairest board test of PARE's claim would be at gabbro's 32 B burst.
  When this was written the FIFO store was retired on granite (section
  1.2); since the 2026-12-18 revert it is granite's store again, and the
  gabbro A/B would still need a record-store gabbro build; gabbro stays on
  the FIFO store (ruled 2026-12-20, MC-046 not taken).

### 4.4 Host interface and ordering

| concern | PARE family | granite |
|---|---|---|
| Host protocol | L2 request interface (address + type), single requestor per channel | AXI4 slave with IDs, narrow bursts, write strobes |
| Read return order | serviced-transactions queue, FCFS by completion cycle | AXI same-id order. FIFO era: tickets at AR allocation plus a reorder ring (`mc_rd_return_ring`, RET_BYPASS / RET_FALLTHRU). Record: a same-id issue gate plus a plain return FIFO |
| Write response | not modeled beyond L2 | one B per AW, AW order per id (BUG-001 fixed 11-07; record: a k-count when the page split cuts an AW into k records) |
| Write data | arrives with the request (L2 line) | AW and W are separate channels. A write is not schedulable until its beats arrive. Fill-order FIFO plus write-data BRAM, 2-deep prefetch skid, drain queue in commit order |
| Combining | none | FIFO era: optional store combiner (`STORE_MERGE_EN`, same id only, by the Micro Architect's never-across-ids rule), off on the SKU. Record: not carried over |
| Narrow transfers | n/a (full lines) | `mc_axi4_narrow_pack` (FIFO era, `NARROW_EN`); zero-strobe padding to a full DRAM burst |

Much of granite's non-scheduler area pays for AXI semantics that a GPU L2
interface does not need. That should be kept in mind when comparing absolute
size (section 5).

### 4.5 Read/write direction handling

- **SMC.** Batches writes and drains them at a high-water mark to amortize
  tWTR (section II-B). The paper says little more about direction policy;
  PARE and MS-PARE keep separate read and write unified queues.
- **granite, FIFO era (granite again since 2026-12-18).**
  - A direction register: columns stay in one direction until it runs dry
    or the batch cap (255, measured 10-30) is reached.
  - `DIR_OWNS_ROWS`: the direction holding the bus may close the other
    direction's row.
  - `DIR_HOLD_IDLE` 8: the bus stays with a direction that still has a
    queued head.
  - An optional read-priority register (MC-024, `SCHED_DIR_RP` with
    wr_starve / wr_burst watermarks, runtime, reset off; since
    2026-12-20 the characterization host sets it per cell from
    `cell_tuning.py`).
- **Record store (granite 12-15..18; pumice).**
  - `DIR_ADAPT` switches direction adaptively, bounded by
    `SCHED_DIR_STARVE`.
  - The batch cap is 0. Under the adaptive switch, caps of 255 / 64 / 16 cut
    long read holds and cost multigen / concurrent col_major_bl8 3.7..28 %
    (MC-045).
  - The starvation bound is proved (DA_STARVE, BMC depth 40, mutant-checked).
  - ISSUE-018 fixed a one-cycle flip-back; the windows mixed_bl8 union rose
    +62..65 %.

granite spends more design effort on read/write turnaround than the paper
describes for any of its three controllers. DDR2's tWTR and read-to-write
gaps are large relative to an 8 B burst, so the bus turn matters more there.

### 4.6 Page policy

- **PARE family.** The bank FSM (Fig. 7) has RD / RDA and WR / WRA states.
  The paper does not say how the AP decision is made.
- **granite.** The runtime engine `mc_page_policy` (CSR-selected, one
  bitstream) has these modes:

  | mode | name | behavior |
  |---|---|---|
  | 1 | static open | never auto-precharge |
  | 2 | static close | always auto-precharge |
  | 3 | fixed open | rows close on an idle timeout |
  | 4 | hybrid | AP on a known conflict; AP on drain where the bank's history arms it; idle timeout otherwise |
  | 0 | build default | in the record build, the predictor's drain arm also runs here (`PP_OPEN_DRAIN_ARM`) |

  The engine also has page-hit / miss / empty telemetry. granite's whole
  "close" side (exact close-on-drain, `AP_SIBLING_HOLD`,
  `DRAIN_CLOSE_ARMED`) has no counterpart in the paper. It is where
  granite's stored same-row bit earns its keep.

### 4.7 Refresh

| design | refresh |
|---|---|
| PARE family | REFpb, RR over 8 banks every tREFIpb; the other banks keep working |
| granite | REFab only (`HAS_REFPB` 0), strict tREFI (`HAS_POSTPONE` 0, `HAS_PULLIN` 0); the scheduler drains open rows with PREs, then all banks refresh; MC-025 `REF_ALIGN` makes board runs repeatable to the cycle |
| pumice (research sibling) | keeps postpone / pull-in / REFpb |

DDR2 has no per-bank refresh, and LPDDR2 does. granite's REFab-only choice
is a SKU reduction. It is not a statement about the paper's approach.

### 4.8 Pick pipeline and the per-bank FSM

- **PARE.** One FSM per bank queue (ACT, then column, then PRE), plus an
  FR-FCFS select across the banks each cycle, with timing registers computing
  the earliest legal next command.
- **granite.** No per-bank FSM. BANK_PICK's three registered stages
  (decode, arbiter, fire) are fed only by flops:
  - lookahead timers (LA = 2) let a request reach the fire stage exactly as
    its timer opens;
  - the fire stage holds a winner that is waiting on a timer;
  - the pop shadow and next-op hint put dependent hops (ACT to COL, PRE to
    ACT) on the JEDEC floor.

  The bank's state lives in `mc_bank_timers` and the open-row image. Most of
  that structure exists to close timing on an FPGA at 75 to 100 MHz with
  every input registered. The paper's HLS flow meets 625 MHz on 3 nm with
  Catapult doing the pipelining.

### 4.9 Clock, technology, and the regime the scheduler lives in

| | PARE evaluation point | granite board point |
|---|---|---|
| controller clock | 625 MHz | 75 MHz (100 MHz closed in TASK-003; pumice estimated ~500 MHz in ASAP7) |
| data per controller cycle | one 32 B atom | one 64-bit DFI word = one 8 B BL4 burst |
| burst per column command | 32 B | 8 B (BL4) / 16 B (BL8) |
| row size | 512 B | 2 KB page (x16, `COL_WIDTH` 10) |
| tRC in controller cycles | 45 ns / 1.6 ns ~ 28 | 60 ns / 13.3 ns ~ 4.5 (MT47H64M16 tRC 60 ns, `pumice_device.py`) |
| channels | many (256 per stack) | one |
| what limits bandwidth | tRC across banks (BpA x BLP) | command slots, turnarounds, and window depth |

PARE's equation (2) is BpA_min(b) = (tRC / tCCD) x atom / b. At granite's
board point tCCD is one controller cycle and an atom is 8 B, so:
- BpA_min(1) ~ 4.5 x 8 B = 36 B;
- BpA_min(2) ~ 18 B.

Section 4.3 sets these figures beside PARE's and gabbro's DDR3 board.

**By PARE's own criterion, granite's DRAM is almost never tRC-bound.** The
scarce resources are different:
- command slots: ACT + PRE + COL per 8 B burst on a close-page or
  bank-interleaved stream (hence the row lane);
- turnaround cycles between reads and writes;
- the scheduler's window over the host's AXI stream.

Section 7 builds on this.

### 4.10 Reliability, energy, and flow

- **ECC.** PARE carries a Hsiao SEC-DED codec in all three controllers.
  granite's RAS plane is absent by SKU choice: no transform pair, no scrub,
  reserved CSR decode only.
- **Metric.** PARE reports energy per bit from gate-level power. granite has
  no energy number; its cost metrics are LUT / FF / slices and WNS under a
  0.2 ns uncertainty budget. The paper's headline (-55 % energy) has no
  granite counterpart at all.
- **Flow.**
  - PARE: SystemC / MatchLib, then Catapult HLS, then VCS, then Fusion
    Compiler, then PrimePower.
  - granite: hand-written SystemVerilog, cocotb, formal (SymbiYosys,
    mutant-checked, e.g. DA_STARVE, the DUAL_ISSUE = 0 equivalence proof),
    Vivado, and the board.
- **Configurability.** granite exposes many knobs as runtime CSRs: page
  mode, direction mode, the read-priority watermarks (the record-store
  build also had starvation bounds and a fairness cap; granite dropped
  those CSRs with the 2026-12-18 revert), and every JEDEC
  timing unless `FIXED_TIMINGS`. The paper's knobs (queue depth, banks,
  timings) are build-time configuration headers.

---

## 5. Absolute size: what is and is not comparable

granite's number covers more than PARE's. It includes the AXI4 intakes, the
write-data BRAM and fill logic, the read-return reorder structure, the
init / training planes, the DFI plane, the CSR block and the page-policy
engine. PARE's 3,608 um^2 covers input queue, TXS, command scheduler,
serviced queue and ECC, without a host-protocol layer or PHY interface.

Comparing **ratios inside each project** is sound:

| comparison | ratio |
|---|---|
| PARE: SMC / PARE | 4.28x area |
| PARE: SMC / MS-PARE | 3.75x area |
| granite: record / FIFO store, `granite_top_geared` LUT | 26,848 / 7,908 = **3.40x** |
| granite: record / FIFO store, FF | 9,167 / 5,715 = 1.60x |
| granite: record / FIFO store, whole board design LUT | 59,340 / 40,186 = 1.48x |
| granite: FIFO store at pool 8 / 16 | 6,275 / 7,206 LUT (-13 %) |
| pumice (FR-FCFS pool, SMC-like) / granite FIFO (MC-034, 11-05 harness) | pumice ~10k LUT larger |

Comparing a um^2 figure with a LUT figure is not meaningful. The table does
not attempt it. Section 5.1 puts granite and pumice on an ASIC footing.

### 5.1 ASAP7 area, with memories priced as SRAM macros (2026-12-16)

Three builds, all `*_top_geared` at the Nexys A7 board geometry
(`HOST_AXI_DATA_WIDTH` 64, `ROW_WIDTH` 13, `COL_WIDTH` 10, `DFI_RATE` 2,
`DRAM_BEAT_WIDTH` 64, `DRAM_BL` 4, `NUM_ENTRIES` 16, `RD_RET_DEPTH` 64,
`HAS_LPDDR2` 0, `DFI_CDC_EN` 0; every other parameter at its SKU default):

| build | source | store | pick |
|---|---|---|---|
| granite FIFO | `66d7a47f4` (`cb00390d1^`, the last FIFO-store commit) | `mc_bank_fifo_store` | BANK_PICK |
| granite record | working tree at `4f6b67762` | `mc_axi4_rec_plane` | BANK_PICK + `REC_LOCK` |
| pumice | working tree at `4f6b67762` | `mc_axi4_rec_plane` | BANK_PICK (`SCHED_CORE` 1, the default) |

The working tree carried uncommitted ISSUE-020 / BUG-011 edits to
`mc_cmd_arb_bank.sv` (a direction-turn flag and a reset-free slot register).
They are a few flops inside the pick and do not move the comparison.

**Flow.**
- yosys 0.62 with the yosys-slang frontend, the method in
  `vault/handbook/asic/rtl-to-asap7-oss-flow.md`.
- Merged ASAP7 RVT TT library, the handbook's `dont_use` list, abc mapped
  against a 1 ns target.
- The design is flattened except for the planes and their main
  sub-blocks, which are kept so that area can be reported per block.
- The figure is **cell area only**: no placement, utilization, routing,
  clock tree or power. Resets are mapped as synchronous (`async2sync`).

**Memory pricing.**
- The memory inventory comes from yosys before mapping.
- A memory becomes an SRAM macro when it has one read port and one write
  port, holds at least 1 kbit, and its read is registered.
- Everything else stays as flops plus read muxes.
- Macro area comes from a fit to the nine `fakeram7_*` LEF sizes that ORFS
  ships for ASAP7:
  area = 0.02242 x bits + 0.7612 x depth + 5.0516 x width - 166 um^2,
  floored at 61.7 um^2 (the 64x21 macro).
- The fit is within 7 % on the large macros and within 27 % on the small
  ones, except the 64x21 macro, which it underestimates by 69 %.
- Small macros are periphery-dominated: a 32x144 macro is priced at
  689 um^2, against about 0.29 um^2 per flop bit before its read mux.

Three columns per build:
- **all-flop**: every memory as flops;
- **SRAM**: registered-read memories as macros, the primary figure;
- **SRAM+**: also prices the large asynchronous-read arrays as macros.
  That would need a registered read in the RTL, so it is a what-if.

**Totals (um^2; flops in brackets).**

| | granite FIFO | granite record | pumice |
|---|---|---|---|
| all-flop, whole top | 40,055 (46,149) | 46,755 (49,014) | 62,542 (69,868) |
| all-flop, core (without width converters) | 29,246 | 35,928 | 51,842 |
| **SRAM, whole top** | **26,409** (25,413) | **32,716** (27,363) | **48,520** (48,217) |
| **SRAM, core** | **15,600** | **21,873** | **37,819** |
| of which SRAM macros | 1,542 (2 macros) | 1,658 (2) | 1,658 (2) |
| SRAM+, core | 13,676 | 20,867 | 22,974 |
| of which SRAM macros | 2,235 (4) | 2,289 (3) | 3,481 (5) |

The SRAM macros in the primary column:
- **granite FIFO:** read-return ring 128x128 and write data 32x128.
- **granite record and pumice:** read-return data 128x131 and write-CAM
  data 32x144.

**Per block, SRAM column (um^2; flops in brackets).**

| block | granite FIFO | granite record | pumice |
|---|---|---|---|
| AXI width converters | 10,810 (9,983) | 10,843 (9,983) | 10,701 (9,843) |
| CSR block | 824 (826) | 869 (873) | 1,092 (943) |
| intakes (AR / AW / W) | 2,008 (2,452) | 1,576 (1,560) | 1,584 (1,560) |
| read return (ring / FIFO) | 2,229 (1,353) | 1,947 (1,290) | 1,947 (1,290) |
| store: slot pool + write data / read CAM | 4,768 (4,838) | 1,982 (1,845) | 1,977 (1,845) |
| store: write CAM + write data | -- | 3,951 (3,157) | 3,990 (3,157) |
| head records (read + write) | -- | 4,879 (1,968) | 4,892 (1,968) |
| plane glue | 239 (176) | 229 (237) | 229 (237) |
| BANK_PICK + row lane | 768 (233) | 1,019 (455) | 1,370 (679) |
| bank + global timers | 821 (633) | 822 (633) | 1,028 (767) |
| page policy + refresh | 361 (375) | 358 (378) | 925 (904) |
| command release FIFO | 1,017 (1,083) | 1,017 (1,083) | 1,016 (1,083) |
| scheduler-plane glue | 8 (10) | 669 (450) | 669 (450) |
| DFI plane + CDC FIFOs | 2,436 (3,388) | 2,435 (3,388) | 16,979 (23,428) |
| init / training / core glue | 110 (63) | 111 (63) | 121 (63) |

**What the numbers say.**

1. **Record store over FIFO store, ASIC: 1.40x the core (1.53x in SRAM+),
   against 3.40x LUT on the FPGA.**
   - The scheduling machinery is the store, the head records, the pick
     and the scheduler-plane glue: 5,544 um^2 in the FIFO build and
     12,500 um^2 in the record build. That is **2.25x**, the closest
     analogue of PARE's SMC / PARE 4.28x and SMC / MS-PARE 3.75x.
   - The ratio shrinks on silicon because the storage the two builds share
     is expensive in flops and cheap in LUTRAM and BRAM: intakes, read
     return, command release, CSR, DFI. The FPGA LUT count is dominated by
     search logic.
2. **The head records, not the CAMs, are the record store's largest
   block.**
   - The two `mc_bank_head_records` instances (`HEAD_EXACT`: any hit in a
     bank becomes the bank's head) take 4,879 um^2 on 1,968 flops, about
     25k cells each.
   - The two CAMs together take 5,933 um^2, and 689 um^2 of that is the
     write-data macro.
   - The exact per-bank head search is therefore the part to target for
     area, before the CAM.
3. **pumice and granite differ mainly in the DFI CDC FIFOs, not the
   scheduler.**
   - pumice's DFI plane builds 128-deep read and 32-deep write and command
     FIFOs as asynchronous-read arrays. granite's are 4, 16 and 4 deep.
   - That costs 14,544 um^2 and about 20k flops. It is the whole of the
     1.73x gap in the SRAM column.
   - With those arrays priced as SRAM (SRAM+), pumice is 1.10x granite
     record.
   - The rest of pumice's extra area is about 1,350 um^2 of runtime mode
     logic in the pick, timers, page policy, refresh and CSR (the
     selectable scheduling, paging and refresh axes).
   - These builds have `DFI_CDC_EN` 0, so those depths buy nothing.
     Section 5.2 traces the sizing to the RTL.
4. **The AXI width converters are the same in all three builds and as
   large as a whole core.**
   - 10.8k um^2 and about 10k flops, the board's 64-bit host side geared
     to the 128-bit controller.
   - That is outside this comparison. Section 5.2 finds the cause: the
     read-side converter keeps a reassembly record for each of 256 AXI IDs.
5. **Against PARE's absolute numbers, order of magnitude only.**
   - ASAP7 is a predictive 7 nm library, and PARE's 3 nm figure includes
     ECC that granite lacks.
   - Logic density from 7 nm to 3 nm is commonly put at about 2.5-3x. On
     that basis PARE's 3,608 um^2 is roughly 9-11k um^2 of ASAP7-class
     area, and SMC's 15,450 um^2 is roughly 39-46k.
   - granite record's scheduling machinery, 12.5k um^2 for 16 + 16 records,
     lands at PARE's size, not SMC's. SMC's 128-entry bank-aligned
     queues are what make it large.

**Frontend notes.** Three constructs needed handling before yosys-slang
would elaborate. The repo RTL is unchanged; the run used scratch copies.
- `pumice_top.sv:331` reads `w_memtype` before its declaration at line 359.
  Run with `--allow-use-before-declare`; Verilator and Vivado accept it.
- `mc_cmd_arb_bank.sv:826`, the `g_no_zq` branch: an `ALWAYS_FF_RST`
  with a reset arm and no else arm. yosys-slang requires the if / else
  form; the scratch copy adds an explicit hold.
- `mc_bank_head_records.sv:380`: a loop beyond slang's default unroll
  limit of 4,000. The limit was raised.

The scripts and logs are in the session scratchpad. They are not in the
repo.

### 5.2 Full-hierarchy ASAP7 run: granite and pumice block by block (2026-12-17)

Section 5.1 keeps only the planes and their main sub-blocks as separate
blocks. This run keeps **every module instance**, so each block in granite
and pumice gets its own area.

- **Builds:** `granite_top_geared` and `pumice_top_geared` from the
  working tree at `d48540ba9`. The tree then carried the ISSUE-020 /
  BUG-011 edits to `mc_cmd_arb_bank.sv`, since committed as `bf0cfbf27`.
- **Settings:** the same geometry, flow and SRAM pricing as the SRAM column
  of section 5.1.
- **Cost of the extra boundaries:** keeping every module separate stops
  optimization across them. Standard-cell area rises 2.5 % for granite
  (31,841 against 31,058 um^2) and 1.3 % for pumice (47,468 against
  46,861). The per-block conclusions are not affected.
- **Output:** each run gives a 113- or 114-row instance tree. The trees are
  in the session scratchpad and are not in the repo. The tables below are
  condensed from them.

**By plane (um^2, standard cells plus SRAM macros; flops in brackets).**

| block | granite | pumice | pumice - granite |
|---|---|---|---|
| **whole top** | **33,499** (28,025) | **49,126** (48,800) | **+15,627** |
| read width converter `axi4_dwidth_converter_rd` | 9,970 (9,050) | 9,809 (8,973) | -161 |
| write width converter `axi4_dwidth_converter_wr` | 888 (933) | 817 (870) | -71 |
| CSR block | 869 (873) | 1,093 (943) | +224 |
| record plane `mc_axi4_rec_plane` | 14,956 (10,285) | 14,884 (10,187) | -72 |
| scheduler plane `mc_scheduler_plane` | 3,950 (3,006) | 5,072 (3,893) | +1,122 |
| DFI plane `mc_dfi_2p1_plane` | 2,540 (3,416) | 17,124 (23,472) | **+14,584** |
| init plane | 104 (68) | 105 (68) | 0 |
| training plane | 199 (394) | 199 (394) | 0 |

**Inside the record plane.** The record plane is the same RTL in both
designs, and it gives the same area in both, within 0.5 %.

| instance | module | granite | pumice |
|---|---|---|---|
| `u_wr_cam` (of which the write-data macro) | `mc_rec_wr_cam` | 3,967 (689) | 3,974 (689) |
| `u_rd_heads` | `mc_bank_head_records` | 2,448 | 2,454 |
| `u_wr_heads` | `mc_bank_head_records` | 2,437 | 2,437 |
| `u_rd_cam` | `mc_rec_rd_cam` | 1,968 | 1,971 |
| `u_rd_ret` (of which the 128x131 data macro) | `mc_rec_rd_return` | 1,965 (969) | 1,965 (969) |
| `u_wr_intake` | `mc_rec_wr_intake` | 1,014 | 964 |
| `u_rd_intake` | `mc_rec_rd_intake` | 925 | 885 |
| plane glue | -- | 233 | 233 |

**Inside the scheduler plane.**

| instance | module | granite | pumice |
|---|---|---|---|
| `u_bank_pick` (incl. `u_row_lane`, 54) | `mc_cmd_arb_bank` | 1,020 (455) | 1,370 (679) |
| `u_cmd_release` (of which `u_cmd_fifo`) | `mc_cmd_release` | 1,062 (636) | 1,062 (636) |
| `u_bank_timers` (8 x `mc_bank_timer`) | `mc_bank_timers` | 735 (8 x 69) | 937 (8 x 103) |
| `u_page_policy` | `mc_page_policy` | 292 (305) | 827 (802) |
| `u_global_timers` | `mc_global_timers` | 108 | 108 |
| `u_refresh` | `mc_xddr2_refresh_ctrl` | 65 | 100 |
| plane glue | -- | 669 | 668 |

**Inside the DFI plane's clock-crossing block `mc_dfi_cdc`.**

| FIFO | granite | pumice |
|---|---|---|
| read data `u_rd_fifo` | 380 (534) | **12,191 (16,788)** |
| write data `u_wd_fifo` | 1,694 (2,334) | 3,374 (4,656) |
| command `u_cmd_fifo` | 158 (218) | 1,233 (1,680) |
| write token `u_wtok_fifo` | 32 | 50 |
| whole `u_cdc` | 2,277 (3,118) | 16,862 (23,174) |

**What the full run adds to section 5.1.**

1. **The DFI read FIFO is a quarter of pumice.**
   - pumice sizes the read CDC FIFO as `RD_RET_DEPTH x BURST_WORDS`, which
     is 128 entries here (`pumice_core.sv:1354`). That one FIFO is
     12,191 um^2, 24.8 % of the design, and 16,788 flops.
   - pumice's write-data FIFO is fixed at 32 entries and its command FIFO
     at `DFI_CMD_FIFO_DEPTH` 32. They add 4,607 um^2 between them.
   - granite applies the same depths only when the crossing is present.
     With `DFI_CDC_EN` 0, `DFI_WD_FIFO_EFF` and `DFI_CMD_FIFO_EFF` take
     the depth as given (`granite_core.sv:1006-1017`). The 2026-11-06
     measurement found 16 cycle-identical to 32 on the same clock.
   - pumice has no such rule, so its same-clock build pays the full
     crossing depth. Of the 15,627 um^2 between the two designs, 14,584 is
     this plane.
   - Porting granite's same-clock rule would remove most of the gap.
     Pricing the 128-deep FIFO as SRAM would also help, but it needs a
     registered read (section 5.1, SRAM+).
2. **The scheduling machinery is the same RTL and costs the same.**
   - The two CAMs and the two head-record blocks come to 10,820 um^2 in
     granite and 10,836 in pumice.
   - The head records (4,885 against 4,891) are still the largest single
     cost, as section 5.1 found.
   - pumice's scheduler plane is 1,122 um^2 larger, all of it
     runtime-selectable mode logic:
     - BANK_PICK, +350;
     - page policy, +535;
     - bank timers, +202 (34 um^2 per bank);
     - refresh, +35.
   - With the CSR block's +224, that is about 1,350 um^2 for pumice's
     three runtime axes: scheduling, paging and refresh.
3. **The read width converter's area is a per-ID table.**
   - `axi4_dwidth_converter_rd` is 9,970 um^2, 29.8 % of granite, and
     9,014 um^2 of that is its own logic. Its three skid buffers are
     955 um^2.
   - The own logic holds about 8.1k flops. Most of them are the per-ID
     reassembly records `rasm_rec_*[NUM_IDS]` (lines 227-254), with
     `NUM_IDS = 1 << AXI_ID_WIDTH`, which is 256 at the board's
     `AXI_ID_WIDTH` 8.
   - Each record carries valid, final, beat count, narrow length, lane,
     mode, mask, size and burst: about 28 bits in the upsize
     configuration, or about 7.2k flops in all.
   - The write converter, which has no per-ID table, is 888 um^2.
   - On an ASIC this block is priced by the ID width, not by the
     controller. One record per ID is enough because a master's AR issue
     for an ID waits while its previous burst is outstanding (the RTL's
     own comment). A table sized to the IDs actually outstanding, or a
     narrower `AXI_ID_WIDTH` at the converter, would shrink it. That
     belongs to `utility-ip/converters`, not to this comparison.
4. **What is left of the PARE comparison.**
   - The like-for-like controller figure is the record plane plus the
     scheduler plane:
     - granite: 18,906 um^2 (14,956 + 3,950);
     - pumice: 19,956 um^2 (14,884 + 5,072).
   - Of granite's 18,906, the scheduling machinery is 12,500 um^2 (section
     5.1). The rest is host protocol and data movement that PARE's
     3,608 um^2 does not include (section 5).
   - The width converters, the CSR block, the DFI plane and the training
     plane have no PARE counterpart. Neither does pumice's oversized CDC.
   - This run does not separate CAM cost from depth cost. That needs the
     same builds at several values of `NUM_ENTRIES` (section 9).
---

## 6. The record store: granite crossed back to the SMC side

### 6.1 Measured result (MC-045, MC-049, ISSUE-018)

**Sim** (char perf suite at component speed, board elaboration, 285 cells,
deterministic):
- union geomean **1.405** over the FIFO store;
- worst -0.87 % (open_page col_major_interleaved_bl16);
- 166 cells within 1 %, 119 above +1 %, 0 mismatches.

Per profile:

| profile | worst | geomean |
|---|---|---|
| every | -0.87 % | 1.589 |
| half_burst | -0.36 % | 1.548 |
| windows | -0.28 % | 1.500 |
| half_threads | -0.36 % | 1.408 |
| half_gap | -0.38 % | 1.272 |
| half_burst8 | -0.70 % | 1.235 |
| multigen | +1.11 % | 1.157 |
| concurrent | +1.48 % | 1.093 |

- Close_page and bank_interleave cells gain by multiples:
  bank_interleave col_major_interleaved_bl4 x1.97.
- **Row-major / incremental streams lose 0.35..0.46 %.**

**Board** (Nexys A7, 75 MHz, txn-scale 4000):
- 289 cells, 0 mismatches;
- against the last FIFO-store board set: 0 cells below -1 %.

**After ISSUE-018** (2026-12-16): windows mixed_bl8 reads 250 to 543 MB/s
in sim (union +62..65 %), confirmed on two board programmings.

### 6.2 What the gain is made of

The row-major result matches PARE's observation exactly: "naturally
streaming kernels consume most or all of a row before moving on, so PARE
observes nearly the same locality without transaction sorting" (V-B). On
granite's streams the CAM bought nothing and cost about 0.4 % (one-cycle
record hand-offs).

The big gains come from close_page, bank_interleave, multi-thread and mixed
traffic. MC-043 section 0 diagnosed the cause **before** the CAM went in:
- a deeper per-burst pool gave BANK_PICK +5..10 %;
- it still left BANK_PICK at 0.955..0.971 of the per-entry arbiter;
- the reason was that BANK_PICK "hands out columns one at a time,
  alternating pairs: about 6,500 single-column runs against pe's 1,240+
  8-column runs".

That is a granularity and streaming problem. It is not a sorting problem.

The data available does not separate the record store's two ingredients:
1. records with `REC_LOCK` (PARE's large transactions, streamed);
2. the CAM with exact hit-first heads and an age matrix (SMC's sorting).

They went in together, and the FIFO store was retired at the time (it is
granite's store again since 2026-12-18). Section 8 lists the
measurement that would split them.

---

## 7. Why the conclusions diverge

PARE's argument has three premises. Each holds for its GPU workloads and
fails, or partly fails, for granite's board:

1. **High natural BpA.**
   - PARE: 128 B L2 lines, 512 B rows, 512 B channel interleave. Its HPC
     kernels average 317.8 B per activate unsorted, and LLM decode reads
     whole rows (Fig. 5).
   - granite (FIFO era): the scheduler saw 8 B entries. Its char profiles
     are built to stress the controller: close_page, bank_interleave,
     random, multi-thread, half-burst and gap families.
   - So the natural locality a non-sorting store "inherits" was both
     smaller and deliberately broken up.
   - Each granite burst is also a quarter of a PARE atom (8 B against
     32 B, section 4.3). The same 128 B of locality costs granite 16 picks
     and 16 column commands, where it costs PARE four.
2. **Enough BLP that extra hits add only slack.**
   - PARE: BpA_min(8) ~ 113 B.
   - granite: tRC is never the limit (section 4.9). By equation (2) the
     DDR2 board needs 4.5 B per activate across 8 banks, under one 8 B
     burst (section 4.3). The binding resources are command slots and
     turnarounds: a BL4 burst leaves two command slots, and ACT plus a
     column command with auto-precharge already fills both.
   - Streaming a record's columns back to back removes per-column
     arbitration churn and turnarounds. That pays on an FPGA DDR2 controller
     whether or not it finds extra row hits.
3. **Controller energy matters.**
   - PARE's break-even analysis (Table I, Fig. 4) trades extra BpA against
     0.09 pJ/bit of controller energy.
   - granite's only cost is area on a fixed part. The Micro Architect
     accepted the record store's area outright (MC-045 ruling 2026-12-15:
     the part is at 99.8 % of slices, and small-area needs go to the planned
     budget variant). That ruling was reversed on 2026-12-18: granite went
     back to the FIFO store, which on the board matched the record store.
   - With energy out of the objective, PARE's main lever is gone.

**Where the two agree.** Both find that streams need no sorting. Both find
that per-bank caps HOL-block. Both find that the area is in the associative
transaction pool. Both find that a dual row/column issue port is needed to
keep BLP.

---

## 8. What PARE suggests for granite's lineage

These are suggestions for the Micro Architect to weigh. None is a decision.

1. **The budget variant is the PARE design point.** The single-threaded,
   LiteDRAM-like budget product planned after DDR3 is where PARE's evidence
   applies. The cheapest structure the paper supports is MS-PARE's, not
   PARE's. MS-PARE costs only 14 % over PARE and recovers the HPCG / AMG
   tails. An FPGA translation:
   - one flat slot queue per direction (LUTRAM), steered by bank ID;
   - a 2-entry head register per bank;
   - one row comparator applying MS-PARE's rule: a miss enters a bank's head
     pair only when it is empty;
   - granite's stored same-row bit for the close.

   That is close to the 2026-11-05 review's "RAM64M region + 3-entry head
   shift register" proposal (about 1,300 LUT below the FIFO store), with
   MS-PARE's guard added.
2. **Keep granularity apart from sorting.** PARE's large-transaction lever
   and the record store's records are the same lever. A record FIFO store
   would answer the open question in section 6.2:
   - records and `REC_LOCK` over per-bank in-order queues;
   - no CAM, no age matrix.

   If it lands near the record store on the char suite, most of MC-045's
   +40 % is granularity, and a budget SKU can have it at FIFO-store cost.
3. **The A/B that would put granite on PARE's axes.** The same char profiles
   on four builds:

   | build | corresponds to |
   |---|---|
   | FIFO store (`origin` before cb00390d1) | PARE without large transactions |
   | record FIFO (item 2) | PARE |
   | record FIFO + MS-PARE guard | MS-PARE |
   | record CAM (granite 12-15..18; pumice) | SMC |

   With LUT / FF / WNS per build and the per-cell deltas, this reproduces
   the paper's Table IV and Fig. 11 for an FPGA DDR2 controller.
4. **Per-bank refresh.** For an LPDDR2 build (`HAS_LPDDR2` 1), REFpb with RR
   (PARE's choice) is already in `mc_xddr2_refresh_ctrl` behind `HAS_REFPB`.
   The paper's argument for it (seven banks keep working) is stronger on a
   single-channel controller than on PARE's many channels.
5. **Measure BpA.** `mc_page_policy` already counts ACTs and columns, and
   `mc_perf_counters` is in granite (MC-042). Bytes per activate per profile
   is a direct read: columns x burst bytes / ACTs. Reporting it beside each
   char cell would place every granite profile on PARE's Fig. 5 axis. It
   would also show directly which profiles a non-sorting store can serve.

---

## 9. What this write-up could not settle

- **The split of MC-045's gain** between records / `REC_LOCK` (granularity)
  and the CAM (sorting). The two went in together (section 6.2, item 8.2).
- **Energy.** granite has no power numbers, FPGA or ASAP7. The paper's
  energy result has no granite counterpart. Section 5.1 gives ASAP7 cell
  area only: no placement, routing, clock tree or power.
- **How PARE's 4.28x splits between removing the CAM and halving the
  depth.** SMC holds 64 entries per direction and PARE 32. The paper gives
  no area for an SMC at 32 entries. The ASAP7 runs here compare the FIFO
  store and the record store at equal depth (16): the scheduling machinery
  is 2.25x larger in the record store. The slope with depth is unmeasured.
  It needs a sweep over `NUM_ENTRIES` 8, 16, 32 and 64 for the FIFO store,
  the record store and pumice's pooled FR-FCFS store (last buildable at
  `b68765a60`), at about 3 minutes per build.
- **BpA of granite's profiles.** It is computable from the existing
  counters but not yet reported (item 8.5).
- **PARE's exact write policy and AP decision.** The paper does not specify
  them beyond the FSM and the section II-B mention of high-water draining.
  The comparisons in sections 4.5 and 4.6 are limited to what it states.
- **ISSUE-004.** granite's own perf proxy disagrees with the board on
  multi-thread half-burst (67 / 94 MB/s in sim against 282-290 on the
  board). Any FIFO-era sim number on those cells is suspect.

---

## 10. Sources

**Paper.** `references/PARE_Micro2026_Final.pdf`: sections II-B, III, IV
(SMC), V (PARE), VI (MS-PARE), VIII (Table IV, Figs. 9, 11, 14, 15),
IX (queue-depth sensitivity).

**granite configuration.**
- `perf-efficient-ip/granite-ddr2-lpddr2/README.md`
- `perf-efficient-ip/granite-ddr2-lpddr2/config/product_config.md`
- `perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv`, at `main`
  and at `cb00390d1^` (the FIFO-store SKU)

**Common-ip RTL headers** (all under `common-ip/rtl/fub/`):
- `mc_bank_fifo_store.sv`
- `mc_cmd_arb_bank.sv`
- `mc_cmd_arb_frfcfs.sv`
- `mc_row_lane.sv`
- `mc_page_policy.sv`
- `mc_xddr2_refresh_ctrl.sv`
- `mc_rec_rd_cam.sv`

**Common-ip docs.**
- `common-ip/docs/mc_record_store.md` (sections 0, 1, 5, 9)

**Tracker** (under `vault/tracking/projects/components/mem-ctrl-ip/`):
- `memory-controllers/task/closed/MC-045.md`
- `memory-controllers/task/closed/MC-034.md`
- `memory-controllers/task/closed/MC-043.md`
- `assets/issue001_fpga_uarch/03_granite_store_pick.md` (2026-11-05 FPGA
  review)
- granite `task/closed/TASK-002.md`
- granite `issue/closed/ISSUE-004.md`

**Handbook.**
- `vault/handbook/design/per-bank-queues-admit-from-the-pool.md`

**Git history.** `git log -- perf-efficient-ip/granite-ddr2-lpddr2`: 91 commits,
2026-10-11 to 2026-12-15.
