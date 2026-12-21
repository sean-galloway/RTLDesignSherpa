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

# The Architecture: axi4 → storage → scheduler → (ras) → training → dfi

This chapter is the vision, written down. The Micro Architect set it out in
the Phase-2 campaign and it drives every block in common-ip. The planes
below are listed in command-flow order. The whole unit, drawn in the
family's diagram house style
([STYLE.md](../assets/graphviz/STYLE.md), the classic DDR-MC course form the
Micro Architect fixed as the reference), is drawn from the RTL as
`pumice_core` composes the planes. On pumice one plane,
`mc_axi4_rec_plane` (the record store, memory-controllers MC-043), holds
the host side and the storage side together. Every other controller
composes the per-burst path: `mc_axi4_plane` in front of a separate store
(granite and gabbro: the per-bank FIFO store, `mc_bank_fifo_store`; scoria
and andesite: `mc_storage_plane`). granite shares pumice's DDR2 / LPDDR2
planes below the store (init, scheduler, training, DFI 2.1); gabbro, scoria
and andesite swap in the DFI 3.1 / 4.0 plane and their own init, refresh
and training blocks (section "What the rocks own" below). granite ran on
the record store from 2026-12-15 (MC-045) until the Micro Architect
reverted it on 2026-12-18; the figure is pumice's alone.

### Figure 2.1: The mem-ctrl-ip whole unit

![The mem-ctrl-ip whole unit (pumice) — AXI channels at top, the record store and the scheduler in the middle, DDR PHY bar at the bottom](../assets/graphviz/01_whole_unit.png)

**Source:** [01_whole_unit.dot](../assets/graphviz/01_whole_unit.dot)

How to read it:

- **Command** runs down the center. The record intakes
  (`mc_rec_wr_intake`, `mc_rec_rd_intake`) apply the address map
  (`mc_addr_mapper`, one per intake) and cut each AW / AR into one record
  per page chunk it touches (`mc_rec_page_split`). The records wait in the
  two record CAMs (`mc_rec_wr_cam`, `mc_rec_rd_cam`); `mc_bank_head_records`
  builds the per-bank head records the BANK_PICK core picks from, beside
  init / refresh and the training plane's maintenance requests. A record
  issues its DRAM bursts one by one in column order and leaves the CAM at
  its last burst. The winning command passes the release line
  (`mc_cmd_release`: the command FIFO, the `CMD_DELAY` release and the fast
  read release) into the DFI plane.
- **Write data** goes down the left. The W beats fill a pool of
  `N_SRAM_SLOTS` burst-sized slots inside `mc_rec_wr_cam`, in AW order; a
  write record is schedulable only once its next burst's data is in. The
  data leaves to the DFI plane in commit order. One B per AW is released, in
  AW order, by the write intake once the AW's last record has drained.
- **Read data** climbs the right. The DFI plane returns it in issue order
  to `mc_rec_rd_return`, a plain FIFO whose entry is taken when the burst
  issues, and the read intake drives it out on R. There is no reorder: the
  read CAM's same-id issue gate makes issue order AR order within each AXI
  ID, so the FIFO's order is already legal (section "The R contract"
  below). There is no snarf and no read / write combining in the record
  store.

## The plane contract

Each plane has exactly one job. The table is the binding statement; the
per-block microarchitecture is in
[common_mas](../../common_mas/common_mas_index.md) and is not restated here.

| Plane | Job | Owns | Does not own |
|---|---|---|---|
| `mc_axi4_rec_plane` (the record store; pumice) | Turn host AXI4 traffic into records and hold them for the scheduler | the record intakes with their address mappers and page split, one B per AW in AW order, the read and write record CAMs, the write-data slot pool, the read return FIFO, the exact per-bank head records with their lookup lanes and per-bank counts, the per-slot record-lock facts; optionally the MC-044 aggregation CAM in front of the intakes (`AGG_DEPTH`, 0 = not built, the shipped value) | Scheduling; the DRAM data path; snarf, combining and narrow transfers (not built: record store design section 8) |
| `mc_axi4_plane` (granite, gabbro, scoria, andesite) | Turn host AXI4 traffic into per-burst memory-command descriptors | AXI4 slave intakes, shallow FIFOs, burst chop/split, address mapping (`mc_addr_mapper` inside each intake), the narrow pack, the B response; the read return ring and the R source select (DRAM or snarf) | Scheduling; the DRAM data path |
| `mc_storage_plane` (scoria, andesite) | Hold the per-burst schedulable-entry pool | rd/wr CAMs (`mc_rd_cmd_cam`, `mc_wr_data_cam` with its write-data slots), the per-bank head records (`mc_bank_head_records`) and, on the head-record CAM store, its lookup lanes and per-bank counts, the read-your-writes snarf, the write commit stream to the DFI plane | The pick itself; DRAM command encoding; address mapping |
| per-bank FIFO store (granite, gabbro) | The same job as `mc_storage_plane` | `mc_bank_fifo_store`: per-(direction, bank) FIFOs of entries (`mc_bank_queue`), the head and head2 records read off the FIFO fronts with a stored same-row-behind bit; the core instantiates it in place of the storage plane (`STORE_BACKEND = 1`). The Micro Architect's rule for granite (2026-12-18): the queues hold records and only the two exposed heads issue, never a record CAM; gabbro stays on it too (2026-12-20, MC-046 not taken) | as `mc_storage_plane` |
| `mc_init_plane` (pumice, granite) | Bring a DDR2 / LPDDR2 DRAM up and keep its mode-register shadow | The JEDEC init sequencer (`mc_xddr2_init_sequencer`), the per-rank mode-register shadow + live CL/CWL/BL decode (`mc_xddr2_mode_register`), the DFI PHY init handshake, init command injection into the scheduler plane's external-init port, `init_state_o` bring-up telemetry | Scheduling; refresh; the CSR/APB hot-update path for mode registers (future; `mr_seq_we` remains the only writer). The DDR3 cores (gabbro, scoria) instantiate `mc_xddr3_init_sequencer` and `mc_xddr3_mode_register` directly, with no init plane around them |
| `mc_scheduler_plane` | Pick the next DRAM command | The schedulable-entry view contract, bank/global timers, the pick core (`SCHED_CORE`), the record lock (`REC_LOCK`), the MC-037 streak cap (`HAS_STREAK_CAP`, `mc_sched_blk_mask`), the adaptive read / write switch (`DIR_ADAPT`), the read-priority register (`HAS_RD_PRIO`), the refresh controller (`mc_xddr2_refresh_ctrl`, `HAS_REFRESH_CTRL`), page policy, the release line (`mc_cmd_release`), the maintenance port, the external-init command injection point (`HAS_INIT_SEQUENCER = 0`) | Where entries are stored (that is the store's job); PHY timing; init sequencing and the MR shadow (owned by `mc_init_plane` since 2026-10-15 on DDR2 / LPDDR2, by the core-level DDR3 blocks on gabbro and scoria; the plane's internal-init generate remains for callers that keep the default `HAS_INIT_SEQUENCER = 1`) |
| `mc_ras_plane` (optional) | Reliability transforms on the data path | ECC insert/check as a transform pair, scrub as a maintenance client | Anything when not instantiated; its absence is a true bypass, not a stub. Today it is a skeleton (`HAS_ECC = 0` elaborates to wiring) and no controller instantiates it |
| `mc_training_plane` (pumice, granite) / `mc_xddr3_training_plane` (gabbro, scoria) | The training control plane as a maintenance client | LPDDR2: ZQ calibration control, DQ calibration (MRR), the maintenance slot select that carries them, the calibration sideband to the DFI read aligner. DDR3: ZQCS scheduling and the write-leveling interface. Both on the shared `mc_training_shell` | The training *search* (PHY responsibility, per doctrine: the family doc's boundary rule) |
| `mc_dfi_NpM_plane` | Deliver commands and data to the PHY at a DFI revision | Command formatter/pipeline, write serializer, read aligner, the aclk↔dfi_clk boundary (`mc_dfi_cdc`: an asynchronous crossing, or synchronous FIFOs with `DFI_CDC_EN = 0` when the two clocks are one net), per generation: `mc_dfi_2p1_plane`, `mc_dfi_3p1_plane`, `mc_dfi_4p0_plane` | Scheduling decisions; training searches |
| `mc_ocelus_plane` (pumice, granite, gabbro, scoria) | Observation | two passive AXI monitor taps on the core's AXI4 slave port, `mc_monlite` on internal events, one AXI-Lite master writing the packets to memory | Anything on the traffic path: it never stalls the controller |

: The plane contract

Beside the planes, the three FPGA cores (pumice, granite, gabbro) can build
`mc_perf_counters` (MC-042) behind their `*_PERF_CNT` parameter: command,
row-outcome, stall and read-latency counters with a snapshot register set.
It is a FUB at the core level, not a plane, and observes only.

## The R contract

The host sees one of three read-data contracts. All are legal AXI4; they
differ in what a reader may assume.

| Return block | Release | What R guarantees | Built by |
|---|---|---|---|
| `mc_rec_rd_return` (record store) | in issue order: a plain FIFO, entry taken at issue | one DRAM burst's beats stay contiguous; reads of different IDs may interleave per burst; a record's bursts, the records of one AR, and all reads of one ID keep AR order, because the read CAM's same-id issue gate lets a read record issue only after every older read record of its ID has issued its last burst; `RLAST` rides the AR's last kept beat | pumice (the record store) |
| `mc_rd_return_ring`, `RD_PER_ID = 0` | in AR order: the ring drains its head once the head's data is complete | reads of all IDs leave in AR order; no interleave on R | granite, gabbro, scoria, andesite (the `mc_axi4_plane` default) |
| `mc_rd_return_ring_id`, `RD_PER_ID = 1` | per AXI ID: a read leaves as soon as its data is complete and every older read of its own ID has left | as the record store: reads of one ID keep AR order and the sub-reads of different IDs may interleave on R, one sub-read's beats contiguous | no shipped configuration since pumice left `mc_axi4_plane` (MC-043); it needs `HAS_SNARF = 0` |

: The three R contracts

Interleaving reads of different IDs on R is legal AXI4, and the Micro
Architect ruled it the pumice contract (2026-12-07) and the record store's
(2026-12-10: "fifo only please. this is the proper uarch."). A master of a
record-store controller must match R beats to their AR by `RID`. The
per-block rules are in the common MAS and in
[mc_record_store.md](../../mc_record_store.md) section 6.

## One scheduler, two implementations

Every controller in the family schedules FR-FCFS. Two pick cores implement
it behind `mc_scheduler_plane`'s `SCHED_CORE` (`mc_common_pkg`
`MC_SCHED_*`): the per-entry arbiter (`mc_cmd_arb_frfcfs`), which classifies
every pool entry each cycle, and BANK_PICK (`mc_cmd_arb_bank`), which picks
among the per-bank head records the store registers. BANK_PICK is the
family core and the plane's default.

- **pumice** runs BANK_PICK on the record store with the record
  lock (`REC_LOCK`: after a column of a record with bursts left, the next
  search starts at the same bank and direction, so a record streams to its
  end), the exact head records (`HEAD_EXACT`), the streak cap
  (`HAS_STREAK_CAP`, with the age gate `REC_FAIR_AGE` = 2048 cycles), the
  adaptive read / write switch (`DIR_ADAPT`), the row-hit lookup lane and
  the row lane (`DUAL_ISSUE`). The scheduler plane refuses `REC_LOCK`
  without BANK_PICK, `HEAD_EXACT` and the streak cap (an elaboration
  error). pumice refuses any other pick core: `mc_cmd_arb_frfcfs` is
  retired for it (MC-043, closed 2026-12-15: every one of 285 simulation
  cells within 1% of the last per-entry-arbiter build, and 193 board cells
  with no mismatch).
- **granite** runs BANK_PICK on the per-bank FIFO store with direction
  ownership (`DIR_OWNS_ROWS`, `DIR_HOLD_IDLE` 8), the read-priority register
  (`HAS_RD_PRIO`), the close-page sibling hold (`BANK_AP_SIBLING_HOLD`,
  since 2026-12-19) and the row lane (`DUAL_ISSUE`); no record lock, streak
  cap or adaptive switch. The FIFO store refuses any other core.
- **gabbro** runs BANK_PICK on the per-bank FIFO store, and refuses any
  other core.
- **scoria** defaults to BANK_PICK on the head-record CAM store and can
  still build the per-entry arbiter (`SCHED_CORE = MC_SCHED_FRFCFS`).
- **andesite**'s rock wrapper builds the per-entry arbiter.

The goal is one implementation, BANK_PICK, in every controller. The
record store design (section 11) planned the record store everywhere as
well; the Micro Architect has since kept both products on the per-bank FIFO
store (granite reverted 2026-12-18, gabbro ruled 2026-12-20), so the record
store is pumice's.

## Why planes — the reason this shape exists

The point of the stack is **drop-in performance features on a stable
contract**. Because the store presents the scheduler the same kind of view
whatever is behind it (per-slot vectors and per-bank head records), a
feature that needs a different entry-pool organization changes the store
only; the scheduler and everything downstream do not move. The family has
now done this four times: the pooled CAM store, the per-bank FIFO store, the
head-record CAM store, and the record store. The record store replaced both
the host plane and the storage plane on pumice; the scheduler
plane took it with three build parameters (`REC_LOCK`, `HEAD_EXACT`,
`HAS_STREAK_CAP`) and per-slot record-lock facts on the seam, and the DFI
plane did not change. The seam is the architecture; the blocks are
replaceable parts on it.

This is also why the scheduler is defined against a **schedulable-entry
view** rather than against the CAMs directly: the pick machinery picks over
schedulable entries, and *something* has to hold those entries. "Storage
off" can never be literally zero hardware: an entry store cannot reach zero.
A build with the smallest store is a configuration of one, not an omission.
No family build uses a one-entry store today (Ch 5.2).

## The three structural rules of the stack

1. **Command flow is one direction.** Descriptors flow axi4 → storage →
   scheduler → dfi (on the record store, the first two are one plane).
   Nothing upstream is consulted after a pick commits; the seam's advisory
   snapshot is the boundary (Ch 2.2).
2. **Maintenance requests; it never preempts** (family doctrine 2, in force
   here unchanged). Refresh, ZQ, calibration are guests on the command bus
   with a request/grant contract into the scheduler's maintenance slots.
3. **Optional planes are param-selected, not compile-selected by absence.**
   The RAS plane exists or it does not; a build without it wires the store
   and DFI planes together directly. What is *never* optional: the entry
   store, the write-data buffer (it cannot reach zero), and the DFI-boundary
   FIFOs (`mc_dfi_cdc`; with one clock they are synchronous, but they stay).

## What the rocks own

For the DDR2 / LPDDR2 controllers (pumice, granite) every
generation-specific block is in common-ip: `mc_xddr2_init_sequencer` and
`mc_xddr2_mode_register` compose `mc_init_plane` (2026-10-15, extracted
from the scheduler plane so init is a first-class plane), and
`mc_xddr2_refresh_ctrl` and `mc_page_policy` remain scheduler-plane
children. Both cores set `HAS_INIT_SEQUENCER = 0` / `HAS_MODE_REGISTER = 0`
and feed the plane's external-init port from `mc_init_plane`.

For DDR3 (gabbro, scoria) the generation blocks are also in common-ip, by
the two-customer rule: `mc_xddr3_init_sequencer`, `mc_xddr3_mode_register`
and `mc_xddr3_refresh_ctrl`, which both cores instantiate beside the
scheduler plane (`HAS_INIT_SEQUENCER = 0`, `HAS_MODE_REGISTER = 0`,
`HAS_REFRESH_CTRL = 0`), and `mc_xddr3_training_plane` (`mc_xddr3_zq_ctrl`,
`mc_xddr3_wrlvl_ifc`). scoria has no rock wrapper around the scheduler
plane any more; `scoria_core` wires `mc_scheduler_plane` directly.

andesite (DDR4 / LPDDR4) is the one rock that still keeps its generation's
blocks rock-side: `andesite_scheduler_plane` is a rock wrapper that
instantiates `mc_scheduler_plane` beside the rock's own init sequencer,
mode register, refresh, ZQ and page-policy children, and
`andesite_training_plane` holds its training interfaces
([mc_scheduler_knobs.md](../../mc_scheduler_knobs.md) §6 documents the
union that made this possible). When a second DDR4 customer appears
(diorite), the extraction follows the same rule that produced this stack.
