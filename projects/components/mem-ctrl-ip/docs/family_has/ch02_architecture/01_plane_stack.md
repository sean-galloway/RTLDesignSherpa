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

# The Plane Stack

## Overview

A controller is a stack of planes. A plane has one job and a fixed
interface to its neighbours, so a part can be replaced without moving the
parts around it. Two planes are the same module in every controller (the
axi4-plane and the scheduler plane). Two are chosen per controller: the
storage-plane, from two approved blocks, and the DFI plane, from three
revisions. Around the stack sit the blocks that belong to one DRAM
generation (init, mode registers, refresh, training) and the optional
observers.

### Figure 4.1: The plane stack and the two per-controller choices

![The plane stack: the axi4-plane, the two storage-planes, the scheduler plane, the DFI plane and the PHY bar](../assets/graphviz/02_plane_stack.png)

**Source:** [02_plane_stack.dot](../assets/graphviz/02_plane_stack.dot)

Read the figure down the centre for the command, down the two outer lanes
for write data (one lane per storage-plane; a controller has one of them)
and up the right edge for read data. The figures of this book follow the
repository block-diagram rules; the notes particular to memory-controller
figures are in [STYLE.md](../assets/graphviz/STYLE.md).

## What each plane owns

The table is the binding statement of each plane's job. The
microarchitecture of each block is in the
[common MAS](../../common_mas/common_mas_index.md), one chapter per plane,
and is not restated here.

| Plane | Job | Owns | Does not own |
|---|---|---|---|
| axi4-plane, `mc_axi4_plane` | Turn host AXI4 bursts into records and return B and R | The address map and the page split in the record intakes, one B per AW, the padding of a partial DRAM burst in both directions, the read return (ring or FIFO); as build options the narrow-transfer pack and the aggregation CAM | Holding requests for the scheduler; scheduling; the DRAM data path |
| storage-plane, `mc_store_cam` or `mc_store_bank_fifo` | Hold the requests and the write data until the scheduler issues them | The request storage, the write data buffer, the per-bank head records it shows the scheduler, the write data stream to the DFI plane | The pick; AXI ordering on R; padding |
| scheduler plane, `mc_scheduler_plane` | Pick the next DRAM command | The pick core (BANK_PICK), the bank and global timers, page policy, the release line, the maintenance grant, the open-row image | Where requests are stored; PHY timing |
| DFI plane, `mc_dfi_2p1_plane` / `mc_dfi_3p1_plane` / `mc_dfi_4p0_plane` | Deliver commands and data to the PHY at one DFI revision | The clock boundary `mc_dfi_cdc`, the command path of the revision, the write serializer, the read aligner | Scheduling; the training search |
| generation blocks (init, mode registers, refresh, training plane) | Bring the DRAM up and keep it alive | The JEDEC init sequence, the mode-register shadow, the refresh request, calibration requests | The pick: they request, the scheduler grants |
| RAS plane, `mc_ras_plane` (optional) | Reliability transforms on the data path | A skeleton only: with `HAS_ECC` 0 it is wiring (`common-ip/rtl/macro/mc_ras_plane.sv:10`, `:23`) | Anything: no controller instantiates it |
| observation, `mc_ocelus_plane`, `mc_perf_counters`, `mc_age_perf_counters` (optional) | Watch | Monitor taps on the AXI4 port and internal events; counters | Anything on the traffic path: it never stalls the controller |

: Table 4.1: The planes and what each owns

## The axi4-plane

There is one axi4-plane. The Micro Architect ruled on 2026-12-27: "There
MUST be a single axi4-plane that works with ALL storage-planes and
scheduler-planes" (memory-controllers MC-062). `mc_axi4_plane` has no
per-store mode; both storage-planes see the same record interface
(`common-ip/rtl/macro/mc_axi4_plane.sv:8-12`).

What it does, at this level:

- It cuts each AW and AR into **records**, one per page chunk the burst
  touches, so that a record lies in one bank and one row
  (`mc_axi4_plane.sv:21-22`). Chapter 5 defines the record.
- It pads a partial DRAM burst **here, for every store**: the write padder
  adds beats with zero strobes, and the read return drops the beats
  outside each burst's window (`mc_axi4_plane.sv:22-24`). A storage-plane
  never pads (doctrine 14).
- It returns one B per AW, and it returns R through the read return.
- It answers an AXI burst type it does not serve (FIXED, WRAP) with SLVERR
  (`mc_axi4_plane.sv:38`).

It does not build read-your-writes forwarding (snarf), read or write
combining, or a shared address mapper (`mc_axi4_plane.sv:50`).

### The read return is the one parameter that follows the store

| `RD_RETURN_RING` | Block | When an entry is taken | Order on R | For |
|---|---|---|---|---|
| 1 | `mc_rd_return_ring` | When the DRAM burst is admitted, in AR order | Reads of all IDs leave in AR order | A store that can issue reads of one ID out of AR order: `mc_store_bank_fifo` |
| 0 | `mc_rec_rd_return`, a plain FIFO | When the burst's read command issues | Issue order; reads of different IDs may interleave, reads of one ID keep AR order | A store whose issue order is already AR order within an ID: `mc_store_cam` |

: Table 4.2: The read return parameter (`mc_axi4_plane.sv:26-36`, `:604`, `:670`)

Both contracts are legal AXI4. A master of a FIFO-return controller must
match R beats to their AR by the ID; a master of a ring-return controller
sees no interleave. The per-bank queues issue the reads of one ID out of
AR order across banks, so `mc_store_bank_fifo` needs the ring
(`common-ip/rtl/macro/mc_store_bank_fifo.sv:31-32`). In `mc_store_cam` a
same-ID issue gate makes issue order AR order within an ID, so the FIFO is
enough (`common-ip/rtl/macro/mc_store_cam.sv:20-22`). granite and gabbro
keep the ring by ruling (doctrine 10).

Two options depend on this parameter and are checked at elaboration: the
narrow-transfer pack (`NARROW_EN`) needs the ring, and the aggregation CAM
(`AGG_DEPTH` above 0) needs the FIFO (`mc_axi4_plane.sv:197-205`).

## The two storage-planes

Only two storage-planes exist (doctrine 13). Both take the same record
interface on top and give the scheduler per-bank head records below.

| | `mc_store_cam` | `mc_store_bank_fifo` |
|---|---|---|
| Kind | Record CAM store | Per-bank FIFO store |
| One stored entry is | A record: it issues its DRAM bursts one by one and leaves at the last | One DRAM burst: each record is expanded into its bursts at the store's intake (`mc_store_bank_fifo.sv:11-15`) |
| Organisation | One CAM per direction | Queues per direction; `NUM_QUEUES` 0 = one queue per bank, N above 0 = N queues each bound to one bank at a time (`common-ip/rtl/fub/mc_bank_fifo_store.sv:121-126`) |
| Order across banks | The CAM's age order | The pool age carried in the queues |
| Read return it needs | FIFO (`RD_RETURN_RING` 0) | Ring (`RD_RETURN_RING` 1) |
| Built by | pumice, scoria, andesite | granite, gabbro (`NUM_QUEUES` 0); the budget flavor uses `NUM_QUEUES` 1 to 3 |
| Class book | [Research class HAS](../../research_has/research_has_index.md) | [Perf-efficient class HAS](../../perf_efficient_has/perf_efficient_has_index.md) |

: Table 4.3: The two approved storage-planes

The store is a flavor decision, not a tuning knob. The research flavor
spends area on a searchable store to find what performance is reachable;
the perf-efficient flavor keeps queues and exposes only their fronts.
granite never takes a record store or a CAM (ruling of 2026-12-18,
doctrine 13).

Some store is always present and it is never zero deep: the scheduler
picks among stored requests, and the write data needs a buffer.

## One scheduler

Every controller schedules FR-FCFS, and every controller builds the same
pick core, BANK_PICK (`mc_cmd_arb_bank`), behind `mc_scheduler_plane`
(`common-ip/rtl/macro/mc_scheduler_plane.sv:124`, `:1569-1570`). BANK_PICK
picks among the per-bank head records the storage-plane shows it and the
maintenance requests. A per-entry pick core, `mc_cmd_arb_frfcfs`, is still
in the scheduler plane behind `SCHED_CORE` (`mc_scheduler_plane.sv:1738-1747`);
no controller selects it. The pumice, scoria, granite and gabbro cores
refuse any other value at elaboration
(`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:530-531`,
`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:500-501`,
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:615-616`,
`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:706-708`), and
andesite's wrapper binds BANK_PICK from its scheduler settings file
(`research-ip/andesite-ddr4-lpddr4/rtl/macro/andesite_scheduler_plane.sv:619`;
its `REC_STORE` parameter was removed by memory-controllers MC-063).

What differs by flavor is what the pick is asked to respect, because the
two stores hold different things:

| | Record CAM store (pumice, scoria, andesite) | Per-bank FIFO store (granite, gabbro) |
|---|---|---|
| Staying with a multi-burst request | The record lock (`REC_LOCK`): after a column of a record with bursts left, the next search starts at the same bank and direction. It needs exact head records and the streak cap (`mc_scheduler_plane.sv:533-534`) | Not needed: each queue entry is one burst |
| Read against write | The adaptive direction switch (`CFG_DIR_ADAPT` 1 in pumice, scoria and andesite), with read priority enabled at reset (`CFG_RD_PRIO_EN` 1) | Direction ownership of open rows (`CFG_DIR_OWNS_ROWS` 1, `CFG_DIR_ADAPT` 0). The read-priority register is built in every member (`CFG_HAS_RD_PRIO` 1 in all six settings files) and is off at reset in this class (`CFG_RD_PRIO_EN` 0) |
| Detail | [pumice MAS](../../pumice_mas/pumice_mas_index.md), [scoria MAS](../../scoria_mas/scoria_mas_index.md), [andesite MAS](../../andesite_mas/andesite_mas_index.md) | [granite MAS](../../granite_mas/granite_mas_index.md), [gabbro MAS](../../gabbro_mas/gabbro_mas_index.md) |

: Table 4.4: What the pick respects, by store

The three structural rules of the scheduler hold for every flavor:

1. **Command flow is one direction.** Requests flow axi4-plane,
   storage-plane, scheduler, DFI plane. Nothing upstream is consulted
   after a pick commits.
2. **Maintenance requests; it never preempts** (family doctrine 2).
   Init, refresh, ZQ and calibration are guests on the command bus with a
   request and a grant.
3. **Safety is structure.** The JEDEC timing windows are held by the bank
   and global timers inside the scheduler plane; no runtime bit disables
   them (doctrine 8).

## Which controller builds what

Read from the composition cores at HEAD.

| | pumice | scoria | andesite | granite | gabbro | diorite |
|---|---|---|---|---|---|---|
| axi4-plane | `mc_axi4_plane` | `mc_axi4_plane` | `mc_axi4_plane` | `mc_axi4_plane` | `mc_axi4_plane` | `mc_axi4_plane` |
| `RD_RETURN_RING` | 0 | 0 | 0 | 1 | 1 | 1 |
| storage-plane | `mc_store_cam` | `mc_store_cam` | `mc_store_cam` | `mc_store_bank_fifo` | `mc_store_bank_fifo` | `mc_store_bank_fifo` |
| Entries per direction (core default, `CFG_NUM_ENTRIES` of each scheduler settings file since 2026-12-28) | 16 | 16 (8 until 2026-12-28) | 16 (8 until 2026-12-28) | 8 (16 until 2026-12-29) | 16, with bank queues 8 deep since 2026-12-29 | 16, bank queues 8 deep (a starting value from gabbro, not measured; MC-065) |
| scheduler | `mc_scheduler_plane` | `mc_scheduler_plane` | `andesite_scheduler_plane`, a wrapper around `mc_scheduler_plane` | `mc_scheduler_plane` | `mc_scheduler_plane` | `mc_scheduler_plane` |
| Init, mode registers | `mc_init_plane` | `mc_xddr3_init_sequencer`, `mc_xddr3_mode_register` in the core | `mc_xddr4_init_sequencer`, `mc_xddr4_mode_register` inside andesite's wrapper | `mc_init_plane` | `mc_xddr3_init_sequencer`, `mc_xddr3_mode_register` in the core | `mc_xddr4_init_sequencer`, `mc_xddr4_mode_register` in the core |
| Refresh | `mc_xddr2_refresh_ctrl` inside the scheduler plane | `mc_xddr3_refresh_ctrl` in the core | `mc_xddr4_refresh_ctrl` inside andesite's wrapper | `mc_xddr2_refresh_ctrl` inside the scheduler plane | `mc_xddr3_refresh_ctrl` in the core | `mc_xddr4_refresh_ctrl` in the core |
| Training plane | `mc_training_plane` | `mc_xddr3_training_plane` | `mc_xddr4_training_plane` | `mc_training_plane` | `mc_xddr3_training_plane` | `mc_xddr4_training_plane` (read leveling and CA / write-data training tied off) |
| DFI plane | `mc_dfi_2p1_plane` | `mc_dfi_3p1_plane` | `mc_dfi_4p0_plane` | `mc_dfi_2p1_plane` | `mc_dfi_3p1_plane` | `mc_dfi_4p0_plane` |
| `mc_ocelus_plane` (build option) | yes | yes | no | yes | yes | yes |
| `mc_perf_counters` (build option) | yes | no | no | yes, with `mc_age_perf_counters` | yes, with `mc_age_perf_counters` | yes, with `mc_age_perf_counters` |
| `mc_ras_plane` | no | no | no | no | no | no |

: Table 4.5: Which controller builds which plane (`pumice_core.sv:773-787`, `:860`, `:1006`, `:1077`, `:1360`, `:1409`, `:1506`, `:1561`; `scoria_core.sv:712-726`, `:799`, `:991`, `:1030`, `:1069`, `:1113`, `:1404`, `:1472`, `:1608`; `andesite_core.sv:565-582`, `:689`, `:832`, `:1047`, `:1133`; `diorite_core.sv:553-574`, `:678`, `:804`, `:867`, `:906`, `:978`, `:1255`, `:1346`, `:1456`, `:1521` (working tree of 2026-12-29); `granite_core.sv:491-504`, `:618`, `:724`, `:762`, `:1028`, `:1106`, `:1195`, `:1242`, `:1262`; `gabbro_core.sv:585-598`, `:710`, `:857`, `:895`, `:936`, `:978`, `:1244`, `:1308`, `:1467`, `:1514`, `:1534`)

diorite is in the table from the working tree of 2026-12-29 (uncommitted, simulation only; its core is `perf-efficient-ip/diorite-ddr4-lpddr4/rtl/top/diorite_core.sv`). The entries per direction are
the core defaults (`pumice_core.sv:62`, `scoria_core.sv:123`,
`andesite_core.sv:84`, `granite_core.sv:43`, `gabbro_core.sv:74`, each
`CFG_NUM_ENTRIES`, line 16 of the controller's scheduler settings file); a
board build may set another value, and that value is in the controller's
MAS. On 2026-12-29 the Micro Architect ruled 8 entries per direction for
the controllers that build `mc_store_bank_fifo` (memory-controllers
MC-065), and then, on gabbro's board trials, "Pool 16, queues 8 deep" for
gabbro alone. So granite runs a pool of 8 with 8-deep bank queues, gabbro
a pool of 16 with 8-deep bank queues (`BANK_FIFO_DEPTH` 8,
`gabbro_core.sv:97`), and the controllers that build `mc_store_cam` stay
at 16.

## Why planes

The point of the stack is that a feature lands in one plane. A new way to
hold requests changes the storage-plane only: the axi4-plane above still
hands it records, and the scheduler below still picks among head records.
The family proved this on 2026-12-27, when the AXI4 half of the former
record plane and the former per-burst host plane became one axi4-plane
under both stores. Old to new, the simulated throughput over 285 cells did
not move: granite 303.30 to 303.31 MB/s write and 315.74 to 315.74 MB/s
read, pumice 305.69 to 305.69 MB/s write and 317.11 to 317.11 MB/s read,
with 0 mismatched beats. Granite's mean read latency rose from 54.51 to
60.30 cycles; pumice's stayed at 105.90 (memory-controllers MC-062,
results of 2026-12-27).

## What a controller still owns

A controller owns its composition core, its package of defaults, its
register block and its top. The DDR4 generation blocks (init sequencer,
mode register, refresh, ZQ, write and read leveling, CA training, the
command formatter and the training plane) were andesite's own while they
had one customer (doctrine 11); since 2026-12-29 diorite is the second, and
they are common-ip's `mc_xddr4_*`. What andesite still owns is its page
policy and a set of blocks the core does not build (ODT, power-down, DFI
signal pack, address mapper, arbiter wrapper, command-history checker).
