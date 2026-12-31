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

# The Performance Counters, `mc_perf_counters` and `mc_age_perf_counters`

The performance counters are two leaf blocks from the common IP,
`mc_perf_counters` and `mc_age_perf_counters`, that a controller core builds
behind one generate parameter. They measure how the controller uses the DRAM
over a window that software opens and closes: commands by kind, how each read
found its row, AXI read stall and latency, how the store's pool age behaved,
and how deep the bank queues got. Nothing in the controller reads them. They
exist only for the `PERF_*` registers.

## Block diagram

### Figure PC.1: Performance counters: the two blocks behind one generate parameter, their taps, and the path to the PERF_* registers

![Performance counters: the two blocks behind one generate parameter, their taps, and the path to the PERF_* registers](../assets/graphviz/perf_counters_overview.png)

**Source:** [perf_counters_overview.dot](../assets/graphviz/perf_counters_overview.dot)

Read it top to bottom. The taps at the top are nets the core already has: the
scheduler's command stream, the store's age and depth events, and the AXI read
channels. They feed the two counter blocks side by side, `mc_perf_counters` on
one side and `mc_age_perf_counters` on the other. Each block's outputs are
shadow registers, which the top maps into the `PERF_*` status fields and the
register block's readback mux puts on the host bus, the bar at the bottom.

The dashed arrows run the other way: `PERF_CTRL.snap` and the two
`PERF_QDEPTH_CFG` thresholds come down from the register block into the
counters. With the generate parameter at 0 neither block is built and every
status field reads 0. The parts of each block are drawn in the three figures
that follow in this chapter, each at the section that describes it.

## About this chapter

This chapter is shared by the granite book, the gabbro book and the diorite
book. The three controllers build the two blocks with the same taps, so the
block is documented once (the Micro Architect, 2026-12-27; diorite added
2026-12-29); the facts that differ are in [Per controller](#per-controller).
andesite builds neither block (it has no `PERF_*` registers and no generate
parameter for them), and neither do pumice and scoria.

Citations are `file:line` at repository commit ae51a748f with the fixes of
2026-12-27 applied. Paths
are relative to `projects/components/mem-ctrl-ip/`; paths that start
`projects/` are repository-root paths. The chapter sits at a different chapter
number in each book, so other chapters of the book are referred to by title,
not by number. In this Markdown source the chapter's own tables and figures
carry the placeholder prefix PC in place of the chapter number; each book's
build writes its own chapter number there, so the printed book shows ordinary
table and figure numbers.

Short path names used in this chapter:

- PC = `common-ip/rtl/fub/mc_perf_counters.sv`
- APC = `common-ip/rtl/fub/mc_age_perf_counters.sv`
- PKG = `common-ip/rtl/includes/mc_common_pkg.sv`
- FS = `common-ip/rtl/fub/mc_bank_fifo_store.sv` (the store core)
- SBF = `common-ip/rtl/macro/mc_store_bank_fifo.sv` (the storage-plane, the module both cores instantiate as `u_fifo_store`; the store core is inside it as `u_store`)
- `granite_core.sv`, `granite_top_geared.sv` = the files of those names under
  `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/`
- `granite_csr.rdl` = `perf-efficient-ip/granite-ddr2-lpddr2/regs/granite_csr.rdl`
- `gabbro_core.sv`, `gabbro_top_geared.sv` = the files of those names under
  `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/`
- `gabbro_csr.rdl` = `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl`

How the blocks relate to the rest of the common IP is in the overview of
the common MAS (`docs/common_mas/ch01_overview/01_overview.md`).

## Purpose

`mc_perf_counters` counts, per window: the `aclk` cycles, the commands of
each kind that went to the DFI plane, the row outcome of each read (hit,
empty, conflict), the cycles the AXI read address channel stalled, the read
occupancy, and the mean read latency by Little's law (PC:15-26).

`mc_age_perf_counters` counts, per window: how often the pick retires out of
age order, how many queue heads sit at age 0 together, whether second records
are at age 0, and how deep the write and read bank queues get (APC:8-52).

The blocks add no logic to the data path. Every counter is a saturating
accumulator with one load term, and there is no FSM in either block (PC:120,
PC:219-231; APC:71, APC:101-104). The row-outcome logic registers its inputs
first, so it adds nothing to the pick core's fire cone (PC:81-90). The store's
event word is decoded from registers that reload every cycle, so it adds a
load, not a logic level, behind the pick's fire (FS:1540-1551).

## Structure and parameters

Both modules are leaves with no sub-instances. `mc_age_perf_counters` has no
parameters (APC:78-96); its counter width is a local constant, 32 (APC:98).

| Parameter of `mc_perf_counters` | Value in both controllers | Meaning | Source |
|---|---|---|---|
| `NUM_BANKS` | 8 | Banks of rank 0, legal 2 to 16 | PC:105, PC:131, PC:198 |
| `ROW_WIDTH` | follows the device (Table PC.9) | Row address width, legal 1 to 18 | PC:106, PC:132, PC:201, PKG:139 |
| `NUM_ENTRIES` | granite 8, gabbro 16 (both 16 until 2026-12-29, memory-controllers MC-065) | Read store slots; the record's slot field and `rd_issue_slot_i` index them, legal 1 to 256 | PC:107-108, PC:133, PC:204 |
| `AXI_ID_WIDTH` | 8 | AXI id width; read only when `R_PER_ID` is 1 | PC:109, PC:134 |
| `R_PER_ID` | 0 | 0 = R bursts never interleave, one mid-burst bit; 1 = one mid-burst bit per AXI id | PC:110, PC:135, PC:433-448 |
| `ROW_CLASS_EN` | default 1 (not overridden) | 1 = the row-outcome counters are built; 0 = they read 0 | PC:111-112, PC:136, PC:341-345 |
| `HEAD_LAG` | 1 | 1 = the head records lag the store by a cycle, so the block reads the second record in the cycle after a read column; 0 = exact records | PC:113-114, PC:137, PC:284 |
| `CNT_W` | default 32 (not overridden) | Width of the plain counters, legal 16 to 32 | PC:115, PC:138, PC:207 |
| `WIDE_W` | default 48 (not overridden) | Width of `cycles`, `rdq_occ_sum`, `rd_lat_sum`, legal 33 to 63 | PC:116, PC:139, PC:210 |
| `OCC_W` | default 16 (not overridden) | Width of the occupancy states and `rdq_occ_max`, legal 4 to 16 | PC:117, PC:140, PC:213 |
| `BKW`, `SLOTW` | derived: 3, and 3 on granite or 4 on gabbro | `$clog2(NUM_BANKS)`, `$clog2(NUM_ENTRIES)` | PC:141-142 |

: Table PC.1: Parameters of `mc_perf_counters` and the values both controllers build

The cores pass both `NUM_ENTRIES` and `ROW_WIDTH` (Table PC.9). The value
they pass for `NUM_ENTRIES` is 8 on granite, which equals the module's own
default (PC:133), and 16 on gabbro; the module's default for `ROW_WIDTH` is 14. A value
outside a legal range stops elaboration with `$error` (PC:197-216).

The default widths are fixed by the shadow type as well: `mc_perf_stat_t` is
declared at `WIDE_W` 48, `CNT_W` 32 and `OCC_W` 16 (PKG:376-395).

| Generate block | Contents | Built in both controllers | Source |
|---|---|---|---|
| `g_mid_one` | One mid-burst bit `r_mid`; `rid_i` is named unused | Yes (`R_PER_ID` 0) | PC:440-448 |
| `g_mid_per_id` | A mid-burst bit per AXI id (2^`AXI_ID_WIDTH` bits) | No | PC:433-439 |
| `g_bad_*` | Elaboration range checks | Only on an illegal parameter | PC:197-216 |

: Table PC.2: Generate blocks inside `mc_perf_counters`

`R_PER_ID` 0 is correct for both controllers because each returns R in AR
order through its read-return ring, with no per-id release, so R bursts never
interleave (PC:96-99; `granite_core.sv:1192-1193`, `gabbro_core.sv:1462-1465`).

## The counters of `mc_perf_counters`

### Figure PC.2: mc_perf_counters: command decode, the command and AXI read counters, and their snapped shadows

![mc_perf_counters: command decode, the command and AXI read counters, and their snapped shadows](../assets/graphviz/perf_counters_cmd_axi.png)

**Source:** [perf_counters_cmd_axi.dot](../assets/graphviz/perf_counters_cmd_axi.dot)

The command stream enters at the top and is decoded once into one increment
per command kind; the AXI read taps enter beside it. Each live counter runs
for the whole window. On a snap every live counter is copied into its shadow
and cleared, and the shadows are what the registers read. The row-outcome
counters are left out of this figure; they have their own figure under
"Row outcome".

The block's fifteen outputs are the fields of `mc_perf_stat_t`
(PKG:379-395). Each is a shadow that holds the last snapped window. The
register offsets are the same in both controllers (Table PC.10).

| Field | Width | Counts | Register | Source |
|---|---|---|---|---|
| `cycles` | 48 | `aclk` cycles between the last two snaps | `PERF_CYCLES_LO` / `_HI` | PC:16, PC:477 |
| `cmd_rd` | 32 | RD and RDA accepted by the DFI plane | `PERF_CMD_RD` | PC:17, PC:247, PC:480 |
| `cmd_rda` | 32 | The RDA subset: op RDA, or RD with the AP bit | `PERF_CMD_RDA` | PC:17, PC:249-250, PC:481 |
| `cmd_wr` | 32 | WR and WRA accepted | `PERF_CMD_WR` | PC:18, PC:248, PC:482 |
| `cmd_wra` | 32 | The WRA subset: op WRA, or WR with the AP bit | `PERF_CMD_WRA` | PC:18, PC:249, PC:251, PC:483 |
| `cmd_act` | 32 | ACT on the main lane plus ACT on the row lane | `PERF_CMD_ACT` | PC:19, PC:252, PC:257, PC:484 |
| `cmd_pre` | 32 | PRE, PREA, every auto-precharge (RDA, WRA), plus row-lane PRE | `PERF_CMD_PRE` | PC:20, PC:253, PC:258-259, PC:485 |
| `row_hit` | 32 | Reads whose first bank command was their own column | `PERF_ROW_HIT` | PC:21, PC:58, PC:341, PC:486 |
| `row_empty` | 32 | Reads whose first bank command was an ACT of their row | `PERF_ROW_EMPTY` | PC:21, PC:59, PC:344-345, PC:487 |
| `row_conflict` | 32 | Reads whose first bank command was a PRE of another open row | `PERF_ROW_CONFLICT` | PC:21, PC:60-61, PC:343, PC:488 |
| `ar_stall` | 32 | Cycles with `arvalid` high and `arready` low | `PERF_AR_STALL` | PC:22, PC:431, PC:489 |
| `rdq_occ_sum` | 48 | Sum over cycles of the read bursts outstanding (AR handshake to RLAST) | `PERF_RDQ_OCC_SUM_LO` / `_HI` | PC:23, PC:478, PC:494-495 |
| `rdq_occ_max` | 16 | Most read bursts outstanding in any cycle | `PERF_RDQ_OCC_MAX` | PC:24, PC:455, PC:491 |
| `rd_lat_sum` | 48 | Sum over cycles of the read bursts with an AR handshake and no R beat yet | `PERF_RD_LAT_SUM_LO` / `_HI` | PC:25, PC:479, PC:496-497 |
| `rd_lat_cnt` | 32 | AR handshakes | `PERF_RD_LAT_CNT` | PC:26, PC:429, PC:490 |

: Table PC.3: Every counter in `mc_perf_stat_t`

Every counter saturates at its width and holds there (PC:219-231). The `_HI`
registers carry bits 47:32 of the 48-bit counters. A command counter can take
more than one event in a cycle (a main-lane ACT and a row-lane ACT in the same
word), so the increment is a small number, not a bit (PC:194, PC:256-259).

### Command counts

The command counters count the scheduler's command stream where the DFI plane
accepts it: `cmd_fire_i` is the stream's valid and ready (PC:44-50,
PC:150-153). The row lane's ACT and PRE ride in the same word and count
through `cmd2_act_i` and `cmd2_pre_i`, which are qualified by `cmd_fire_i`
inside the block (PC:154-156, PC:257-259). A core without a row lane ties
them to 0; both cores gate them with their `DUAL_ISSUE` parameter (Table
PC.9).

`cmd_ap_i` makes a column with the AP bit count as RDA or WRA whatever its op
code (PC:249).

The count is taken in `aclk`, before the DFI plane, so it does not depend on
the DFI clock crossing or on the memory type's command formatter. Every
command accepted there reaches the DFI pins one to one when the build has one
sub-command per column (`N_SUBCMD` 1); with more, the column counts are
scheduler columns, not DFI sub-columns (PC:44-48, PC:121-122). Both
controllers resolve `N_SUBCMD` to 1 at their default geometry (Table PC.9).

The stream is the scheduler plane's whole output. Initialization commands
enter the scheduler plane through its init port
(`granite_core.sv:921-924`, `gabbro_core.sv:1134`), and refresh commands
leave on the same stream, but only the RD, WR, ACT and PRE classes have
counters (PC:247-253).

### Row outcome

#### Figure PC.3: mc_perf_counters row outcome: three registered stages from the picked command to the hit, miss and conflict counters

![mc_perf_counters row outcome: three registered stages from the picked command to the hit, miss and conflict counters](../assets/graphviz/perf_counters_row_outcome.png)

**Source:** [perf_counters_row_outcome.dot](../assets/graphviz/perf_counters_row_outcome.dot)

Follow the three stages downward: the command is registered, then matched
against the read head of its bank, then counted. Because of those stages the
row-outcome shadows take the snap two cycles after the other shadows, so a
read classified just before the snap is still counted in the window it
belongs to.

Each read is classified once, at the pick, by the first command that fires on
its bank on its behalf while it is that bank's read head (PC:52-57):

- its own column: a hit;
- an ACT of its row: an empty;
- a PRE of another open row (a main-lane or row-lane PRE, a PREA on an open
  bank, or a write column's auto-precharge) while the record's hit flag is 0:
  a conflict (PC:58-61, PC:272-273, PC:318-321).

A PRE of the read's own open row (refresh, page timeout, the write side) does
not classify it; the read then takes an ACT of its row and counts as an empty.
An ACT of another row does not classify it either; the read then needs a PRE
and counts as a conflict. This is the pick's view, not the DFI stream's, where
the same PRE and ACT pair would read as a conflict (PC:76-80).

| Port | Meaning | Source |
|---|---|---|
| `pick_i` (`mc_pick_evt_t`) | The command as the pick core fires it into the release FIFO, and the row lane beside it | PC:159, PKG:434-449 |
| `rd_head_i` | Each bank's read-head record | PC:160 |
| `rd_head2_i` | Each bank's second record (the pick core's pop shadow) | PC:161 |
| `rd_slot_row_i` | The store's per-slot rows, `NUM_ENTRIES` x `ROW_WIDTH` bits | PC:162, PC:289-294 |
| `rd_issue_i`, `rd_issue_slot_i` | A read column issued, and its slot | PC:163-164 |
| `bank_open_i` | Rank 0's open-bank image | PC:165 |

: Table PC.4: Row-outcome inputs of `mc_perf_counters`

The classification reads the pick event, not the command stream, because the
stream trails the pick by the release delay and the classification needs the
pick core's state of the same cycle (PC:48-55, PKG:434-438).

**Which record.** With `HEAD_LAG` 1 the head record still shows the popped
head in the cycle after a read column on that bank, and the pick core decodes
the second record then. The block does the same: for a bank that had a read
column in the cycle before (`r_rdcol_q`), it reads `rd_head2_i`
(PC:62-67, PC:280-285, PC:402).

**One bit per slot.** `r_done` holds one "classified" bit per store slot. A
row command for the head sets the head's slot. The slot's column clears it,
and counts a hit only if it was clear (PC:68-70, PC:337-345, PC:415-423). The
bit is per slot, not per bank, so that a store able to issue a read past the
head would leave the head's classification with the head (PC:70-72). In one
cycle up to `NUM_BANKS` reads can take an empty or a conflict, so those two
increments are popcounts (PC:349-357).

**Pipeline.** Three register stages (PC:81-90):

- Stage 0 registers the pick's command classes, bank and row for both lanes,
  each bank's record fields (valid, hit, slot), the bank image and the read
  issue, as they stand (PC:296-303, PC:387-405).
- Stage 1 computes, per bank, "a PRE of another open row fired for a valid
  head" and "an ACT of the head's row fired", with the head's slot. The ACT
  test compares the slot's row with the ACT's row (PC:305-331, PC:406-412).
  Stage 1 reads the slot rows a cycle after the pick; a slot that is a bank's
  head at the pick is live, so its row has not changed (PC:88-90).
- Stage 2 reads `r_done`, counts, and updates it (PC:334-357, PC:415-423).

The three row counters therefore run two register stages behind the others.

**Equality with `cmd_rd`.** Row outcomes are taken at the pick and `cmd_rd`
at the DFI plane's accept, up to the release delay later. So
`row_hit + row_empty + row_conflict` equals `cmd_rd` exactly only when, at
both snaps, no read is part-way (classified, not yet issued) and the release
FIFO is empty (PC:72-75).

### AXI read side

`arvalid_i`, `arready_i`, `rvalid_i`, `rready_i`, `rlast_i` and `rid_i` are
the AXI read channels at the core boundary (PC:167-173).

Two occupancy states are kept, each `OCC_W` bits (PC:239-241):

- `r_rd_out`: bursts with an AR handshake and no RLAST yet. `rdq_occ_sum`
  adds it every cycle and `rdq_occ_max` is its running maximum
  (PC:478, PC:491, PC:494-495).
- `r_nofirst`: bursts with an AR handshake and no R beat yet. `rd_lat_sum`
  adds it every cycle (PC:479, PC:496-497).

Both states hold at all-ones instead of wrapping (PC:492-497).

Mean read latency, from the AR handshake to the first R handshake, is
`rd_lat_sum / rd_lat_cnt` when every read of the window has completed. This
is Little's law: the sum does not care which read a first beat belongs to, so
R need not be in AR order. It needs only that a burst's first beat is
recognisable, which is what `R_PER_ID` selects (PC:92-99, PC:442-446).

## `PERF_CTRL.snap` and reading a window

`snap_i` is a single-cycle pulse from `PERF_CTRL.snap`, a write-only
single-pulse field (PC:147-148; Table PC.10). Both blocks take the same pulse.

In the snap cycle:

- every shadow takes its live counter, which holds the cycles before the snap
  cycle;
- every live counter restarts with this cycle's increment.

So no event is lost or counted twice across a snap, and `cycles` reads exactly
the snap-to-snap distance (PC:28-32, PC:450-453, PC:477-490, PC:502-530). The
running maximum restarts from 0 and takes the snap cycle's value (PC:454-455,
PC:491). The two occupancy states are not counters, and a snap does not touch
them (PC:32-33, PC:239-241).

The three row-outcome counters run two register stages behind the others.
Their live counters restart, and their shadows load, on a twice-delayed snap,
`r_snap_q2`, so an event of cycle t still lands in the window that holds
cycle t and every counter shares the same window edges (PC:34-38, PC:413-414,
PC:486-488, PC:532-542).

Because those three shadows load two cycles after the others, a `PERF_*` read
must come 4 or more `aclk` cycles after the snap write. The PeakRDL
passthrough interface acknowledges a read in its request cycle and never
stalls, so a back-to-back read could return the previous window's row
counters. Any APB, AXI-Lite or UART host path is slower than that (PC:38-42).

The software sequence is (`granite_csr.rdl:872-876`,
`gabbro_csr.rdl:696-700`):

1. Write `PERF_CTRL.snap` = 1 to open a window, and discard what the shadows
   now hold.
2. Run the traffic.
3. Write `PERF_CTRL.snap` = 1 again to close the window.
4. Read the `PERF_*` registers. A `_LO` / `_HI` pair cannot tear, because the
   shadows do not change until the next snap.

## Interfaces of `mc_perf_counters`

| Group | Signals | Neighbour | Source |
|---|---|---|---|
| Clock, reset | `aclk`, `aresetn` | core | PC:144-145 |
| Snap | `snap_i` | `PERF_CTRL.snap`, through the top and the core's `perf_snap_i` | PC:148 |
| Command stream | `cmd_fire_i`, `cmd_op_i`, `cmd_ap_i`, `cmd2_act_i`, `cmd2_pre_i` | scheduler plane to DFI plane | PC:151-156 |
| Row outcome | Table PC.4 | scheduler plane, store | PC:159-165 |
| AXI read | `arvalid_i`, `arready_i`, `rvalid_i`, `rready_i`, `rlast_i`, `rid_i` | core AXI port | PC:168-173 |
| Counters | 15 registered outputs, `cycles_o` to `rd_lat_cnt_o`; the core connects each to the field of the same name in its `perf_stat_o` | top, `PERF_*` registers | PC:176-190 |

: Table PC.5: Interfaces of `mc_perf_counters`

All fifteen outputs are registers (PC:502-542). Every input is used
combinationally or registered inside the block; none is passed through.

## The pool-age and queue-depth counters, `mc_age_perf_counters`

### Figure PC.4: mc_age_perf_counters: the store events in, the thirteen pool-age and queue-depth counters, and their shadows

![mc_age_perf_counters: the store events in, the thirteen pool-age and queue-depth counters, and their shadows](../assets/graphviz/perf_age_counters.png)

**Source:** [perf_age_counters.dot](../assets/graphviz/perf_age_counters.dot)

The store's event word enters at the top. The age events are classified on
one side and the queue depths are compared on the other, and both feed one
rank of live counters with their shadows below; the two thresholds from
`PERF_QDEPTH_CFG` reach only the two over-threshold counters. The snap is the
same pulse that `mc_perf_counters` takes, so both blocks close the same
window.

The block was added on 2026-12-26 at the Micro Architect's request
(memory-controllers MC-058) to measure how often more than one entry sits at
age 0, in the controller's own counters. The queue-depth counters were added
the same day, to size the bank queues per direction from what a run actually
used (APC:8-14, APC:45-52). The block rides the same generate parameter and
the same snap as `mc_perf_counters`.

The store's age rule gives each entry an age one above the pool's youngest,
so while retirements go oldest first one queue head is at age 0. A retirement
of a head that is not at age 0 leaves the entry at 0 where it is and can bring
the entry at 1 down beside it (APC:16-20, FS:1546-1548). There is a second way
for two heads to be at age 0 together: an AW and an AR accepted in the same
cycle are given the same age and tie (FS:1277-1278), so they reach age 0
together with every retirement in age order. The counters do not tell the two
cases apart. The age is `$clog2(2 x NUM_ENTRIES)` bits wide, 4 bits on granite at 8
entries and 5 bits on gabbro at 16, enough for the rank of an entry among the live entries of both
directions (FS:515-517). The age rule itself is described in the store chapter
of this book.

### What the store exports

`mc_bank_fifo_store` drives `age_evt_o`, an `mc_age_evt_t` (FS:314-318,
PKG:397-414). It is decoded from register vectors that reload every cycle,
with no enable and no hold: the per-queue pops, the per-queue head age-0
flags, the per-queue second-record (head2) age-0 flags, the deepest queue per
direction, and the push strobe and pre-push depth per direction
(FS:1552-1602). The events therefore reach the counters one register behind
the store's own cycle (PKG:397-399).

| Field | Width | Meaning | Source |
|---|---|---|---|
| `ret` | 1 | A retirement (a bank-queue pop) in the cycle before | FS:1595-1596, FS:1604 |
| `ret_at0` | 1 | The popped head's age-0 flag was up | FS:1597-1598, FS:1605 |
| `heads0` | 6 | Queue heads at age 0, both directions: 0 to 2 x `NUM_BANKS`, so 0 to 16 in both controllers | FS:1614-1616 |
| `h2_any0` | 1 | One or more second records (head2, the first peek position) at age 0 | FS:1570-1571, FS:1599-1600, FS:1606 |
| `ret_h2_at0` | 1 | The popped queue's second record was at age 0 as well | FS:1607 |
| `wq_depth`, `rq_depth` | 6 each | Entries in the deepest write / read bank queue, from the store's own occupancy counts | FS:1560-1567, FS:1589-1590, FS:1608-1609 |
| `wq_push`, `rq_push` | 1 each | A write / read record entered a bank queue | FS:1593-1594, FS:1610, FS:1612 |
| `wq_push_depth`, `rq_push_depth` | 6 each | Entries that queue already held before the push | FS:1591-1592, FS:1611, FS:1613 |

: Table PC.6: `mc_age_evt_t`, the store's pool-age and queue-depth events

With the store's `HAS_AGE` at 0 the pop and age-flag registers load 0. The
queue-depth registers still run, because they come from the occupancy counts
(FS:1554-1558, FS:1570-1571, FS:1589-1598). The second-record flags also need
the store's `HEAD2_EN` at 1; at 0 they load 0 (FS:1570-1571). Both controllers
build `HAS_AGE` 1 and `HEAD2_EN` 1 by default (Table PC.9).

Nothing in the store reads the event word. A build that leaves it unread (the
generate parameter at 0) is expected to carry no logic for it after synthesis
(FS:314-317). This has not been confirmed by a synthesis report (open
question 5).

Only the per-bank FIFO store drives the event word. Every other store backend
a core can select ties it to 0 (Table PC.9).

### The counters

Each event counter is a 32-bit saturating accumulator with one load term; the
three maxima are 8-bit running maxima (APC:98-104, APC:120-160). The shadows
are an `mc_age_perf_stat_t` (PKG:416-432).

| Counter | Register | Increments when | Source |
|---|---|---|---|
| `ret` | `PERF_AGE_RET` | A retirement: one per column command | APC:112, APC:150 |
| `ret_ooo` | `PERF_AGE_RET_OOO` | A retirement of a head not at age 0 while another head was at age 0: the pick passed over the oldest (out of age order) | APC:113, APC:151 |
| `ret_tie` | `PERF_AGE_RET_TIE` | A retirement of a head at age 0 while two or more heads were at age 0: the pick's rotation chose among them | APC:115, APC:153 |
| `cyc_any0` | `PERF_AGE_CYC_ANY0` | Each cycle with one or more heads at age 0 | APC:110, APC:154 |
| `cyc_multi0` | `PERF_AGE_CYC_MULTI0` | Each cycle with two or more heads at age 0 | APC:111, APC:155 |
| `heads0_max` | `PERF_AGE_HEADS0_MAX` (bits 7:0) | Running maximum of the heads at age 0 in a cycle | APC:122-124, APC:158 |
| `ret_none0` | `PERF_AGE_RET_NONE0` | A retirement while no head was at age 0 (see below) | APC:114, APC:152 |
| `ret_h2_0` | `PERF_AGE_RET_H2_0` | A retirement of a queue whose second record was at age 0 as well: after the pop that queue still shows an aged head | APC:108, APC:156 |
| `cyc_h2_0` | `PERF_AGE_CYC_H2_0` | Each cycle with one or more second records at age 0: two entries of one queue at age 0 | APC:109, APC:157 |
| `wq_depth_max` | `PERF_QDEPTH_WR_MAX` (bits 7:0) | Running maximum of the deepest write bank queue | APC:127, APC:148 |
| `rq_depth_max` | `PERF_QDEPTH_RD_MAX` (bits 7:0) | Running maximum of the deepest read bank queue | APC:128, APC:149 |
| `wq_over` | `PERF_QDEPTH_WR_OVER` | A write push into a queue that already held `PERF_QDEPTH_CFG.wr_thresh` entries or more | APC:117, APC:146 |
| `rq_over` | `PERF_QDEPTH_RD_OVER` | A read push into a queue that already held `PERF_QDEPTH_CFG.rd_thresh` entries or more | APC:118, APC:147 |

: Table PC.7: Every counter in `mc_age_perf_stat_t`

Every retirement falls in exactly one of three groups: the head was at age 0
(`ret` minus the other two), `ret_ooo`, or `ret_none0` (APC:60, APC:113-114).
`ret_tie` is the part of the at-age-0 retirements that had company.

**The second record.** Inside one queue the ages rise from head to tail, so a
second record at age 0 means the head is at age 0 too: two entries of the same
bank queue are aged (FS:1548-1550). The head counters cannot see that, because
they count one flag per queue, and it matters to the pick's cost function
because the pick reads both records.

**Why `ret_none0` exists.** The store's retirement strobe is a register
(`r_age_dec`, FS:1298-1305), so the ages step one cycle after a pop. A
retirement in the very next cycle sees the flags from before the step: the
pool's oldest entry still shows age 1 and no head is flagged. In that cycle
the pick has no aged head to prefer, so the retirement is neither in nor out
of age order by the flags the pick reads (APC:62-68). Back-to-back columns do
this.

**Bank-queue depth.** The last four rows of Table PC.7 size the bank queues
per direction. `PERF_QDEPTH_WR_MAX` and `PERF_QDEPTH_RD_MAX` read the deepest
a write queue and a read queue got in the window. `PERF_QDEPTH_CFG` names a
depth under test per direction (`wr_thresh` bits 7:0, `rd_thresh` bits 15:8,
both reset 8), and the two `OVER` counters count the pushes that found their
queue already holding that many entries: the pushes a queue of that depth
would have refused. The threshold is compared against the pre-push depth and
changes no behaviour (APC:45-52, APC:87-89, APC:117-118). In both controllers
each bank queue is 8 deep. On granite that is the pool (`NUM_ENTRIES` 8,
`BANK_FIFO_DEPTH` 0), so a queue never refuses a record the pool has a slot
for. On gabbro the pool is 16 and `BANK_FIFO_DEPTH` is 8, so a record can
wait for room in its bank queue while the pool still has free slots
(Table PC.9). At 8 deep a
push finds at most 7 entries in its queue (the store admits only into a queue
holding fewer than 8, FS:738-740), so at the reset thresholds of 8 the two
`OVER` counters stay at 0; a threshold has to be set below 8 to count
anything.

### Snap behaviour

The snap is the same `PERF_CTRL.snap` pulse and behaves as on
`mc_perf_counters`: in the snap cycle each shadow takes its live value and
each live counter restarts from that cycle's increment; the three maxima
restart from 0 and take that cycle's value (APC:124-128, APC:146-158,
APC:163-181). All thirteen shadows load in the snap cycle itself; none uses a
delayed snap, so the 4-cycle read rule comes only from the row counters of
`mc_perf_counters`.

The events arrive one register late, so this block's window edges sit one
cycle after the command counters of `mc_perf_counters` (APC:54-58). A snap
taken on a quiet controller sees no difference.

### Interfaces

| Group | Signals | Neighbour | Source |
|---|---|---|---|
| Clock, reset | `aclk`, `aresetn` | core | APC:81-82 |
| Snap | `snap_i` | `PERF_CTRL.snap`, the same net as `mc_perf_counters` | APC:85 |
| Thresholds | `wr_thresh_i`, `rd_thresh_i` (8 bits each) | `PERF_QDEPTH_CFG`, through the top and the core's `perf_qd_wr_thresh_i` / `perf_qd_rd_thresh_i` | APC:88-89 |
| Events | `evt_i` (`mc_age_evt_t`) | the store's `age_evt_o` | APC:92 |
| Counters | `stat_o` (`mc_age_perf_stat_t`), registered | top, `PERF_AGE_*` and `PERF_QDEPTH_*` registers | APC:95, APC:163-181 |

: Table PC.8: Interfaces of `mc_age_perf_counters`

## Per controller

The parameters `NUM_BANKS`, `NUM_ENTRIES`, `AXI_ID_WIDTH`, `HEAD_LAG` and
`R_PER_ID` resolve to the same values in both controllers; `ROW_CLASS_EN`,
`CNT_W`, `WIDE_W` and `OCC_W` are left at the module defaults in both. Only
`ROW_WIDTH` follows the device. The port connections are the same expressions
on the same net names in both cores. The CSR names, offsets, fields and reset
values are identical; only the RDL line numbers differ.

| Item | granite | gabbro |
|---|---|---|
| Instance of `mc_perf_counters` | `granite_core.g_perf.u_perf` (`granite_core.sv:1195-1239`) | `gabbro_core.g_perf.u_perf` (`gabbro_core.sv:1467-1511`) |
| Instance of `mc_age_perf_counters` | `granite_core.g_perf.u_age_perf` (`granite_core.sv:1242-1250`) | `gabbro_core.g_perf.u_age_perf` (`gabbro_core.sv:1514-1522`) |
| Generate gate | `GRANITE_PERF_CNT`, default 0 in core and top (`granite_core.sv:111`, `:1194`; `granite_top_geared.sv:65`, passed at `:541`) | `GABBRO_PERF_CNT`, default 0 in core and top (`gabbro_core.sv:128`, `:1466`; `gabbro_top_geared.sv:91`, passed at `:690`) |
| Gate at 0 | `g_no_perf` drives `perf_stat_o` and `perf_age_stat_o` to 0 and names the unread inputs unused (`granite_core.sv:1251-1256`) | The same (`gabbro_core.sv:1523-1528`) |
| `NUM_BANKS` | `NUM_BANKS` = 8 (`granite_core.sv:1196`, `:36`) | `NUM_BANKS` = `GABBRO_NUM_BANKS` = 8 (`gabbro_core.sv:1468`, `:67`; `gabbro_pkg.sv:32`) |
| `ROW_WIDTH` | `ROW_WIDTH` = 14 by default (`granite_core.sv:1197`, `:37`); 13 on the Nexys A7 rig (`granite_char_harness.sv:32`, `granite_char_macro.sv:46`) | `ROW_WIDTH` = `GABBRO_ROW_WIDTH` = 15 (`gabbro_core.sv:1469`, `:68`; `gabbro_pkg.sv:33`) |
| `NUM_ENTRIES` | `NUM_ENTRIES` = `CFG_NUM_ENTRIES` = 8 (16 until 2026-12-29, memory-controllers MC-065), the scheduler settings file's value since 2026-12-28, equal to `GRANITE_SEAM_N` (`granite_core.sv:1198`, `:43`; `granite_pkg.sv:37`) | `NUM_ENTRIES` = `CFG_NUM_ENTRIES` = 16 (the second ruling of 2026-12-29 kept gabbro at 16, with a `DRIFT` comment against granite's 8), equal to `GABBRO_SEAM_N` (`gabbro_core.sv:1470`, `:74`; `gabbro_pkg.sv:61`) |
| `AXI_ID_WIDTH` | `IW` = `AXI_ID_WIDTH` = 8 (`granite_core.sv:1199`, `:157`, `:33`) | `IW` = `AXI_ID_WIDTH` = 8 (`gabbro_core.sv:1471`, `:184`, `:61`) |
| `HEAD_LAG` | constant 1 (`granite_core.sv:1200`) | constant 1 (`gabbro_core.sv:1472`) |
| `R_PER_ID` | constant 0 (`granite_core.sv:1201`) | constant 0 (`gabbro_core.sv:1473`) |
| `snap_i` | `perf_snap_i` (`granite_core.sv:245`, `:1205`, `:1245`) from `PERF_CTRL.snap` (`granite_top_geared.sv:662`) | `perf_snap_i` (`gabbro_core.sv:314`, `:1477`, `:1517`) from `PERF_CTRL.snap` (`gabbro_top_geared.sv:823`) |
| Command taps | `w_cmd_v && w_cmd_rdy`, `w_cmd_op`, `w_cmd_ap`, `DUAL_ISSUE && w_cmd2_act`, `DUAL_ISSUE && w_cmd2_pre` (`granite_core.sv:1206-1210`); `DUAL_ISSUE` default 1 (`:74`) | The same expressions (`gabbro_core.sv:1478-1482`); `DUAL_ISSUE` default 1 (`:86`) |
| Row-outcome taps | `w_pick_evt` (declared `:411`, driven by the scheduler plane's `pick_evt_o`, `:958`), `w_rd_head`, `w_rd_head2`, `w_rd_sch_row`, `w_rd_issue_v && w_rd_issue_rdy`, `w_rd_issue_slot`, `w_bank_row_active[0]` (`granite_core.sv:1211-1217`) | The same nets: `w_pick_evt` (declared `:498`, driven `:1173`), and the rest (`gabbro_core.sv:1483-1489`) |
| AXI read taps | The core's `s_axi_ar*` / `s_axi_r*` (`granite_core.sv:1218-1223`) | The core's `s_axi_ar*` / `s_axi_r*` (`gabbro_core.sv:1490-1495`), which are the DFI-word side of the top's width converter, not the host port (`gabbro_core.sv:1462-1463`) |
| Thresholds | `perf_qd_wr_thresh_i`, `perf_qd_rd_thresh_i` (`granite_core.sv:246-247`, `:1246-1247`) from `PERF_QDEPTH_CFG` (`granite_top_geared.sv:663-664`) | The same (`gabbro_core.sv:315-316`, `:1518-1519`; `gabbro_top_geared.sv:824-825`) |
| Event word | `w_age_evt` (`granite_core.sv:613`, `:1248`), driven by `g_fifo_store.u_fifo_store.age_evt_o` (`:692`): the storage-plane passes the store core's event word straight out (SBF:144, SBF:342) | `w_age_evt` (`gabbro_core.sv:504`, `:1520`), driven by `g_fifo_store.u_fifo_store.age_evt_o` (`:784`), the same pass-through |
| Store backends that drive the event word 0 | none; every buildable value is the FIFO store (`granite_core.sv:63`) | none; the default is 1 (`gabbro_core.sv:92`) |
| Store `HAS_AGE` | default 1 (`granite_core.sv:93`, passed `:621`) | default 1 (`gabbro_core.sv:112`, passed `:713`) |
| Store `HEAD2_EN` | default 1 (`granite_core.sv:78`, passed `:619`) | default 1 (`gabbro_core.sv:98`, passed `:711`) |
| Bank-queue depth | `BANK_FIFO_DEPTH` 0 = `NUM_ENTRIES` (`granite_core.sv:77`, passed `:618`) | `BANK_FIFO_DEPTH` 8 since 2026-12-29 (`gabbro_core.sv:97`, passed `:709`) |
| Shadows to the top | `perf_stat_o` -> `w_perf`, `perf_age_stat_o` -> `w_perf_age` (`granite_core.sv:248-249`; `granite_top_geared.sv:372-373`, `:665-666`) | The same names (`gabbro_core.sv:317-318`; `gabbro_top_geared.sv:302-303`, `:826-827`) |
| Shadows to the register block | `granite_top_geared.sv:415-446` (`PERF_INFO.built` at `:413`) | `gabbro_top_geared.sv:546-577` (`PERF_INFO.built` at `:543`) |
| `DFI_RATE`, `N_SUBCMD` | `DFI_RATE` 2 (`granite_core.sv:39`); `N_SUBCMD` = 1 when `DFI_RATE` does not exceed the burst length (`:149`), which holds at the core defaults and on the Nexys A7 rig | `DFI_RATE` 4 (`gabbro_core.sv:70`, `gabbro_pkg.sv:35`); `N_SUBCMD` 1 (`:166`, `:1400`) |
| What the command count precedes | The DDR2 / LPDDR2 formatter, so the count is the same for both memory types and for either `DFI_CDC_EN` setting (`granite_core.sv:1183-1187`) | The DFI plane, so the count is the same for either `DFI_CDC_EN` setting (`gabbro_core.sv:1451-1456`) |

: Table PC.9: The two instances, parameter by parameter and tap by tap

### diorite

diorite builds the same two blocks behind `DIORITE_PERF_CNT`, with gabbro's taps. Table PC.14 gives its values against the same items as the table above; no measurement of the counters on diorite is recorded in this book (the gate defaults to 0).

| Item | diorite |
|---|---|
| Instance of `mc_perf_counters` | `diorite_core.g_perf.u_perf` (`diorite_core.sv:1457-1501`) |
| Instance of `mc_age_perf_counters` | `diorite_core.g_perf.u_age_perf` (`diorite_core.sv:1502-1510`) |
| Generate gate | `DIORITE_PERF_CNT`, default 0 in core and top (`diorite_core.sv:129`, `:1456`; `diorite_top_geared.sv:90`, passed at `:699`) |
| Gate at 0 | `g_no_perf` drives `perf_stat_o` and `perf_age_stat_o` to 0 and names the unread inputs unused (`diorite_core.sv:1511-1516`) |
| `NUM_BANKS` | 16, the flat {BG, BA} (`diorite_core.sv:1458`, `:87`; `diorite_pkg.sv:40`). The per-bank row-outcome state is 16 wide |
| `ROW_WIDTH` | 15 (`diorite_core.sv:1459`, `:89`; `diorite_pkg.sv:42`) |
| `NUM_ENTRIES` | `CFG_NUM_ENTRIES` = 16, a `DRIFT` line against granite's 8 (`diorite_core.sv:1460`, `:96`; `diorite_sched_cfg.svh:18`) |
| `AXI_ID_WIDTH` | `IW` = 8 (`diorite_core.sv:1461`) |
| `HEAD_LAG`, `R_PER_ID` | constants 1 and 0 (`diorite_core.sv:1462-1463`) |
| `snap_i`, thresholds | `perf_snap_i`, `perf_qd_wr_thresh_i`, `perf_qd_rd_thresh_i` (`diorite_core.sv:309-311`, `:1467`, `:1505-1507`) from `PERF_CTRL.snap` and `PERF_QDEPTH_CFG` (`diorite_top_geared.sv:844-846`) |
| Command taps | `w_cmd_v && w_cmd_rdy`, `w_cmd_op`, `w_cmd_ap`; the row-lane taps `cmd2_act_i` and `cmd2_pre_i` are tied 0 because `mc_dfi_4p0_plane` has no row lane (`diorite_core.sv:1468-1472`; memory-controllers MC-066). `PERF_CMD_ACT` and `PERF_CMD_PRE` therefore count the main lane only, which is the only lane diorite has |
| Row-outcome taps | `w_pick_evt` (declared `:480`, driven by the scheduler plane's `pick_evt_o`, `:1233`), `w_rd_head`, `w_rd_head2`, `w_rd_sch_row`, `w_rd_issue_v && w_rd_issue_rdy`, and `w_bank_row_active[0]` (`diorite_core.sv:1473-1479`) |
| Event word | `w_age_evt` (`diorite_core.sv:482`, `:1508`), driven by `g_fifo_store.u_fifo_store.age_evt_o` (`:755`) |
| Store `HAS_AGE`, `HEAD2_EN`, `BANK_FIFO_DEPTH` | 1, 1 and 8 (`diorite_core.sv:122`, `:111`, `:110`) |
| Shadows to the register block | `diorite_top_geared.sv:552-586` (`PERF_INFO.built` at `:552`) |
| Register block | `PERF_*` at 0x300-0x384, the same offsets and fields as granite and gabbro (`diorite_csr.rdl:701-914`; generated map `regs/generated/docs/diorite_csr.md`) |
| `heads0` range | 0 to 32 (2 x 16 banks), not 0 to 16: the diorite RDL still says "0 .. 16" (`diorite_csr.rdl:862`); the field is 8 bits (`:863`), so it holds the value |
| What the command count precedes | The DFI 4.0 plane `mc_dfi_4p0_plane`, one command per DFI cycle (MC-066) |

: Table PC.14: The performance counters in diorite

The `gabbro_pkg.sv` and `granite_pkg.sv` cited above are
`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv` and
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv`. The two
granite rig files are under
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/`.

### Registers

The register names, offsets, field layouts and reset values are the same in
granite and gabbro, and in diorite (Table PC.14 names diorite's RDL lines). The field-by-field description is in the Registers chapter
of this book.

| Register | Offset (both) | Field, bits | Access and reset | `granite_csr.rdl` | `gabbro_csr.rdl` |
|---|---|---|---|---|---|
| `PERF_CTRL` | 0x300 | `snap` [0] | write-only single pulse, reset 0 | 1036-1042 | 727-733 |
| `PERF_INFO` | 0x304 | `built` [0] | read-only, driven with the generate parameter | 1044-1049 | 735-740 |
| `PERF_CYCLES_LO` / `_HI` | 0x308 / 0x30C | `VAL` [31:0] / [15:0] | read-only shadow, 0 after reset | 1055, 1062 | 746, 753 |
| `PERF_CMD_RD` | 0x310 | `VAL` [31:0] | read-only shadow, 0 after reset | 1068 | 759 |
| `PERF_CMD_RDA` | 0x314 | `VAL` [31:0] | as above | 1074 | 765 |
| `PERF_CMD_WR` | 0x318 | `VAL` [31:0] | as above | 1080 | 771 |
| `PERF_CMD_WRA` | 0x31C | `VAL` [31:0] | as above | 1086 | 777 |
| `PERF_CMD_ACT` | 0x320 | `VAL` [31:0] | as above | 1092 | 783 |
| `PERF_CMD_PRE` | 0x324 | `VAL` [31:0] | as above | 1098 | 789 |
| `PERF_ROW_HIT` | 0x328 | `VAL` [31:0] | as above | 1104 | 795 |
| `PERF_ROW_EMPTY` | 0x32C | `VAL` [31:0] | as above | 1110 | 801 |
| `PERF_ROW_CONFLICT` | 0x330 | `VAL` [31:0] | as above | 1116 | 807 |
| `PERF_AR_STALL` | 0x334 | `VAL` [31:0] | as above | 1122 | 813 |
| `PERF_RDQ_OCC_SUM_LO` / `_HI` | 0x338 / 0x33C | `VAL` [31:0] / [15:0] | as above | 1128, 1135 | 819, 826 |
| `PERF_RDQ_OCC_MAX` | 0x340 | `VAL` [15:0] | as above | 1142 | 833 |
| `PERF_RD_LAT_SUM_LO` / `_HI` | 0x344 / 0x348 | `VAL` [31:0] / [15:0] | as above | 1148, 1155 | 839, 846 |
| `PERF_RD_LAT_CNT` | 0x34C | `VAL` [31:0] | as above | 1161 | 852 |
| `PERF_AGE_RET` | 0x350 | `VAL` [31:0] | as above | 1171-1175 | 856-860 |
| `PERF_AGE_RET_OOO` | 0x354 | `VAL` [31:0] | as above | 1177-1181 | 862-866 |
| `PERF_AGE_RET_TIE` | 0x358 | `VAL` [31:0] | as above | 1183-1187 | 868-872 |
| `PERF_AGE_CYC_ANY0` | 0x35C | `VAL` [31:0] | as above | 1189-1193 | 874-878 |
| `PERF_AGE_CYC_MULTI0` | 0x360 | `VAL` [31:0] | as above | 1195-1199 | 880-884 |
| `PERF_AGE_HEADS0_MAX` | 0x364 | `VAL` [7:0], reserved [31:8] | as above | 1201-1206 | 886-891 |
| `PERF_AGE_RET_NONE0` | 0x368 | `VAL` [31:0] | as above | 1208-1212 | 893-897 |
| `PERF_AGE_RET_H2_0` | 0x36C | `VAL` [31:0] | as above | 1214-1218 | 899-903 |
| `PERF_AGE_CYC_H2_0` | 0x370 | `VAL` [31:0] | as above | 1220-1224 | 905-909 |
| `PERF_QDEPTH_CFG` | 0x374 | `wr_thresh` [7:0], `rd_thresh` [15:8] | read-write, reset 8 and 8 | 1226-1231 | 911-916 |
| `PERF_QDEPTH_WR_MAX` | 0x378 | `VAL` [7:0] | read-only shadow, 0 after reset | 1233-1237 | 918-922 |
| `PERF_QDEPTH_RD_MAX` | 0x37C | `VAL` [7:0] | as above | 1239-1243 | 924-928 |
| `PERF_QDEPTH_WR_OVER` | 0x380 | `VAL` [31:0] | as above | 1245-1249 | 930-934 |
| `PERF_QDEPTH_RD_OVER` | 0x384 | `VAL` [31:0] | as above | 1251-1255 | 936-940 |

: Table PC.10: The `PERF_*` registers, with the RDL lines in each controller

The read-only fields are hardware-written with no storage in the register
block, so "0 after reset" is the reset value of the shadows in the counter
blocks (PC:503-515, PC:533-536; APC:164-165), or the tie-off when the blocks
are not built.

On a build without the counters `PERF_INFO.built` reads 0 and every read-only
`PERF_*` register reads 0. `PERF_QDEPTH_CFG` is a plain read-write register in
the register block; it keeps what software writes on any build, and has no
effect without the counters.

On the gabbro board build `PERF_QDEPTH_CFG` is a false path, like the other
configuration registers: it is in the false-path list of the Genesys2
constraints
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/fpga/constraints/timing.xdc:37-38`).
Software must therefore write it before it opens a window, not while one is
running. granite's board constraints list it too
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/fpga/constraints/ddr2_char_top.xdc:354-355`);
no granite bitstream builds the counters, so the register drives no logic
there. `PERF_CTRL` is in neither list and stays timed.

### Builds and tests that turn the counters on

| Build or test | granite | gabbro |
|---|---|---|
| Core and top defaults | 0 (`granite_core.sv:111`, `granite_top_geared.sv:65`) | 0 (`gabbro_core.sv:128`, `gabbro_top_geared.sv:91`) |
| Core testbench | 0: the `granite_core` tests pass no `GRANITE_PERF_CNT`, so the core default holds (`perf-efficient-ip/granite-ddr2-lpddr2/dv/tests/top/test_granite_core.py:629-652`) | 0: snap tied low, shadows read 0 (`perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tb/gabbro_core_tb.sv:225-228`) |
| Top-level DV perf test | 1, with `DFI_CDC_EN` 0: `test_granite_top_perf` (`perf-efficient-ip/granite-ddr2-lpddr2/dv/tests/top/test_granite_top_perf.py:318`) | 1, with `DFI_CDC_EN` 0: `test_gabbro_top_perf` (`perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tests/top/test_gabbro_top_perf.py:286`) |
| Char harness and macro, as modules | 0 by default (`granite_char_harness.sv:71`, `granite_char_macro.sv:62`) | 0 by default (`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_harness.sv:91`, `gabbro_char_macro.sv:92` in the same directory) |
| UART simulation top of the rig | 0 by default (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/dv/tb/granite_char_uart_tb_top.sv:78`); the 285-cell char perf proxy sets it to 1 when the tree's TB top has the parameter (`research-ip/pumice-ddr2-lpddr2/dv/tests/perf/test_pumice_char_perf.py:636-642`) | 1 by default, the board build's value (`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/dv/tb/gabbro_char_uart_tb_top.sv:30-31`) |
| Board build | 0 on every Nexys A7 bitstream: no build file overrides the harness default | 1 by default on the Genesys2 build: the build Makefile exports it and `create_project.tcl` passes it as the top's generic (under `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/`: `Makefile:45-49`, `fpga/tcl/create_project.tcl:69-77`, `rtl/gabbro_char_top.sv:72`, `:488`); `GABBRO_PERF_CNT=0` on the command line gives the counter-free core |
| Board host | none reads the counters | `gabbro_perf.py` reads the `mc_perf_counters` registers and the `PERF_AGE_*` and `PERF_QDEPTH_*` registers, by name, around every timed phase, into a companion `_perf.csv` (`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/host/gabbro_perf.py:25-60`) |

: Table PC.11: Which builds and tests carry the counters, per controller

A cache-ip board build on the Genesys2 that instances gabbro also sets
`GABBRO_PERF_CNT` to 1 by default
(`projects/fpga-systems/Genesys2/cache-ip/basalt/build-gabbro/Makefile:75`).

So on granite every counter value so far comes from simulation: no board
bitstream carries the blocks, `PERF_INFO.built` reads 0 there, and the
read-only `PERF_*` registers read 0. On gabbro the board build carries them.

## How it is checked

- `mc_perf_counters` alone: `common-ip/dv/tests/fub/test_mc_perf_counters.py`.
- `mc_age_perf_counters` alone:
  `common-ip/dv/tests/fub/test_mc_age_perf_counters.py` drives the event word
  every cycle against a cycle model across random snaps, with a second cell
  that deposits the live counters just below the top and checks that they
  hold at 0xFFFFFFFF. Seven deliberate breaks of the RTL (the tie term, the
  two-or-more threshold, the increment, the two terms that split `ret_ooo`
  from `ret_none0`, and the two second-record terms) are recorded as each
  failing it (MC-058 tracker entry of 2026-12-26, "7 mutations caught").
- In granite: `test_granite_top_perf` builds the top with `GRANITE_PERF_CNT`
  1 and compares the registers against probes in three traffic windows
  (serial, storm, mixed). For the second block it samples the store's pops
  and age-0 flags every cycle, runs them through the block's contract, and
  compares the registers in each window; it also checks that retirements
  equal RD plus WR columns and that at most one bank queue pops in any cycle
  (`test_granite_top_perf.py:33-39`, `:184-192`, `:231`, `:253`, `:278`,
  `:294`).
- In gabbro: `test_gabbro_top_perf` builds the top with `GABBRO_PERF_CNT` 1
  and `DFI_CDC_EN` 0. It compares every `mc_perf_counters` register against a
  probe that decodes commands from the DFI pins and handshakes at the core's
  AXI port, in three windows (serial, mixed, idle). For the second block it
  checks that the registers read 0 at reset, and compares the `PERF_AGE_*`
  and `PERF_QDEPTH_*` registers with the store probe in the serial and mixed
  windows; it also checks that retirements equal RD plus WR columns and that
  at most one bank queue pops in any cycle
  (`test_gabbro_top_perf.py:4-34`, `:144-159`, `:186`, `:214`, `:250`).
- In the granite perf proxy: the suite snaps before and after each cell
  through the controller's own registers, writes `PERF_QDEPTH_CFG`, and puts
  the values in the results CSV
  (`research-ip/pumice-ddr2-lpddr2/dv/tests/perf/test_pumice_char_perf.py:258-296`).
- On the gabbro board: the host records every window (Table PC.11).

## Measured results

Each number below belongs to the controller it was measured on. Nothing
measured on one controller transfers to the other: the two run different
devices, DFI rates and traffic suites.

### Measured on granite

All granite numbers were taken at 16 entries per direction, before
memory-controllers MC-065, and are from simulation: the 285-cell char perf proxy with
`GRANITE_PERF_CNT` 1, snapped around each cell through the controller's own
registers (memory-controllers MC-058, 2026-12-26; results file
`research-ip/pumice-ddr2-lpddr2/dv/tests/perf/csv/granite_char_perf_mc058_agecnt.csv`).
The per-profile tables are in the store chapter of this book (section
"Measured on granite", Tables 8.14 to 8.16); the totals are repeated here.

| Quantity, all 285 cells | Value |
|---|---|
| Retirements | 31,047,672 |
| Retired at age 0 | 38.0 % |
| Retired with no head flagged (`ret_none0`) | 36.3 % |
| Passed over (`ret_ooo`) | 25.7 % |
| Ties among heads at age 0 (`ret_tie`) | 8.4 % of retirements |
| Cycles with two or more heads at age 0, of the cycles with any | 15.6 % |
| Most heads at age 0 together | 5 |
| Cells that reach two or more heads at age 0 | 170 |
| Cells that reach five | 11 |
| Cells with no passed-over retirement | 75 |
| Cells with a second record at age 0 | 206 |
| Retirements whose queue's second record was at age 0 | 4.0 % |
| Cycles with a second record at age 0, of the cycles with any head at 0 | 9.9 % |

: Table PC.12: Pool-age counters measured on granite, simulation, 285 char cells

Further granite observations recorded with that run:

- In a single back-to-back stream (profile `half_burst`) 70 % of retirements
  see no flagged head. That is the cost of the registered retirement strobe.
- In the profiles closest to mixed traffic (`concurrent`, `multigen`,
  `windows`) a second record is at age 0 in 80 to 90 % of the cycles that
  have any aged head.
- Queue depth, queues 16 deep, thresholds 8 and 8
  (`granite_char_perf_mc058_qdepth.csv`, in the same directory): the deepest
  write queue exceeds 8
  in 103 cells and reaches 15 or 16 in 78; the deepest read queue exceeds 8
  in 99 cells and reaches 15 or 16 in 68; 2,844,940 pushes, about 9 % of the
  31,047,672, found the queue holding 8 or more. The cells that fill are single-bank streams, where one
  queue holds the whole 16-record pool. What a shallower queue would cost was
  not priced.
- Building the counters did not move the suite: every bandwidth, cycle-count
  and latency column was identical in all 285 cells with 0 mismatches against
  the run without them. Only the write back-pressure percentage differed (179
  cells, at most 0.26 points), because the snap and readback accesses between
  cells shift where the meter window starts.
- At the top level (`test_granite_top_perf`; the stimulus is seeded per run,
  so the counts move a few percent between runs): one read at a time retires
  512 of 512 at age 0; a 96-read storm on 16 ids passes over 298 of 768;
  mixed reads and writes pass over 667 of 1,024, with up to three heads at
  age 0.

Not measured on granite: any counter on the board. The granite board passes
of 2026-12-26 ran with the counters not built.

No `mc_perf_counters` value (commands, row outcome, latency) is quoted for
granite in this chapter.

### Measured on gabbro

From the Genesys2 board pass of 2026-12-26 (build `sku100mc058`, 100 MHz,
`GABBRO_PERF_CNT` 1, eight char profiles at txn-scale 4000, 189 cells, 0
mismatched; MC-058 tracker entry "gabbro board pass with the age on"):

| Quantity, all 189 cells | Value |
|---|---|
| Retirements | 122,235,712 |
| Cells whose deepest write queue exceeds 8 | 92 |
| Cells whose deepest read queue exceeds 8 | 99 |
| Write pushes that met a queue holding 8 or more | 24,341,265 |
| Read pushes that met a queue holding 8 or more | 24,179,220 |

: Table PC.13: Queue-depth counters measured on gabbro, Genesys2 board, 189 char cells

The queues were 16 deep (the pass predates memory-controllers MC-065; gabbro's queues are 8 deep since, under the same pool of 16) and the thresholds 8 and 8. The values are in the
eight `char_gabbro_sku100mc058_<profile>_2026-12-26_perf.csv` files under
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/results/csv/`, one row per
timed phase of a cell. The `every` file holds the four
`col_major_bl8_multiid` cells twice; the totals above count each cell once.
The per-cell bandwidth and latency of the pass are in
`char_gabbro_board_mc058_old_vs_new_2026-12-26.csv` in the same directory.

The host recorded the `PERF_AGE_*` registers per window in the same `_perf`
CSVs. No summary of them (shares at age 0, with no head flagged, passed over,
ties, heads at age 0, second records) has been made, so this chapter gives
none for gabbro.

Board runs that carry the `mc_perf_counters` registers exist for gabbro: the
`_perf.csv` files under
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/results/csv/`. The files
dated 2026-12-09 to 2026-12-21 were taken before the pool age was ported and
describe the store without it. This chapter quotes no number from them.

Not measured on gabbro: the pool-age counters in simulation over a char
suite, and the top-level retirement counts quoted for granite above.

## Open questions and stale comments

Stale or garbled comments, both controllers unless stated:

1. `granite_core.sv:1188-1191` and `gabbro_core.sv:1457-1461` read "the read
   issue (w_rd_issue_v / slot), the bank image, and (w_rd_head, either storage
   backend) and the store's per-slot rows". The phrase "and (w_rd_head, ...)"
   is a broken edit. The intended list is: the pick event, the read issue and
   slot, the bank image, the head records `w_rd_head` / `w_rd_head2`, and the
   per-slot rows.
2. `granite_core.sv:108-110` and `gabbro_core.sv:125-127` say that with the
   gate at 0 the core is "bit-identical to before". The comment predates the
   pool age: the default core now builds the store with `HAS_AGE` 1 whatever
   the gate is, and the store's event registers exist in the RTL on every
   build (FS:1574-1602).
3. APC:22-26 lists three input fields (`ret`, `ret_at0`, `heads0`). The event
   word now has eleven (PKG:400-414). FS:1544-1545 says "the three event
   fields are decoded from those registers" for the same reason.
4. APC:65-66 says back-to-back columns happen because "tCCD is one controller
   cycle at DFI rate 2". That describes granite. The file is shared; gabbro
   runs `DFI_RATE` 4 (`gabbro_core.sv:70`). The statement that back-to-back
   columns land in `ret_none0` holds for both.
5. `granite_csr.rdl:1006-1012` heads the second block "Pool-age counters
   (0x350 - 0x373) ... granite only". Both parts are out of date: the block
   now runs to 0x384 with the queue-depth registers, and gabbro has the same
   registers at the same offsets. `gabbro_csr.rdl:830-831` has only a
   two-line comment and no address range.
6. `granite_csr.rdl:868-871` and `gabbro_csr.rdl:692-695` say the block at
   0x300 to 0x34F is "the same block, at the same addresses" across the
   family's register maps and that a build without the parameter "reads every
   PERF_* register as 0". The first is true of 0x300 to 0x34F only and does
   not mention the registers that follow; the second is not true of
   `PERF_QDEPTH_CFG`, which is read-write.
7. `granite_core.sv:249` and `granite_core.sv:1240-1241` call the second
   block's output "pool-age counters" and list only the `PERF_AGE_*`
   registers. The block also carries the queue-depth counters. The gabbro
   comments name both (`gabbro_core.sv:318`, `:1512-1513`). granite only.
8. The range of `heads0` is written three ways: "0 .. 2 * NUM_BANKS"
   (APC:26), "(0 .. 32)" (PKG:413), and "0 .. 16" in both RDLs
   (`granite_csr.rdl:1046`, `gabbro_csr.rdl:864`). The field is 6 bits; 0 to
   16 is right for both controllers and 32 is the most the field's 16-bank
   limit allows. The wording differs, not the behaviour.
9. PC:62-65 and PC:98-102 name the stores `HEAD_LAG` and `R_PER_ID` apply to
   in a sentence that was re-wrapped mid-line by a later edit (PC:63-66,
   PC:100-102). The meaning is intact.
10. PC:544-555 names `pick_i.bank`, `pick_i.row`, `pick_i.row2`,
    `pick_i.bank2`, `rd_head_i[b].slot` and `rd_head2_i[b].slot` as "fields
    the classification does not read". The low bits of each are read
    (PC:274-275, PC:396-397, PC:405); only the bits above `ROW_WIDTH`,
    `BKW` and `SLOTW` are unused. The comment is loose, the logic is not
    affected.
11. APC:16-20 says the age rule gives every entry a distinct age, and
    FS:1546-1548 says an out-of-order retirement is "the only way a second
    head reaches age 0". FS:1277-1278 says an AW and an AR accepted in one
    cycle take the same age and tie. The two comments leave that case out;
    the consequence is that `cyc_multi0` and `ret_tie` also count such pairs.

Open questions:

1. `HEAD_LAG` is a constant 1 in both instances. It matches the per-bank FIFO
   store, which is now the only store either core builds.
2. Closed 2026-12-27: the backends that left the event word at 0 are archived.
3. granite: no board build carries the counters (Table PC.11). The parameter
   reaches the controller through the char harness and macro
   (`granite_char_harness.sv:71`, `:716`; `granite_char_macro.sv:62`,
   `:734`); what is missing is the build knob in the rig's
   `create_project.tcl`, which the gabbro board build has. `PERF_QDEPTH_CFG`
   is already in the false-path list of `ddr2_char_top.xdc:354-355`, as on
   gabbro.
4. Both controllers: `PERF_QDEPTH_WR_MAX` and `PERF_QDEPTH_RD_MAX` declare
   only `VAL[7:0]` with no reserved field for bits 31:8, and
   `PERF_QDEPTH_CFG` declares none for bits 31:16, while
   `PERF_AGE_HEADS0_MAX` declares one (Table PC.10). Harmless, but
   inconsistent.
5. Both controllers: that synthesis removes the store's event registers when
   the gate is 0 is stated in the RTL (FS:314-317) and was listed as not done
   in the MC-058 tracker for granite. Not verified for either controller.
6. gabbro: the board `_perf.csv` files of 2026-12-09 to 2026-12-21 predate
   the pool age and should not be read as results for the documented tree.
   The pass of 2026-12-26 is the first with the age on, and its comparison
   with the earlier pass is not a pure age comparison: other shared-RTL
   commits landed between the two, and gabbro has no board knob for
   `HAS_AGE` (MC-058 tracker).
7. gabbro: the `PERF_AGE_*` values of the 2026-12-26 board pass are in the
   CSVs but have not been summarised. Until they are, the at-age-0, no-head
   and passed-over shares are known for granite only.
8. Not verified: that initialization and refresh commands all leave on the
   counted command stream. The init port was traced into the scheduler plane
   (`granite_core.sv:921-924`, `gabbro_core.sv:1134`) and from there to the
   init inputs of the pick core, `u_bank_pick`
   (`common-ip/rtl/macro/mc_scheduler_plane.sv:778-780`, `:1645-1647`); the
   path inside the pick core to the stream's output was not. It matters only for reading `cmd_act` and `cmd_pre` over a window
   that includes initialization.

(diorite) The range comment of `PERF_AGE_HEADS0_MAX` is "0 .. 16" (`diorite_csr.rdl:862`); with 16 banks the count of heads at age 0 can reach 32. The field holds it; the comment is stale for this controller.
