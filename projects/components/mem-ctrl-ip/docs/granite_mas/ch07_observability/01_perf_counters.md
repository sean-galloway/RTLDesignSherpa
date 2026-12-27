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

# The Performance Counters, `g_perf.u_perf` (`mc_perf_counters`)

This chapter covers granite's performance counters: one `mc_perf_counters`
inside `granite_core`, built only when `GRANITE_PERF_CNT` is 1. It lists what
each counter counts in granite, the taps granite gives the block, the
parameter values, the `PERF_*` registers and the snap protocol, and which
builds turn the block on. How the shared block works inside is in the common
MAS
([common MAS chapter 11, `mc_perf_counters`](../../../common-ip/docs/common_mas/ch11_ocelus_plane/01_mc_ocelus_plane.md)).

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`, read at commit acdf31cdd with the memory-controllers MC-058 change set applied (the documented tree, [Document information](../ch00_front_matter/00_document_info.md)). For
`granite_core.sv` and `granite_top_geared.sv` the line numbers are those of
the committed file. Paths that start `projects/` are repository-root
paths.

Short path names used in this chapter:

- GC = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv`
- GT = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv`
- RDL = `perf-efficient-ip/granite-ddr2-lpddr2/regs/granite_csr.rdl`
- PC = `common-ip/rtl/fub/mc_perf_counters.sv`
- PKG = `common-ip/rtl/includes/mc_common_pkg.sv`
- PT = `perf-efficient-ip/granite-ddr2-lpddr2/dv/tests/top/test_granite_top_perf.py`
- APC = `common-ip/rtl/fub/mc_age_perf_counters.sv`
- FS = `common-ip/rtl/fub/mc_bank_fifo_store.sv`
- CM = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_macro.sv`
- CH = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_harness.sv`
- PP = `research-ip/pumice-ddr2-lpddr2/dv/tests/perf/test_pumice_char_perf.py`

## Purpose in granite

The counters measure how granite uses the DRAM over a window that software
opens and closes: how many commands of each kind went to the DFI plane, how
each read found its row, how long the AXI read port stalled, and the mean read
latency by Little's law (PC:15-26). Nothing in the controller reads them. They
exist only for the `PERF_*` registers.

The block adds no logic to the data path. Every counter is a saturating
accumulator with one load term, and there is no FSM (PC:120, PC:219-231).
The row-outcome logic registers its inputs first, so it adds nothing to the
pick core's fire cone (PC:81-91).

## Instance, build switch and parameters

The instance is `granite_core.g_perf.u_perf` (GC:1435-1480). It exists only
under `generate if (GRANITE_PERF_CNT)`. With `GRANITE_PERF_CNT` 0,
`g_no_perf` ties `perf_stat_o` to 0 (GC:1492-1497).

`GRANITE_PERF_CNT` defaults to 0 in the core and in the top (GC:116,
GT:63), and the top passes it to the core (GT:531).

| Build | `GRANITE_PERF_CNT` | Source |
|---|---|---|
| `granite_core` / `granite_top_geared` defaults | 0 | GC:116, GT:63 |
| DV test `test_granite_top_perf` | 1 | PT:316-317 |
| Perf proxy (the 285-cell char suite in simulation) | 1: the suite sets it when the tree's TB top has the parameter | PP:616-621 |
| Nexys A7 board rig (every bitstream) | 0: the char harness and macro carry the parameter at its default and no board file overrides it | CH:71, CM:62 |

: Table 12.1: Which builds carry the counters

No committed board build carries the counters. On every board bitstream
`PERF_INFO.built` reads 0 and every `PERF_*` register reads 0 (GT:412;
RDL:1024-1034).

| Parameter | Value in granite | Source |
|---|---|---|
| `NUM_BANKS` | `NUM_BANKS` (8) | GC:1437, PC:131 |
| `ROW_WIDTH` | `ROW_WIDTH` (14; 13 on the rig) | GC:1438, PC:132 |
| `NUM_ENTRIES` | `NUM_ENTRIES` = `GRANITE_SEAM_N` = 16 | GC:1439, GC:39 |
| `AXI_ID_WIDTH` | `IW` = `AXI_ID_WIDTH` (8) | GC:1440, GC:29 |
| `HEAD_LAG` | 1 (the per-bank FIFO store's records lag a cycle) | GC:1441 |
| `R_PER_ID` | 0 (R returns in AR order, no interleave) | GC:1442 |
| `ROW_CLASS_EN` | default 1: row-outcome counters built | PC:136 |
| `CNT_W` | default 32 | PC:138 |
| `WIDE_W` | default 48 | PC:139 |
| `OCC_W` | default 16 | PC:140 |

: Table 12.2: Parameters of `u_perf`

`R_PER_ID` 0 builds `g_mid_one`, a single mid-burst bit (PC:433-448). That is
correct for granite because its read-return ring releases R in AR order with
no interleave (GC:1433-1434).

## Hierarchy

| Instance path | Module | File | Built in granite |
|---|---|---|---|
| `granite_core.g_perf.u_perf` | `mc_perf_counters` | PC | Only when `GRANITE_PERF_CNT` = 1 (GC:1435-1436) |
| `u_perf.g_mid_one` | logic, no sub-instance | PC | Yes, `R_PER_ID` = 0 (PC:440-448) |
| `u_perf.g_mid_per_id` | logic, no sub-instance | PC | No (PC:433-439) |
| `granite_core.g_no_perf` | tie-off | GC | When `GRANITE_PERF_CNT` = 0 (GC:1492-1497) |

: Table 12.3: Instances of the performance counters

`mc_perf_counters` is a leaf module. It has no sub-instances.

## The counters

`perf_stat_o` is an `mc_perf_stat_t` (PKG:379-395). Each field is a shadow
that holds the last snapped window.

| Field | Width | Counts in granite | `PERF_*` register | Offset | Source |
|---|---|---|---|---|---|
| `cycles` | 48 | `aclk` cycles between the last two snaps | `PERF_CYCLES_LO` / `_HI` | 0x308 / 0x30C | PC:16, RDL:1055, RDL:1062 |
| `cmd_rd` | 32 | RD and RDA accepted by the DFI plane | `PERF_CMD_RD` | 0x310 | PC:17, PC:247, RDL:1068 |
| `cmd_rda` | 32 | the RDA subset (op RDA, or RD with the AP bit) | `PERF_CMD_RDA` | 0x314 | PC:17, PC:249-250, RDL:1074 |
| `cmd_wr` | 32 | WR and WRA accepted | `PERF_CMD_WR` | 0x318 | PC:18, PC:248, RDL:1080 |
| `cmd_wra` | 32 | the WRA subset | `PERF_CMD_WRA` | 0x31C | PC:18, PC:251, RDL:1086 |
| `cmd_act` | 32 | ACT on the main lane plus the row lane | `PERF_CMD_ACT` | 0x320 | PC:19, PC:256, RDL:1092 |
| `cmd_pre` | 32 | PRE, PREA, every auto-precharge, plus row-lane PRE | `PERF_CMD_PRE` | 0x324 | PC:20, PC:257-258, RDL:1098 |
| `row_hit` | 32 | reads whose first bank command was their own column | `PERF_ROW_HIT` | 0x328 | PC:21, PC:52-62, RDL:1104 |
| `row_empty` | 32 | reads whose first bank command was an ACT of their row | `PERF_ROW_EMPTY` | 0x32C | PC:21, PC:52-62, RDL:1110 |
| `row_conflict` | 32 | reads whose first bank command was a PRE of another open row | `PERF_ROW_CONFLICT` | 0x330 | PC:21, PC:52-62, RDL:1116 |
| `ar_stall` | 32 | cycles with `arvalid` high and `arready` low at the core | `PERF_AR_STALL` | 0x334 | PC:22, RDL:1122 |
| `rdq_occ_sum` | 48 | sum over cycles of read bursts outstanding (AR to RLAST) | `PERF_RDQ_OCC_SUM_LO` / `_HI` | 0x338 / 0x33C | PC:23, RDL:1128, RDL:1135 |
| `rdq_occ_max` | 16 | most read bursts outstanding in any cycle | `PERF_RDQ_OCC_MAX` | 0x340 | PC:24, RDL:1142 |
| `rd_lat_sum` | 48 | sum over cycles of read bursts with an AR and no R beat yet | `PERF_RD_LAT_SUM_LO` / `_HI` | 0x344 / 0x348 | PC:25, RDL:1148, RDL:1155 |
| `rd_lat_cnt` | 32 | AR handshakes | `PERF_RD_LAT_CNT` | 0x34C | PC:26, RDL:1161 |

: Table 12.4: Every counter in `mc_perf_stat_t`

Mean read latency, from AR handshake to the first R beat, is
`rd_lat_sum / rd_lat_cnt` when every read of the window has completed
(PC:92-104).

Every counter saturates at its width (PC:219-231). The `_HI` registers carry
bits 47:32 of the 48-bit counters.

### Where granite taps the commands

The command counters count at the scheduler's command stream where the DFI
plane accepts it: `cmd_fire_i` = `w_cmd_v && w_cmd_rdy` (GC:1447). The row
lane's ACT and PRE ride in the same word, so they count as `cmd2_act_i` and
`cmd2_pre_i`, gated by `DUAL_ISSUE` (GC:1450-1451). The count is taken before
the DDR2 or LPDDR2 formatter and in `aclk`, so it is the same for both memory
types and for either `DFI_CDC_EN` setting (GC:1423-1427). Every command
accepted there reaches the DFI pins one to one, because granite builds have
`N_SUBCMD` 1 (PC:44-51, PC:121-122).

`cmd_ap_i` = `w_cmd_ap` makes a column with the AP bit count as RDA or WRA,
whatever its op code (GC:1449, PC:249).

### Where granite taps the row outcome

Each read is classified once, at the pick, by the first command that fires on
its bank on its behalf while it is that bank's read head (PC:52-80). The
taps are as follows.

| Port | granite net | Meaning | Source |
|---|---|---|---|
| `pick_i` | `w_pick_evt` | the scheduler plane's `pick_evt_o`: the command as the pick core fires it, and the row lane beside it | GC:1452, GC:1253 |
| `rd_head_i` | `w_rd_head` | each bank's read-head record | GC:1453 |
| `rd_head2_i` | `w_rd_head2` | each bank's second record (the pop shadow) | GC:1454 |
| `rd_slot_row_i` | `w_rd_sch_row` | the store's per-slot rows | GC:1455 |
| `rd_issue_i`, `rd_issue_slot_i` | `w_rd_issue_v && w_rd_issue_rdy`, `w_rd_issue_slot` | a read column issued, and its slot | GC:1456-1457 |
| `bank_open_i` | `w_bank_row_active[0]` | rank 0's open-bank image | GC:1458 |

: Table 12.5: Row-outcome taps

`HEAD_LAG` 1 matches the per-bank FIFO store, whose head record still shows
the popped head in the cycle after a read column. The block reads
`rd_head2_i` for that bank in that cycle (PC:62-68).

Row outcomes are taken at the pick and the command counts at the DFI plane's
accept, up to the release delay later. So `hit + empty + conflict` equals
`cmd_rd` exactly only when, at both snaps, no read is part-way and the
release FIFO is empty (PC:72-75).

### Where granite taps the AXI read port

`arvalid_i`, `arready_i`, `rvalid_i`, `rready_i`, `rlast_i` and `rid_i` are the
core's own `s_axi_*` read signals (GC:1459-1464).

## `PERF_CTRL.snap` and reading a window

`PERF_CTRL.snap` is a write-only single-pulse field (RDL:1036-1042). The top
connects its value to `perf_snap_i` (GT:647). The core passes it to
`snap_i` (GC:1446).

In the snap cycle:

- every shadow takes its live counter, which holds the cycles before the snap
  cycle;
- every live counter restarts with this cycle's increment.

So no event is lost or counted twice across a snap, and `cycles` reads exactly
the snap-to-snap distance (PC:28-33, PC:502-530). The two occupancy states
(reads outstanding, reads with no first R) are not counters, and a snap does
not touch them (PC:31-33).

The three row-outcome counters run two register stages behind the others, so
their shadows load on a twice-delayed snap, `r_snap_q2` (PC:34-43,
PC:532-542). A `PERF_*` read must come 4 or more `aclk` cycles after the snap
write; a back-to-back read through the PeakRDL passthrough could return the
previous window's row counters (PC:38-43). Any APB, AXI-Lite or UART host path
is slower than that.

The software sequence is (RDL:1024-1034):

1. Write `PERF_CTRL.snap` = 1 to open a window, and discard what the shadows
   now hold.
2. Run the traffic.
3. Write `PERF_CTRL.snap` = 1 again to close the window.
4. Read the `PERF_*` registers. A `_LO` / `_HI` pair cannot tear, because the
   shadows do not change until the next snap.

## Interfaces

| Group | Signals | Neighbour | Source |
|---|---|---|---|
| Clock, reset | `aclk`, `aresetn` | core | GC:1444-1445 |
| Snap | `snap_i` <- `perf_snap_i` | top, `PERF_CTRL.snap` | GC:1446, GC:248, GT:647 |
| Command stream | `cmd_fire_i`, `cmd_op_i`, `cmd_ap_i`, `cmd2_act_i`, `cmd2_pre_i` | scheduler to DFI plane | GC:1447-1451 |
| Row outcome | Table 12.5 | scheduler plane, store | GC:1452-1458 |
| AXI read | `arvalid_i`, `arready_i`, `rvalid_i`, `rready_i`, `rlast_i`, `rid_i` | core AXI port | GC:1459-1464 |
| Counters | 15 outputs into `perf_stat_o` | top, `PERF_*` registers | GC:1465-1479, GC:251, GT:413-430 |

: Table 12.6: Performance-counter interfaces

## CSR fields

| Register | Offset | Field | Bits | Reset | Meaning | Source |
|---|---|---|---|---|---|---|
| `PERF_CTRL` | 0x300 | `snap` | 0 | 0, write-only pulse | snapshot and restart | RDL:1036-1042, GT:647 |
| `PERF_INFO` | 0x304 | `built` | 0 | hw: `GRANITE_PERF_CNT` | 1 = counters built | RDL:1044-1049, GT:412 |
| `PERF_CYCLES_LO` to `PERF_RD_LAT_CNT` | 0x308-0x34C | `VAL` | 31:0 or 15:0 | hw, 0 at reset | Table 12.4 | RDL:1051-1161, GT:413-430 |

: Table 12.7: Performance-counter CSR fields

## The pool-age counters, `g_perf.u_age_perf` (`mc_age_perf_counters`)

Added 2026-12-26 (memory-controllers MC-058, the Micro Architect's request:
measure how often more than one entry sits at age 0, and track it in the
controller's own counters). A second counter block rides the same build
switch and the same snap. It answers one question about the store's pool age:
how often the pick retires out of age order, and how many queue heads then sit
at age 0 together.

The store's age rule gives every entry a distinct age while retirements go
oldest first, so exactly one queue head is at age 0. A retirement of a head
that is NOT at age 0 leaves the entry at 0 where it is and can bring the entry
at 1 down beside it. That is the only way a second head reaches age 0 in
granite: the age is as wide as the pool, so the clamp at the top is never
reached
([the store chapter](../ch04_host_and_store/02_store.md)).

### What the store exports

`mc_bank_fifo_store` has one more output, `age_evt_o` (`mc_age_evt_t`,
FS:307-312, PKG:397-414). It is decoded from six register vectors that
reload every cycle (streaming flops: no enable, no hold): the per-queue pops,
the per-queue head age-0 flags and the per-queue second-record (head2) age-0
flags, write and read (FS:1368-1418). Registering
them as they stand adds a load, not a logic level, behind the pick's fire.

| Field | Width | Meaning | Source |
|---|---|---|---|
| `ret` | 1 | A retirement (a bank-queue pop) in the cycle before | FS:1420 |
| `ret_at0` | 1 | The popped head's age-0 flag was up | FS:1421 |
| `heads0` | 6 | Queue heads at age 0, both directions (0 to 16 in granite) | FS:1430-1432 |
| `h2_any0` | 1 | One or more second records (head2, the first peek position) at age 0 | FS:1386-1387, FS:1422 |
| `ret_h2_at0` | 1 | The popped queue's second record was at age 0 as well | FS:1423 |
| `wq_depth`, `rq_depth` | 6 each | Entries in the deepest write / read bank queue, from the store's own occupancy counts | FS:1376-1383, FS:1424-1425 |
| `wq_push`, `rq_push` | 1 each | A write / read record entered a bank queue | FS:1409-1410, FS:1426, FS:1428 |
| `wq_push_depth`, `rq_push_depth` | 6 each | Entries that queue already held before the push | FS:1407-1408, FS:1427, FS:1429 |

: Table 12.8: `mc_age_evt_t`, the store's pool-age events

At `HAS_AGE` 0 the registers load 0 (FS:1411-1414). Nothing in the store reads
them, so a build that leaves the port unread (`GRANITE_PERF_CNT` 0, the board)
carries no logic for it: `g_no_perf` only names the signal as unused
(GC:1492-1496). The other store backends drive the event word 0 (GC:635,
GC:868).

### The counters

`u_age_perf` (GC:1483-1491) is a leaf module with no parameters and no FSM
(APC:78-96). Each counter is a 32-bit saturating accumulator with one load
term (APC:101-104, APC:130-160).

| Counter | Register | Counts | Source |
|---|---|---|---|
| `ret` | `PERF_AGE_RET` 0x350 | Retirements: one per column command | APC:112, APC:150 |
| `ret_ooo` | `PERF_AGE_RET_OOO` 0x354 | Retirements of a head not at age 0 while another head WAS at age 0: the pick passed over the oldest (out of age order) | APC:107, APC:135 |
| `ret_none0` | `PERF_AGE_RET_NONE0` 0x368 | Retirements while NO head was at age 0 (see below) | APC:114, APC:152 |
| `ret_tie` | `PERF_AGE_RET_TIE` 0x358 | Retirements of a head at age 0 while two or more heads were at age 0 (the pick's rotation chose among them) | APC:115, APC:153 |
| `cyc_any0` | `PERF_AGE_CYC_ANY0` 0x35C | Cycles with one or more heads at age 0 | APC:110, APC:154 |
| `cyc_multi0` | `PERF_AGE_CYC_MULTI0` 0x360 | Cycles with two or more heads at age 0 | APC:111, APC:155 |
| `heads0_max` | `PERF_AGE_HEADS0_MAX` 0x364 (bits 7:0) | Most heads at age 0 in any cycle | APC:124, APC:158 |
| `ret_h2_0` | `PERF_AGE_RET_H2_0` 0x36C | Retirements of a queue whose second record (head2) was at age 0 as well: after the pop that queue still shows an aged head | APC:108, APC:156 |
| `cyc_h2_0` | `PERF_AGE_CYC_H2_0` 0x370 | Cycles with one or more second records at age 0: two entries of one queue at age 0 | APC:109, APC:157 |
| `wq_depth_max`, `rq_depth_max` | `PERF_QDEPTH_WR_MAX` 0x378, `PERF_QDEPTH_RD_MAX` 0x37C (bits 7:0) | The deepest any write / read bank queue got in the window | APC:148-149 |
| `wq_over`, `rq_over` | `PERF_QDEPTH_WR_OVER` 0x380, `PERF_QDEPTH_RD_OVER` 0x384 | Pushes into a queue that already held `PERF_QDEPTH_CFG.wr_thresh` / `rd_thresh` entries or more | APC:117-118, APC:146-147 |

: Table 12.9: Every counter in `mc_age_perf_stat_t` (PKG:418-432)

**Bank-queue depth** (the Micro Architect, 2026-12-26; built). The last two rows size the bank queues per direction from what a
run actually used. Each bank queue is `NUM_ENTRIES` (16) deep today, the same
as the pool, so a queue never refuses a record the pool admitted.
`PERF_QDEPTH_WR_MAX` and `PERF_QDEPTH_RD_MAX` read the deepest a write queue
and a read queue got.
`PERF_QDEPTH_CFG` (0x374, read-write, reset 8 and 8) names a depth under test
per direction, and the two `OVER` counters count the pushes that found their
queue already holding that many entries: the pushes a queue of that depth
would have refused. The threshold changes no behaviour (RDL:1227-1255,
GT:440-443, GT:648-649).

Every retirement falls in exactly one of three groups: the head was at age 0
(`ret` minus the other two), `ret_ooo`, or `ret_none0`. `ret_tie` is the part
of the at-age-0 retirements that had company.

**The second record.** Inside one queue the ages rise from head to tail, so a
second record at age 0 means the head is at age 0 too: two entries of the
same bank queue are aged. The head counters cannot see that (they count one
flag per queue), and it matters to the pick's cost function because the pick
reads both records. Added at the Micro Architect's request, 2026-12-26.

**Why `ret_none0` exists.** The store's retirement strobe is registered, so
the ages step one cycle after a pop. A retirement in the very next cycle sees
the flags from before the step: the pool's oldest entry still shows age 1 and
no head is flagged. Back-to-back columns do this on every cycle of a stream.
In that cycle the pick has no aged head to prefer, so the retirement is
neither in nor out of age order by the flags the pick reads (APC:60-68). The
first cut of this block counted these under `ret_ooo`; the first 285-cell run
showed that mixed two different things, and the counter was split the same
day.

The snap is the same `PERF_CTRL.snap` pulse and behaves as on `u_perf`: in the
snap cycle each shadow takes its live value and each live counter restarts
from that cycle's increment (APC:150-158, APC:163-181). The events arrive one
register late, so this block's window edges sit one cycle after `u_perf`'s
command counters. A snap on a quiet controller, which is how every window in
this document is taken, sees no difference.

### Wiring

| Group | Signals | Neighbour | Source |
|---|---|---|---|
| Clock, reset, snap | `aclk`, `aresetn`, `snap_i` <- `perf_snap_i` | core, `PERF_CTRL.snap` | GC:1484-1486 |
| Events | `evt_i` <- `w_age_evt` <- `u_fifo_store.age_evt_o` | store | GC:1489, GC:633, GC:850 |
| Counters | `stat_o` -> `perf_age_stat_o` -> `w_perf_age` | top, `PERF_AGE_*` registers | GC:1490, GC:252, GT:370, GT:431-439, GT:651 |
| Registers | `PERF_AGE_RET` to `PERF_AGE_CYC_H2_0`, 0x350 to 0x370, read-only, `VAL` | software | RDL:1163-1224 |

: Table 12.10: Pool-age counter interfaces and registers

The registers are granite-only. The `PERF_*` block at 0x300 to 0x34F is the
same in gabbro and pumice; these nine sit after it (RDL:1163-1169).

### How it is checked

- The block alone: `common-ip/dv/tests/fub/test_mc_age_perf_counters.py`
  drives the event word every cycle against a cycle model across random
  snaps, with a second cell that deposits the live counters just below the top
  and checks that they hold at 0xFFFFFFFF. Seven deliberate breaks of the RTL
  (the tie term, the two-or-more threshold, the increment, the two terms
  that split `ret_ooo` from `ret_none0`, and the two second-record terms)
  each fail it.
- In granite: `test_granite_top_perf` samples the store's pops and age-0
  flags every cycle, runs them through the same model, and compares all nine
  registers in its three windows (PT:184-192). It also checks that
  retirements equal RD plus WR columns, and that at most one queue pops in
  any cycle.
- In the perf proxy: the suite snaps before and after each cell through the
  controller's own registers and writes the nine values to the results CSV
  (PP:255-281). The measured numbers are in
  [the store chapter](../ch04_host_and_store/02_store.md).

## Stale comments and open questions

Stale or garbled comment:

- GC:1429-1432 reads "the read issue (w_rd_issue_v / slot), the bank image,
  and (w_rd_head, either storage backend) and the store's per-slot rows". The
  phrase "and (w_rd_head, ...)" is a broken edit. The intended list is: the
  pick event, the read issue and slot, the bank image, the head records
  `w_rd_head` / `w_rd_head2`, and the per-slot rows (GC:1452-1458).

Open question:

1. No board build carries the counters (Table 12.1), so every `PERF_*` and
   `PERF_AGE_*` number for granite so far comes from simulation. The
   parameter now reaches the controller through the char harness and macro
   (CH:71, CM:62); what is missing is only the build knob. The gabbro board build turns its
   equivalent on (`projects/fpga-systems/Genesys2/cache-ip/basalt/build-gabbro/Makefile:75`).
   Should the granite rig get a `GRANITE_PERF_CNT` knob in
   `create_project.tcl` alongside `GRANITE_HAS_MON`?
