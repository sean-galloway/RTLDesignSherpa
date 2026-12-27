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

# The Performance Counters, `g_perf.u_perf` and `g_perf.u_age_perf`

This chapter covers gabbro's performance counters: one `mc_perf_counters` and
one `mc_age_perf_counters` inside `gabbro_core`, both built only when
`GABBRO_PERF_CNT` is 1. It lists what each counter counts in gabbro, the taps
gabbro gives the blocks, the parameter values, the `PERF_*` registers and the
snap protocol, and which builds turn the blocks on. How the shared blocks work
inside is in the common MAS
([common MAS chapter 11, `mc_perf_counters`](../../../common-ip/docs/common_mas/ch11_ocelus_plane/01_mc_ocelus_plane.md)).

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`, read at commit 2d1b29b3e with the
uncommitted working-tree changes applied (the documented tree,
[Document information](../ch00_front_matter/00_document_info.md)). Paths that
start `projects/` are repository-root paths.

Short path names used in this chapter:

- GC = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv`
- GT = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv`
- RDL = `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl`
- PC = `common-ip/rtl/fub/mc_perf_counters.sv`
- APC = `common-ip/rtl/fub/mc_age_perf_counters.sv`
- FS = `common-ip/rtl/fub/mc_bank_fifo_store.sv`
- PKG = `common-ip/rtl/includes/mc_common_pkg.sv`
- PT = `perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tests/top/test_gabbro_top_perf.py`
- BM = `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/Makefile`
- BT = `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/fpga/tcl/create_project.tcl`
- CT = `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/rtl/gabbro_char_top.sv`
- CH = `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_harness.sv`
- CM = `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv`
- HP = `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/host/gabbro_perf.py`

## Purpose in gabbro

The counters measure how gabbro uses the DRAM over a window that software
opens and closes: how many commands of each kind went to the DFI plane, how
each read found its row, how long the AXI read port stalled, and the mean read
latency by Little's law (PC:15-26). The second block measures the store's pool
age and the depth the bank queues reach (APC:8-52). Nothing in the controller
reads either block. They exist only for the `PERF_*` registers.

The blocks add no logic to the data path. Every counter is a saturating
accumulator with one load term, and there is no FSM (PC:120, PC:219-231;
APC:71, APC:101-104). The row-outcome logic registers its inputs first, so it
adds nothing to the pick core's fire cone (PC:81-91).

## Instance, build switch and parameters

The instances are `gabbro_core.g_perf.u_perf` (GC:1584-1628) and
`gabbro_core.g_perf.u_age_perf` (GC:1631-1639). They exist only under
`generate if (GABBRO_PERF_CNT)` (GC:1583). With `GABBRO_PERF_CNT` 0,
`g_no_perf` ties `perf_stat_o` and `perf_age_stat_o` to 0 and names the unread
inputs as unused (GC:1640-1645).

`GABBRO_PERF_CNT` defaults to 0 in the core and in the top (GC:122, GT:89),
and the top passes it to the core (GT:690).

| Build | `GABBRO_PERF_CNT` | Source |
|---|---|---|
| `gabbro_core` / `gabbro_top_geared` defaults | 0 | GC:122, GT:89 |
| Core testbench `gabbro_core_tb` | 0: snap tied low, shadows read 0 | `perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tb/gabbro_core_tb.sv:222` |
| DV test `test_gabbro_top_perf` | 1 | PT:286 |
| Genesys2 char harness and macro, as modules | 0 (parameter default) | CH:91, CM:92 |
| Genesys2 board build (`build-gabbro`) | 1: the build Makefile default, passed as the top's generic | BM:45-49, BT:69-77, CT:72, CT:488 |
| Genesys2 UART simulation gate | 1 | `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/dv/tb/gabbro_char_uart_tb_top.sv:30-31` |

: Table 13.1: Which builds carry the counters

The board build carries the counters by default. `GABBRO_PERF_CNT=0` on the
build command line gives the counter-free core (BM:45-47). On a build without
them `PERF_INFO.built` reads 0 and every other `PERF_*` register reads 0,
except `PERF_QDEPTH_CFG`, which is a plain read-write register and keeps what
software writes (GT:543; RDL:716-719, RDL:911-916).

| Parameter | Value in gabbro | Source |
|---|---|---|
| `NUM_BANKS` | `NUM_BANKS` (8) | GC:1585, GC:63 |
| `ROW_WIDTH` | `ROW_WIDTH` (15) | GC:1586, GC:64 |
| `NUM_ENTRIES` | `NUM_ENTRIES` = `GABBRO_SEAM_N` = 16 | GC:1587, GC:70 |
| `AXI_ID_WIDTH` | `IW` = `AXI_ID_WIDTH` (8) | GC:1588, GC:57 |
| `HEAD_LAG` | 1 (the per-bank FIFO store's records lag a cycle) | GC:1589 |
| `R_PER_ID` | 0 (R returns in AR order, no interleave) | GC:1590 |
| `ROW_CLASS_EN` | default 1: row-outcome counters built | PC:136 |
| `CNT_W` | default 32 | PC:138 |
| `WIDE_W` | default 48 | PC:139 |
| `OCC_W` | default 16 | PC:140 |

: Table 13.2: Parameters of `u_perf`

`R_PER_ID` 0 builds `g_mid_one`, a single mid-burst bit (PC:433-448). That is
correct for gabbro because its read-return ring releases R in AR order with
no interleave (GC:1579-1582). `u_age_perf` has no parameters (APC:78-96).

`HEAD_LAG` is a constant 1 in the instance (GC:1589). It is right for the
default store (`STORE_BACKEND` 1). Whether it is also right for the
alternative entry-store backend was not checked (open question 2).

## Hierarchy

| Instance path | Module | File | Built in gabbro |
|---|---|---|---|
| `gabbro_core.g_perf.u_perf` | `mc_perf_counters` | PC | Only when `GABBRO_PERF_CNT` = 1 (GC:1583-1584) |
| `u_perf.g_mid_one` | logic, no sub-instance | PC | Yes, `R_PER_ID` = 0 (PC:440-448) |
| `u_perf.g_mid_per_id` | logic, no sub-instance | PC | No (PC:433-439) |
| `gabbro_core.g_perf.u_age_perf` | `mc_age_perf_counters` | APC | Only when `GABBRO_PERF_CNT` = 1 (GC:1631) |
| `gabbro_core.g_no_perf` | tie-off | GC | When `GABBRO_PERF_CNT` = 0 (GC:1640-1645) |

: Table 13.3: Instances of the performance counters

Both modules are leaves. They have no sub-instances.

## The counters of `u_perf`

`perf_stat_o` is an `mc_perf_stat_t` (PKG:379-395). Each field is a shadow
that holds the last snapped window. Every register has one read-only field,
`VAL`.

| Field | Width | Counts in gabbro | `PERF_*` register | Offset | Source |
|---|---|---|---|---|---|
| `cycles` | 48 | `aclk` cycles between the last two snaps | `PERF_CYCLES_LO` / `_HI` | 0x308 / 0x30C | PC:16, RDL:746, RDL:753, GT:544-545 |
| `cmd_rd` | 32 | RD and RDA accepted by the DFI plane | `PERF_CMD_RD` | 0x310 | PC:17, PC:247, RDL:759, GT:546 |
| `cmd_rda` | 32 | the RDA subset (op RDA, or RD with the AP bit) | `PERF_CMD_RDA` | 0x314 | PC:17, PC:249-250, RDL:765, GT:547 |
| `cmd_wr` | 32 | WR and WRA accepted | `PERF_CMD_WR` | 0x318 | PC:18, PC:248, RDL:771, GT:548 |
| `cmd_wra` | 32 | the WRA subset | `PERF_CMD_WRA` | 0x31C | PC:18, PC:251, RDL:777, GT:549 |
| `cmd_act` | 32 | ACT on the main lane plus the row lane | `PERF_CMD_ACT` | 0x320 | PC:19, PC:256-257, RDL:783, GT:550 |
| `cmd_pre` | 32 | PRE, PREA, every auto-precharge, plus row-lane PRE | `PERF_CMD_PRE` | 0x324 | PC:20, PC:258-259, RDL:789, GT:551 |
| `row_hit` | 32 | reads whose first bank command was their own column | `PERF_ROW_HIT` | 0x328 | PC:21, PC:52-62, RDL:795, GT:552 |
| `row_empty` | 32 | reads whose first bank command was an ACT of their row | `PERF_ROW_EMPTY` | 0x32C | PC:21, PC:52-62, RDL:801, GT:553 |
| `row_conflict` | 32 | reads whose first bank command was a PRE of another open row | `PERF_ROW_CONFLICT` | 0x330 | PC:21, PC:52-62, RDL:807, GT:554 |
| `ar_stall` | 32 | cycles with `arvalid` high and `arready` low at the core | `PERF_AR_STALL` | 0x334 | PC:22, RDL:813, GT:555 |
| `rdq_occ_sum` | 48 | sum over cycles of read bursts outstanding (AR to RLAST) | `PERF_RDQ_OCC_SUM_LO` / `_HI` | 0x338 / 0x33C | PC:23, RDL:819, RDL:826, GT:556-557 |
| `rdq_occ_max` | 16 | most read bursts outstanding in any cycle | `PERF_RDQ_OCC_MAX` | 0x340 | PC:24, RDL:833, GT:558 |
| `rd_lat_sum` | 48 | sum over cycles of read bursts with an AR and no R beat yet | `PERF_RD_LAT_SUM_LO` / `_HI` | 0x344 / 0x348 | PC:25, RDL:839, RDL:846, GT:559-560 |
| `rd_lat_cnt` | 32 | AR handshakes | `PERF_RD_LAT_CNT` | 0x34C | PC:26, RDL:852, GT:561 |

: Table 13.4: Every counter in `mc_perf_stat_t`

Mean read latency, from AR handshake to the first R beat, is
`rd_lat_sum / rd_lat_cnt` when every read of the window has completed
(PC:92-102).

Every counter saturates at its width (PC:219-231). The `_HI` registers carry
bits 47:32 of the 48-bit counters.

### Where gabbro taps the commands

The command counters count at the scheduler's command stream where the DFI
plane accepts it: `cmd_fire_i` = `w_cmd_v && w_cmd_rdy` (GC:1595). The row
lane's ACT and PRE ride in the same word, so they count as `cmd2_act_i` and
`cmd2_pre_i`, gated by `DUAL_ISSUE` (GC:1598-1599). The count is taken in
`aclk`, before the DFI 3.1 plane, so it is the same for either `DFI_CDC_EN`
setting (GC:1568-1573). Every command accepted there reaches the DFI pins one
to one, because gabbro's geometry gives `N_SUBCMD` 1: a BL8 burst is 4 DFI
phases at `DFI_RATE` 4 (GC:158-161, GC:1570; PC:44-51, PC:121-122).

`cmd_ap_i` = `w_cmd_ap` makes a column with the AP bit count as RDA or WRA,
whatever its op code (GC:1597, PC:249).

The stream counted here is the scheduler's output only. It includes the init
commands (they inject through the scheduler plane's external-init port,
GC:1251-1254), refresh and ZQCS, but only RD, WR, ACT and PRE classes have
counters.

### Where gabbro taps the row outcome

Each read is classified once, at the pick, by the first command that fires on
its bank on its behalf while it is that bank's read head (PC:52-80). The
taps are as follows.

| Port | gabbro net | Meaning | Source |
|---|---|---|---|
| `pick_i` | `w_pick_evt` | the scheduler plane's `pick_evt_o`: the command as the pick core fires it, and the row lane beside it | GC:1600, GC:1343, PKG:439-449 |
| `rd_head_i` | `w_rd_head` | each bank's read-head record | GC:1601 |
| `rd_head2_i` | `w_rd_head2` | each bank's second record (the pop shadow) | GC:1602 |
| `rd_slot_row_i` | `w_rd_sch_row` | the store's per-slot rows | GC:1603 |
| `rd_issue_i`, `rd_issue_slot_i` | `w_rd_issue_v && w_rd_issue_rdy`, `w_rd_issue_slot` | a read column issued, and its slot | GC:1604-1605 |
| `bank_open_i` | `w_bank_row_active[0]` | rank 0's open-bank image | GC:1606 |

: Table 13.5: Row-outcome taps

`HEAD_LAG` 1 matches the per-bank FIFO store, whose head record still shows
the popped head in the cycle after a read column. The block reads
`rd_head2_i` for that bank in that cycle (PC:62-67).

Row outcomes are taken at the pick and the command counts at the DFI plane's
accept, up to the release delay later. So `hit + empty + conflict` equals
`cmd_rd` exactly only when, at both snaps, no read is part-way and the
release FIFO is empty (PC:72-75).

### Where gabbro taps the AXI read port

`arvalid_i`, `arready_i`, `rvalid_i`, `rready_i`, `rlast_i` and `rid_i` are the
core's own `s_axi_*` read signals (GC:1607-1612). They are the DFI-word side
of the top's width converter, not the host port (GC:1579-1580).

## `PERF_CTRL.snap` and reading a window

`PERF_CTRL.snap` is a write-only single-pulse field (RDL:727-733). The top
connects its value to `perf_snap_i` (GT:818). The core passes it to `snap_i`
of both blocks (GC:1594, GC:1634).

In the snap cycle:

- every shadow takes its live counter, which holds the cycles before the snap
  cycle;
- every live counter restarts with this cycle's increment.

So no event is lost or counted twice across a snap, and `cycles` reads exactly
the snap-to-snap distance (PC:28-33, PC:477-490, PC:502-530). The two
occupancy states (reads outstanding, reads with no first R) are not counters,
and a snap does not touch them (PC:31-33).

The three row-outcome counters run two register stages behind the others, so
their shadows load on a twice-delayed snap, `r_snap_q2` (PC:34-43,
PC:486-488, PC:532-542). A `PERF_*` read must come 4 or more `aclk` cycles
after the snap write; a back-to-back read through the PeakRDL passthrough
could return the previous window's row counters (PC:38-42). Any APB, AXI-Lite
or UART host path is slower than that.

The software sequence is (RDL:720-724):

1. Write `PERF_CTRL.snap` = 1 to open a window, and discard what the shadows
   now hold.
2. Run the traffic.
3. Write `PERF_CTRL.snap` = 1 again to close the window.
4. Read the `PERF_*` registers. A `_LO` / `_HI` pair cannot tear, because the
   shadows do not change until the next snap.

## Interfaces of `u_perf`

| Group | Signals | Neighbour | Source |
|---|---|---|---|
| Clock, reset | `aclk`, `aresetn` | core | GC:1592-1593 |
| Snap | `snap_i` <- `perf_snap_i` | top, `PERF_CTRL.snap` | GC:1594, GC:306, GT:818 |
| Command stream | `cmd_fire_i`, `cmd_op_i`, `cmd_ap_i`, `cmd2_act_i`, `cmd2_pre_i` | scheduler to DFI plane | GC:1595-1599 |
| Row outcome | Table 13.5 | scheduler plane, store | GC:1600-1606 |
| AXI read | `arvalid_i`, `arready_i`, `rvalid_i`, `rready_i`, `rlast_i`, `rid_i` | core AXI port | GC:1607-1612 |
| Counters | 15 outputs into `perf_stat_o` -> `w_perf` | top, `PERF_*` registers | GC:1613-1627, GC:309, GT:300, GT:821, GT:544-561 |

: Table 13.6: Interfaces of `u_perf`

## CSR fields of `u_perf`

| Register | Offset | Field | Bits | Reset | Meaning | Source |
|---|---|---|---|---|---|---|
| `PERF_CTRL` | 0x300 | `snap` | 0 | 0, write-only pulse | snapshot and restart | RDL:727-733, GT:818 |
| `PERF_INFO` | 0x304 | `built` | 0 | hw: `GABBRO_PERF_CNT` | 1 = counters built | RDL:735-740, GT:543 |
| `PERF_CYCLES_LO` to `PERF_RD_LAT_CNT` | 0x308-0x34C | `VAL` | 31:0 or 15:0 | hw, 0 at reset | Table 13.4 | RDL:742-852, GT:544-561 |

: Table 13.7: CSR fields of `u_perf`

## The pool-age and queue-depth counters, `g_perf.u_age_perf`

Ported to gabbro on 2026-12-26 at the Micro Architect's request, with the
store's pool age (GC:102-105, GC:1629-1630; RDL:854-855). A second counter
block rides the same build switch and the same snap. It answers two questions
about the store: how often the pick retires out of age order and how many
queue heads then sit at age 0 together, and how deep the bank queues get in
each direction.

The store's age rule gives every entry a distinct age while retirements go
oldest first, so exactly one queue head is at age 0. A retirement of a head
that is not at age 0 leaves the entry at 0 where it is and can bring the entry
at 1 down beside it (APC:16-20). The store chapter (Chapter 7) describes the
age rule.

### What the store exports

`mc_bank_fifo_store` drives `age_evt_o` (`mc_age_evt_t`, FS:308-312,
PKG:397-414), which the core carries as `w_age_evt` (GC:496, GC:817). It is
decoded from register vectors that reload every cycle (no enable, no hold):
the per-queue pops, the per-queue head age-0 flags, the per-queue
second-record (head2) age-0 flags, and the queue-depth values, write and read
(FS:1368-1418). The events therefore reach the counters one register behind
the store's own cycle.

| Field | Width | Meaning | Source |
|---|---|---|---|
| `ret` | 1 | A retirement (a bank-queue pop) in the cycle before | FS:1420 |
| `ret_at0` | 1 | The popped head's age-0 flag was up | FS:1421 |
| `heads0` | 6 | Queue heads at age 0, both directions (0 to 16 in gabbro: 8 banks, two directions) | FS:1430-1432 |
| `h2_any0` | 1 | One or more second records (head2, the first peek position) at age 0 | FS:1386-1387, FS:1422 |
| `ret_h2_at0` | 1 | The popped queue's second record was at age 0 as well | FS:1423 |
| `wq_depth`, `rq_depth` | 6 each | Entries in the deepest write / read bank queue, from the store's own occupancy counts | FS:1376-1383, FS:1405-1406, FS:1424-1425 |
| `wq_push`, `rq_push` | 1 each | A write / read record entered a bank queue | FS:1409-1410, FS:1426, FS:1428 |
| `wq_push_depth`, `rq_push_depth` | 6 each | Entries that queue already held before the push | FS:1407-1408, FS:1427, FS:1429 |

: Table 13.8: `mc_age_evt_t`, the store's pool-age and queue-depth events

At `HAS_AGE` 0 the pop and age-flag registers load 0; the queue-depth
registers still run, because they come from the occupancy counts
(FS:1371-1374, FS:1405-1414). gabbro builds `HAS_AGE` 1 (GC:105, GC:726).
Nothing in the store reads the event word, so a build that leaves it unread
(`GABBRO_PERF_CNT` 0) carries no logic for it (FS:308-311, GC:1643). The
alternative entry-store backend drives the event word 0 (GC:835).

### The counters

`u_age_perf` is a leaf module with no parameters and no FSM (APC:71,
APC:78-96). Each event counter is a 32-bit saturating accumulator with one
load term; the three maxima are 8-bit running maxima (APC:98-104,
APC:121-160). `perf_age_stat_o` is an `mc_age_perf_stat_t` (PKG:418-432).

| Counter | Register | Offset | Increments when | Source |
|---|---|---|---|---|
| `ret` | `PERF_AGE_RET` | 0x350 | A retirement: one per column command | APC:112, APC:150, RDL:860, GT:562 |
| `ret_ooo` | `PERF_AGE_RET_OOO` | 0x354 | A retirement of a head not at age 0 while another head was at age 0: the pick passed over the oldest (out of age order) | APC:113, APC:151, RDL:866, GT:563 |
| `ret_tie` | `PERF_AGE_RET_TIE` | 0x358 | A retirement of a head at age 0 while two or more heads were at age 0 (the pick's rotation chose among them) | APC:115, APC:153, RDL:872, GT:564 |
| `cyc_any0` | `PERF_AGE_CYC_ANY0` | 0x35C | Each cycle with one or more heads at age 0 | APC:110, APC:154, RDL:878, GT:565 |
| `cyc_multi0` | `PERF_AGE_CYC_MULTI0` | 0x360 | Each cycle with two or more heads at age 0 | APC:111, APC:155, RDL:884, GT:566 |
| `heads0_max` | `PERF_AGE_HEADS0_MAX` (bits 7:0) | 0x364 | Running maximum of heads at age 0 in a cycle | APC:124, APC:158, RDL:886-891, GT:567 |
| `ret_none0` | `PERF_AGE_RET_NONE0` | 0x368 | A retirement while no head was at age 0 (see below) | APC:114, APC:152, RDL:897, GT:568 |
| `ret_h2_0` | `PERF_AGE_RET_H2_0` | 0x36C | A retirement of a queue whose second record (head2) was at age 0 as well: after the pop that queue still shows an aged head | APC:108, APC:156, RDL:903, GT:569 |
| `cyc_h2_0` | `PERF_AGE_CYC_H2_0` | 0x370 | Each cycle with one or more second records at age 0: two entries of one queue at age 0 | APC:109, APC:157, RDL:909, GT:570 |
| `wq_depth_max` | `PERF_QDEPTH_WR_MAX` (bits 7:0) | 0x378 | Running maximum of the deepest write bank queue | APC:127, APC:148, RDL:918-922, GT:571 |
| `rq_depth_max` | `PERF_QDEPTH_RD_MAX` (bits 7:0) | 0x37C | Running maximum of the deepest read bank queue | APC:128, APC:149, RDL:924-928, GT:572 |
| `wq_over` | `PERF_QDEPTH_WR_OVER` | 0x380 | A write push into a queue that already held `PERF_QDEPTH_CFG.wr_thresh` entries or more | APC:117, APC:146, RDL:930-934, GT:573 |
| `rq_over` | `PERF_QDEPTH_RD_OVER` | 0x384 | A read push into a queue that already held `PERF_QDEPTH_CFG.rd_thresh` entries or more | APC:118, APC:147, RDL:936-940, GT:574 |

: Table 13.9: Every counter in `mc_age_perf_stat_t`

Every retirement falls in exactly one of three groups: the head was at age 0
(`ret` minus the other two), `ret_ooo`, or `ret_none0` (APC:60). `ret_tie` is
the part of the at-age-0 retirements that had company.

**The second record.** Inside one queue the ages rise from head to tail, so a
second record at age 0 means the head is at age 0 too: two entries of the
same bank queue are aged (FS:1364-1366). The head counters cannot see that,
because they count one flag per queue.

**Why `ret_none0` exists.** The store's retirement strobe is registered, so
the ages step one cycle after a pop. A retirement in the very next cycle sees
the flags from before the step: the pool's oldest entry still shows age 1 and
no head is flagged. In that cycle the pick has no aged head to prefer, so the
retirement is neither in nor out of age order by the flags the pick reads
(APC:62-68). Back-to-back columns do this; on gabbro a column occupies one
`aclk` cycle of DQ (`BURST_WORDS` 1, GC:160), so columns can follow each other
in consecutive cycles when tCCD allows.

**Bank-queue depth.** The last four rows size the bank queues per direction
from what a run actually used. Each bank queue is `NUM_ENTRIES` (16) deep in
gabbro, the same as the pool (`BANK_FIFO_DEPTH` 0 selects `NUM_ENTRIES`,
GC:89-90, GC:723). `PERF_QDEPTH_WR_MAX` and `PERF_QDEPTH_RD_MAX` read the
deepest a write queue and a read queue got in the window. `PERF_QDEPTH_CFG`
(0x374, read-write, `wr_thresh` bits 7:0 and `rd_thresh` bits 15:8, both reset
8) names a depth under test per direction, and the two `OVER` counters count
the pushes that found their queue already holding that many entries: the
pushes a queue of that depth would have refused. The threshold changes no
behaviour (RDL:911-916, GT:819-820, GC:307-308, GC:1635-1636).

### Snap behaviour

The snap is the same `PERF_CTRL.snap` pulse and behaves as on `u_perf`: in the
snap cycle each shadow takes its live value and each live counter restarts
from that cycle's increment; the maxima restart from 0 and take that cycle's
value (APC:124-128, APC:146-158, APC:163-181). All thirteen shadows load in
the snap cycle itself; none uses the delayed snap. The events arrive one
register late, so this block's window edges sit one cycle after `u_perf`'s
command counters (APC:54-58). A snap taken on a quiet controller sees no
difference.

### Wiring

| Group | Signals | Neighbour | Source |
|---|---|---|---|
| Clock, reset, snap | `aclk`, `aresetn`, `snap_i` <- `perf_snap_i` | core, `PERF_CTRL.snap` | GC:1632-1634 |
| Thresholds | `wr_thresh_i`, `rd_thresh_i` <- `perf_qd_wr_thresh_i`, `perf_qd_rd_thresh_i` | top, `PERF_QDEPTH_CFG` | GC:1635-1636, GC:307-308, GT:819-820 |
| Events | `evt_i` <- `w_age_evt` <- `u_fifo_store.age_evt_o` | store | GC:1637, GC:496, GC:817 |
| Counters | `stat_o` -> `perf_age_stat_o` -> `w_perf_age` | top, `PERF_AGE_*` and `PERF_QDEPTH_*` registers | GC:1638, GC:310, GT:301, GT:822, GT:562-574 |
| Registers | `PERF_AGE_RET` to `PERF_QDEPTH_RD_OVER`, 0x350 to 0x384; read-only `VAL` except `PERF_QDEPTH_CFG` | software | RDL:854-940 |

: Table 13.10: Pool-age and queue-depth counter interfaces and registers

## How it is checked

- `mc_age_perf_counters` alone:
  `common-ip/dv/tests/fub/test_mc_age_perf_counters.py`. `mc_perf_counters`
  alone: `common-ip/dv/tests/fub/test_mc_perf_counters.py`.
- In gabbro: `test_gabbro_top_perf` builds `gabbro_top_geared` with
  `GABBRO_PERF_CNT` 1 and `DFI_CDC_EN` 0 (PT:286). It compares every `u_perf`
  register against a probe that decodes commands from the DFI pins and
  handshakes at the core's AXI port, in three windows: serial, mixed and idle
  (PT:4-34). For the second block it checks that the registers read 0 at
  reset, samples the store through a probe run through the block's contract,
  and compares the `PERF_AGE_*` and `PERF_QDEPTH_*` registers in each window
  (PT:145-156, PT:186-187, PT:214, PT:248-249). It also checks that at most
  one bank queue pops in any cycle (PT:250-251). This chapter did not run the
  test.
- On the board: the host tool reads the `u_perf` registers by name around
  every timed phase and writes them to a companion `_perf.csv` (HP:1-18,
  HP:26-41). It does not read the `PERF_AGE_*` or `PERF_QDEPTH_*` registers
  (open question 1).

## Measured results

Board runs that carry the `u_perf` counters exist: the `_perf.csv` files
under `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/results/csv/`, dated
2026-12-09 to 2026-12-21. This chapter quotes no number from them; Chapter 17
covers board status.

The pool-age and queue-depth counters are not yet measured on gabbro. They
were ported on 2026-12-26, after the latest board run in the repository, and
no simulation or board result for them is recorded.

## Open questions and stale comments

Stale or garbled comments:

- GC:1574-1578 reads "the read issue (w_rd_issue_v / slot), the bank image,
  and (w_rd_head, either storage backend) and the store's per-slot rows". The
  phrase "and (w_rd_head, ...)" is a broken edit. The intended list is: the
  pick event, the read issue and slot, the bank image, the head records
  `w_rd_head` / `w_rd_head2`, and the per-slot rows (GC:1600-1606).
- APC:65-66 says back-to-back columns happen because "tCCD is one controller
  cycle at DFI rate 2". That describes the DDR2 sibling. gabbro runs
  `DFI_RATE` 4 (GC:66); the statement about consecutive-cycle columns still
  holds there, but for gabbro's own geometry (`BURST_WORDS` 1).
- RDL:716-719 says the block at 0x300 to 0x34F is "the same block, at the same
  addresses" across the family's register maps. That is true of 0x300 to
  0x34F only; the comment does not mention that 0x350 to 0x384 now follow
  (RDL:854-855 does).
- RDL:888 gives the range of `PERF_AGE_HEADS0_MAX` as "0 .. 16", which is
  right for gabbro. PKG:413 gives the event field's range as "(0 .. 32)" and
  APC:26 as "0 .. 2 * NUM_BANKS". The field is 6 bits; the three comments
  disagree only in wording, not in gabbro's behaviour.
- GC:119-121 says that with `GABBRO_PERF_CNT` 0 the core is "bit-identical to
  before". The comment predates the pool age: the default core now builds
  `HAS_AGE` 1 whatever `GABBRO_PERF_CNT` is (GC:105).

Open questions:

1. The board host tool reads only the `u_perf` registers (HP:26-41). Nothing
   on the board path reads `PERF_AGE_*` or `PERF_QDEPTH_*`, or writes
   `PERF_QDEPTH_CFG`. Should `gabbro_perf.py` gain them before the next board
   pass, so the ported counters are collected?
2. `HEAD_LAG` is fixed at 1 (GC:1589) and the block reads `rd_head2_i` in the
   cycle after a read column. With `STORE_BACKEND` 0 the records come from
   `mc_bank_head_records` (GC:935-977). Whether those records lag in the same
   way, so that the row-outcome counters stay right on that backend, was not
   checked. No gabbro test builds `GABBRO_PERF_CNT` 1 with `STORE_BACKEND` 0.
3. With `STORE_BACKEND` 0 and `GABBRO_PERF_CNT` 1, `w_age_evt` is 0
   (GC:835), so every `PERF_AGE_*` and `PERF_QDEPTH_*` counter reads 0 while
   `PERF_INFO.built` reads 1. Software cannot tell "no events" from "this
   backend has none". Is a second build bit wanted?
4. `PERF_QDEPTH_WR_MAX` and `PERF_QDEPTH_RD_MAX` declare only `VAL[7:0]` with
   no reserved field for bits 31:8 (RDL:918-928), while `PERF_AGE_HEADS0_MAX`
   declares one (RDL:889-890). Harmless, but inconsistent.
5. The existing board `_perf.csv` files were taken before the pool age was
   ported. They describe the store without the age and should not be read as
   results for the documented tree.
