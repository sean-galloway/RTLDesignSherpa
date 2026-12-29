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

# Performance Counters (mc_perf_counters in pumice)

pumice can build one block of 15 saturating counters that count DRAM
commands, classify the row outcome of every read, and measure the AXI read
port. The host reads them through the `PERF_*` registers at 0x300 to 0x34C.

**The Nexys A7 board build compiles the counters out.** The build switch
`PUMICE_PERF_CNT` defaults to 0 and the board chain never sets it, so on the
board every `PERF_*` counter register reads 0 and `PERF_INFO.built` reads 0.
The counters exist only in simulation builds that set the parameter to 1.
The rest of this chapter describes the block as built with the parameter 1.

## Block diagram

### Figure 14.1: pumice performance counters: event taps, live counters, snap to shadows, register read

![pumice performance counters: event taps, live counters, snap to shadows, register read](../assets/graphviz/82_pumice_perf_counters.png)

**Source:** [82_pumice_perf_counters.dot](../assets/graphviz/82_pumice_perf_counters.dot)

Read it top-down. The three boxes at the top are nets `pumice_core` already
has; the counter block only observes them and drives nothing back. The
counter block's 15 shadow values leave as one struct, `perf_stat_o`, are
mapped onto read-only register fields in `pumice_top`, and are read by the
host on the register bus at the bottom.

The dashed path on the right is the only control: a write of 1 to
`PERF_CTRL.snap` makes a one-cycle pulse that copies every live counter into
its shadow and restarts the live counter.

## About this chapter

Every statement is read from the documented tree (commit `ae51a748f` with the fixes of 2026-12-27 applied). The block,
`mc_perf_counters`, is common code that granite and gabbro also build; their
shared chapter describes it for those two. pumice builds it with two
parameters set differently (`HEAD_LAG` 0 and `R_PER_ID` 1), does not build
the pool-age counter block `mc_age_perf_counters`, and has no `PERF_AGE_*`
or `PERF_QDEPTH_*` registers, so pumice has this chapter of its own.

Citations are `file:line`. Table 14.1 gives the short file names. Paths are
relative to `projects/components/mem-ctrl-ip/` unless they start with
`projects/`, which is relative to the repository root.

| Citation key | Path |
|---|---|
| `mc_perf_counters.sv` | `common-ip/rtl/fub/mc_perf_counters.sv` |
| `mc_common_pkg.sv` | `common-ip/rtl/includes/mc_common_pkg.sv` |
| `mc_scheduler_plane.sv` | `common-ip/rtl/macro/mc_scheduler_plane.sv` |
| `mc_store_cam.sv` | `common-ip/rtl/macro/mc_store_cam.sv` |
| `pumice_core.sv` | `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv` |
| `pumice_top.sv` | `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top.sv` |
| `pumice_top_geared.sv` | `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top_geared.sv` |
| `pumice_csr.rdl` | `research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl` |
| `pumice_csr.md` | `research-ip/pumice-ddr2-lpddr2/regs/generated/docs/pumice_csr.md` (PeakRDL output, the offset authority) |
| `ddr2_char_macro.sv` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/rtl/ddr2_char_macro.sv` |
| `ddr2_char_top.sv` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/ddr2_char_top.sv` |
| `create_project.tcl` | `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/fpga/tcl/create_project.tcl` |
| `test_pumice_top_perf.py` | `research-ip/pumice-ddr2-lpddr2/dv/tests/top/test_pumice_top_perf.py` |
| `test_mc_perf_counters.py` | `common-ip/dv/tests/fub/test_mc_perf_counters.py` |

: Table 14.1: Source files and citation keys

## Purpose

The counters answer three questions about a window of traffic without a
logic analyzer:

- how many of each DRAM command the scheduler issued;
- for every read column, whether its row was already open (hit), closed
  (empty), or occupied by another row (conflict);
- how long reads waited at the AXI port and how many were outstanding.

A window is the time between two writes of `PERF_CTRL.snap`. All 15 counters
share the same window edges, so their values can be compared with each
other (`mc_perf_counters.sv:28-42`).

## Instance and build switch

The block is `g_perf.u_perf` in `pumice_core`, built only when the parameter
`PUMICE_PERF_CNT` is 1 (`pumice_core.sv:1505-1551`). The parameter defaults
to 0 at all three levels (`pumice_core.sv:170`, `pumice_top.sv:73`,
`pumice_top_geared.sv:90`) and is passed down unchanged
(`pumice_top_geared.sv:414`, `pumice_top.sv:473`).

With the parameter 0 the core drives `perf_stat_o` to 0 and does not read
the snap pulse (`pumice_core.sv:1552-1555`). Every `PERF_*` counter register
then reads 0 and `PERF_INFO.built` reads 0 (`pumice_top.sv:246`).

**The Nexys A7 board build does not carry the counters.** The board chain is
`ddr2_char_top` to `ddr2_char_harness` to `ddr2_char_macro` to
`pumice_top_geared`. The macro's instance of `pumice_top_geared` passes no
`PUMICE_PERF_CNT` (`ddr2_char_macro.sv:544-581`), and the board's project
script has no knob for it (`create_project.tcl`; a search of the repository
finds the parameter set to 1 only at `test_pumice_top_perf.py:284`). On the
board every `PERF_*` register reads 0.

## Parameters

Table 14.2 gives each parameter of `mc_perf_counters` as pumice passes it,
the value it resolves to through the board chain, and the value under the
`pumice_core` defaults where that differs. The board chain does not build
the block; the "board chain" column is what the block would get if
`PUMICE_PERF_CNT` were set there.

| Parameter | Module default | pumice passes | Board chain | pumice_core default | Effect |
|---|---|---|---|---|---|
| `NUM_BANKS` | 8 (`mc_perf_counters.sv:131`) | `NUM_BANKS` (`pumice_core.sv:1507`) | 8 (`ddr2_char_macro.sv:100`) | 8 (`pumice_core.sv:51`) | banks in the row-outcome pipeline; increment width 4 bits (`mc_perf_counters.sv:194`) |
| `ROW_WIDTH` | 14 (`:132`) | `ROW_WIDTH` (`pumice_core.sv:1508`) | 13 (`ddr2_char_top.sv:37`, `ddr2_char_macro.sv:105`) | 14 (`pumice_core.sv:52`) | width of the two row compares in stage 1 |
| `NUM_ENTRIES` | 8 (`:133`) | `NUM_ENTRIES` (`pumice_core.sv:1509`) | 16 (`ddr2_char_macro.sv:114`, `:573`) | 16 (`pumice_core.sv:62`) | read slots: 16 "classified" bits |
| `AXI_ID_WIDTH` | 8 (`:134`) | `IW` (`pumice_core.sv:1510`) | 8 (`ddr2_char_macro.sv:87`) | 8 (`pumice_core.sv:39`) | with `R_PER_ID` 1: 256 mid-burst bits |
| `HEAD_LAG` | 1 (`:137`) | `1'b0` (`pumice_core.sv:1511`) | 0 | 0 | the record of a bank is always its head record |
| `R_PER_ID` | 0 (`:135`) | `RD_PER_ID` (`pumice_core.sv:1512`) | 1 | 1 (`pumice_core.sv:165`) | first R beat tracked per AXI id |
| `ROW_CLASS_EN` | 1 (`:136`) | `SCHED_CORE_EFF == MC_SCHED_BANK_PICK` (`pumice_core.sv:1513`) | 1 | 1 (`pumice_core.sv:565`) | the three row-outcome counters count |
| `CNT_W` | 32 (`:138`) | not passed | 32 | 32 | width of the 11 event counters |
| `WIDE_W` | 48 (`:139`) | not passed | 48 | 48 | width of the cycle counter and the two sums |
| `OCC_W` | 16 (`:140`) | not passed | 16 | 16 | width of the occupancy states and the maximum |

: Table 14.2: mc_perf_counters parameters as pumice builds the block

Three of these values are fixed by pumice, not chosen per build:

- `HEAD_LAG` is the literal 0. pumice's record store (`mc_store_cam`) keeps exact head
  records, so the head record already shows the next read in the cycle
  after a read column (`pumice_core.sv:1511`, `mc_perf_counters.sv:62-67`).
  granite and gabbro pass 1.
- `R_PER_ID` is `RD_PER_ID`, which is `!HAS_SNARF` and must be 1: the core
  refuses to elaborate with `RD_PER_ID` 0 (`pumice_core.sv:165`,
  `pumice_core.sv:545-547`). pumice's read return answers in issue order, so
  bursts of different ids interleave on R (`pumice_core.sv:1502-1504`).
  granite and gabbro pass 0.
- `ROW_CLASS_EN` is 1 because `SCHED_CORE_EFF` is the scheduler setting
  `CFG_SCHED_CORE`, which is `MC_SCHED_BANK_PICK` in pumice's settings file
  (`pumice_core.sv:565`), and the core refuses any
  other scheduler core (`pumice_core.sv:530-532`).

The module checks its ranges at elaboration: `NUM_BANKS` 2 to 16,
`ROW_WIDTH` 1 to 18, `NUM_ENTRIES` 1 to 256, `CNT_W` 16 to 32, `WIDE_W` 33
to 63, `OCC_W` 4 to 16 (`mc_perf_counters.sv:197-216`,
`mc_common_pkg.sv:139`).

| Generate block | Built in pumice | What it holds | Source |
|---|---|---|---|
| `g_perf` (in `pumice_core`) | when `PUMICE_PERF_CNT` is 1 | the instance `u_perf` | `pumice_core.sv:1505` |
| `g_no_perf` (in `pumice_core`) | when `PUMICE_PERF_CNT` is 0 | `perf_stat_o` tied to 0 | `pumice_core.sv:1552-1555` |
| `g_mid_per_id` (in `u_perf`) | yes (`R_PER_ID` 1) | `r_mid`, 256 bits, one per AXI id | `mc_perf_counters.sv:433-439` |
| `g_mid_one` (in `u_perf`) | no | one `r_mid` bit; `rid_i` unread | `mc_perf_counters.sv:440-448` |

: Table 14.3: Generate blocks that decide what pumice builds

## Event taps

Table 14.4 lists every input of the block, the net `pumice_core` connects,
and where that net is driven. Every tap is in the `aclk` domain.

| Block input | Connected in pumice_core | Driven by |
|---|---|---|
| `snap_i` | `perf_snap_i` (`pumice_core.sv:1517`) | `PERF_CTRL.snap`, a one-cycle pulse from the register block (`pumice_top.sv:524`, `pumice_csr.rdl:1132`) |
| `cmd_fire_i` | `w_cmd_v && w_cmd_rdy` (`:1527`) | the scheduler plane's command stream accepted by the DFI plane (`pumice_core.sv:653`, `:1443-1444`) |
| `cmd_op_i`, `cmd_ap_i` | `w_cmd_op`, `w_cmd_ap` (`:1528-1529`) | the same command word (`pumice_core.sv:654`, `:659`) |
| `cmd2_act_i`, `cmd2_pre_i` | `DUAL_ISSUE && w_cmd2_act`, `DUAL_ISSUE && w_cmd2_pre` (`:1530-1531`) | the row lane that rides the same command word (`pumice_core.sv:662`); `DUAL_ISSUE` defaults to 1 (`pumice_core.sv:200`) |
| `pick_i` | `w_pick_evt` (`:1532`) | `u_sched_plane.pick_evt_o` (`pumice_core.sv:1347`), the command at the pick, before the release delay (`mc_scheduler_plane.sv:2026-2034`) |
| `rd_head_i` | `w_rd_head` (`:1533`) | the store's read head record per bank (`u_store.rd_head_o`, `pumice_core.sv:934`, `mc_store_cam.sv:176`) |
| `rd_head2_i` | `w_rd_head2` (`:1534`) | the store's second read record per bank (`u_store.rd_head2_o`, `pumice_core.sv:935`); never selected with `HEAD_LAG` 0 |
| `rd_slot_row_i` | `w_rd_sch_row` (`:1535`) | the row address of each of the 16 read slots (`pumice_core.sv:629`, `:920`) |
| `rd_issue_i` | `w_rd_issue_v && w_rd_issue_rdy` (`:1536`) | the scheduler's read issue accepted by the store (`pumice_core.sv:639`, `:953`, `:955`) |
| `rd_issue_slot_i` | `w_rd_issue_slot` (`:1537`) | the slot of that read (`pumice_core.sv:640`, `:954`) |
| `bank_open_i` | `w_bank_row_active[0]` (`:1538`) | `u_sched_plane.bank_row_active_o`, rank 0 (`pumice_core.sv:1344`) |
| `arvalid_i`, `arready_i` | `s_axi_arvalid`, `s_axi_arready` (`:1539-1540`) | the core's AXI AR channel |
| `rvalid_i`, `rready_i`, `rlast_i`, `rid_i` | `s_axi_rvalid`, `s_axi_rready`, `s_axi_rlast`, `s_axi_rid` (`:1541-1544`) | the core's AXI R channel |

: Table 14.4: Event taps of g_perf.u_perf in pumice_core

The AXI taps are the ports of `pumice_core`, not the host port of
`pumice_top_geared`. When the host data width differs from the core width,
the geared top puts data-width converters between them
(`pumice_top_geared.sv:278-280`), and the counters then see the core side.
On the board chain the two widths are equal (host 64 bits, DRAM beat 32
bits times DFI rate 2; `ddr2_char_top.sv:239-245`,
`pumice_top_geared.sv:131`), so the direct connection is built
(`pumice_top_geared.sv:259`) and the two ports are the same nets.

## The counters

Table 14.5 is the complete list: the 15 fields of `mc_perf_stat_t`
(`mc_common_pkg.sv:379-395`), the event that increments each, where the
event is formed, and the register that reads it. Every counter saturates at
all ones and never wraps (`mc_perf_counters.sv:219-231`).

| Counter | Width | Increments on | Event formed at | Register |
|---|---|---|---|---|
| `cycles` | 48 | every `aclk` cycle | `mc_perf_counters.sv:477` | PERF_CYCLES_LO 0x308, PERF_CYCLES_HI 0x30C |
| `cmd_rd` | 32 | an accepted RD or RDA command | `:247`, `:480` | PERF_CMD_RD 0x310 |
| `cmd_rda` | 32 | an accepted read with auto-precharge: op RDA, or RD with the AP bit | `:249-250`, `:481` | PERF_CMD_RDA 0x314 |
| `cmd_wr` | 32 | an accepted WR or WRA command | `:248`, `:482` | PERF_CMD_WR 0x318 |
| `cmd_wra` | 32 | an accepted write with auto-precharge: op WRA, or WR with the AP bit | `:249`, `:251`, `:483` | PERF_CMD_WRA 0x31C |
| `cmd_act` | 32 | an accepted ACT on the main lane, plus a row-lane ACT in the same word (0, 1 or 2 per cycle) | `:252`, `:257`, `:484` | PERF_CMD_ACT 0x320 |
| `cmd_pre` | 32 | an accepted PRE or PREA, or an auto-precharge column (RDA, WRA), plus a row-lane PRE (0, 1 or 2 per cycle) | `:253`, `:258-259`, `:485` | PERF_CMD_PRE 0x324 |
| `row_hit` | 32 | a read column issued for a slot that no row command has classified | `:341`, `:486` | PERF_ROW_HIT 0x328 |
| `row_empty` | 32 | an ACT of the head read's row, with no precharge for it in the same cycle (0 to 8 per cycle) | `:322-324`, `:344-345`, `:487` | PERF_ROW_EMPTY 0x32C |
| `row_conflict` | 32 | a precharge of another open row on the head read's bank (0 to 8 per cycle) | `:318-321`, `:343`, `:488` | PERF_ROW_CONFLICT 0x330 |
| `ar_stall` | 32 | a cycle with `arvalid` high and `arready` low | `:431`, `:489` | PERF_AR_STALL 0x334 |
| `rdq_occ_sum` | 48 | every cycle, by the number of read bursts outstanding | `:478`, `:494-495` | PERF_RDQ_OCC_SUM_LO 0x338, PERF_RDQ_OCC_SUM_HI 0x33C |
| `rdq_occ_max` | 16 | holds the largest number of read bursts outstanding in the window | `:491` | PERF_RDQ_OCC_MAX 0x340 |
| `rd_lat_sum` | 48 | every cycle, by the number of read bursts that have no R beat yet | `:479`, `:496-497` | PERF_RD_LAT_SUM_LO 0x344, PERF_RD_LAT_SUM_HI 0x348 |
| `rd_lat_cnt` | 32 | an AR handshake | `:429`, `:490` | PERF_RD_LAT_CNT 0x34C |

: Table 14.5: The 15 counters: event, source line in mc_perf_counters.sv, and register

## Command, cycle and read-port counters

### Figure 14.2: pumice mc_perf_counters, part 1: command, cycle and read-port counters

![pumice mc_perf_counters, part 1: command, cycle and read-port counters](../assets/graphviz/83_pumice_perf_cmd_axi.png)

**Source:** [83_pumice_perf_cmd_axi.dot](../assets/graphviz/83_pumice_perf_cmd_axi.dot)

The left column counts commands, the center column counts cycles, and the
right column measures the AXI read port. All three feed one row of shadow
registers. The snap pulse in the center restarts the live counters and
loads the shadows in the same cycle.

### Commands

Commands are counted where the scheduler plane's command stream is accepted
by the DFI plane: `w_cmd_v && w_cmd_rdy` (`pumice_core.sv:1518`). That point
is after the scheduler's release delay, so a command is counted when it is
handed to the DFI plane, not when it is picked
(`mc_perf_counters.sv:44-50`). The row lane's ACT and PRE ride in the same
command word and are counted in the same cycle
(`mc_perf_counters.sv:257-259`).

`cmd_rd` includes RDA and `cmd_wr` includes WRA. `cmd_pre` includes every
auto-precharge, so it is the number of row closes of every kind
(`mc_perf_counters.sv:15-20`).

### Cycles

`r_cycles` adds 1 every cycle (`mc_perf_counters.sv:477`). Because a snap
restarts it from that cycle's own increment, the shadow reads exactly the
number of cycles from one snap to the next (`mc_perf_counters.sv:28-32`).

### AXI read port

Two occupancy states track the read port. A snap does not touch either
(`mc_perf_counters.sv:239-241`):

- `r_rd_out`: read bursts with an AR handshake and no last R beat yet. It
  goes up on an AR handshake and down on an R beat with RLAST
  (`mc_perf_counters.sv:494-495`).
- `r_nofirst`: read bursts with an AR handshake and no R beat at all yet.
  It goes up on an AR handshake and down on a burst's first R beat
  (`mc_perf_counters.sv:496-497`).

Every cycle `rdq_occ_sum` adds `r_rd_out` and `rd_lat_sum` adds `r_nofirst`
(`mc_perf_counters.sv:478-479`). With every read of a window complete,
`rd_lat_sum` divided by `rd_lat_cnt` is the mean number of cycles from AR
handshake to first R handshake (`mc_perf_counters.sv:92-97`).

**pumice difference: first R beat per id.** A first R beat is an R beat for
which the mid-burst bit is 0. pumice returns reads in issue order, so the
beats of bursts with different ids interleave on R, and one mid-burst bit
is not enough. pumice builds one bit per AXI id: `r_mid` is 256 bits at
`AXI_ID_WIDTH` 8, indexed by `rid_i`; an R beat writes `NOT rlast` to its
id's bit (`mc_perf_counters.sv:433-439`). This relies on the beats of one id
never interleaving, which the AXI4 protocol requires of the R channel for a
single id (`mc_perf_counters.sv:98-102`).

## Row outcome

### Figure 14.3: pumice mc_perf_counters, part 2: row outcome of each read, classified at the pick in three register stages

![pumice mc_perf_counters, part 2: row outcome of each read, classified at the pick in three register stages](../assets/graphviz/84_pumice_perf_row_outcome.png)

**Source:** [84_pumice_perf_row_outcome.dot](../assets/graphviz/84_pumice_perf_row_outcome.dot)

Read the center column downward: the pick is decoded, registered (stage 0),
matched per bank against the head read (stage 1), registered again, and
classified (stage 2). The snap pulse on the left is delayed two cycles so
that the row counters use the same window as the others. `r_done` on the
right is the memory that makes each read count once.

### What is classified

Each read column is classified once, by the first command the pick core
fires on its bank on its behalf while it is that bank's read head
(`mc_perf_counters.sv:52-61`):

- its own read column: **hit**;
- an ACT of its row: **empty**;
- a precharge of another open row on its bank while the record's `hit` flag
  is 0: **conflict**. The precharge may be a PRE or WRA on that bank, a
  row-lane PRE on that bank, or a PREA (`mc_perf_counters.sv:318-321`).

A precharge of the read's own open row does not classify it; the read then
takes an ACT and counts as empty. An ACT of another row does not classify
it either (`mc_perf_counters.sv:76-80`).

The classification uses the pick event `w_pick_evt`, not the command stream
the command counters use. The pick event is the command as the pick core
fires it, before the release delay, so it lines up with the head records of
the same cycle (`pumice_core.sv:665-668`, `mc_common_pkg.sv:434-449`).

### Which record: pumice reads the head record only

For each bank the block needs the record the pick core is deciding on in
this cycle. The selection is one line:

`w_rec[b] = (HEAD_LAG && r_rdcol_q[b]) ? rd_head2_i[b] : rd_head_i[b]`
(`mc_perf_counters.sv:284`).

With pumice's `HEAD_LAG` 0 the selection is always `rd_head_i`. The second
record input `rd_head2_i` is connected (`pumice_core.sv:1525`) and never
selected, and the register `r_rdcol_q` is still assigned every cycle
(`mc_perf_counters.sv:402`) while nothing reads it. A synthesis tool removes
both. From the record the block reads three fields: `vld`, `hit` and `slot`
(`mc_perf_counters.sv:403-405`).

### One bit per slot

`r_done` holds one "classified" bit per read slot, 16 bits on pumice
(`mc_perf_counters.sv:337`, `mc_perf_counters.sv:193`). An empty or a
conflict sets the bit of the head's slot. The slot's read column clears the
bit, and counts a hit only if the bit was clear
(`mc_perf_counters.sv:341`, `mc_perf_counters.sv:417-423`).

The bit is per slot, not per bank, because a lookup lane may issue a read
that is not the bank's head; the head's classification must stay with the
head (`mc_perf_counters.sv:68-72`).

On pumice a record can cover more than one DRAM burst. The record's first
burst takes the empty, conflict or hit of its row command, and its later
bursts are hits, because the slot's bit is cleared at each column
(`test_pumice_top_perf.py:35-39`).

### Pipeline and the delayed snap

| Stage | Registers | Holds | Source |
|---|---|---|---|
| 0 | `r0_*` | pick classes, the two banks and rows, per bank `vld` / `hit` / `slot`, the open-bank image, the read issue and its slot | `mc_perf_counters.sv:297-303`, `:388-405` |
| 1 | `r_s1_*` | per bank: a precharge for the head fired, an ACT for the head fired, the head's slot; the read issue and its slot | `mc_perf_counters.sv:328-331`, `:407-412` |
| 2 | `r_hit`, `r_empty`, `r_conflict`, `r_done` | the three live counters and the classified bits | `mc_perf_counters.sv:486-488`, `:417-423` |

: Table 14.6: Row-outcome pipeline stages

Stage 0 registers the pick as it stands, so the counter block adds no logic
to the pick core's timing path (`mc_perf_counters.sv:81-90`). None of the
stage registers has an enable; each reloads every cycle.

Because the row counters increment two cycles after the pick, they use a
snap delayed by two flops, `r_snap_q2` (`mc_perf_counters.sv:413-414`,
`:486-488`, `:532-542`). An event of cycle t therefore lands in the same
window in every counter.

### Equality with cmd_rd

`row_hit + row_empty + row_conflict` equals `cmd_rd` exactly when, at both
snaps, no read is classified but not yet issued and the release FIFO is
empty (`mc_perf_counters.sv:72-75`). The pumice top-level test checks this
sum in its storm phase (`test_pumice_top_perf.py:23-25`).

## PERF_CTRL.snap and reading a window

`PERF_CTRL.snap` is a write-only single-pulse field: a write of 1 drives
`perf_snap_i` high for one cycle (`pumice_csr.rdl:1132`,
`pumice_top.sv:524`). In that cycle:

- the 12 shadows of Figure 14.2 take their live values
  (`mc_perf_counters.sv:516-529`);
- each live counter takes 0 plus that cycle's increment, so no event is
  lost or counted twice (`mc_perf_counters.sv:477-491`);
- two cycles later the three row-outcome shadows load and their live
  counters restart (`mc_perf_counters.sv:486-488`, `:532-542`).

Software procedure: write snap once to start a window and discard what it
returns; run traffic; write snap again; read the registers
(`pumice_csr.rdl:1117-1122`). A read of a row-outcome register must come 4
or more `aclk` cycles after the snap write, because the register block
answers a read in its request cycle (`mc_perf_counters.sv:38-42`). A 48-bit
value is split into a `_LO` and a `_HI` register; both come from the same
shadow, so the pair cannot tear (`pumice_top.sv:249-250`, `:261-262`,
`:264-265`).

## Registers

The 20 registers are at the same offsets as in granite and gabbro
(`pumice_csr.rdl:1112-1116`). pumice's map ends the block at 0x34C: there
are no `PERF_AGE_*` or `PERF_QDEPTH_*` registers (`pumice_csr.md:112-133`).
The field-level reference is in
[the register chapter](../ch08_registers/01_csr_map.md).

| Offset | Register | Access | Reads | RDL | Mapped at |
|---|---|---|---|---|---|
| 0x300 | PERF_CTRL.snap [0] | write-only pulse | none | `pumice_csr.rdl:1132` | `pumice_top.sv:524` |
| 0x304 | PERF_INFO.built [0] | read-only | the `PUMICE_PERF_CNT` parameter | `pumice_csr.rdl:1139` | `pumice_top.sv:246` |
| 0x308 | PERF_CYCLES_LO | read-only | `cycles[31:0]` | `pumice_csr.rdl:1146` | `pumice_top.sv:249` |
| 0x30C | PERF_CYCLES_HI [15:0] | read-only | `cycles[47:32]` | `pumice_csr.rdl:1152` | `pumice_top.sv:250` |
| 0x310 | PERF_CMD_RD | read-only | `cmd_rd` | `pumice_csr.rdl:1159` | `pumice_top.sv:251` |
| 0x314 | PERF_CMD_RDA | read-only | `cmd_rda` | `pumice_csr.rdl:1165` | `pumice_top.sv:252` |
| 0x318 | PERF_CMD_WR | read-only | `cmd_wr` | `pumice_csr.rdl:1171` | `pumice_top.sv:253` |
| 0x31C | PERF_CMD_WRA | read-only | `cmd_wra` | `pumice_csr.rdl:1177` | `pumice_top.sv:254` |
| 0x320 | PERF_CMD_ACT | read-only | `cmd_act` | `pumice_csr.rdl:1183` | `pumice_top.sv:255` |
| 0x324 | PERF_CMD_PRE | read-only | `cmd_pre` | `pumice_csr.rdl:1189` | `pumice_top.sv:256` |
| 0x328 | PERF_ROW_HIT | read-only | `row_hit` | `pumice_csr.rdl:1195` | `pumice_top.sv:257` |
| 0x32C | PERF_ROW_EMPTY | read-only | `row_empty` | `pumice_csr.rdl:1201` | `pumice_top.sv:258` |
| 0x330 | PERF_ROW_CONFLICT | read-only | `row_conflict` | `pumice_csr.rdl:1207` | `pumice_top.sv:259` |
| 0x334 | PERF_AR_STALL | read-only | `ar_stall` | `pumice_csr.rdl:1213` | `pumice_top.sv:260` |
| 0x338 | PERF_RDQ_OCC_SUM_LO | read-only | `rdq_occ_sum[31:0]` | `pumice_csr.rdl:1219` | `pumice_top.sv:261` |
| 0x33C | PERF_RDQ_OCC_SUM_HI [15:0] | read-only | `rdq_occ_sum[47:32]` | `pumice_csr.rdl:1225` | `pumice_top.sv:262` |
| 0x340 | PERF_RDQ_OCC_MAX [15:0] | read-only | `rdq_occ_max` | `pumice_csr.rdl:1232` | `pumice_top.sv:263` |
| 0x344 | PERF_RD_LAT_SUM_LO | read-only | `rd_lat_sum[31:0]` | `pumice_csr.rdl:1239` | `pumice_top.sv:264` |
| 0x348 | PERF_RD_LAT_SUM_HI [15:0] | read-only | `rd_lat_sum[47:32]` | `pumice_csr.rdl:1245` | `pumice_top.sv:265` |
| 0x34C | PERF_RD_LAT_CNT | read-only | `rd_lat_cnt` | `pumice_csr.rdl:1252` | `pumice_top.sv:266` |

: Table 14.7: PERF_* registers of pumice_csr (offsets from pumice_csr.md:112-131)

On the board, `PERF_CTRL` is not in the false-path list of configuration
registers, so the snap pulse is a timed path; this has no effect while the
board does not build the counters.

## Builds and tests

| Build or test | PUMICE_PERF_CNT | Geometry | What it checks | Source |
|---|---|---|---|---|
| Nexys A7 board build | 0, no knob | 8 banks, 16 entries, `ROW_WIDTH` 13 | nothing: the counters are not built | `ddr2_char_macro.sv:544-581` |
| `test_pumice_top_perf`, cell `perf` | 1 | `pumice_top`, `NUM_ENTRIES` 8, DRAM beat 64, BL8, DFI rate 2 | `PERF_INFO.built` reads 1; then four windows (serial, storm, mixed, idle) in which every counter equals a reference probe that decodes commands from the DFI pins and watches AR / R at the core | `test_pumice_top_perf.py:4-43`, `:262`, `:284` |
| `test_mc_perf_counters`, cell `per_id` | (block alone) | `R_PER_ID` 1, `AXI_ID_WIDTH` 4, interleaved R bursts | the per-id first-beat tracking pumice uses | `test_mc_perf_counters.py:42`, `:76` |
| `test_mc_perf_counters`, cell `exact` | (block alone) | `HEAD_LAG` 0 | the record selection pumice uses | `test_mc_perf_counters.py:43`, `:78` |
| `pumice_core_tb_top` | 0 | core bench | nothing: `perf_snap_i` tied 0 | `research-ip/pumice-ddr2-lpddr2/dv/tb/pumice_core_tb_top.sv:258` |

: Table 14.8: Builds and tests that concern the pumice performance counters

No test builds the block with the board's geometry (16 entries, 13-bit
rows, both pumice parameter settings together at `AXI_ID_WIDTH` 8).

## Measured results

None. No pumice board build carries the counters, so there is no board
reading of any `PERF_*` register.

## Open questions and stale comments

1. No pumice board build can turn the counters on: `ddr2_char_macro` does
   not pass `PUMICE_PERF_CNT` (`ddr2_char_macro.sv:544-581`) and the project
   script has no knob. granite's board macro carries the equivalent
   parameter (`GRANITE_PERF_CNT`,
   `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_macro.sv:62`,
   `:733`). A board reading of the pumice counters needs the same
   parameter added to `ddr2_char_macro` and its harness.
2. With `R_PER_ID` 1 and `AXI_ID_WIDTH` 8 the block builds a 256-bit
   `r_mid` register with a 256-way read and write decode
   (`mc_perf_counters.sv:434-438`). The board's traffic generators use far
   fewer ids. The area cost has not been measured, because no synthesis run
   has built the block for pumice.
3. `pumice_core.sv:1498` is a garbled comment: "the bank image, and
   (w_rd_head) and the store's per-slot rows". The intended list is the
   read issue, the bank image, the head records (`w_rd_head`) and the
   per-slot rows.
4. `pumice_core.sv:168-169` ends "the core bit-identical to before". The
   first half of the comment ("no counter logic, perf_stat_o reads 0") is
   the checkable fact; "before" names a past state of the code and should
   go.
5. With `HEAD_LAG` 0, `rd_head2_i` is never selected and `r_rdcol_q` is a
   register nothing reads (`mc_perf_counters.sv:284`, `:402`). The block's
   unused-signal list at `mc_perf_counters.sv:544-556` does not name
   `r_rdcol_q` or the unread `rd_head2_i` fields `vld` and `hit` for this
   case. Whether the lint run is clean for the pumice parameter set was not
   checked.
6. `pumice_core.sv:1491` says the taps are "as gabbro_core's and
   granite_core's". They are not the same in two respects, both stated two
   lines below in the instance: `HEAD_LAG` and `R_PER_ID`. The comment
   should say so.
