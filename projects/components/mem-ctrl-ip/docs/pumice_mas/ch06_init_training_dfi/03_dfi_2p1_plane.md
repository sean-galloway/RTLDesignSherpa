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

# The DFI Plane, `u_dfi_plane` (`mc_dfi_2p1_plane`)

This chapter covers `u_dfi_plane`, the one `mc_dfi_2p1_plane` that
`pumice_core` instantiates. It is the last plane before the PHY: it takes the
scheduler's command words, the record store's write data and the PHY's read
data, and drives the DFI 2.1 bus. It lists what pumice gives the plane, every
child down to the leaf FIFOs, the FIFO depths pumice chooses, the phase and
latency knobs, and the DFI port list. How the shared plane works inside is in
the common MAS
([common MAS chapter 7, the DFI 2.1 plane](../../../common-ip/docs/common_mas/ch07_dfi_2p1_plane/01_mc_dfi_2p1_plane.md)).

## Block diagram

### Figure 13.1: The pumice DFI 2.1 plane as the board build has it: four FIFOs, the command path, the write serializer and the read aligner, down to the DFI pins

![The pumice DFI 2.1 plane as the board build has it: four FIFOs, the command path, the write serializer and the read aligner, down to the DFI pins](../assets/graphviz/67_pumice_dfi_plane.png)

**Source:** [67_pumice_dfi_plane.dot](../assets/graphviz/67_pumice_dfi_plane.dot)

Every figure of this chapter draws the board build (Nexys A7,
`ddr2_char_top`): one clock (`dfi_clk` is the `aclk` net), `DFI_CDC_EN` 0,
DFI 1:2, a 64-bit DFI word, one DFI word per burst, the row lane built, no
calibration capture, no command-history checker. The note box in the figure
lists those values and what the `pumice_core` defaults build instead:
`DFI_CDC_EN` 1, so the four FIFOs are `gaxi_fifo_async`, the init levels
cross as tokens and `g_lost_sync` is built; Table 13.4 gives the depths per
build.

The figure reads in four columns. On the left, the PHY init handshake through
two sticky flops. Next, the write data: from the record store's write-data
drain into the write-data FIFO, then through the write serializer to the
pins; a one-bit token FIFO beside it records each fully staged burst. The
centre, heavy, is the command: from the scheduler's release into the command
FIFO, through the command path to the command pins. On the right, green, the
read data climbs: from the pins through the read aligner into the read-data
FIFO and out to the read return ring. The dashed arrows are the sideband
between the columns: the staged token that lets a WR go, `wr_fire` to the
serializer, `rd_fire` to the aligner and the aligner's slot-free hold back.

Every command passes through the command FIFO: pumice does not build the
command fall-through that granite builds (see "FIFO depths and the
`DFI_CDC_EN` choice"). The plane edge at
the bottom states the timing class of each pin group. The command pins come
from the formatters' output flops through one AND / OR level. The write data,
enable and mask are combinational from the write-data FIFO head and the
serializer's owed count. `dfi_rddata_en` is combinational from the aligner's
delay line, and the returned read word goes into the read-data FIFO with no
register in front of it.

## About the citations

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`, read in the documented tree: commit
ae51a748f with the fixes of 2026-12-27 applied
([Document information](../ch00_front_matter/00_document_info.md)).
Paths that start `rtl/` or `projects/` are repository-root paths.

Short path names used in this chapter:

- PC = `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv`
- PT = `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top.sv`
- PG = `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top_geared.sv`
- RDL = `research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl`
- DP = `common-ip/rtl/macro/mc_dfi_2p1_plane.sv`
- DC = `common-ip/rtl/fub/mc_dfi_cdc.sv`
- CP = `common-ip/rtl/fub/mc_dfi_cmd_path.sv`
- CF = `common-ip/rtl/fub/mc_xddr2_cmd_formatter.sv`
- WS = `common-ip/rtl/fub/mc_dfi_wr_serializer.sv`
- RA = `common-ip/rtl/fub/mc_dfi_rd_aligner.sv`
- SP = `common-ip/rtl/macro/mc_scheduler_plane.sv`
- DT = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/ddr2_char_top.sv`
- DH = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/ddr2_char_harness.sv`
- DM = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/rtl/ddr2_char_macro.sv`

The board builds `ddr2_char_top` (DT), which instantiates `ddr2_char_harness`
(DT:297), which instantiates `ddr2_char_macro` (DH:736), which instantiates
`pumice_top_geared` (DM:545), then `pumice_top` (PG:396), then `pumice_core`
(PT:435).

## Purpose in pumice

The DFI plane has four jobs:

- carry commands, write data and read data between the controller clock
  (`ctl_clk` = `aclk`) and the PHY clock (`dfi_clk`), or decouple them with
  same-clock FIFOs when the two are one net (DC:46-57);
- turn each command word into DFI command-bus signals on the right DFI phase,
  for DDR2 or LPDDR2 (CP:244-251, CF:132-334);
- drive write data `t_phy_wrlat` DFI cycles after each WR (WS:7-11, WS:86-89);
- open the read-enable window `t_rddata_en` cycles after each RD and capture
  the returned words, plus the calibration word after an MRR (RA:7-12,
  RA:119-140, RA:193-249).

It also carries the PHY init handshake for the init plane (chapter 11).

## Instance and parameters

The instance is `pumice_core.u_dfi_plane` (PC:1433-1510). The module file is
DP.

| Parameter | Value in pumice | Board value | Core default | Source |
|---|---|---|---|---|
| `NUM_RANKS` | `NUM_RANKS` | 1 | 1 | PC:1434, PC:48; DM:567 |
| `NUM_BANKS` | `NUM_BANKS` | 8 | 8 | PC:1435, PC:49; DM:568 |
| `ROW_WIDTH` | `ROW_WIDTH` | 13 | 14 | PC:1436, PC:50; DT:37 |
| `COL_WIDTH` | `COL_WIDTH` | 10 | 10 | PC:1437, PC:51; DM:107, DM:570 |
| `DFI_RATE` | `DFI_RATE` | 2 | 2 | PC:1438, PC:52; DT:245 |
| `DRAM_BEAT_WIDTH` | `DRAM_BEAT_WIDTH` | 32 | 64 | PC:1439, PC:53; DT:240 |
| `DFI_BEATS_PER_BURST` | `BL_PUMICE` = `DRAM_BL >> BL_SHIFT` | 2 (BL4, shift 1) | 8 (BL8, shift 0) | PC:1440, PC:334-336, PC:59; DT:244, DT:257-261 |
| `N_SUBCMD` | `N_SUBCMD` | 1 | 1 | PC:1441, PC:352 |
| `SUB_COL_STRIDE` | `SUB_COL_STRIDE` = `DRAM_BL` | 4 | 8 | PC:1442, PC:355 |
| `SUB_PHASE_STRIDE` | `SUB_PHASE_STRIDE` | 1 | 1 | PC:1443, PC:359 |
| `SUBW_MAX` | `$clog2(N_SUBCMD + 1)` | 1 | 1 | PC:1444, PC:665 |
| `BURST_WORDS` | `BURST_WORDS` = `BL_PUMICE / DFI_RATE` | 1 | 4 | PC:1445, PC:351 |
| `HAS_CAL_CAPTURE` | `HAS_LPDDR2 ? 1 : 0` | 0 | 1 | PC:1450, PC:104; DT:348-352 |
| `RD_MAX_OUTSTANDING` | `RD_RET_DEPTH` | 64 | 32 | PC:1451, PC:81; DT:320-324 |
| `RD_FIFO_DEPTH` | `RD_RET_DEPTH * BURST_WORDS` | 64 | 128 | PC:1452 |
| `WD_FIFO_DEPTH` | the constant 32 | 32 | 32 | PC:1456 |
| `CMD_FIFO_DEPTH` | `DFI_CMD_FIFO_DEPTH` | 32 | 32 | PC:1457, PC:208 |
| `DFI_CDC_EN` | `DFI_CDC_EN` | 0 | 1 | PC:1458, PC:198; DM:68, DM:552 |
| `CMD_HISTORY_EN` | `CMD_HISTORY_EN` | 0 | 0 | PC:1459, PC:321; DM:56, DM:546 |
| `HIST_T_RFC`, `HIST_T_RTW`, `HIST_T_WTR` | `HIST_T_RFC_CORE`, `HIST_T_RTW_CORE`, `HIST_T_WTR_CORE` | 0 | 0 | PC:1460-1462, PC:325-327; DM:79-81, DM:561-563 |
| `DUAL_ISSUE` | `DUAL_ISSUE` | 1 | 1 | PC:1463, PC:303; DM:77, DM:559 |

: Table 13.1: Parameters pumice passes to `u_dfi_plane`

| Parameter | Default left | Source |
|---|---|---|
| `CMD_FALLTHRU` | 0 (no command fall-through) | DP:70 |
| `N_FLOP_CROSS` | 2 | DP:64 |
| `USE_JOHNSON` | 0 (Gray pointers) | DP:68 |
| `HIST_T_RCD`, `HIST_T_RP`, `HIST_T_RAS` | 0 | DP:94-96 |
| `BL_WORDS` | `BURST_WORDS` | DP:100 |
| `RD_EN_CYC` | `BL_WORDS` | DP:107 |
| `DFI_DATA_WIDTH` | `DRAM_BEAT_WIDTH * DFI_RATE` (64 board, 128 core default) | DP:73 |
| `CMD_DW` | op + rank + bank + row + col + ap + mrr bits | DP:115 |

: Table 13.2: Plane parameters pumice leaves at their defaults

The core computes its own command-word width, which adds the row-lane fields
`{act, pre, bank, row}` when `DUAL_ISSUE` is 1 (PC:651-652), and packs the
word to match (PC:748-752). On the board the word is 52 bits: 5 op, 1 rank,
3 bank, 13 row, 10 column, the auto-precharge and MRR flags, and 18 bits of
row lane.

The board values come from three places. `ddr2_char_top` sets the geometry:
`ROW_WIDTH` 13, `DRAM_BEAT_WIDTH` 32, `DRAM_DEVICE_WIDTH` 16, `DFI_RATE` 2,
`DRAM_BL` 4 unless the build defines `PUMICE_DRAM_BL`, `RD_RET_DEPTH` 64
unless it defines `PUMICE_RD_RET_DEPTH`, and `HAS_LPDDR2` 0 unless it defines
`CHAR_LPDDR2` (DT:37, DT:240-261, DT:320-324, DT:348-352). `ddr2_char_macro`
sets `DFI_CDC_EN` 0, because it ties `dfi_clk` to `mc_clk` (DM:62-68, DM:587).
Everything else is the `pumice_core` default; neither top has a
`DFI_CMD_FIFO_DEPTH` or `CMD_FALLTHRU` parameter.

## Hierarchy

| Instance path | Module | File | Built in pumice |
|---|---|---|---|
| `u_dfi_plane` | `mc_dfi_2p1_plane` | DP | Yes (PC:1433) |
| `u_dfi_plane.u_cdc` | `mc_dfi_cdc` | DC | Yes (DP:243-284) |
| `u_cdc.g_async.u_cmd_fifo` | `gaxi_fifo_async` | `rtl/cdc/gaxi_fifo_async.sv` | `DFI_CDC_EN` = 1: core default, not the board (DC:131-147) |
| `u_cdc.g_async.u_wd_fifo` | `gaxi_fifo_async` | `rtl/cdc/gaxi_fifo_async.sv` | `DFI_CDC_EN` = 1 (DC:194-210) |
| `u_cdc.g_async.u_wtok_fifo` | `gaxi_fifo_async`, depth `2 x WD_DEPTH` | `rtl/cdc/gaxi_fifo_async.sv` | `DFI_CDC_EN` = 1 (DC:213-229) |
| `u_cdc.g_async.u_rd_fifo` | `gaxi_fifo_async` | `rtl/cdc/gaxi_fifo_async.sv` | `DFI_CDC_EN` = 1 (DC:232-248) |
| `u_cdc.g_async.u_istart_tok` | `gaxi_fifo_async`, 1 bit, depth 4 | `rtl/cdc/gaxi_fifo_async.sv` | `DFI_CDC_EN` = 1 (DC:259-264) |
| `u_cdc.g_async.u_icmp_tok` | `gaxi_fifo_async`, 1 bit, depth 4 | `rtl/cdc/gaxi_fifo_async.sv` | `DFI_CDC_EN` = 1 (DC:290-295) |
| `u_cdc.g_sync.u_cmd_fifo` | `gaxi_fifo_sync` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | `DFI_CDC_EN` = 0: the board (DC:325-338) |
| `u_cdc.g_sync.u_wd_fifo` | `gaxi_fifo_sync` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | `DFI_CDC_EN` = 0 (DC:351-364) |
| `u_cdc.g_sync.u_wtok_fifo` | `gaxi_fifo_sync`, depth `WD_DEPTH` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | `DFI_CDC_EN` = 0 (DC:366-379) |
| `u_cdc.g_sync.u_rd_fifo` | `gaxi_fifo_sync` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | `DFI_CDC_EN` = 0 (DC:382-395) |
| `u_dfi_plane.u_cmd` | `mc_dfi_cmd_path` | CP | Yes (DP:291-339) |
| `u_cmd.g_sub[0].u_fmt` | `mc_xddr2_cmd_formatter` | CF | Yes, one per `N_SUBCMD` (CP:265-330) |
| `u_cmd.g_row2.u_fmt_row2` | `mc_xddr2_cmd_formatter` | CF | `DUAL_ISSUE` = 1: yes (CP:337-393) |
| `u_cmd.g_dfi_cmd_history.u_dfi_cmd_history` | `mc_cmd_history_checker` | `common-ip/rtl/fub/` | Only with `CMD_HISTORY_EN` != 0: DV builds, not the board (CP:445-480) |
| `u_dfi_plane.u_wr` | `mc_dfi_wr_serializer` | WS | Yes (DP:344-362) |
| `u_dfi_plane.u_rd` | `mc_dfi_rd_aligner` | RA | Yes (DP:368-399) |
| `u_rd.g_cal_capture` | capture logic, no sub-instance | RA | `HAS_CAL_CAPTURE` = 1: core default, not the board (RA:194-249) |
| `u_dfi_plane.g_lost_sync.u_lost_sync` | `sync_pulse` | `rtl/cdc/sync_pulse.sv` | `DFI_CDC_EN` = 1: core default, not the board (DP:402-410) |

: Table 13.3: Every instance in pumice's DFI plane

The plane's own logic outside the children is the active-gear phase mask on
the two DFI enable buses (DP:209-227) and the pack and unpack of the FIFO
words (DP:229-238).

### `u_cdc`, the CDC block

#### Figure 13.2: The DFI plane FIFOs (u_cdc) in the board build's same-clock form: four synchronous FIFOs and the write accept coupling, with no command fall-through

![The DFI plane FIFOs (u_cdc) in the board build's same-clock form: four synchronous FIFOs and the write accept coupling, with no command fall-through](../assets/graphviz/68_pumice_dfi_cdc.png)

**Source:** [68_pumice_dfi_cdc.dot](../assets/graphviz/68_pumice_dfi_cdc.dot)

The figure draws the same-clock form (`g_sync`, DC:312-405), which is what
the board builds. The controller side is at the top and the PHY side of the
block is the bar at the bottom. From the left: the two sticky init flops;
the write-data FIFO with the accept coupling above it (a word is accepted
only when both the data FIFO and the token FIFO have room, and the burst's
last word also pushes a token, in the same cycle); the token FIFO; the
command FIFO; and the read-data FIFO, green, climbing. Each FIFO is a
registered boundary, and nothing crosses the block combinationally: a command
offered by the scheduler is written into the command FIFO and reaches the
command path from its head.

The `pumice_core` default (`DFI_CDC_EN` 1, `g_async`, DC:128-310) has the
same four lanes with `gaxi_fifo_async` in place of each FIFO, the token FIFO
at twice the write-data depth, the token pushed one controller cycle after
the last word, and the init levels as one-bit token FIFOs into sticky
latches.

This block is the plane's one clock crossing. It holds four FIFOs: commands,
write data, a write-staged token, and read data (DC:7-22). With
`DFI_CDC_EN` 1 they are Gray-pointer async FIFOs with `N_FLOP_CROSS` 2, and
the init start and complete levels cross as one-bit tokens into sticky
latches (DC:128-310). With `DFI_CDC_EN` 0 they are synchronous FIFOs of the
same depths, and the init levels are plain sticky flops (DC:312-405). The
same-clock form is legal only when `ctl_clk` and `dfi_clk` are one net
(DC:46-57); the board macro ties them (DM:585-588).

In the crossing form the write-staged token is pushed one controller cycle
after a burst's last data word, so the data pointer always settles before its
token (memory-controllers BUG-002; DC:180-192). In the same-clock form, which
the board builds, the token is pushed in the same cycle as the last word
(DC:347-349). The command path will not issue a WR until a token is waiting,
so write data is never behind its command at the PHY (CP:220-226).

`mc_dfi_cdc` has a `CMD_FALLTHRU` option that lets a command skip the empty
command FIFO in the same cycle, in the same-clock form only (DC:58-64,
DC:339-345). pumice leaves it at 0, so `w_cft` is constant 0 and the command
path always sees the FIFO head (DC:340-343). granite passes 1. See open
question 2.

The crossing form also keeps command-FIFO stall counters (DC:149-176). They
are flops inside `g_async` that no logic in the design reads; a `final
$display` prints them at the end of a Verilator run (DC:173-176).

### `u_cmd`, the command path

#### Figure 13.3: The DFI command path (u_cmd): one command word in, accept gate and base phase, two registered formatters and a combinational phase merge

![The DFI command path (u_cmd): one command word in, accept gate and base phase, two registered formatters and a combinational phase merge](../assets/graphviz/69_pumice_dfi_cmd_path.png)

**Source:** [69_pumice_dfi_cmd_path.dot](../assets/graphviz/69_pumice_dfi_cmd_path.dot)

The command word from `u_cdc` enters at the top centre, heavy. The first box
unpacks it, applies the accept gate (the two structural holds arrive from the
top left) and picks the base phase from the phase CSRs at the top right. Two
lanes leave it: the main operation to the main formatter `g_sub[0].u_fmt`,
and the row lane's ACT or PRE to `g_row2.u_fmt_row2`. Each formatter registers
its outputs; the phase merge under them is combinational (AND of the
active-low controls, OR of address, bank and ODT) and drives the pins. On the
left, the fire strobes are registered one cycle after the accept, which lines
them up with the formatter flops.

So the DFI command pins are the formatter flops plus one AND / OR level, not
flops themselves (CP:409-427), and `cmd_ready` and `wr_accept` go back to
`u_cdc` combinationally (CP:436-438). The command-history checker is not in
the figure: the board does not build it.

The command path runs on `dfi_clk`. It pops one command word, unpacks
`{op, rank, bank, row, col, ap, mrr}` (CP:178-185) and the row-lane fields
(CP:350), and gates it (CP:226):

- a RD waits until the read aligner has a free tracking slot (`rd_op_ready`);
- a WR waits until its write-staged token is present (`wr_op_ready`).

It then picks the base phase: RD and RDA on `rd_phase_i`, WR and WRA on
`wr_phase_i`, every other command on `row_phase_i` (CP:244-251). Each
`g_sub[s].u_fmt` formatter places its command on its phase, and the outputs
are merged into one multi-phase word (CP:265-330, CP:409-427). pumice has
`N_SUBCMD` 1 on the board and at the core defaults, so only `g_sub[0]`
exists. The command is accepted when the gate is open (CP:436-438). One cycle
later it raises `wr_fire`, `rd_fire` or `mrr_fire` for the serializer and
aligner (CP:512-524).

### `u_cmd.g_sub[0].u_fmt` and `u_cmd.g_row2.u_fmt_row2`, the formatters

#### Figure 13.4: The DDR2 / LPDDR2 command formatter (mc_xddr2_cmd_formatter): a combinational truth table and phase pack in front of the output registers

![The DDR2 / LPDDR2 command formatter (mc_xddr2_cmd_formatter): a combinational truth table and phase pack in front of the output registers](../assets/graphviz/70_pumice_cmd_formatter.png)

**Source:** [70_pumice_cmd_formatter.dot](../assets/graphviz/70_pumice_cmd_formatter.dot)

One figure serves both instances; they are the same module. The operation
and the target phase enter at the top, combinational from the command path.
The DDR2 truth table (left) and the LPDDR2 CA word (centre) are both decoded
every cycle and `memtype_i` selects between them. For DDR2 the phase pack
places the result on the given phase and NOP on the other; for LPDDR2 it
puts the 20-bit CA word in `dfi_address[19:0]` with `cs_n` on phase 0
(CF:371-378). The output registers are the
only state, so a command appears on the formatter outputs one cycle after it
is accepted. The widths on the bar are the board's: two phases of 13 address
bits and 3 bank bits.

`mc_xddr2_cmd_formatter` holds the JEDEC truth tables:

- the DDR2 `cs_n`, `ras_n`, `cas_n`, `we_n`, bank and address encoding
  (CF:132-241);
- the LPDDR2 CA word, including MRW and MRR from the row field's
  `{MA, OP}` packing (CF:250-334).

For DDR2 it places the command on the phase it is given, NOP on every other
phase (CF:352-390), and it registers every output (CF:395-415). LPDDR2 is
simulated only on pumice: the CA-word path is what the RTL builds, it has
not run on a board, and board work on it waits for an LPDDR board. Its `cmd_ready_o` is
always 1 (CF:404, CF:413). `dfi_odt_o` is always 0: the per-phase ODT value
is assigned only `'0` (CF:120, CF:140), so the merged `dfi_odt_o` pin of
the plane is constant 0 in every pumice build. See open question 1.

`u_fmt_row2` exists when `DUAL_ISSUE` is 1. It formats the row lane's ACT or
PRE on `row_phase_i` in the same DFI word as the main command, DDR2 only
(CP:337-393). The core enables the lane only when the memory is DDR2,
`SCHED_POLICY.dual_issue` is 1, `row_phase` differs from both `rd_phase` and
`wr_phase`, and the run-time sub-command count is 1 (PC:700-703). With the
RDL resets all three phases are 0 (RDL:261-262, RDL:287), so the lane is off
until software sets a distinct `row_phase`. What the scheduler does with the
lane is in chapter 10.

### `u_cmd.g_dfi_cmd_history`, the command-history checker

This block has no figure: no shipped build contains it, and inside this plane
it is one library checker instance with no structure of its own.

When `CMD_HISTORY_EN` is not 0 the command path instantiates
`mc_cmd_history_checker` as `u_dfi_cmd_history` (CP:445-480), the same module
the scheduler plane builds from the same knob (chapter 10), bound to the
commands as they are accepted out of the command FIFO, so the spacing it
sees is the spacing the DRAM sees (CP:440-444). It is a simulation
scoreboard. pumice passes it three windows of its own, `HIST_T_RFC_CORE`,
`HIST_T_RTW_CORE` and `HIST_T_WTR_CORE` (PC:319-327, PC:1459-1462); the
scheduler-side scoreboard does not take them and keeps the scheduler
plane's default windows. The plane's `HIST_T_RCD`, `HIST_T_RP` and
`HIST_T_RAS` are not passed and stay 0 (DP:94-96).

The board build has `CMD_HISTORY_EN` 0 at every level (`ddr2_char_top` does not pass
it; DH:35, DM:56, PG:70, PC:321), so the generate is empty. The DV top
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/dv/tb/ddr2_char_uart_tb_top.sv`
exposes the knob and the three windows (lines 31, 57-59, 166, 188).

### `u_wr`, the write serializer

#### Figure 13.5: The DFI write-data path: the write-data FIFO, the fire delay line, the owed-burst count and the drive, with no state machine

![The DFI write-data path: the write-data FIFO, the fire delay line, the owed-burst count and the drive, with no state machine](../assets/graphviz/71_pumice_dfi_wr_path.png)

**Source:** [71_pumice_dfi_wr_path.dot](../assets/graphviz/71_pumice_dfi_wr_path.dot)

The left column is the data: write words from the record store into the
write-data FIFO of `u_cdc` (drawn here because the serializer pops it), then
the drive, the plane's gear mask and the pins. The right side is the control,
all dashed: `wr_fire` from the command path shifts into the 32-bit delay line
`r_age`; the maturity tap picks the bit `t_phy_wrlat` cycles old; each mature
fire adds one to the owed-burst count `r_owed`, and each driven last word
takes one away. The serializer drives whenever a burst is owed and the FIFO
has a word.

The registered state is the FIFO, `r_age` and `r_owed`. Nothing is registered
between the FIFO head and the pins: `dfi_wrdata` is the FIFO head, and the
enable and mask are combinational from `r_owed`, the maturity tap and the
FIFO's valid (WS:96-115).

The serializer keeps a shift register of WR fires. A fire matures
`t_phy_wrlat` DFI cycles later (WS:75-89). The delay line is sized by
`MAX_WRLAT` = 31 (WS:75); the tap compare accepts an index up to 32
(WS:76-88), and a fire never matures for a larger field value. Each mature fire
adds one burst to an owed count of 3 bits (WS:92-95). While a burst is owed
and the write-data FIFO has a word, it drives one word per cycle with
`dfi_wrdata_en` on every phase and `dfi_wrdata_mask = ~strb` (WS:96-115).
pumice builds it without DBI (`HAS_DBI` default 0, WS:104-115).

The scheduler releases each command `CMD_DELAY_EFF` cycles after it fires, so
that a WR's data is already staged in the write-data FIFO when the WR
arrives: `5 + 2 x BURST_WORDS`, which is 7 on the board and 13 at the core
defaults (PC:666-670). Chapter 10 covers the release.

### `u_rd`, the read aligner

#### Figure 13.6: The DFI read-data path: the enable window down the left, the returned words back up the right through the capture gate and the read-data FIFO

![The DFI read-data path: the enable window down the left, the returned words back up the right through the capture gate and the read-data FIFO](../assets/graphviz/72_pumice_dfi_rd_path.png)

**Source:** [72_pumice_dfi_rd_path.dot](../assets/graphviz/72_pumice_dfi_rd_path.dot)

The left column goes down: `rd_fire` admits a read into the 32-bit delay
line, the enable-window tap picks the bit `t_rddata_en` cycles old and drives
`dfi_rddata_en` on both phases. The right column comes back up, green: the
PHY's `dfi_rddata` and `dfi_rddata_valid` pass the capture gate and are pushed
into the read-data FIFO of `u_cdc`, which the read return ring pops. In the
middle are the two counters the gate uses: the reads in flight
(`r_outstanding`, which also gives `op_ready` back to the command path and
`rd_ret_busy` to the scheduler) and the window credit (`r_credit`). The
calibration capture is dashed: the board does not build it.

The registered state is the delay line, the two counters and the FIFO.
`dfi_rddata_en` is combinational from the delay line, and the returned word
reaches the FIFO's write port with no register (RA:178-181). The PHY cannot
be back-pressured, so a word that meets a full FIFO is lost.

The aligner admits a read on `op_valid && op_ready`. `op_ready` is low once
`RD_MAX_OUTSTANDING` reads are in flight (RA:107-111): 64 on the board, 32 at
the core defaults. Each admitted read opens `dfi_rddata_en` on every phase
for `RD_EN_CYC` DFI cycles (1 on the board, 4 at the core defaults), starting
`t_rddata_en` cycles later (RA:119-140). The delay line is sized by
`MAX_RDDATA_EN` = 31 plus the window width (RA:119-120); the window never
opens for a field value past the end of the line.

Captured words need two things: a read must be outstanding, and a credit from
the enable window must be available. The credit includes the current
enable cycle, combinationally (RA:143-176). This rejects the a7ddrphy's
preamble `rddata_valid`, which comes one cycle before the window (RA:147-161).
The `BURST_WORDS`-th word of a read is marked last (RA:178-181).

`rd_ret_busy_o` is 1 while any read is outstanding (RA:183). It goes to the
scheduler plane (PC:1476, PC:1323), which synchronizes it with two flops
(SP:1061-1071) and passes the result to the pick core (SP:1599). A captured word that meets a full read FIFO is
lost and pulses `err_beat_lost_o` (RA:358). The plane carries that pulse to
`aclk` through `u_lost_sync` when the CDC is on, and as a wire when it is
off (DP:402-413). It reaches the Ocelus plane as the `RD_BEAT_LOST` event
(PC:1479, PC:1624).

pumice sizes the read FIFO so that this cannot happen: the read return ring
holds at most `RD_RET_DEPTH` reads, the aligner tracks the same number, and
the FIFO holds `RD_RET_DEPTH x BURST_WORDS` words (PC:1446-1452).

`g_cal_capture` is built when `HAS_CAL_CAPTURE` is 1. It arms on `cal_expect`,
tracks the MRR's own enable window apart from the demand reads, and captures
the first valid word inside it while no demand read is outstanding
(RA:185-243; memory-controllers BUG-019). The training plane chapter
(chapter 12) covers the other end.

### `g_lost_sync.u_lost_sync`

A `sync_pulse` from `dfi_clk` to `ctl_clk` for the lost-beat pulse
(DP:402-410). With `DFI_CDC_EN` 0 the pulse is passed straight through
(DP:411-412). The board therefore does not build the instance: there the
block is one wire. It has no figure of its own because it is a single
library synchronizer with no structure in this plane; the lost-beat pulse
is the `rd_beat_lost` output at the top of Figure 13.6.

## FIFO depths and the `DFI_CDC_EN` choice

pumice's depths do not depend on `DFI_CDC_EN`. The same expressions feed
both forms (PC:1451-1457):

- **Read return.** `RD_RET_DEPTH x BURST_WORDS`. The aligner cannot push back
  on `dfi_rddata_valid`, so the FIFO must hold every read the return ring can
  have in flight (PC:1446-1449).
- **Write data.** The constant 32. The comment above it gives the need:
  write data is staged for `CMD_DELAY` cycles before its command, so the FIFO
  must hold `CMD_DELAY / BURST_WORDS + 2` bursts without stalling the store's
  drain (PC:1453-1455). The token FIFO beside it is `WD_DEPTH` deep in the
  same-clock form and `2 x WD_DEPTH` in the crossing form (DC:366-379,
  DC:213-229).
- **Command.** `DFI_CMD_FIFO_DEPTH`, 32. The parameter's comment records why:
  the FIFO sits after the scheduler's fire, so a stall on its write side
  would be invisible to the scheduler's JEDEC counters; the plane default of
  8 was proven to stream a burst at one command per cycle, and 32 is kept as
  margin for a real two-clock crossing (PC:199-208).

| Build | `DFI_CDC_EN` | `BURST_WORDS` | `RD_RET_DEPTH` | Read FIFO | Write FIFO | Token FIFO | Command FIFO | Source |
|---|---|---|---|---|---|---|---|---|
| `pumice_core`, `pumice_top`, `pumice_top_geared` defaults | 1 | 4 | 32 | 128 | 32 | 64 | 32 | PC:198, PC:81; PT:62; PG:82, PG:121 |
| Nexys A7 board, shipped (BL4) | 0 | 1 | 64 | 64 | 32 | 32 | 32 | DM:68, DT:257-261, DT:320-324 |
| Nexys A7 board with `PUMICE_DRAM_BL` = 8 | 0 | 2 | 64 | 128 | 32 | 32 | 32 | DT:257-259, PC:351 |

: Table 13.4: DFI FIFO depths per build

The board macro ties `dfi_clk` to `mc_clk` (DM:587), so `DFI_CDC_EN` 0 is the
legal same-clock form. The macro's comment records that the crossing form ran
on this board from 2026-10-24 to 2026-11-07 because the parameter was not
passed down, and that the change took the scheduler-to-pins latency from 7
cycles to about 3 (DM:62-67). The comment is the only source of those two
numbers; it cites no run.

For contrast, granite on the same board uses a 4-deep read FIFO, a 16-deep
write FIFO and a 4-deep command FIFO with the fall-through (the granite MAS,
chapter 13). pumice's same-clock build keeps the depths it uses across a
crossing. See open question 2.

## `DFI_RATE`, gear and phase assignment

`DFI_RATE` is the number of DFI phases per controller cycle, which must equal
the PHY's `nphases`. It sets every DFI bus width (PC:362, PC:370). The top
drives `gear_i` with `log2(DFI_RATE)` (PT:174, PT:589), and the
`DFI_PHASE.gear_ratio` field reads the same constant back (PT:247); the field
is read-only (RDL:263-269). On the board that is 1 (DFI 1:2). With gear equal
to `log2(DFI_RATE)` the plane's phase mask is all ones, and the enable
outputs are unchanged (DP:209-227).

| Knob | Field | Reset | Effect | Source |
|---|---|---|---|---|
| `rd_phase_i` | `DFI_PHASE.rd_phase` [2:0] | 0 | phase of RD / RDA | RDL:261, PT:579, CP:247 |
| `wr_phase_i` | `DFI_PHASE.wr_phase` [6:4] | 0 | phase of WR / WRA | RDL:262, PT:580, CP:248 |
| `row_phase_i` | `DFI_PHASE.row_phase` [15:13] | 0 | phase of every other command and of the row lane | RDL:287, PT:581, CP:249 |
| `gear_i` | build constant; `DFI_PHASE.gear_ratio` [8:7] read-only | `log2(DFI_RATE)` | active phases = `1 << gear` | PT:174, PT:247, PT:589, DP:214-227 |
| `bl_i` | `DFI_PHASE.bl` [12:9] | 8 | run-time sub-command count and strides | RDL:280, PT:590, PC:683-694 |

: Table 13.5: Phase and gear controls

The top passes only the low `PHW` bits of each phase field (PT:579-581). The
core derives the run-time sub-command count from `bl_i` and the gear
(PC:683-694): it is the active phase count divided by `bl_i >> BL_SHIFT` when
the phase count is the larger, else 1. On the board the active phase count is
2 and `bl_i >> 1` is 2 for BL4 and 4 at the reset value 8, so the count is 1
either way, which is also the build's maximum. The sub-command column stride
follows `bl_i` directly (PC:690); with one sub-command per word it is not
used.

## `t_phy_wrlat` and `t_rddata_en`

| Knob | Field | Reset | Unit | Limit | Source |
|---|---|---|---|---|---|
| `t_phy_wrlat_i` | `PHY_TIMING.t_phy_wrlat` [7:0] | 1 | DFI cycles from the WR fire to the first `dfi_wrdata_en` | sized for 31 (WS:75); tap index accepted up to 32 (WS:76-88) | RDL:311, PT:585, WS:86-89 |
| `t_rddata_en_i` | `PHY_TIMING.t_rddata_en` [15:8] | 6 | DFI cycles from the RD admit to the first `dfi_rddata_en` | sized for 31 (RA:119); line length 31 + window width (RA:120-131) | RDL:312, PT:586, RA:122-131 |

: Table 13.6: PHY latency controls

Both feed `dfi_clk`-domain logic straight from the CSR. They are static
configuration and must not change during traffic. The fire strobes are
registered one cycle after the command is accepted, to line up with the
formatter's registered outputs (CP:507-524).

`pumice_top` also uses the two fields to put a floor under the read-to-write
spacing it hands the scheduler: `t_rddata_en + RD_EN_CYC_TOP - t_phy_wrlat`,
clamped to the range 0 to 255 (PT:404-433). `RD_EN_CYC_TOP` there is `(DRAM_BL + DFI_RATE - 1) / DFI_RATE`
(PT:417), which is 2 on the board, while the plane's own enable window is
`RD_EN_CYC` = `BURST_WORDS` = 1 DFI cycle (DP:100, DP:107). See open
question 5.

## Interfaces

| Group | Signals | Domain | Neighbour | Source |
|---|---|---|---|---|
| Clocks | `ctl_clk` = `aclk`, `ctl_rstn`; `dfi_clk`, `dfi_rstn` | both | core | PC:1465-1466, PC:1480-1481 |
| Command in | `cmd_valid_i`, `cmd_ready_o`, `cmd_data_i` | ctl | scheduler release | PC:1467-1469 |
| Write data in | `wd_valid_i`, `wd_ready_o`, `wd_data_i` = `{last, strb, data}` | ctl | record store write-data drain | PC:1470-1472 |
| Read data out | `rd_valid_o`, `rd_ready_i`, `rd_data_o` = `{last, resp, data}` | ctl | read-return ring | PC:1473-1475 |
| Read busy | `rd_ret_busy_o` | dfi (synchronized in the scheduler) | scheduler | PC:1476, PC:1323 |
| Init | `init_start_i`, `init_complete_o` | ctl | init plane | PC:1477-1478 |
| Lost beat | `rd_beat_lost_o` | ctl | Ocelus plane | PC:1479, PC:1624 |
| Config | `memtype_i`, `rd_phase_i`, `wr_phase_i`, `row_phase_i`, `t_phy_wrlat_i`, `t_rddata_en_i`, `gear_i`, `n_subcmd_i`, `sub_col_stride_i`, `sub_phase_stride_i` | static | top CSRs, core | PC:1482-1491 |
| Calibration | `cal_expect_i`, `cal_data_o`, `cal_valid_o` | dfi | training plane | PC:1505-1507 |

: Table 13.7: DFI plane interfaces toward the controller

| DFI signal | Direction | Width (core default / board) | Source |
|---|---|---|---|
| `dfi_address_o` | out | `ROW_WIDTH x DFI_RATE` (28 / 26) | PC:1492, DP:173 |
| `dfi_bank_o` | out | `BKW x DFI_RATE` (6 / 6) | PC:1493, DP:174 |
| `dfi_cas_n_o`, `dfi_ras_n_o`, `dfi_we_n_o` | out | `DFI_RATE` each (2 / 2) | PC:1494-1496, DP:175-177 |
| `dfi_cs_n_o` | out | `NUM_RANKS x DFI_RATE` (2 / 2) | PC:1497, DP:178 |
| `dfi_odt_o` | out, always 0 | `NUM_RANKS x DFI_RATE` (2 / 2) | PC:1498, DP:179 |
| `dfi_wrdata_o` | out | `DFI_DATA_WIDTH` (128 / 64) | PC:1499, DP:181 |
| `dfi_wrdata_en_o` | out | `DFI_RATE` (2 / 2) | PC:1500, DP:182 |
| `dfi_wrdata_mask_o` | out | `DFI_DATA_WIDTH / 8` (16 / 8) | PC:1501, DP:183 |
| `dfi_rddata_en_o` | out | `DFI_RATE` (2 / 2) | PC:1502, DP:185 |
| `dfi_rddata_i` | in | `DFI_DATA_WIDTH` (128 / 64) | PC:1503, DP:186 |
| `dfi_rddata_valid_i` | in | `DFI_RATE` (2 / 2) | PC:1504, DP:187 |
| `dfi_init_start_o` | out | 1 | PC:1508, DP:193 |
| `dfi_init_complete_i` | in | 1 | PC:1509, DP:194 |

: Table 13.8: DFI port list

`pumice_core` has no `dfi_cke`, `dfi_ctrlupd`, `dfi_phyupd` or
`dfi_dram_clk_disable` ports. The board macro ties its versions to constants,
`dfi_cke` high and the rest 0 (DM:537-540).

## CSR fields that drive the plane

| Register | Offset | Field | Bits | Reset | Drives | Source |
|---|---|---|---|---|---|---|
| `DFI_PHASE` | 0x060 | `rd_phase` | 2:0 | 0 | `rd_phase_i` | RDL:261, PT:579 |
| `DFI_PHASE` | 0x060 | `wr_phase` | 6:4 | 0 | `wr_phase_i` | RDL:262, PT:580 |
| `DFI_PHASE` | 0x060 | `gear_ratio` | 8:7 | hw (read-only) | reads `log2(DFI_RATE)` | RDL:269, PT:247 |
| `DFI_PHASE` | 0x060 | `bl` | 12:9 | 8 | `bl_i` | RDL:280, PT:590 |
| `DFI_PHASE` | 0x060 | `row_phase` | 15:13 | 0 | `row_phase_i` | RDL:287, PT:581 |
| `PHY_TIMING` | 0x064 | `t_phy_wrlat` | 7:0 | 1 | `t_phy_wrlat_i` | RDL:311, PT:585 |
| `PHY_TIMING` | 0x064 | `t_rddata_en` | 15:8 | 6 | `t_rddata_en_i` | RDL:312, PT:586 |
| `PHY_TIMING` | 0x064 | `memtype` | 16 | 0 (DDR2) | `memtype_i` | RDL:313, PT:372-373, PT:489 |
| `SCHED_POLICY` | 0x068 | `dual_issue` | 12 | 1 | the row-lane enable, with the phase rule given under the formatters above | RDL:725, PT:582, PC:700-703 |

: Table 13.9: CSR fields of the DFI plane

## Stale comments and open questions

Stale or contradicting comments (the RTL wins):

- CP:243 says the base phase is "everything else phase 0". The code uses
  `row_phase_i` (CP:249).
- CF:17-19 says "v1 places the issued command on phase 0", CF:93 says "All
  other commands stay on phase 0", and CF:350-351 says non-R/W commands use
  phase 0. The formatter places RD and WR on their phases and every other
  command on `row_phase_i` (CF:352-359).
- CP:17-18 names the history checker `pumice_cmd_history_checker`. The
  instance is `mc_cmd_history_checker` (CP:459).
- PC:322-324 says a testbench may want the wire checker armed while the
  scheduler one is not, or the reverse. One knob, `CMD_HISTORY_EN`, builds
  both (PC:1136, PC:1459); what stays separate is the windows.
- PC:19-21 says the datapath crossing is "async gaxi FIFOs only". With
  `DFI_CDC_EN` 0, which the board builds, the FIFOs are synchronous
  (DC:312-405).
- PC:28 names the documentation as `docs/uarch/PUMICE_DFI_PLANE_UARCH.md`;
  this chapter is the current description of the plane in pumice.
- RDL:267-268 says the Nexys A7 a7ddrphy has `nphases` 4, "so this reads 2".
  The shipped board build is DFI 1:2 (DT:245), so `gear_ratio` reads 1
  (PT:174, PT:247). RDL:275-279 likewise describes the board as BL8 at
  `nphases` 4; the shipped build is BL4 at 1:2 (DT:251-261).
- A comment in `ddr2_char_top` at DT:235-237 says the `gear_ratio` RTL
  reset is 2 and "the host sets it explicitly". The field is read-only and
  driven from the build (RDL:269, PT:247). The host's `set_dfi_phase`
  docstring carries the same statement
  (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/host/pumice_device.py:379-380`).
- PC:301-302 says of the row lane that "the CSR resets OFF".
  `SCHED_POLICY.dual_issue` resets to 1 (RDL:725). The lane is off at reset
  because the three phase fields all reset to 0 (PC:700-703), not because of
  the enable.
- PC:1453-1455 gives the write-FIFO need as `CMD_DELAY / BURST_WORDS + 2`
  bursts; the value under it is the constant 32, not that expression
  (PC:1456). With the board's `CMD_DELAY_EFF` 7 and `BURST_WORDS` 1 the need
  is 9 words, so 32 covers it.

Open questions:

1. `dfi_odt_o` is constant 0: the formatter's per-phase ODT value is only
   ever assigned `'0` (CF:120, CF:140, CF:369, CF:388), both formatters'
   outputs are ORed (CP:409-427), and the plane passes the result to the pin
   (DP:179). Does the board PHY drive DDR2 ODT itself, or is ODT missing?
2. pumice does not pass `CMD_FALLTHRU` (PC:1433-1463), so the board's
   same-clock build writes every command into the 32-deep command FIFO and
   reads it back, where granite's same-clock build lets a command pass an
   empty FIFO in its own cycle (DC:58-64, DC:339-345). The read and write
   FIFOs likewise keep their crossing depths (64 and 32 against granite's 4
   and 16). Is that intended for the research line, or should pumice take
   the fall-through and the smaller same-clock depths?
3. The DFI command pins are not flops. Each formatter registers its outputs
   (CF:395-415), and the command path then merges the main formatter and the
   row-lane formatter with one AND / OR level (CP:409-427) before the plane's
   output ports. Is one logic level after the last flop acceptable at the PHY
   boundary for every target, or should the merge sit in front of a single
   output register?
4. Three more PHY-facing signals are combinational in the board build:
   `dfi_wrdata`, `dfi_wrdata_en` and `dfi_wrdata_mask` from the write-data
   FIFO head and the owed count (WS:96-115), `dfi_rddata_en` from the
   aligner's delay line (RA:119-140, masked at DP:226-227), and
   `dfi_rddata` / `dfi_rddata_valid` into the read-data FIFO's write port
   (RA:178-181). Should the plane register them, at the cost of one cycle
   each that `t_phy_wrlat` and `t_rddata_en` would absorb?
5. `pumice_top`'s read-to-write floor uses `RD_EN_CYC_TOP` =
   `(DRAM_BL + DFI_RATE - 1) / DFI_RATE` (PT:417), which counts device beats
   per DFI phase and gives 2 on the board. The plane's enable window is
   `BURST_WORDS` = 1 DFI cycle there, because one DFI phase carries two
   16-bit device beats (PC:334-336, PC:351; DP:100, DP:107). The floor is
   one cycle higher than the window it is meant to cover whenever
   `DRAM_BEAT_WIDTH` exceeds `DRAM_DEVICE_WIDTH`. Is the extra cycle
   intended margin, or should the floor use `BURST_WORDS`?
6. `CMD_HISTORY_EN` arms the DFI-wire checker with only three of its six
   windows: pumice passes `HIST_T_RFC`, `HIST_T_RTW` and `HIST_T_WTR` and
   leaves `HIST_T_RCD`, `HIST_T_RP` and `HIST_T_RAS` at 0 (PC:1459-1462,
   DP:94-99). A window of 0 disables that check
   (`common-ip/rtl/fub/mc_cmd_history_checker.sv:43`), so tRCD, tRP and tRAS
   are not audited at the wire. Is the wire checker meant to audit only
   those three spacings?
