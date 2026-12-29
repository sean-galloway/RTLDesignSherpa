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
`granite_core` instantiates. It is the last plane before the PHY: it takes the
scheduler's command words, the store's write data and the PHY's read data,
and drives the DFI 2.1 bus. It lists what granite gives the plane, every
child down to the leaf FIFOs, the FIFO depths granite chooses, the phase and
latency knobs, and the DFI port list. How the shared plane works inside is in
the common MAS
([common MAS, the DFI 2.1 plane](../../shared_mas/ch_dfi_2p1_plane/01_dfi_2p1_plane.md)).

## Block diagram

### Figure 12.1: The granite DFI 2.1 plane as the board SKU builds it: four FIFOs, the command path, the write serializer and the read aligner, down to the DFI pins

![The granite DFI 2.1 plane as the board SKU builds it: four FIFOs, the command path, the write serializer and the read aligner, down to the DFI pins](../assets/graphviz/67_granite_dfi_plane.png)

**Source:** [67_granite_dfi_plane.dot](../assets/graphviz/67_granite_dfi_plane.dot)

Every figure of this chapter draws the board SKU (Nexys A7,
`granite_char_top`): one clock (`dfi_clk` is the `aclk` net), `DFI_CDC_EN` 0,
DFI 1:2, a 64-bit DFI word, one DFI word per burst, the row lane built, no
calibration capture. The note box in the figure lists those values and what
the `granite_core` defaults build instead: `DFI_CDC_EN` 1, so the four FIFOs
are `gaxi_fifo_async`, the init levels cross as tokens and `g_lost_sync` is
built; Table 12.4 gives the depths per build.

The figure reads in four columns. On the left, the PHY init handshake through
two sticky flops. Next, the write data: from the store's write-data drain
into the write-data FIFO, then through the write serializer to the pins; a
one-bit token FIFO beside it records each fully staged burst. The centre,
heavy, is the command: from the scheduler's release into the command FIFO
(skipped when it is empty), through the command path to the command pins. On
the right, green, the read data climbs: from the pins through the read
aligner into the read-data FIFO and out to the read return ring. The dashed
arrows are the sideband between the columns: the staged token that lets a WR
go, `wr_fire` to the serializer, `rd_fire` to the aligner and the aligner's
slot-free hold back.

The plane edge at the bottom states the timing class of each pin group. The
command pins come from the formatters' output flops through one AND / OR
level. The write data, enable and mask are combinational from the write-data
FIFO head and the serializer's owed count. `dfi_rddata_en` is combinational
from the aligner's delay line, and the returned read word goes into the
read-data FIFO with no register in front of it.

## About the citations

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`. Every file is read at commit ae51a748f
with the fixes of 2026-12-27, the scheduler settings file of 2026-12-28 and
the scheduler convergence of 2026-12-28 (memory-controllers MC-063) applied, and every line number is a line of that
tree. Paths that start `rtl/` or
`projects/` are repository-root paths.

Short path names used in this chapter:

- GC = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv`
- GT = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv`
- GP = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv`
- RDL = `perf-efficient-ip/granite-ddr2-lpddr2/regs/granite_csr.rdl`
- DP = `common-ip/rtl/macro/mc_dfi_2p1_plane.sv`
- DC = `common-ip/rtl/fub/mc_dfi_cdc.sv`
- CP = `common-ip/rtl/fub/mc_dfi_cmd_path.sv`
- CF = `common-ip/rtl/fub/mc_xddr2_cmd_formatter.sv`
- WS = `common-ip/rtl/fub/mc_dfi_wr_serializer.sv`
- RA = `common-ip/rtl/fub/mc_dfi_rd_aligner.sv`
- SP = `common-ip/rtl/macro/mc_scheduler_plane.sv`
- AB = `common-ip/rtl/fub/mc_cmd_arb_bank.sv`
- CT = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv`
- CM = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_macro.sv`
- CH = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_harness.sv`

## Purpose in granite

The DFI plane has four jobs:

- carry commands, write data and read data between the controller clock
  (`ctl_clk` = `aclk`) and the PHY clock (`dfi_clk`), or decouple them with
  same-clock FIFOs when the two are one net (DC:46-57);
- turn each command word into DFI command-bus signals on the right DFI phase,
  for DDR2 or LPDDR2 (CP:226-251, CF:132-334);
- drive write data `t_phy_wrlat` DFI cycles after each WR (WS:7-11, WS:86-89);
- open the read-enable window `t_rddata_en` cycles after each RD and capture
  the returned words, plus the calibration word after an MRR (RA:7-12,
  RA:119-140, RA:193-249).

It also carries the PHY init handshake for the init plane (chapter 10,
Section 12.9).

## Instance and parameters

The instance is `granite_core.u_dfi_plane` (GC:1106-1177). The module file is
DP.

| Parameter | Value in granite | Core default value | Source |
|---|---|---|---|
| `NUM_RANKS` | `NUM_RANKS` | 1 | GC:1107, GC:35 |
| `NUM_BANKS` | `NUM_BANKS` | 8 | GC:1108, GC:36 |
| `ROW_WIDTH` | `ROW_WIDTH` | 14 (13 on the rig, CT:29) | GC:1109, GC:37 |
| `COL_WIDTH` | `COL_WIDTH` | 10 | GC:1110, GC:38 |
| `DFI_RATE` | `DFI_RATE` | 2 (rig: 2, or 4 under `GRANITE_DFI4`) | GC:1111, GC:39, CT:221-228 |
| `DRAM_BEAT_WIDTH` | `DRAM_BEAT_WIDTH` | 64 (rig: 32) | GC:1112, GC:40, CT:219 |
| `DFI_BEATS_PER_BURST` | `BL_PUMICE` = `DRAM_BL >> BL_SHIFT` | 8 (rig: 2, or 4 under DFI4) | GC:1113, GC:144-147 |
| `N_SUBCMD` | `N_SUBCMD` | 1 | GC:1114, GC:150 |
| `SUB_COL_STRIDE` | `SUB_COL_STRIDE` = `DRAM_BL` | 8 | GC:1115, GC:151 |
| `SUB_PHASE_STRIDE` | `SUB_PHASE_STRIDE` | 1 | GC:1116, GC:152 |
| `SUBW_MAX` | `$clog2(N_SUBCMD + 1)` | 1 | GC:1117, GC:319 |
| `BURST_WORDS` | `BURST_WORDS` | 4 (rig: 1) | GC:1118, GC:149 |
| `HAS_CAL_CAPTURE` | `HAS_LPDDR2 ? 1 : 0` | 1 (rig: 0, CT:536) | GC:1119 |
| `RD_MAX_OUTSTANDING` | `RD_RET_DEPTH` | 32 (rig: 64, CT:612-616) | GC:1120, GC:44 |
| `RD_FIFO_DEPTH` | `DFI_RD_FIFO_EFF` | see Section 12.6 | GC:1121, GC:1082-1083 |
| `WD_FIFO_DEPTH` | `DFI_WD_FIFO_EFF` | see Section 12.6 | GC:1122, GC:1092-1094 |
| `CMD_FIFO_DEPTH` | `DFI_CMD_FIFO_EFF` | see Section 12.6 | GC:1123, GC:1103-1104 |
| `DFI_CDC_EN` | `DFI_CDC_EN` | 1 (rig: 0) | GC:1124, GC:84, CM:52 |
| `CMD_FALLTHRU` | `GRANITE_DFI_CMD_FALLTHRU` = 1 | 1 | GC:1125, GP:92 |
| `CMD_HISTORY_EN` | 0 | - | GC:1126 |
| `HIST_T_RFC`, `HIST_T_RTW`, `HIST_T_WTR` | 0 | - | GC:1127-1129 |
| `DUAL_ISSUE` | `DUAL_ISSUE` | 1 | GC:1130, GC:76 |

: Table 12.1: Parameters granite passes to `u_dfi_plane`

| Parameter | Default left | Source |
|---|---|---|
| `N_FLOP_CROSS` | 2 | DP:64 |
| `USE_JOHNSON` | 0 (Gray pointers) | DP:68 |
| `HIST_T_RCD`, `HIST_T_RP`, `HIST_T_RAS` | 0 | DP:94-96 |
| `BL_WORDS` | `BURST_WORDS` | DP:100 |
| `RD_EN_CYC` | `BL_WORDS` | DP:107 |
| `DFI_DATA_WIDTH` | `DRAM_BEAT_WIDTH * DFI_RATE` (128 core, 64 rig) | DP:73 |
| `CMD_DW` | op + rank + bank + row + col + ap + mrr bits | DP:115 |

: Table 12.2: Plane parameters granite leaves at their defaults

The core computes its own command-word width, which adds the row-lane fields
when `DUAL_ISSUE` is 1 (GC:314-315), and packs the word to match
(GC:415-421).

## Hierarchy

| Instance path | Module | File | Built in granite |
|---|---|---|---|
| `u_dfi_plane` | `mc_dfi_2p1_plane` | DP | Yes (GC:1106) |
| `u_dfi_plane.u_cdc` | `mc_dfi_cdc` | DC | Yes (DP:243-284) |
| `u_cdc.g_async.u_cmd_fifo` | `gaxi_fifo_async` | `rtl/cdc/gaxi_fifo_async.sv` | `DFI_CDC_EN` = 1 (DC:128-147) |
| `u_cdc.g_async.u_wd_fifo` | `gaxi_fifo_async` | `rtl/cdc/gaxi_fifo_async.sv` | `DFI_CDC_EN` = 1 (DC:194-210) |
| `u_cdc.g_async.u_wtok_fifo` | `gaxi_fifo_async`, depth `2 x WD_DEPTH` | `rtl/cdc/gaxi_fifo_async.sv` | `DFI_CDC_EN` = 1 (DC:213-229) |
| `u_cdc.g_async.u_rd_fifo` | `gaxi_fifo_async` | `rtl/cdc/gaxi_fifo_async.sv` | `DFI_CDC_EN` = 1 (DC:232-248) |
| `u_cdc.g_async.u_istart_tok` | `gaxi_fifo_async`, 1 bit, depth 4 | `rtl/cdc/gaxi_fifo_async.sv` | `DFI_CDC_EN` = 1 (DC:259-264) |
| `u_cdc.g_async.u_icmp_tok` | `gaxi_fifo_async`, 1 bit, depth 4 | `rtl/cdc/gaxi_fifo_async.sv` | `DFI_CDC_EN` = 1 (DC:290-295) |
| `u_cdc.g_sync.u_cmd_fifo` | `gaxi_fifo_sync` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | `DFI_CDC_EN` = 0 (DC:325-338) |
| `u_cdc.g_sync.u_wd_fifo` | `gaxi_fifo_sync` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | `DFI_CDC_EN` = 0 (DC:351-364) |
| `u_cdc.g_sync.u_wtok_fifo` | `gaxi_fifo_sync`, depth `WD_DEPTH` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | `DFI_CDC_EN` = 0 (DC:366-379) |
| `u_cdc.g_sync.u_rd_fifo` | `gaxi_fifo_sync` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | `DFI_CDC_EN` = 0 (DC:382-395) |
| `u_dfi_plane.u_cmd` | `mc_dfi_cmd_path` | CP | Yes (DP:291-339) |
| `u_cmd.g_sub[0].u_fmt` | `mc_xddr2_cmd_formatter` | CF | Yes, one per `N_SUBCMD` (CP:265-330) |
| `u_cmd.g_row2.u_fmt_row2` | `mc_xddr2_cmd_formatter` | CF | `DUAL_ISSUE` = 1 (CP:337-393) |
| `u_cmd.g_dfi_cmd_history.u_dfi_cmd_history` | `mc_cmd_history_checker` | `common-ip/rtl/fub/` | No: `CMD_HISTORY_EN` = 0 (CP:445-480) |
| `u_dfi_plane.u_wr` | `mc_dfi_wr_serializer` | WS | Yes (DP:344-362) |
| `u_dfi_plane.u_rd` | `mc_dfi_rd_aligner` | RA | Yes (DP:368-399) |
| `u_rd.g_cal_capture` | capture logic, no sub-instance | RA | `HAS_CAL_CAPTURE` = 1 (RA:194-249) |
| `u_dfi_plane.g_lost_sync.u_lost_sync` | `sync_pulse` | `rtl/cdc/sync_pulse.sv` | `DFI_CDC_EN` = 1 (DP:402-410) |

: Table 12.3: Every instance in granite's DFI plane

The plane's own logic outside the children is the active-gear phase mask on
the two DFI enable buses (DP:209-227) and the pack and unpack of the FIFO
words (DP:229-238).

### `u_cdc`, the CDC block

#### Figure 12.2: The DFI plane FIFOs (u_cdc) in the board SKU's same-clock form: four synchronous FIFOs, the write accept coupling and the command fall-through

![The DFI plane FIFOs (u_cdc) in the board SKU's same-clock form: four synchronous FIFOs, the write accept coupling and the command fall-through](../assets/graphviz/68_granite_dfi_cdc.png)

**Source:** [68_granite_dfi_cdc.dot](../assets/graphviz/68_granite_dfi_cdc.dot)

The figure draws the same-clock form (`g_sync`, DC:312-405), which is what
the board SKU builds. The controller side is at the top and the PHY side of
the block is the bar at the bottom. From the left: the two sticky init
flops; the write-data FIFO with the accept coupling above it (a word is
accepted only when both the data FIFO and the token FIFO have room, and the
burst's last word also pushes a token, in the same cycle); the token FIFO;
the command FIFO with the fall-through select under it; and the read-data
FIFO, green, climbing. Each FIFO is a registered boundary. The one
combinational crossing is the command fall-through: when the command FIFO is
empty the offered command goes to the command path in the same cycle and is
never written.

The `granite_core` default (`DFI_CDC_EN` 1, `g_async`, DC:128-310) has the
same four lanes with `gaxi_fifo_async` in place of each FIFO, the token FIFO
at twice the write-data depth, the token pushed one controller cycle after
the last word, the init levels as one-bit token FIFOs into sticky latches,
and no fall-through.

This block is the plane's one clock crossing. It holds four FIFOs: commands,
write data, a write-staged token, and read data (DC:7-22). With
`DFI_CDC_EN` 1 they are Gray-pointer async FIFOs with `N_FLOP_CROSS` 2, and the
init start and complete levels cross as one-bit tokens into sticky latches
(DC:128-310). With `DFI_CDC_EN` 0 they are synchronous FIFOs of the same
depths, except the token FIFO, which is `WD_DEPTH` deep and not twice that
(DC:215, DC:368), and the init levels are plain sticky flops (DC:312-405). The same-clock
form is legal only when `ctl_clk` and `dfi_clk` are one net (DC:46-57).

In the crossing form the write-staged token is pushed one controller cycle
after a burst's last data word, so the data pointer always settles before its
token (memory-controllers BUG-002; DC:180-192). In the same-clock form, which
the board SKU builds, the token is pushed in the same cycle as the last word
(DC:347-349). The command path will not issue a
WR until a token is waiting, so write data is never behind its command at the
PHY (CP:220-226).

`CMD_FALLTHRU` 1 lets a command skip the empty command FIFO in the same
cycle, but only in the same-clock form (DC:58-64, DC:339-345). In the
crossing form the parameter has no effect.

The command-FIFO stall counters in the crossing form have no output port.
Simulation reads them by hierarchy and prints them at the end of a run
(DC:149-176).

### `u_cmd`, the command path

#### Figure 12.3: The DFI command path (u_cmd): one command word in, accept gate and base phase, two registered formatters and a combinational phase merge

![The DFI command path (u_cmd): one command word in, accept gate and base phase, two registered formatters and a combinational phase merge](../assets/graphviz/69_granite_dfi_cmd_path.png)

**Source:** [69_granite_dfi_cmd_path.dot](../assets/graphviz/69_granite_dfi_cmd_path.dot)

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
`u_cdc` combinationally (CP:436-438).

The command path runs on `dfi_clk`. It pops one command word, unpacks
`{op, rank, bank, row, col, ap, mrr}` (CP:178-185) and the row-lane fields
(CP:350), and gates it (CP:226):

- a RD waits until the read aligner has a free tracking slot (`rd_op_ready`);
- a WR waits until its write-staged token is present (`wr_op_ready`).

It then picks the base phase: RD and RDA on `rd_phase_i`, WR and WRA on
`wr_phase_i`, every other command on `row_phase_i` (CP:244-251). Each
`g_sub[s].u_fmt` formatter places its command on its phase, and the outputs
are merged into one multi-phase word (CP:265-330, CP:409-427). Granite has
`N_SUBCMD` 1 in every committed build, so only `g_sub[0]` exists. The command
is accepted when the gate is open (CP:436-438). One cycle later it raises
`wr_fire`, `rd_fire` or `mrr_fire` for the serializer and aligner (CP:512-524).

The command path does not build the history checker: `CMD_HISTORY_EN` is 0
(CP:445).

### `u_cmd.g_sub[0].u_fmt` and `u_cmd.g_row2.u_fmt_row2`, the formatters

#### Figure 12.4: The DDR2 / LPDDR2 command formatter (mc_xddr2_cmd_formatter): a combinational truth table and phase pack in front of the output registers

![The DDR2 / LPDDR2 command formatter (mc_xddr2_cmd_formatter): a combinational truth table and phase pack in front of the output registers](../assets/graphviz/70_granite_cmd_formatter.png)

**Source:** [70_granite_cmd_formatter.dot](../assets/graphviz/70_granite_cmd_formatter.dot)

One figure serves both instances; they are the same module. The operation
and the target phase enter at the top, combinational from the command path.
The DDR2 truth table (left) and the LPDDR2 CA word (centre) are both decoded
every cycle and `memtype_i` selects between them. The phase pack places the
result on the given phase and NOP on the other. The output registers are the
only state, so a command appears on the formatter outputs one cycle after it
is accepted. The widths on the bar are the board's: two phases of 13 address
bits and 3 bank bits. The phase placement is the DDR2 path. With LPDDR2 the
20-bit CA word goes on the low 20 bits of `dfi_address` with `cs_n` on phase
0, and the target phase is not used (CF:371-378).

`mc_xddr2_cmd_formatter` holds the JEDEC truth tables:

- the DDR2 `cs_n`, `ras_n`, `cas_n`, `we_n`, bank and address encoding
  (CF:132-241);
- the LPDDR2 CA word, including MRW and MRR from the row field's
  `{MA, OP}` packing (CF:250-334).

For DDR2 it places the command on the phase it is given, NOP on every other
phase (CF:352-390), and registers every output (CF:395-415). Its `cmd_ready_o` is
always 1 (CF:404, CF:413). `dfi_odt_o` is always 0: the per-phase ODT value
is assigned only `'0` (CF:120, CF:140), so the merged `dfi_odt_o` pin of
the plane is constant 0 in every granite build. See open item 1.

`u_fmt_row2` exists when `DUAL_ISSUE` is 1. It formats the row lane's ACT or
PRE on `row_phase_i` in the same DFI word as the main command, DDR2 only
(CP:337-393). The core enables the lane only when the memory is DDR2,
`SCHED_POLICY.dual_issue` is 1, `row_phase` differs from both `rd_phase` and
`wr_phase`, and `N_SUBCMD` is 1 at run time (GC:425-428). With the RDL
resets, all three phases are 0 (RDL:292), so the lane is off until software
sets a distinct `row_phase`.

### `u_wr`, the write serializer

#### Figure 12.5: The DFI write-data path: the write-data FIFO, the fire delay line, the owed-burst count and the drive, with no state machine

![The DFI write-data path: the write-data FIFO, the fire delay line, the owed-burst count and the drive, with no state machine](../assets/graphviz/71_granite_dfi_wr_path.png)

**Source:** [71_granite_dfi_wr_path.dot](../assets/graphviz/71_granite_dfi_wr_path.dot)

The left column is the data: write words from the store into the write-data
FIFO of `u_cdc` (drawn here because the serializer pops it), then the drive,
the plane's gear mask and the pins. The right side is the control, all
dashed: `wr_fire` from the command path shifts into the 32-bit delay line
`r_age`; the maturity tap picks the bit `t_phy_wrlat` cycles old; each mature
fire adds one to the owed-burst count `r_owed`, and each driven last word
takes one away. The serializer drives whenever a burst is owed and the FIFO
has a word.

The registered state is the FIFO, `r_age` and `r_owed`. Nothing is registered
between the FIFO head and the pins: `dfi_wrdata` is the FIFO head, and the
enable and mask are combinational from `r_owed`, the maturity tap and the
FIFO's valid (WS:96-115).

The serializer keeps a shift register of WR fires. A fire matures
`t_phy_wrlat` DFI cycles later (WS:75-89). The design range is 0 to 31
(`MAX_WRLAT`, WS:75); 32 also matures, and a larger value never matures, so
no write data is driven (WS:81-88). Each mature fire
adds one burst to an owed count (WS:92-95). While a burst is owed and the
write-data FIFO has a word, it drives one word per cycle with
`dfi_wrdata_en` on every phase and `dfi_wrdata_mask = ~strb` (WS:96-115).
granite builds it without DBI (`HAS_DBI` default 0, WS:104-115).

### `u_rd`, the read aligner

#### Figure 12.6: The DFI read-data path: the enable window down the left, the returned words back up the right through the capture gate and the read-data FIFO

![The DFI read-data path: the enable window down the left, the returned words back up the right through the capture gate and the read-data FIFO](../assets/graphviz/72_granite_dfi_rd_path.png)

**Source:** [72_granite_dfi_rd_path.dot](../assets/graphviz/72_granite_dfi_rd_path.dot)

The left column goes down: `rd_fire` admits a read into the delay line (31 +
`RD_EN_CYC` bits, RA:119-122: 32 on the board, 35 at the core defaults), the enable-window tap picks the bit `t_rddata_en` cycles old and drives
`dfi_rddata_en` on both phases. The right column comes back up, green: the
PHY's `dfi_rddata` and `dfi_rddata_valid` pass the capture gate and are pushed
into the read-data FIFO of `u_cdc`, which the read return ring pops. In the
middle are the two counters the gate uses: the reads in flight
(`r_outstanding`, which also gives `op_ready` back to the command path and
`rd_ret_busy` to the scheduler) and the window credit (`r_credit`). The
calibration capture is dashed: the board SKU does not build it.

The registered state is the delay line, the two counters and the FIFO.
`dfi_rddata_en` is combinational from the delay line, and the returned word
reaches the FIFO's write port with no register (RA:178-181). The PHY cannot
be back-pressured, so a word that meets a full FIFO is lost.

The aligner admits a read on `op_valid && op_ready`. `op_ready` is low once
`RD_MAX_OUTSTANDING` reads are in flight (RA:107-111). Each admitted read
opens `dfi_rddata_en` on every phase for `RD_EN_CYC` DFI cycles, starting
`t_rddata_en` cycles later (RA:119-140). The design range is 0 to 31
(`MAX_RDDATA_EN`, RA:119); 32 still gives the full window, and above that the
window is cut short or never opens (RA:129-131).

Captured words need two things: a read must be outstanding, and a credit from
the enable window must be available. The credit includes the current
enable cycle, combinationally (RA:143-176). This rejects the a7ddrphy's
preamble `rddata_valid`, which comes one cycle before the window (RA:147-161).
The `BURST_WORDS`-th word of a read is marked last (RA:178-181).

`rd_ret_busy_o` is 1 while any read is outstanding (RA:183). It goes to the
scheduler (GC:1143, GC:972), which synchronizes it with two flops before use
(SP:1085-1096), where it gates nothing (open item 5). A captured word that meets a full read FIFO is lost and
pulses `err_beat_lost_o` (RA:358). The plane carries that pulse to `aclk`
through `u_lost_sync` when the CDC is on, and as a wire when it is off
(DP:402-413). It reaches the Ocelus
plane as the `RD_BEAT_LOST` event (GC:1146, GC:1301).

`g_cal_capture` is built when `HAS_CAL_CAPTURE` is 1. It arms on `cal_expect`,
tracks the MRR's own enable window apart from the demand reads, and captures
the first valid word inside it while no demand read is outstanding
(RA:185-243; memory-controllers BUG-019).

### `g_lost_sync.u_lost_sync`

A `sync_pulse` from `dfi_clk` to `ctl_clk` for the lost-beat pulse
(DP:402-410). With `DFI_CDC_EN` 0 the pulse is passed straight through
(DP:411-412). The board SKU therefore does not build the instance: there the
block is one wire. It has no figure of its own because it is a single
library synchronizer with no structure in this plane; the lost-beat pulse
is the `rd_beat_lost` output at the top of Figure 12.6.

## FIFO depths and the `DFI_CDC_EN` choice

granite chooses each FIFO depth from `DFI_CDC_EN` (GC:1076-1104):

- **Read return.** `DFI_RD_FIFO_DEPTH` when the CDC is off and the parameter
  is above 0. Otherwise `RD_RET_DEPTH x BURST_WORDS` (GC:1082-1083). The
  aligner cannot push back on `dfi_rddata_valid`, so across a crossing the
  FIFO must hold every read the return ring can have in flight (GC:1076-1081).
- **Write data.** `DFI_WD_FIFO_DEPTH` when the CDC is off. With the CDC on, the
  next power of two at or above `CMD_DELAY_EFF + 1 + BURST_WORDS` if the given
  depth is smaller (GC:1092-1094). `CMD_DELAY_EFF` is `5 + 2 x BURST_WORDS`
  when `CMD_DELAY` is 0, the default (GC:320, GC:45).
- **Command.** `DFI_CMD_FIFO_DEPTH` when the CDC is off. With the CDC on, 32
  if the given depth is smaller (GC:1103-1104).

| Build | `DFI_CDC_EN` | `BURST_WORDS` | `RD_RET_DEPTH` | Read FIFO | Write FIFO | Command FIFO | Source |
|---|---|---|---|---|---|---|---|
| `granite_core` / `granite_top_geared` defaults | 1 | 4 | 32 | 128 | 32 (need 18) | 32 | GC:84, GT:49, GT:89, GT:73-75 |
| Nexys A7 rig, 1:2 (default) | 0 | 1 | 64 | 4 | 16 | 4 | CM:52, CH:61, CH:79, CT:612-616 |
| Nexys A7 rig, 1:4 (`GRANITE_DFI4`) | 0 | 1 | 64 | 4 | 16 | 4 | CT:221-235 |
| Nexys A7 rig with `GRANITE_DFI_CDC_EN=1` | 1 | 1 | 64 | 64 | 16 (need 9) | 32 | CT:555-557 |

: Table 12.4: DFI FIFO depths per build

The rig ties `dfi_clk` to `mc_clk` (CM:751), so its default `DFI_CDC_EN` 0 is
the legal same-clock form. Setting `GRANITE_DFI_CDC_EN=1` on the rig runs the
async FIFOs on one clock. That is legal, only slower.

## `DFI_RATE`, gear and phase assignment

`DFI_RATE` is the number of DFI phases per controller cycle, which must equal
the PHY's `nphases`. It sets every DFI bus width (GC:154, GC:164-170). The top
drives `gear_i` with `log2(DFI_RATE)` (GT:115, GT:635), and the top's
`DFI_PHASE.gear_ratio` field reads the same constant back (GT:405). With gear
equal to `log2(DFI_RATE)` the plane's phase mask is all ones, and the enable
outputs are unchanged (DP:209-227).

| Knob | Field | Reset | Effect | Source |
|---|---|---|---|---|
| `rd_phase_i` | `DFI_PHASE.rd_phase` [2:0] | 0 | phase of RD / RDA | RDL:292, GT:627, CP:247 |
| `wr_phase_i` | `DFI_PHASE.wr_phase` [6:4] | 0 | phase of WR / WRA | RDL:292, GT:628, CP:248 |
| `row_phase_i` | `DFI_PHASE.row_phase` [15:13] | 0 | phase of every other command and of the row lane | RDL:292, GT:629, CP:249 |
| `gear_i` | build constant; `DFI_PHASE.gear_ratio` [8:7] read-only | `log2(DFI_RATE)` | active phases = `1 << gear` | GT:115, GT:405, GT:635, DP:214-227 |
| `bl_i` | `DFI_PHASE.bl` [12:9] | 8 | runtime sub-command count and strides | RDL:292, GT:636, GC:352-361 |

: Table 12.5: Phase and gear controls

The top passes only the low `PHW` bits of each phase field (GT:627-629). The
core derives the run-time sub-command count from `bl_i` and the gear
(GC:352-361). It is 1 in every committed build, because the active phase
count never exceeds `bl_i >> BL_SHIFT` there.

## `t_phy_wrlat` and `t_rddata_en`

| Knob | Field | Reset | Unit | Limit | Source |
|---|---|---|---|---|---|
| `t_phy_wrlat_i` | `PHY_TIMING.t_phy_wrlat` [7:0] | 1 | DFI cycles from the WR fire to the first `dfi_wrdata_en` | 31 by design (WS:75); 32 still works (WS:81-88) | RDL:322, GT:633, WS:86-89 |
| `t_rddata_en_i` | `PHY_TIMING.t_rddata_en` [15:8] | 6 | DFI cycles from the RD admit to the first `dfi_rddata_en` | 31 by design (RA:119); 32 still works (RA:129-131) | RDL:322, GT:634, RA:122-131 |

: Table 12.6: PHY latency controls

Both feed `dfi_clk`-domain logic straight from the CSR. They are static
configuration and must not change during traffic. The fire strobes are
registered one cycle after the command is accepted, to line up with the
formatter's registered outputs (CP:507-524).

## Interfaces

| Group | Signals | Domain | Neighbour | Source |
|---|---|---|---|---|
| Clocks | `ctl_clk` = `aclk`, `ctl_rstn`; `dfi_clk`, `dfi_rstn` | both | core | GC:1132-1133, GC:1147-1148 |
| Command in | `cmd_valid_i`, `cmd_ready_o`, `cmd_data_i` | ctl | scheduler release FIFO | GC:1134-1136 |
| Write data in | `wd_valid_i`, `wd_ready_o`, `wd_data_i` = `{last, strb, data}` | ctl | store write-data drain | GC:1137-1139 |
| Read data out | `rd_valid_o`, `rd_ready_i`, `rd_data_o` = `{last, resp, data}` | ctl | read-return ring | GC:1140-1142 |
| Read busy | `rd_ret_busy_o` | dfi (synchronized in the scheduler) | scheduler | GC:1143 |
| Init | `init_start_i`, `init_complete_o` | ctl | init plane | GC:1144-1145 |
| Lost beat | `rd_beat_lost_o` | ctl | Ocelus plane | GC:1146 |
| Config | `memtype_i`, `rd_phase_i`, `wr_phase_i`, `row_phase_i`, `t_phy_wrlat_i`, `t_rddata_en_i`, `gear_i`, `n_subcmd_i`, `sub_col_stride_i`, `sub_phase_stride_i` | static | top CSRs, core | GC:1149-1158 |
| Calibration | `cal_expect_i`, `cal_data_o`, `cal_valid_o` | dfi | training plane | GC:1172-1174 |

: Table 12.7: DFI plane interfaces toward the controller

| DFI signal | Direction | Width (core default / rig 1:2) | Source |
|---|---|---|---|
| `dfi_address_o` | out | `ROW_WIDTH x DFI_RATE` (28 / 26) | GC:1159, DP:173 |
| `dfi_bank_o` | out | `BKW x DFI_RATE` (6 / 6) | GC:1160, DP:174 |
| `dfi_cas_n_o`, `dfi_ras_n_o`, `dfi_we_n_o` | out | `DFI_RATE` each | GC:1161-1163, DP:175-177 |
| `dfi_cs_n_o` | out | `NUM_RANKS x DFI_RATE` | GC:1164, DP:178 |
| `dfi_odt_o` | out, always 0 | `NUM_RANKS x DFI_RATE` | GC:1165, DP:179 |
| `dfi_wrdata_o` | out | `DFI_DATA_WIDTH` (128 / 64) | GC:1166, DP:181 |
| `dfi_wrdata_en_o` | out | `DFI_RATE` | GC:1167, DP:182 |
| `dfi_wrdata_mask_o` | out | `DFI_DATA_WIDTH / 8` | GC:1168, DP:183 |
| `dfi_rddata_en_o` | out | `DFI_RATE` | GC:1169, DP:185 |
| `dfi_rddata_i` | in | `DFI_DATA_WIDTH` | GC:1170, DP:186 |
| `dfi_rddata_valid_i` | in | `DFI_RATE` | GC:1171, DP:187 |
| `dfi_init_start_o` | out | 1 | GC:1175, DP:193 |
| `dfi_init_complete_i` | in | 1 | GC:1176, DP:194 |

: Table 12.8: DFI port list

`granite_core` has no `dfi_cke`, `dfi_ctrlupd`, `dfi_phyupd` or
`dfi_dram_clk_disable` ports. The rig ties its versions to
constants, `dfi_cke` high and the rest 0 (CM:668-671).

## CSR fields that drive the plane

| Register | Offset | Field | Bits | Reset | Drives | Source |
|---|---|---|---|---|---|---|
| `DFI_PHASE` | 0x060 | `rd_phase` | 2:0 | 0 | `rd_phase_i` | RDL:292, GT:627 |
| `DFI_PHASE` | 0x060 | `wr_phase` | 6:4 | 0 | `wr_phase_i` | RDL:292, GT:628 |
| `DFI_PHASE` | 0x060 | `gear_ratio` | 8:7 | hw (read-only) | reads `log2(DFI_RATE)` | RDL:292, GT:405 |
| `DFI_PHASE` | 0x060 | `bl` | 12:9 | 8 | `bl_i` | RDL:292, GT:636 |
| `DFI_PHASE` | 0x060 | `row_phase` | 15:13 | 0 | `row_phase_i` | RDL:292, GT:629 |
| `PHY_TIMING` | 0x064 | `t_phy_wrlat` | 7:0 | 1 | `t_phy_wrlat_i` | RDL:322, GT:633 |
| `PHY_TIMING` | 0x064 | `t_rddata_en` | 15:8 | 6 | `t_rddata_en_i` | RDL:322, GT:634 |
| `PHY_TIMING` | 0x064 | `memtype` | 16 | 0 (DDR2) | `memtype_i` | RDL:315, GT:484-485 |
| `SCHED_POLICY` | 0x068 | `dual_issue` | 12 | 1 | the row-lane enable, with the phase rule in Section 12.5.3 | RDL:621, RDL:626 (instance of `mc_sched_policy_r`; the field is at `common-ip/regs/mc_sched_csr.rdl:107`), GT:630, GC:425-428 |

: Table 12.9: CSR fields of the DFI plane

## Open questions and stale comments

Stale or contradicting comments (the RTL wins):

- CP:243 says the base phase is "everything else phase 0". The code uses
  `row_phase_i` (CP:249). CF:17-19, CF:93-94 and CF:348-351 say the same of
  the formatter; its code places RD and WR on their phases and every other
  command on `row_phase_i` (CF:352-359).
- CP:17-18 names the history checker `pumice_cmd_history_checker`. The
  instance is `mc_cmd_history_checker` (CP:459).
- DC:8-12 says all traffic crosses only through `gaxi_fifo_async`. With
  `DFI_CDC_EN` 0, the board SKU, the FIFOs are `gaxi_fifo_sync` and there is
  no crossing (DC:312-405).
- DC:58-64 documents `CMD_FALLTHRU` as "same-clock form only". The parameter
  is still passed as 1 on crossing builds, where it does nothing (open
  item 2).
- WS:75 and RA:119 name 31 as the largest latency. The index tests accept 32
  (WS:88, RA:131).

Open items:

1. `dfi_odt_o` is constant 0: the formatter's per-phase ODT value is only
   ever assigned `'0` (CF:120, CF:140, CF:369, CF:388), both formatters'
   outputs are ORed (CP:409-427), and the plane passes the result to the pin
   (DP:179). Consequence: the controller never asserts ODT on a write; a
   board that needs DRAM-side termination has to get it from the PHY or do
   without.
2. `CMD_FALLTHRU` is 1 in every granite build (GP:92) but works only in the
   same-clock form (DC:339-344). Consequence: on a `DFI_CDC_EN` 1 build the
   parameter is inert, and the one-cycle saving it names does not apply.
3. The DFI command pins are not flops. Each formatter registers its outputs
   (CF:395-415), and the command path then merges the main formatter and the
   row-lane formatter with one AND / OR level (CP:409-427) before the plane's
   output ports. Consequence: the PHY's command inputs see one logic level
   after the last flop.
4. Three more PHY-facing signal groups are combinational:
   `dfi_wrdata`, `dfi_wrdata_en` and `dfi_wrdata_mask` from the write-data
   FIFO head and the owed count (WS:96-115), `dfi_rddata_en` from the
   aligner's delay line (RA:126-135, masked at DP:226-227), and
   `dfi_rddata` / `dfi_rddata_valid` into the read-data FIFO's write port
   (RA:178-181). Consequence: these paths count against the PHY-boundary
   timing budget of every target.
5. `rd_ret_busy_o` leaves the aligner on `dfi_clk` (RA:183) and the
   scheduler plane synchronizes it with two flops (SP:1085-1096), but it
   gates nothing in granite: the pick core reads it only under
   `REF_WAIT_RD_RETURN`, which granite leaves at 0 (AB:213, AB:1729).
   Consequence: the aligner output, the two flops and the core's
   `r_rd_pipe_busy` are dead logic in every granite build.
