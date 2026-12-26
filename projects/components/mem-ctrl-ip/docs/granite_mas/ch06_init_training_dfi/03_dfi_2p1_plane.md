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
([common MAS chapter 7, the DFI 2.1 plane](../../../common-ip/docs/common_mas/ch07_dfi_2p1_plane/01_mc_dfi_2p1_plane.md)).

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`, read at commit acdf31cdd with the memory-controllers MC-058 change set applied (the documented tree, [Document information](../ch00_front_matter/00_document_info.md)). For
`granite_core.sv` and `granite_top_geared.sv` the line numbers are those of
the committed file. Paths that start `rtl/` or `projects/` are
repository-root paths.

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
- CT = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv`
- CM = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_macro.sv`
- CH = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_harness.sv`

## Purpose in granite

The DFI plane has four jobs:

- carry commands, write data and read data between the controller clock
  (`ctl_clk` = `aclk`) and the PHY clock (`dfi_clk`), or decouple them with
  same-clock FIFOs when the two are one net (DC:44-55);
- turn each command word into DFI command-bus signals on the right DFI phase,
  for DDR2 or LPDDR2 (CP:226-251, CF:132-334);
- drive write data `t_phy_wrlat` DFI cycles after each WR (WS:7-11, WS:86-89);
- open the read-enable window `t_rddata_en` cycles after each RD and capture
  the returned words, plus the calibration word after an MRR (RA:7-12,
  RA:119-140, RA:193-249).

It also carries the PHY init handshake for the init plane (chapter 9,
Section 11.7).

## Instance and parameters

The instance is `granite_core.u_dfi_plane` (GC:1345-1416). The module file is
DP.

| Parameter | Value in granite | Core default value | Source |
|---|---|---|---|
| `NUM_RANKS` | `NUM_RANKS` | 1 | GC:1346, GC:31 |
| `NUM_BANKS` | `NUM_BANKS` | 8 | GC:1347, GC:32 |
| `ROW_WIDTH` | `ROW_WIDTH` | 14 (13 on the rig, CT:29) | GC:1348, GC:33 |
| `COL_WIDTH` | `COL_WIDTH` | 10 | GC:1349, GC:34 |
| `DFI_RATE` | `DFI_RATE` | 2 (rig: 2, or 4 under `GRANITE_DFI4`) | GC:1350, GC:35, CT:221-228 |
| `DRAM_BEAT_WIDTH` | `DRAM_BEAT_WIDTH` | 64 (rig: 32) | GC:1351, GC:36, CT:219 |
| `DFI_BEATS_PER_BURST` | `BL_PUMICE` = `DRAM_BL >> BL_SHIFT` | 8 (rig: 2, or 4 under DFI4) | GC:1352, GC:149-152 |
| `N_SUBCMD` | `N_SUBCMD` | 1 | GC:1353, GC:155 |
| `SUB_COL_STRIDE` | `SUB_COL_STRIDE` = `DRAM_BL` | 8 | GC:1354, GC:156 |
| `SUB_PHASE_STRIDE` | `SUB_PHASE_STRIDE` | 1 | GC:1355, GC:157 |
| `SUBW_MAX` | `$clog2(N_SUBCMD + 1)` | 1 | GC:1356, GC:320 |
| `BURST_WORDS` | `BURST_WORDS` | 4 (rig: 1) | GC:1357, GC:154 |
| `HAS_CAL_CAPTURE` | `HAS_LPDDR2 ? 1 : 0` | 1 (rig: 0, CT:536) | GC:1358 |
| `RD_MAX_OUTSTANDING` | `RD_RET_DEPTH` | 32 (rig: 64, CT:612-616) | GC:1359, GC:40 |
| `RD_FIFO_DEPTH` | `DFI_RD_FIFO_EFF` | see Section 11.4 | GC:1360, GC:1321-1322 |
| `WD_FIFO_DEPTH` | `DFI_WD_FIFO_EFF` | see Section 11.4 | GC:1361, GC:1331-1333 |
| `CMD_FIFO_DEPTH` | `DFI_CMD_FIFO_EFF` | see Section 11.4 | GC:1362, GC:1342-1343 |
| `DFI_CDC_EN` | `DFI_CDC_EN` | 1 (rig: 0) | GC:1363, GC:88, CM:52 |
| `CMD_FALLTHRU` | `GRANITE_DFI_CMD_FALLTHRU` = 1 | 1 | GC:1364, GP:92 |
| `CMD_HISTORY_EN` | 0 | - | GC:1365 |
| `HIST_T_RFC`, `HIST_T_RTW`, `HIST_T_WTR` | 0 | - | GC:1366-1368 |
| `DUAL_ISSUE` | `DUAL_ISSUE` | 1 | GC:1369, GC:80 |

: Table 11.1: Parameters granite passes to `u_dfi_plane`

| Parameter | Default left | Source |
|---|---|---|
| `N_FLOP_CROSS` | 2 | DP:64 |
| `USE_JOHNSON` | 0 (Gray pointers) | DP:68 |
| `HIST_T_RCD`, `HIST_T_RP`, `HIST_T_RAS` | 0 | DP:94-96 |
| `BL_WORDS` | `BURST_WORDS` | DP:100 |
| `RD_EN_CYC` | `BL_WORDS` | DP:107 |
| `DFI_DATA_WIDTH` | `DRAM_BEAT_WIDTH * DFI_RATE` (128 core, 64 rig) | DP:73 |
| `CMD_DW` | op + rank + bank + row + col + ap + mrr bits | DP:115 |

: Table 11.2: Plane parameters granite leaves at their defaults

The core computes its own command-word width, which adds the row-lane fields
when `DUAL_ISSUE` is 1 (GC:315-316), and packs the word to match
(GC:416-422).

## Hierarchy

| Instance path | Module | File | Built in granite |
|---|---|---|---|
| `u_dfi_plane` | `mc_dfi_2p1_plane` | DP | Yes (GC:1345) |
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

: Table 11.3: Every instance in granite's DFI plane

The plane's own logic outside the children is the active-gear phase mask on
the two DFI enable buses (DP:209-227) and the pack and unpack of the FIFO
words (DP:229-238).

### `u_cdc`, the CDC block

This block is the plane's one clock crossing. It holds four FIFOs: commands,
write data, a write-staged token, and read data (DC:7-22). With
`DFI_CDC_EN` 1 they are Gray-pointer async FIFOs with `N_FLOP_CROSS` 2, and the
init start and complete levels cross as one-bit tokens into sticky latches
(DC:128-310). With `DFI_CDC_EN` 0 they are synchronous FIFOs of the same
depths, and the init levels are plain sticky flops (DC:312-405). The same-clock
form is legal only when `ctl_clk` and `dfi_clk` are one net (DC:44-55).

The write-staged token is pushed one controller cycle after a burst's last
data word, so the data pointer always settles before its token
(memory-controllers BUG-002; DC:180-192). The command path will not issue a
WR until a token is waiting, so write data is never behind its command at the
PHY (CP:220-226).

`CMD_FALLTHRU` 1 lets a command skip the empty command FIFO in the same
cycle, but only in the same-clock form (DC:58-64, DC:339-345). In the
crossing form the parameter has no effect.

The command-FIFO stall counters in the crossing form are for simulation
display only (DC:149-176).

### `u_cmd`, the command path

The command path runs on `dfi_clk`. It pops one command word, unpacks
`{op, rank, bank, row, col, ap, mrr}` and the row-lane fields (CP:178-185),
and gates it (CP:226):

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

`mc_xddr2_cmd_formatter` holds the JEDEC truth tables:

- the DDR2 `cs_n`, `ras_n`, `cas_n`, `we_n`, bank and address encoding
  (CF:132-241);
- the LPDDR2 CA word, including MRW and MRR from the row field's
  `{MA, OP}` packing (CF:250-334).

It places the command on the phase it is given, NOP on every other phase
(CF:352-390), and registers every output (CF:395-415). Its `cmd_ready_o` is
always 1 (CF:405, CF:414). `dfi_odt_o` is always 0: the per-phase ODT value
is assigned only `'0` (CF:120, CF:140).

`u_fmt_row2` exists when `DUAL_ISSUE` is 1. It formats the row lane's ACT or
PRE on `row_phase_i` in the same DFI word as the main command, DDR2 only
(CP:337-393). The core enables the lane only when the memory is DDR2,
`SCHED_POLICY.dual_issue` is 1, `row_phase` differs from both `rd_phase` and
`wr_phase`, and `N_SUBCMD` is 1 at run time (GC:426-429). With the RDL
resets, all three phases are 0 (RDL:311), so the lane is off until software
sets a distinct `row_phase`.

### `u_wr`, the write serializer

The serializer keeps a shift register of WR fires. A fire matures
`t_phy_wrlat` DFI cycles later (WS:75-89), up to 31 (WS:75). Each mature fire
adds one burst to an owed count (WS:92-95). While a burst is owed and the
write-data FIFO has a word, it drives one word per cycle with
`dfi_wrdata_en` on every phase and `dfi_wrdata_mask = ~strb` (WS:96-115).
granite builds it without DBI (`HAS_DBI` default 0, WS:104-115).

### `u_rd`, the read aligner

The aligner admits a read on `op_valid && op_ready`. `op_ready` is low once
`RD_MAX_OUTSTANDING` reads are in flight (RA:107-111). Each admitted read
opens `dfi_rddata_en` on every phase for `RD_EN_CYC` DFI cycles, starting
`t_rddata_en` cycles later, up to 31 (RA:119-140).

Captured words need two things: a read must be outstanding, and a credit from
the enable window must be available. The credit includes the current
enable cycle, combinationally (RA:143-176). This rejects the a7ddrphy's
preamble `rddata_valid`, which comes one cycle before the window (RA:147-161).
The `BURST_WORDS`-th word of a read is marked last (RA:178-181).

`rd_ret_busy_o` is 1 while any read is outstanding (RA:183). It goes to the
scheduler (GC:1382, GC:1212), which synchronizes it with two flops before use
(SP:1061-1071). A captured word that meets a full read FIFO is lost and
pulses `err_beat_lost_o` (RA:358). The plane carries that pulse to `aclk`
through `u_lost_sync` when the CDC is on (DP:402-413). It reaches the Ocelus
plane as the `RD_BEAT_LOST` event (GC:1385, GC:1536).

`g_cal_capture` is built when `HAS_CAL_CAPTURE` is 1. It arms on `cal_expect`,
tracks the MRR's own enable window apart from the demand reads, and captures
the first valid word inside it while no demand read is outstanding
(RA:185-243; memory-controllers BUG-019).

### `g_lost_sync.u_lost_sync`

A `sync_pulse` from `dfi_clk` to `ctl_clk` for the lost-beat pulse
(DP:402-410). With `DFI_CDC_EN` 0 the pulse is passed straight through
(DP:411-412).

## FIFO depths and the `DFI_CDC_EN` choice

granite chooses each FIFO depth from `DFI_CDC_EN` (GC:1315-1343):

- **Read return.** `DFI_RD_FIFO_DEPTH` when the CDC is off and the parameter
  is above 0. Otherwise `RD_RET_DEPTH x BURST_WORDS` (GC:1321-1322). The
  aligner cannot push back on `dfi_rddata_valid`, so across a crossing the
  FIFO must hold every read the return ring can have in flight (GC:1315-1320).
- **Write data.** `DFI_WD_FIFO_DEPTH` when the CDC is off. With the CDC on, the
  next power of two at or above `CMD_DELAY_EFF + 1 + BURST_WORDS` if the given
  depth is smaller (GC:1331-1333). `CMD_DELAY_EFF` is `5 + 2 x BURST_WORDS`
  when `CMD_DELAY` is 0, the default (GC:321, GC:41).
- **Command.** `DFI_CMD_FIFO_DEPTH` when the CDC is off. With the CDC on, 32
  if the given depth is smaller (GC:1342-1343).

| Build | `DFI_CDC_EN` | `BURST_WORDS` | `RD_RET_DEPTH` | Read FIFO | Write FIFO | Command FIFO | Source |
|---|---|---|---|---|---|---|---|
| `granite_core` / `granite_top_geared` defaults | 1 | 4 | 32 | 128 | 32 (need 18) | 32 | GC:88, GT:47, GT:86, GT:71-73 |
| Nexys A7 rig, 1:2 (default) | 0 | 1 | 64 | 4 | 16 | 4 | CM:52, CH:61, CH:79, CT:612-616 |
| Nexys A7 rig, 1:4 (`GRANITE_DFI4`) | 0 | 1 | 64 | 4 | 16 | 4 | CT:221-235 |
| Nexys A7 rig with `GRANITE_DFI_CDC_EN=1` | 1 | 1 | 64 | 64 | 16 (need 9) | 32 | CT:555-557 |

: Table 11.4: DFI FIFO depths per build

The rig ties `dfi_clk` to `mc_clk` (CM:751), so its default `DFI_CDC_EN` 0 is
the legal same-clock form. Setting `GRANITE_DFI_CDC_EN=1` on the rig runs the
async FIFOs on one clock. That is legal, only slower.

## `DFI_RATE`, gear and phase assignment

`DFI_RATE` is the number of DFI phases per controller cycle, which must equal
the PHY's `nphases`. It sets every DFI bus width (GC:159, GC:169-175). The top
drives `gear_i` with `log2(DFI_RATE)` (GT:112, GT:616), and the top's
`DFI_PHASE.gear_ratio` field reads the same constant back (GT:402). With gear
equal to `log2(DFI_RATE)` the plane's phase mask is all ones, and the enable
outputs are unchanged (DP:209-227).

| Knob | Field | Reset | Effect | Source |
|---|---|---|---|---|
| `rd_phase_i` | `DFI_PHASE.rd_phase` [2:0] | 0 | phase of RD / RDA | RDL:311, GT:610, CP:247 |
| `wr_phase_i` | `DFI_PHASE.wr_phase` [6:4] | 0 | phase of WR / WRA | RDL:311, GT:611, CP:248 |
| `row_phase_i` | `DFI_PHASE.row_phase` [15:13] | 0 | phase of every other command and of the row lane | RDL:311, GT:612, CP:249 |
| `gear_i` | build constant; `DFI_PHASE.gear_ratio` [8:7] read-only | `log2(DFI_RATE)` | active phases = `1 << gear` | GT:112, GT:402, GT:616, DP:214-227 |
| `bl_i` | `DFI_PHASE.bl` [12:9] | 8 | runtime sub-command count and strides | RDL:311, GT:617, GC:353-362 |

: Table 11.5: Phase and gear controls

The top passes only the low `PHW` bits of each phase field (GT:610-612). The
core derives the run-time sub-command count from `bl_i` and the gear
(GC:353-362). It is 1 in every committed build, because the active phase
count never exceeds `bl_i >> BL_SHIFT` there.

## `t_phy_wrlat` and `t_rddata_en`

| Knob | Field | Reset | Unit | Limit | Source |
|---|---|---|---|---|---|
| `t_phy_wrlat_i` | `PHY_TIMING.t_phy_wrlat` [7:0] | 1 | DFI cycles from the WR fire to the first `dfi_wrdata_en` | 31 (WS:75) | RDL:341, GT:614, WS:86-89 |
| `t_rddata_en_i` | `PHY_TIMING.t_rddata_en` [15:8] | 6 | DFI cycles from the RD admit to the first `dfi_rddata_en` | 31 (RA:119) | RDL:341, GT:615, RA:122-131 |

: Table 11.6: PHY latency controls

Both feed `dfi_clk`-domain logic straight from the CSR. They are static
configuration and must not change during traffic. The fire strobes are
registered one cycle after the command is accepted, to line up with the
formatter's registered outputs (CP:505-524).

## Interfaces

| Group | Signals | Domain | Neighbour | Source |
|---|---|---|---|---|
| Clocks | `ctl_clk` = `aclk`, `ctl_rstn`; `dfi_clk`, `dfi_rstn` | both | core | GC:1371-1372, GC:1386-1387 |
| Command in | `cmd_valid_i`, `cmd_ready_o`, `cmd_data_i` | ctl | scheduler release FIFO | GC:1373-1375 |
| Write data in | `wd_valid_i`, `wd_ready_o`, `wd_data_i` = `{last, strb, data}` | ctl | store write-data drain | GC:1376-1378 |
| Read data out | `rd_valid_o`, `rd_ready_i`, `rd_data_o` = `{last, resp, data}` | ctl | read-return ring | GC:1379-1381 |
| Read busy | `rd_ret_busy_o` | dfi (synchronized in the scheduler) | scheduler | GC:1382 |
| Init | `init_start_i`, `init_complete_o` | ctl | init plane | GC:1383-1384 |
| Lost beat | `rd_beat_lost_o` | ctl | Ocelus plane | GC:1385 |
| Config | `memtype_i`, `rd_phase_i`, `wr_phase_i`, `row_phase_i`, `t_phy_wrlat_i`, `t_rddata_en_i`, `gear_i`, `n_subcmd_i`, `sub_col_stride_i`, `sub_phase_stride_i` | static | top CSRs, core | GC:1388-1397 |
| Calibration | `cal_expect_i`, `cal_data_o`, `cal_valid_o` | dfi | training plane | GC:1411-1413 |

: Table 11.7: DFI plane interfaces toward the controller

| DFI signal | Direction | Width (core default / rig 1:2) | Source |
|---|---|---|---|
| `dfi_address_o` | out | `ROW_WIDTH x DFI_RATE` (28 / 26) | GC:1398, DP:173 |
| `dfi_bank_o` | out | `BKW x DFI_RATE` (6 / 6) | GC:1399, DP:174 |
| `dfi_cas_n_o`, `dfi_ras_n_o`, `dfi_we_n_o` | out | `DFI_RATE` each | GC:1400-1402, DP:175-177 |
| `dfi_cs_n_o` | out | `NUM_RANKS x DFI_RATE` | GC:1403, DP:178 |
| `dfi_odt_o` | out, always 0 | `NUM_RANKS x DFI_RATE` | GC:1404, DP:179 |
| `dfi_wrdata_o` | out | `DFI_DATA_WIDTH` (128 / 64) | GC:1405, DP:181 |
| `dfi_wrdata_en_o` | out | `DFI_RATE` | GC:1406, DP:182 |
| `dfi_wrdata_mask_o` | out | `DFI_DATA_WIDTH / 8` | GC:1407, DP:183 |
| `dfi_rddata_en_o` | out | `DFI_RATE` | GC:1408, DP:185 |
| `dfi_rddata_i` | in | `DFI_DATA_WIDTH` | GC:1409, DP:186 |
| `dfi_rddata_valid_i` | in | `DFI_RATE` | GC:1410, DP:187 |
| `dfi_init_start_o` | out | 1 | GC:1414, DP:193 |
| `dfi_init_complete_i` | in | 1 | GC:1415, DP:194 |

: Table 11.8: DFI port list

`granite_core` has no `dfi_cke`, `dfi_ctrlupd`, `dfi_phyupd` or
`dfi_dram_clk_disable` ports. The rig ties its versions to
constants, `dfi_cke` high and the rest 0 (CM:668-671).

## CSR fields that drive the plane

| Register | Offset | Field | Bits | Reset | Drives | Source |
|---|---|---|---|---|---|---|
| `DFI_PHASE` | 0x060 | `rd_phase` | 2:0 | 0 | `rd_phase_i` | RDL:311, GT:610 |
| `DFI_PHASE` | 0x060 | `wr_phase` | 6:4 | 0 | `wr_phase_i` | RDL:311, GT:611 |
| `DFI_PHASE` | 0x060 | `gear_ratio` | 8:7 | hw (read-only) | reads `log2(DFI_RATE)` | RDL:311, GT:402 |
| `DFI_PHASE` | 0x060 | `bl` | 12:9 | 8 | `bl_i` | RDL:311, GT:617 |
| `DFI_PHASE` | 0x060 | `row_phase` | 15:13 | 0 | `row_phase_i` | RDL:311, GT:612 |
| `PHY_TIMING` | 0x064 | `t_phy_wrlat` | 7:0 | 1 | `t_phy_wrlat_i` | RDL:341, GT:614 |
| `PHY_TIMING` | 0x064 | `t_rddata_en` | 15:8 | 6 | `t_rddata_en_i` | RDL:341, GT:615 |
| `PHY_TIMING` | 0x064 | `memtype` | 16 | 0 (DDR2) | `memtype_i` | RDL:334, GT:476-477 |
| `SCHED_POLICY` | 0x068 | `dual_issue` | 12 | 1 | the row-lane enable, with the phase rule in Section 11.3.3 | RDL:672, RDL:688, GT:613, GC:426-429 |

: Table 11.9: CSR fields of the DFI plane

## Stale comments and open questions

Stale or contradicting comments (the RTL wins):

- CP:243 says the base phase is "everything else phase 0". The code uses
  `row_phase_i` (CP:249).
- CF:17-19 says "v1 places the issued command on phase 0", and CF:93 says
  "All other commands stay on phase 0". The formatter places RD and WR on
  their phases and every other command on `row_phase_i` (CF:352-359).
- CF:350-351 says non-R/W commands use phase 0. Same as above.
- CP:17-18 names the history checker `pumice_cmd_history_checker`. The
  instance is `mc_cmd_history_checker` (CP:459).

Open questions:

1. `dfi_odt_o` is never driven to 1 (CF:120, CF:140). Does the board PHY drive
   DDR2 ODT itself, or is ODT missing?
2. `CMD_FALLTHRU` is 1 in every granite build (GP:92) but works only in the
   same-clock form (DC:339-345). On a `DFI_CDC_EN` 1 build it is inert. Is
   that intended, or should the core pass `CMD_FALLTHRU && !DFI_CDC_EN`?
