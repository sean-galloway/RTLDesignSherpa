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


# The DFI Plane, `u_dfi_plane` (`mc_dfi_3p1_plane`)

## Block diagram

### Figure 13.1: The DFI 3.1 plane u_dfi_plane and the gabbro_core stages behind it, Genesys2 board build

![The DFI 3.1 plane u_dfi_plane and the gabbro_core stages behind it, Genesys2 board build](../assets/graphviz/65_gabbro_dfi_plane.png)

**Source:** [65_gabbro_dfi_plane.dot](../assets/graphviz/65_gabbro_dfi_plane.dot)

The figure draws the Genesys2 board build (`gabbro_char_macro`:
`DFI_CDC_EN` 0, `dfi_clk` and `aclk` both the board's `mc_clk`), as every
figure in this chapter does. The note box in each figure lists what the
`gabbro_core` default (`DFI_CDC_EN` 1, two clocks) builds instead.

It reads in four columns. Write data goes down the left: the store's commit
stream into the write-data FIFO, the write serializer, the core's write-data
offset stage, the PHY. The command goes down the centre on the heavy line: the
scheduler plane's command word into the command FIFO (or past it, when the
FIFO is empty), the command path with its two formatters, the core's static
ODT stage, the PHY. Read data comes back up the right in green: the PHY, the
read aligner, the read-return FIFO, the axi4-plane's read return ring. The
write-leveling pins cross on the far right. The command path tells the two
data paths when a column was issued (the dashed write fire and read fire).

The registered boundaries are the FIFOs on the controller side, the formatter
flops inside the command path, the offset stage's delay line (taps 1 to 3) and
the ODT flop. The write serializer and the read aligner time their enables
from flops but pass the data straight through; the section "Registered and
combinational crossings at the PHY pins" lists every pin.

This chapter covers `u_dfi_plane`, the one `mc_dfi_3p1_plane` that
`gabbro_core` instantiates, and the two small DFI-side stages `gabbro_core`
adds after it: the static ODT stage and the write-data offset stage. It lists
what gabbro builds of the plane, every child down to the leaf FIFOs, the FIFO
depths gabbro chooses, the phase and latency knobs, and the DFI pin list. How
the shared plane works inside is in the common MAS
([common MAS, the DFI 3.1 plane](../../shared_mas/ch_dfi_3p1_plane/01_dfi_3p1_plane.md)).

granite builds `mc_dfi_2p1_plane`. gabbro's plane reuses three of the same
leaf blocks (the crossing `mc_dfi_cdc`, the write serializer and the read
aligner) and differs in the command path, the DDR3 command formatter, the
way the row lane is placed, the write-leveling crossing, and the ODT, CKE,
RESET# and write-data-offset handling. Every value below is read from the
gabbro tree; none is carried from the granite MAS.

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`, read at commit ae51a748f with the fixes of 2026-12-27 applied and the scheduler settings file and the scheduler convergence (memory-controllers MC-063) of 2026-12-28 added (the documented
tree, [Document information](../ch00_front_matter/00_document_info.md)). Paths
that start `rtl/` or `projects/` are repository-root paths.

Short path names used in this chapter:

- GC = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv`
- GT = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv`
- GP = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv`
- RDL = `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl`
- DP = `common-ip/rtl/macro/mc_dfi_3p1_plane.sv`
- DC = `common-ip/rtl/fub/mc_dfi_cdc.sv`
- CP = `common-ip/rtl/fub/mc_dfi_3p1_cmd_path.sv`
- CF = `common-ip/rtl/fub/mc_xddr3_dfi_cmd_formatter.sv`
- WS = `common-ip/rtl/fub/mc_dfi_wr_serializer.sv`
- RA = `common-ip/rtl/fub/mc_dfi_rd_aligner.sv`
- SP = `common-ip/rtl/macro/mc_scheduler_plane.sv`
- CM = `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv`
- CH = `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_harness.sv`
- HD = `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/host/gabbro_device.py`

## Purpose in gabbro

The DFI plane has five jobs:

- carry commands, write data and read data between the controller clock
  (`ctl_clk` = `aclk`) and the PHY clock (`dfi_clk`), or decouple them with
  same-clock FIFOs when the two are one net (DC:46-57). The Genesys2 board
  build is the second case: both are `mc_clk` (CM:691-692);
- turn each command word into DDR3 command-bus signals on the right DFI
  phase: a column on the read or write phase, every other command and the
  row lane on the row phase (CP:259-267, CP:359-493, CF:128-253);
- drive write data `t_phy_wrlat` DFI cycles after each WR (WS:84-101);
- open the read-enable window `t_rddata_en` cycles after each RD and capture
  the returned words (RA:114-135, RA:162-183);
- carry the write-leveling request, mode, strobe, acknowledge and prime DQ
  bit between the two clocks (DP:441-505).

It also carries the PHY init handshake for the init sequencer (chapter 10).

Two things the DFI pin bus needs are not the plane's: CKE and RESET# come
from the init sequencer (Section "CKE, RESET# and the data-phase chip
selects"), and ODT and the DFI 3.1 write-data offset are stages in
`gabbro_core` behind the plane (Sections "ODT" and "The write-data offset
stage").

## Instance and parameters

The instance is `gabbro_core.u_dfi_plane` (GC:1308-1387). The module file is
DP. The core's parameter defaults are the Genesys2 geometry (GP:31-41); the
rig changes only `DFI_CDC_EN` (CM:668-687).

| Parameter | Value in gabbro | Evaluated | Source |
|---|---|---|---|
| `NUM_RANKS` | `NUM_RANKS` | 1 | GC:1309, GP:31 |
| `NUM_CS` | `NUM_CS` = `NUM_RANKS` | 1 | GC:1310, GC:66 |
| `NUM_BANKS` | `NUM_BANKS` | 8 | GC:1311, GP:32 |
| `ROW_WIDTH` | `ROW_WIDTH` | 15 | GC:1312, GP:33 |
| `COL_WIDTH` | `COL_WIDTH` | 10 | GC:1313, GP:34 |
| `DFI_RATE` | `DFI_RATE` | 4 | GC:1314, GP:35 |
| `DRAM_BEAT_WIDTH` | `DRAM_BEAT_WIDTH` | 64 | GC:1315, GP:39 |
| `DFI_BEATS_PER_BURST` | `BL_PUMICE` = `DRAM_BL >> BL_SHIFT` | 8 >> 1 = 4 | GC:1316, GC:162-164 |
| `N_SUBCMD` | `N_SUBCMD` | 1 (`DFI_RATE` 4 is not above `BL_PUMICE` 4) | GC:1317, GC:167 |
| `SUB_COL_STRIDE` | `SUB_COL_STRIDE` = `DRAM_BL` | 8 | GC:1318, GC:168 |
| `SUB_PHASE_STRIDE` | `SUB_PHASE_STRIDE` | 1 | GC:1319, GC:169 |
| `SUBW_MAX` | `$clog2(N_SUBCMD + 1)` | 1 | GC:1320, GC:406 |
| `BURST_WORDS` | `BL_PUMICE / DFI_RATE` | 4 / 4 = 1 | GC:1321, GC:166 |
| `RD_EN_CYC` | `RD_EN_CYC_CORE` = `(BL_PUMICE + DFI_RATE - 1) / DFI_RATE` | (4 + 3) / 4 = 1 | GC:1322, GC:179 |
| `RD_MAX_OUTSTANDING` | `RD_RET_DEPTH` | 32 | GC:1323, GC:75 |
| `RD_FIFO_DEPTH` | `DFI_RD_FIFO_EFF` | 32 with the crossing, 4 on the rig | GC:1324, GC:1290-1291 |
| `WD_FIFO_DEPTH` | `DFI_WD_FIFO_EFF` | 16 | GC:1325, GC:1292-1294 |
| `CMD_FIFO_DEPTH` | `DFI_CMD_FIFO_EFF` | 32 with the crossing, 4 on the rig | GC:1326, GC:1295-1296 |
| `DFI_CDC_EN` | `DFI_CDC_EN` | 1 by default, 0 on the rig | GC:1327, GC:100, CM:681 |
| `CMD_FALLTHRU` | `GABBRO_DFI_CMD_FALLTHRU` | 1 | GC:1328, GP:88 |
| `DUAL_ISSUE` | `DUAL_ISSUE` | 1 | GC:1329, GC:88 |
| `CMD_HISTORY_EN` | 0 | no command-history checker | GC:1330 |
| `HIST_T_RFC`, `HIST_T_RTW`, `HIST_T_WTR` | 0 | unused with the checker off | GC:1331-1333 |
| `HIST_T_RCD`, `HIST_T_RP`, `HIST_T_RAS` | not set | plane default 0; unused with the checker off | DP:97-99 |
| `N_FLOP_CROSS` | not set | plane default 2 | DP:65 |
| `USE_JOHNSON` | not set | plane default 0 (Gray pointers) | DP:69 |

: Table 13.1: Parameters of `u_dfi_plane`

`BL_SHIFT` is `$clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH)` = `$clog2(64 / 32)`
= 1 (GC:162-163): one DFI phase carries 64 bits over the 32-bit DQ bus, two
device beats. A BL8 burst is therefore 4 DFI phases, one DFI word.

The widths that follow:

| Derived value | Expression | Evaluated | Source |
|---|---|---|---|
| `DFI_DATA_WIDTH` | `DRAM_BEAT_WIDTH * DFI_RATE` | 256 | DP:76, GC:181 |
| `DFI_STRB_WIDTH` | `DFI_DATA_WIDTH / 8` | 32 | DP:77 |
| `DFI_EN_WIDTH`, `DFI_VALID_WIDTH` | `DFI_RATE` | 4 | DP:78-79 |
| `DFI_ADDR_BUS_W` | `ROW_WIDTH * DFI_RATE` | 60 | DP:84, GC:194 |
| `DFI_BANK_BUS_W` | `$clog2(NUM_BANKS) * DFI_RATE` | 12 | DP:85, GC:195 |
| `DFI_CTRL_BUS_W` | `1 * DFI_RATE` | 4 | DP:86, GC:196 |
| `DFI_CS_BUS_W` | `NUM_RANKS * DFI_RATE` | 4 | DP:87, GC:197 |
| `PHW` | `$clog2(DFI_RATE)` | 2 | DP:90, GC:189 |
| `CMD_DW` | op 5 + rank 1 + bank 3 + row 15 + col 10 + ap 1, plus the lane's phase 2 + act 1 + pre 1 + bank 3 + row 15 | 35 + 22 = 57 | DP:123-124, GC:403-404, `common-ip/rtl/includes/mc_common_pkg.sv:59-78` |
| `WD_DW` | `1 + DFI_STRB_WIDTH + DFI_DATA_WIDTH` | 289 | DP:125 |
| `RD_DW` | `1 + 2 + DFI_DATA_WIDTH` | 259 | DP:126 |

: Table 13.2: Derived widths at gabbro's geometry

## Hierarchy

| Instance path | Module | File | Built in gabbro |
|---|---|---|---|
| `u_dfi_plane` | `mc_dfi_3p1_plane` | DP | Yes, always (GC:1308) |
| `u_dfi_plane.u_cdc` | `mc_dfi_cdc` | DC | Yes, always (DP:268-309) |
| `u_dfi_plane.u_cdc.g_async.u_cmd_fifo`, `u_wd_fifo`, `u_wtok_fifo`, `u_rd_fifo`, `u_istart_tok`, `u_icmp_tok` | `gaxi_fifo_async` | `rtl/cdc/gaxi_fifo_async.sv` | Only when `DFI_CDC_EN` = 1: the default (DC:128-310) |
| `u_dfi_plane.u_cdc.g_sync.u_cmd_fifo`, `u_wd_fifo`, `u_wtok_fifo`, `u_rd_fifo` | `gaxi_fifo_sync` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` | Only when `DFI_CDC_EN` = 0: the rig (DC:312-408) |
| `u_dfi_plane.u_cmd` | `mc_dfi_3p1_cmd_path` | CP | Yes, always (DP:316-362) |
| `u_dfi_plane.u_cmd.g_sub[0].u_fmt` | `mc_xddr3_dfi_cmd_formatter` | CF | Yes; one instance, `N_SUBCMD` is 1 (CP:281-339) |
| `u_dfi_plane.u_cmd.g_row2.u_fmt_row2` | `mc_xddr3_dfi_cmd_formatter` | CF | Yes: `DUAL_ISSUE` 1 and `DFI_RATE` above 1 (CP:359-420) |
| `u_dfi_plane.u_cmd.g_dfi_cmd_history.u_dfi_cmd_history` | `mc_cmd_history_checker` | (simulation checker) | No: `CMD_HISTORY_EN` 0 (CP:531-550) |
| `u_dfi_plane.u_wr` | `mc_dfi_wr_serializer` | WS | Yes, always (DP:367-385); `HAS_DBI` 0 |
| `u_dfi_plane.u_rd` | `mc_dfi_rd_aligner` | RA | Yes, always (DP:391-423); `HAS_CAL_CAPTURE` 0, `HAS_DBI` 0 |
| `u_dfi_plane.g_lost_sync.u_lost_sync` | `sync_pulse` | `rtl/cdc/sync_pulse.sv` | Only when `DFI_CDC_EN` = 1 (DP:426-434); a wire on the rig (DP:435-437) |
| `u_dfi_plane.u_wl_req_sync`, `u_wl_mode_sync` | `cdc_synchronizer` (3 flops, `NUM_CS` bits), into `dfi_clk` | `rtl/cdc/cdc_synchronizer.sv` | Yes, always (DP:460-471) |
| `u_dfi_plane.u_wl_ack_sync`, `u_wl_dq_sync` | `cdc_synchronizer` (3 flops), into `ctl_clk` | `rtl/cdc/cdc_synchronizer.sv` | Yes, always (DP:478-489) |
| `u_dfi_plane.u_wl_strobe_sync` | `sync_pulse` (3 stages) | `rtl/cdc/sync_pulse.sv` | Yes, always (DP:498-505) |
| `gabbro_core.g_odt_sync.u_odt_sync` | `cdc_synchronizer` (3 flops, 1 bit) | `rtl/cdc/cdc_synchronizer.sv` | Only when `DFI_CDC_EN` = 1 (GC:1401-1407); one flop `r_odt_on` on the rig (GC:1408-1415) |
| `gabbro_core` write-data offset line | `r_wrdata_dly`, `r_wrmask_dly` (3 stages) | GC | Yes, always (GC:1426-1445) |

: Table 13.3: Every instance in gabbro's DFI plane and the core's DFI-side stages

The write-leveling synchronizers have no `DFI_CDC_EN` branch: they are built
on the same-clock rig too (DP:460-505).

### `u_cdc`, the crossing

### Figure 13.2: The DFI crossing u_cdc on the Genesys2 board build: four synchronous FIFOs, the command fall-through, two sticky init flops

![The DFI crossing u_cdc on the Genesys2 board build: four synchronous FIFOs, the command fall-through, two sticky init flops](../assets/graphviz/66_gabbro_dfi_cdc.png)

**Source:** [66_gabbro_dfi_cdc.dot](../assets/graphviz/66_gabbro_dfi_cdc.dot)

The controller side is the top row and the PHY side is the bar; on the board
both are on `mc_clk`. Each stream has its own column. From the left: the
write-data FIFO and the staged-burst token FIFO beside it, the command FIFO
with the head select under it, the two sticky init flops, and the read-return
FIFO, whose data climbs in green. All four FIFOs are `gaxi_fifo_sync` in mux
mode (`REGISTERED` 0, the module default): the head word is read from the
array without an output flop.

The head select is the command fall-through. When the command FIFO is empty,
the command the scheduler offers is shown to the command path in the same
cycle; if the command path takes it, it is never written. Otherwise it is
written and leaves from the head as usual.

`mc_dfi_cdc` is the only command and data crossing between `aclk` and
`dfi_clk`. It has two forms, chosen by `DFI_CDC_EN`. The board builds the
same-clock form (`g_sync`), which Figure 13.2 draws; the `gabbro_core`
default is the asynchronous form (`g_async`).

In the asynchronous form (`g_async`) it holds six asynchronous FIFOs:
commands, write data, the write-burst-staged token, read data, and one token
each for init start and init complete (DC:131-310). The staged token for a
write burst is pushed one controller cycle after the burst's last data word,
so the token can never lead its data through two independent synchronizers
(DC:105-113, DC:185-192); the token FIFO is twice the write-data depth
(DC:213-216).

In the same-clock form (`g_sync`, the rig) the four FIFOs are synchronous
(`gaxi_fifo_sync`), clocked by `ctl_clk`, at the depths the core passes
(command 4, write data 16, read 4; Table 13.6); the token FIFO is the
write-data depth (16), pushed in the same cycle as the last word is accepted
(DC:346-380); and the init levels are plain sticky flops with no token FIFOs
(DC:397-405). The write-data FIFO accepts a word only when the token FIFO can
take a token too (DC:348), as in the asynchronous form. With `CMD_FALLTHRU` 1 a command
that finds the command FIFO empty is offered to the command path in its own
cycle and, if taken, is never written (DC:339-344). `CMD_FALLTHRU` acts only
in this form; the asynchronous form does not read it.

The asynchronous form counts the cycles the command FIFO's write side
stalls (`r_cmd_stall_cnt`, DC:158-176). The counter is plain RTL, not under a
simulation guard; only its end-of-run print is (DC:173-176). A non-zero
count means a sizing defect (DC:149-157).

### `u_cmd`, the command path

### Figure 13.3: The DFI command path u_cmd: main command and row lane, each placed on its phase, merged into one 4-phase word

![The DFI command path u_cmd: main command and row lane, each placed on its phase, merged into one 4-phase word](../assets/graphviz/67_gabbro_dfi_cmd_path.png)

**Source:** [67_gabbro_dfi_cmd_path.dot](../assets/graphviz/67_gabbro_dfi_cmd_path.dot)

The command word enters at the top centre and is unpacked into the main
command and the row lane. The main command goes down the heavy centre line
through the main formatter stage; the lane goes down the right through its own
formatter stage. Both formatter stages end in flops, and the rotation amount
for each is registered beside them. Below the flops the phase rotate and
merge is combinational and drives the DFI command pins.

The left column is the issue gate: a read needs a free slot in the read
aligner and a write needs its staged token. The gate is also the ready back
to the command FIFO. An issued column sets a fire flop, which reaches the
write serializer or the read aligner one cycle after the issue, in step with
the formatter flops.

On the board the command word can come straight from the scheduler plane
through the fall-through of `u_cdc`, so the path from the scheduler's command
output to the formatter flops is combinational in that case.

`mc_dfi_3p1_cmd_path` runs on `dfi_clk`. It unpacks the command word
(CP:185-202), decides whether the command may be accepted, and drives the
formatters.

It enforces no JEDEC timing. The only holds are structural (CP:229-241): a
read waits for a free slot in the read aligner (`rd_op_ready_i`), and a write
waits for its burst's staged token (`wr_op_ready_i`). Every spacing comes
from the scheduler. This is why the core clamps tCCD to at least
`BURST_WORDS` before the scheduler sees it (GC:431-434): the command path
does not pace columns.

On accept it pops the command FIFO, pops the staged token with a write
(CP:519-524), and one cycle later pulses `wr_fire_o` or `rd_fire_o`
(CP:582-592). The one-cycle register lines the fire strobes up with the
formatter's registered outputs.

A simulation-only counter records the cycles a write sat at the head of the
command FIFO without its data staged (`r_wr_held_cnt`, CP:555-575). The
design intent is that it stays 0 (CP:173-178).

### `u_cmd.g_sub[0].u_fmt` and `u_cmd.g_row2.u_fmt_row2`, the formatters

### Figure 13.4: The DDR3 command formatter: one operation in, one registered four-phase DFI command out

![The DDR3 command formatter: one operation in, one registered four-phase DFI command out](../assets/graphviz/74_gabbro_cmd_formatter.png)

**Source:** [74_gabbro_cmd_formatter.dot](../assets/graphviz/74_gabbro_cmd_formatter.dot)

Both instances are this block. The operation enters at the top centre,
combinationally from the command path. The DDR3 truth table turns it into the
pins of one phase; the phase select on the right picks the phase (the read
phase, the write phase, or phase 0); the phase pack puts the one-phase command
on that phase and a deselected NOP on the other three. The only registers are
the output flops at the bottom, so a command is on the formatter's outputs one
cycle after it is presented.

The dashed box is the LPDDR3 command/address word encoder (CF:262-353). It is
in the module, but `gabbro_core` ties `memtype_i` to the constant
`MEMTYPE_DDR3` (GC:397), so the phase pack never selects it (CF:390-397).

`mc_xddr3_dfi_cmd_formatter` decodes one command into the DDR3 truth table
(CF:128-253) and registers the result on every phase (CF:414-434).

| Operation | CS | RAS | CAS | WE | Bank | Address | Source |
|---|---|---|---|---|---|---|---|
| `OP_NOP` (valid) | low | high | high | high | 0 | 0 | CF:143-145 |
| `OP_ACT` | low | low | high | high | bank | row | CF:147-153 |
| `OP_RD` / `OP_RDA` | low | high | low | high | bank | column; A10 = 1 for RDA | CF:155-172 |
| `OP_WR` / `OP_WRA` | low | high | low | low | bank | column; A10 = 1 for WRA | CF:174-189 |
| `OP_PRE` | low | low | high | low | bank | 0 (A10 0) | CF:191-197 |
| `OP_PREA` | low | low | high | low | 0 | A10 = 1 | CF:199-205 |
| `OP_REF` | low | low | low | high | 0 | 0 | CF:207-211 |
| `OP_MRS` | low | low | low | low | MR index | MR value, taken from the row field | CF:213-225 |
| `OP_ZQCL` | low | high | high | low | 0 | A10 = 1 | CF:233-239 |
| `OP_ZQCS` | low | high | high | low | 0 | 0 | CF:241-246 |
| any other valid operation | low | high | high | high | 0 | 0 | CF:140, CF:248-251 |
| no valid command | high | high | high | high | 0 | 0 | CF:129-136 |

: Table 13.4: DDR3 command encoding in `mc_xddr3_dfi_cmd_formatter`

Chip select is low for the addressed rank only (CF:118-126, CF:140), and it
is driven low for every valid command before the operation is decoded, so an
operation the table does not list goes out as a selected NOP, not a
deselect. The
formatter's `dfi_odt_o` is 0 for every command (CF:136; no branch assigns
it). The burst-length input is unused (CF:436); address bit 12 (burst chop)
is never set, so every column is a fixed BL8 column.

The formatter itself places a read on `rd_phase_i`, a write on `wr_phase_i`
and every other command on phase 0 (CF:371-378, CF:401-407). It has no
row-phase input. The row phase is applied one level up, in the command path,
by rotating the formatter's output (next section).

`u_fmt_row2` is the row lane's formatter. It takes an ACT or a PRE (ACT wins
if both are set), rank 0, the lane's bank and row, and both phase inputs 0
(CP:399-420). It is valid only for a DDR3 command word whose lane bits are
set, under the same accept gate as the main command (CP:403).

### `u_wr`, the write serializer

### Figure 13.5: The DFI write-data path on the Genesys2 board build: staged burst, launch at t_phy_wrlat, the write-data offset, static ODT

![The DFI write-data path on the Genesys2 board build: staged burst, launch at t_phy_wrlat, the write-data offset, static ODT](../assets/graphviz/68_gabbro_dfi_wr_path.png)

**Source:** [68_gabbro_dfi_wr_path.dot](../assets/graphviz/68_gabbro_dfi_wr_path.dot)

The figure shows the whole write-data path, of which `u_wr` is the middle:
the launch delay line, the owed-burst counter and the drive box. Data goes
down the heavy left-centre line: the write-data FIFO of `u_cdc`, the drive
decision, the core's write-data offset stage (Figure 13.8), the PHY. The
timing goes down the centre-right: the write fire from the command path
enters the launch delay line, the tap at `t_phy_wrlat` makes a burst due, and
the owed-burst counter keeps the drive open until the burst's last word has
gone. The staged-burst token FIFO on the far left feeds the command path's
issue gate, not the serializer. The static ODT stage on the far right
(Figure 13.9) shares only the PHY bar with the rest.

`u_wr` holds no data flop. The data and mask at the plane's edge are the
FIFO head, and the enable is a combinational decode of the counter, the delay
line and the FIFO's valid.

`mc_dfi_wr_serializer` has no state machine. A shift register of write fires
marks when each write matures, `t_phy_wrlat` cycles after its fire; a small
counter holds the matured bursts still owed a drive (WS:78-95). While a burst
is owed and the write-data FIFO has a word, it drives that word, pops the
FIFO and asserts all four `dfi_wrdata_en` phases (WS:97-101). The mask is the
inverted strobe while driving and 0 otherwise (WS:113). A driven word marked
last completes the burst (WS:117-127). At gabbro's `BURST_WORDS` 1 every
burst is one word.

`dfi_wrdata_o` is the FIFO head, unregistered (WS:112); the enable is
combinational from the same condition (WS:101).

### `u_rd`, the read aligner

### Figure 13.6: The DFI read-data path u_rd on the Genesys2 board build: the enable down the left, the data back up the right

![The DFI read-data path u_rd on the Genesys2 board build: the enable down the left, the data back up the right](../assets/graphviz/69_gabbro_dfi_rd_path.png)

**Source:** [69_gabbro_dfi_rd_path.dot](../assets/graphviz/69_gabbro_dfi_rd_path.dot)

The left column is the enable: the read fire is admitted into the
outstanding-reads counter, enters the enable delay line, and the tap at
`t_rddata_en` drives `dfi_rddata_en` for one cycle. The right column is the
return, in green: the PHY's data and valid enter the capture box, which passes
the word straight into the read-return FIFO of `u_cdc`, and the FIFO feeds the
read return ring. The centre holds the capture credit, which each enabled
cycle mints and each captured word spends.

The aligner has no data flop: the word goes from the DFI pins into the FIFO's
write port in the same cycle. The two status outputs leave at the top centre.
On the board the lost-beat pulse is a wire, and nothing reads either status
(see "`g_lost_sync.u_lost_sync`" and the open questions).

`mc_dfi_rd_aligner` admits a read on `rd_fire` while fewer than
`MAX_OUTSTANDING` (32) are in flight (RA:109-112). A shift register of admits
opens the enable window: all four `dfi_rddata_en` phases are high in the
cycles `t_rddata_en` to `t_rddata_en + EN_CYC - 1` after each admit
(RA:122-135). `EN_CYC` is 1 in gabbro, so the window is one cycle per read.

Capture is gated twice: a read must be outstanding, and an enable credit
must be available. Each enabled cycle mints one credit, counted in the same
cycle it is minted, and each captured word spends one (RA:162-175). A
`dfi_rddata_valid` with no credit is ignored. With `BL_WORDS` 1 every
captured word is marked last and retires one outstanding read (RA:176-181,
RA:256-262). The response is always OKAY (RA:180).

The aligner cannot refuse the PHY. A word presented while the read FIFO is
full is lost, and `err_beat_lost_o` pulses (RA:266-272, RA:358).

The calibration-capture sideband and read DBI are compiled out
(`HAS_CAL_CAPTURE` 0, `HAS_DBI` 0; DP:398-399, RA:243-248); `mrr_fire_i` and
`cal_expect_i` are tied to 0 (DP:418-419).

### `g_lost_sync.u_lost_sync`

This block has no figure of its own: the board does not build it, and where
it is built it is a single library pulse synchronizer with nothing around it.

With the crossing on, a `sync_pulse` carries the aligner's lost-beat pulse
from `dfi_clk` to `ctl_clk` (DP:426-434). On the rig the generate branch is
`g_lost_same`, a wire (DP:435-437), drawn as the dashed "lost beat" line in
Figure 13.6. The pulse leaves the plane as `rd_beat_lost_o` and feeds the
Ocelus plane's `ev_rd_beat_lost_i` (GC:1349, GC:1573); the board does not
build the Ocelus plane (`HAS_MON` 0, CM:89), so on the board the pulse has no
reader.

### The write-leveling crossing

### Figure 13.7: The write-leveling crossing in u_dfi_plane: levels through 3-flop synchronizers, the strobe through a pulse synchronizer

![The write-leveling crossing in u_dfi_plane: levels through 3-flop synchronizers, the strobe through a pulse synchronizer](../assets/graphviz/70_gabbro_dfi_wrlvl_cdc.png)

**Source:** [70_gabbro_dfi_wrlvl_cdc.dot](../assets/graphviz/70_gabbro_dfi_wrlvl_cdc.dot)

Three columns, one per direction and kind. Left: the leveling request and
the leveling mode, two levels from the training plane, each through a 3-flop
synchronizer to the PHY pins. Centre: the strobe, a one-cycle pulse, through a
pulse synchronizer that turns one pulse in into one pulse out. Right, in
green: the acknowledge and the prime DQ bit coming back from the PHY, each
through a 3-flop synchronizer to the training plane.

These five cells have no `DFI_CDC_EN` branch, so the board builds them even
though both sides are `mc_clk`. There each is a fixed delay: 3 cycles for a
level, and 4 cycles for the strobe (the pulse synchronizer's toggle flop,
then three synchronizer flops; the output pulse is the XOR of the last
synchronizer flop and a copy of it one cycle older,
`rtl/cdc/sync_pulse.sv:177-206`).
The board leaves the three output pins open and ties the two inputs inactive
(CM:784-792): leveling on the Genesys2 is done by the PHY's own logic.

The plane owns the one clock boundary, so the leveling pins cross here
(DP:198-209). Each level is synchronized in its active-high form and
inverted on the far side, because the synchronizer resets to 0 and an
active-low level fed in directly would read "asserted" for the first cycles
out of reset (DP:444-457).

| Signal | From | To | Primitive | Source |
|---|---|---|---|---|
| leveling request per chip select | `wl_req_cs_n_i` (`ctl_clk`) | `dfi_phylvl_req_cs_n_o` | `cdc_synchronizer`, 3 flops | DP:455, DP:460-465, DP:472 |
| write-leveling mode per chip select | `wl_wrlvl_cs_n_i` (`ctl_clk`) | `dfi_phy_wrlvl_cs_n_o` | `cdc_synchronizer`, 3 flops | DP:456, DP:466-471, DP:473 |
| strobe | `wl_strobe_i` (`ctl_clk`, one cycle) | `dfi_wrlvl_strobe_o` (one `dfi_clk` cycle) | `sync_pulse`, 3 stages | DP:498-505 |
| acknowledge per chip select | `dfi_phylvl_ack_cs_n_i` (`dfi_clk`) | `wl_ack_cs_n_o` | `cdc_synchronizer`, 3 flops | DP:457, DP:478-483, DP:490 |
| prime DQ bit | `dfi_prime_dq_i` (`dfi_clk`) | `wl_prime_dq_o` | `cdc_synchronizer`, 3 flops | DP:484-491 |

: Table 13.5: The write-leveling crossing

The `ctl_clk` side is the training plane (GC:1377-1381, chapter 12). The rig
leaves all five pins unconnected or tied inactive (CM:788-792).

## FIFO depths and the `DFI_CDC_EN` choice

gabbro derives each FIFO depth from `DFI_CDC_EN` with the same expressions as
granite (GC:1288-1296):

- **Read return.** `DFI_RD_FIFO_DEPTH` (4) when the crossing is off and the
  parameter is above 0; otherwise `RD_RET_DEPTH x BURST_WORDS` = 32 x 1 = 32
  (GC:1290-1291).
- **Write data.** The need is `CMD_DELAY_EFF + 1 + BURST_WORDS`. With
  `CMD_DELAY` 0, `CMD_DELAY_EFF` is `5 + 2 x BURST_WORDS` = 7 (GC:407,
  GC:76), so the need is 7 + 1 + 1 = 9. The given depth 16 covers it, so the
  depth is 16 in both forms (GC:1292-1294).
- **Command.** `DFI_CMD_FIFO_DEPTH` (4) when the crossing is off; 32 with the
  crossing on, since 4 is below 32 (GC:1295-1296).

| Build | `DFI_CDC_EN` | Read FIFO | Write-data FIFO | Staged-token FIFO | Command FIFO | Source |
|---|---|---|---|---|---|---|
| `gabbro_core` / `gabbro_top_geared` defaults | 1 | 32 | 16 (need 9) | 32 | 32 | GC:100, GC:136-140, GT:76, GT:99-101, DC:215 |
| Genesys2 rig | 0 | 4 | 16 | 16 | 4 | CM:681, CM:691-692, DC:368 |

: Table 13.6: DFI FIFO depths per build

The rig ties `dfi_clk` and `dfi_rstn` to the controller clock and reset
(CM:691-692), which is what makes the same-clock form legal (DC:54-56).

The core does not justify the three same-clock depths in its own text; it
points at granite's core for the measurements behind them (GC:1288-1289).
See the open questions.

## Command word and phase placement

### The command word

The scheduler's command reaches the plane as one word (GC:505-512). With
`DUAL_ISSUE` 1 it is, from the top bit down:

| Field | Bits | Width | Meaning |
|---|---|---|---|
| `row_phase` | 56:55 | 2 | the DFI phase for every non-column command and for the lane |
| lane `act` | 54 | 1 | the lane carries an ACT |
| lane `pre` | 53 | 1 | the lane carries a PRE |
| lane `bank` | 52:50 | 3 | the lane's bank |
| lane `row` | 49:35 | 15 | the lane's row |
| `ap` | 34 | 1 | auto precharge (not read by the command path: the operation code already distinguishes RDA and WRA) |
| `col` | 33:24 | 10 | column |
| `row` | 23:9 | 15 | row, or the mode-register value for MRS |
| `bank` | 8:6 | 3 | bank, or the mode-register index for MRS |
| `rank` | 5 | 1 | rank |
| `op` | 4:0 | 5 | `dram_op_e` |

: Table 13.7: The DFI command word at gabbro's geometry (GC:506-507, CP:191, CP:199)

The row phase travels with the command through the command FIFO, so the
plane needs no separate row-phase port (CP:46-47).

### Where each command lands

| Command | DFI phase | How | Source |
|---|---|---|---|
| RD, RDA | `rd_phase_i` | the formatter's own placement | CP:263, CF:374, CF:401-407 |
| WR, WRA | `wr_phase_i` | the formatter's own placement | CP:264, CF:375 |
| ACT, PRE, PREA, REF, MRS, ZQCL, ZQCS as the main command | `row_phase` | the formatter places it on phase 0; the command path rotates sub 0's registered output by `row_phase` | CP:371-381, CP:443-459 |
| the row lane's ACT or PRE | `row_phase` | `u_fmt_row2` places it on phase 0; its output is always rotated by `row_phase` | CP:379, CP:461-474 |

: Table 13.8: Phase placement of every command

The rotation moves formatter phase 0 to phase `rot`: output phase `p` takes
formatter phase `(p - rot) mod DFI_RATE` (CP:438-442). The rotation amounts
are registered beside the formatters' output flops, so they describe the
command those flops hold (CP:366-381). A column is never rotated: its
rotation amount is 0 (CP:378). With `row_phase` 0 the placement is exactly
the single-issue one.

The main command and the lane are then merged into one DFI word: the
active-low control signals are ANDed, and address, bank and ODT are ORed
(CP:495-503). A phase that neither formatter drives is a deselected NOP.

So init MRS commands, the init ZQCL, refresh and periodic ZQCS all ride
`row_phase` as well.

### The row lane and the gate that protects it

The merge is safe only when the lane and the main command sit on different
phases. If an ACT (RAS low) were ANDed onto the phase that holds a WR (CAS
and WE low), all three would be low and the DRAM would decode a mode
register set (GC:513-517, CP:61-63).

The command path does not check this. `gabbro_core` does, in the enable it
gives the scheduler (GC:518-521):

`w_dual_en = DUAL_ISSUE && dual_issue_en_i && (row_phase_i != rd_phase_i) && (row_phase_i != wr_phase_i) && (w_n_subcmd == 1)`

`dual_issue_en_i` is `SCHED_POLICY.dual_issue` (GT:788). The last term keeps
the lane off when more than one column command is packed into a DFI word,
since a packed sub-command could land on the row phase. `w_n_subcmd` is the
run-time count derived from `DFI_PHASE.bl` and the gear (GC:441-450): with
`bl` 8 and gear 2 it is 1, because the active rate 4 is not above
`bl >> BL_SHIFT` = 4.

When `w_dual_en` is 0 the scheduler's row lane is disabled (GC:1060), so the
lane formatter stays idle. The row phase still applies to every
non-column main command.

The scheduler, not this plane, keeps the lane off the main command's bank
and applies tRRD, tFAW, tRFC and tZQCS to it (CP:63-65; chapter 9).

On the rig the host programs `rd_phase` 2 and `wr_phase` 3 (HD:32), which
leaves `row_phase` 0 or 1 legal for the lane (GP:105-107).

### Gear

`gear_i` selects how many of the `DFI_RATE` phases are active:
`1 << gear_i` (DP:239-247). The top drives it with the build constant
`log2(DFI_RATE)` = 2 (GT:126-128, GT:795), so all four phases are active and
the enable masks are all ones (DP:249-252). `DFI_PHASE.gear_ratio` is
read-only and reports the same build constant: since 2026-12-28 the top
drives the field from `GEAR_RATIO` (RDL:218-221, GT:541), the form pumice
and granite have. It does not drive the core, and a write is ignored.

## Write data: `t_phy_wrlat` and the write-data offset stage

A write's data is staged ahead of its command. The store hands each burst to
the plane's write-data FIFO when the scheduler commits the write (chapter 8),
and the scheduler releases the command `CMD_DELAY_EFF` cycles later
(chapter 9). The command path accepts the WR only when the burst's token is
present (CP:241).

From the accept:

1. cycle 0: the WR is accepted; the formatter registers it (CF:414-434).
2. cycle 1: the WR is on the DFI command bus, and `wr_fire` is high
   (CP:588).
3. cycle 1 + `t_phy_wrlat`: the serializer drives `dfi_wrdata`,
   `dfi_wrdata_mask` and all four `dfi_wrdata_en` phases (WS:79-89,
   WS:97-101). With `t_phy_wrlat` 0 the enable is in the same cycle as the
   command on the bus.

`t_phy_wrlat` values above 32 never mature (WS:75-76, WS:86-89).

### The write-data offset stage

### Figure 13.8: The write-data offset stage in gabbro_core: a 3-stage delay line and the t_phy_wrdata tap

![The write-data offset stage in gabbro_core: a 3-stage delay line and the t_phy_wrdata tap](../assets/graphviz/75_gabbro_dfi_wrdata_offset.png)

**Source:** [75_gabbro_dfi_wrdata_offset.dot](../assets/graphviz/75_gabbro_dfi_wrdata_offset.dot)

The enable goes straight down the left from the plane to the PHY. The data
and mask go down the centre into a three-stage delay line that shifts every
cycle; the tap select under it takes either the plane's output itself (tap 0,
no flop) or stage 0, 1 or 2 (taps 1 to 3). The tap number is the CSR field on
the right. The board's host programs tap 1, so on the board the data and mask
pins come from a flop.

DFI 3.1 allows the data to trail its enable by `tphy_wrdata`. The serializer
drives both in the same cycle, so `gabbro_core` adds a delay line behind the
plane, on `dfi_clk` (GC:1418-1445):

- three stages of `dfi_wrdata` and `dfi_wrdata_mask`, with no reset
  (GC:1426-1436);
- `t_phy_wrdata_i` selects the tap: 0 is the plane's output unregistered,
  1 to 3 are the first to third stage (GC:1437-1445);
- `dfi_wrdata_en_o` is not delayed (GC:1369): it leaves the plane directly.

So a burst's data lands exactly `t_phy_wrdata` cycles after each of its
enable cycles. The field is quasi-static: it is an `aclk` CSR read by
`dfi_clk` logic and must not change during traffic (GC:1425).

The Genesys2 PHY needs the data one cycle after the enable; the host
programs `PHY_TIMING.t_phy_wrdata` 1 with `t_phy_wrlat` equal to the rig's
command delay (HD:139-144, CH:40-48).

## Read data: `t_rddata_en`, `RD_EN_CYC` and the return

From the accept of a read:

1. cycle 0: the RD is accepted, if the aligner has a free slot (CP:241).
2. cycle 1: the RD is on the DFI command bus and `rd_fire` admits it to the
   aligner (CP:589, RA:112).
3. cycle 1 + `t_rddata_en`: `dfi_rddata_en` is high on all four phases for
   `RD_EN_CYC` = 1 cycle (RA:126-135).
4. when the PHY returns the word with `dfi_rddata_valid`, the aligner pushes
   `{last, OKAY, data}` into the read FIFO (RA:168-181, DP:260-263).
5. the word crosses to `aclk` and leaves on `rd_valid_o` to the axi4-plane's
   read return ring (GC:1343-1345, chapter 6).

`t_rddata_en` values above 32 never open the window: the delay line is 31
cycles plus `EN_CYC` deep (RA:119-120, RA:129-132).

`RD_EN_CYC` is set explicitly. The plane's default would be `BL_WORDS`, which
the plane itself calls wrong when a DFI phase carries more than one device
beat (DP:108-116). gabbro computes it from the burst length in DFI phases:
`(BL_PUMICE + DFI_RATE - 1) / DFI_RATE` = 1 (GC:170-179). Two cycles would
mint a second capture credit per read, and the next read's word would be
taken a cycle early (GC:174-178). The top repeats the same derivation for
its tRTW floor (GT:241-248).

`rd_ret_busy_o` is high while any read is outstanding in the aligner. It is
a combinational decode of the `dfi_clk` counter `r_outstanding`, not a flop
(RA:183), and the DFI plane does not synchronize it. The scheduler plane
passes it through two `aclk` flops (GC:1348, GC:1186, SP:1085-1094) and hands
it to the pick core, which uses it only to hold a refresh until read data has
returned, under `REF_WAIT_RD_RETURN`
(`common-ip/rtl/fub/mc_cmd_arb_bank.sv:1706-1713`, `:1729`). gabbro leaves
that parameter at its default 0 (`mc_cmd_arb_bank.sv:213`; GP:74-76), so
nothing in gabbro reads the signal. The core's restart-quiesce logic does not
use it either and counts reads to their return on `aclk` instead
(GC:846-850).

The top keeps tRTW at or above `t_rddata_en + RD_EN_CYC - t_phy_wrlat`,
clamped to 0 and 255, so a read's data has left the DQ bus before a write's
arrives (GT:617-637).

## The init handshake

The init sequencer's `dfi_init_start` level enters the plane as
`init_start_i`, and the PHY's `dfi_init_complete` returns as
`init_complete_o` (GC:1346-1347, GC:1374-1375). Across the crossing each
level travels as a one-bit token pushed on its rising edge and sets a sticky
flop on the far side (DC:250-310); in the same-clock form each is a sticky
flop directly (DC:397-405): the start flop sets in the first cycle
`init_start_i` is high and the complete flop in the first cycle
`dfi_init_complete_i` is high. Both are sticky until reset in both forms: once
set, neither falls again, so a second start from a run-time restart is not
visible at the PHY pin and the sequencer sees `init_complete` already high
(open question 3).

The rig's PHY has no init handshake. The harness ties `dfi_init_complete_i`
high and leaves `dfi_init_start_o` open (CH:592-594), so the init sequencer
starts at reset release.

## ODT

### Figure 13.9: The static ODT stage in gabbro_core on the Genesys2 board build: the CSR level gated by init done, one flop, one OR

![The static ODT stage in gabbro_core on the Genesys2 board build: the CSR level gated by init done, one flop, one OR](../assets/graphviz/78_gabbro_dfi_static_odt.png)

**Source:** [78_gabbro_dfi_static_odt.dot](../assets/graphviz/78_gabbro_dfi_static_odt.dot)

The centre column is the stage: the CSR level is ANDed with `init_done`,
registered in one flop on `dfi_clk`, and ORed over the plane's ODT on every
rank and phase. The plane's ODT enters from the left; it is the formatters'
constant 0, so today the pin is the static level alone. On a `DFI_CDC_EN` 1
build the flop is a 3-flop synchronizer instead (the note box).

The plane's `dfi_odt_o` is the formatters' ODT, which is 0 for every command
(CF:136, CP:499). `gabbro_core` takes it as `w_plane_dfi_odt` and ORs a
static level over it (GC:1302-1304, GC:1367, GC:1416):

- the source is `odt_static_i & init_done_o` (GC:1400): ODT is low through
  power-up and the init MRS chain, high from `init_done`, and low again from
  the cycle a run-time restart drops `init_done`;
- with the crossing on, the level is synchronized into `dfi_clk` by a 3-flop
  `cdc_synchronizer` (GC:1401-1407); on a same-clock build it is one
  `dfi_clk` flop (GC:1408-1415);
- the result drives every rank and every phase:
  `dfi_odt_o = w_plane_dfi_odt | {DFI_CS_BUS_W{w_odt_on}}` (GC:1416).

`odt_static_i` is `PHY_TIMING.odt_static`, reset 1 (RDL:266, GT:794). Static
ODT is what makes the DRAM's MR1 RTT_nom and MR2 RTT_WR settings act
(GC:279-282). gabbro has no per-command (dynamic) ODT: the OR is there so
that a later one could take control (GC:1397-1398).

## CKE, RESET# and the data-phase chip selects

These DFI pins are driven by `gabbro_core`, outside the plane:

| Pin | Driver | Clock | Source |
|---|---|---|---|
| `dfi_cke_o` | the init sequencer's `cke_o`, replicated to every rank and phase | `aclk` level | GC:535, GC:866 |
| `dfi_reset_n_o` | the init sequencer's `dram_reset_n_o` | `aclk` level | GC:865 |
| `dfi_wrdata_cs_n_o` | constant 0 (rank 0 selected) | none | GC:1298-1299 |
| `dfi_rddata_cs_n_o` | constant 0 (rank 0 selected) | none | GC:1298-1300 |

: Table 13.9: DFI pins driven outside the plane

CKE and RESET# are not synchronized into `dfi_clk`. They move only during
init, and a split-clock integration must treat them as quasi-static levels
(GC:42-46). On the rig the two clocks are one net.

## Registered and combinational crossings at the PHY pins

Not every DFI pin leaves from a flop. The table lists what drives each pin
group in the cycle it changes, on the Genesys2 board build.

| Pin group | Last flop before the pin | Logic after that flop | Source |
|---|---|---|---|
| `dfi_address`, `dfi_bank`, `dfi_ras_n`, `dfi_cas_n`, `dfi_we_n`, `dfi_cs_n` | the formatters' output flops and the rotation flops `r_rot_main`, `r_rot_lane` | the phase rotate (a 4:1 select per phase) and the AND / OR merge of the main command and the lane | CF:414-434, CP:371-381, CP:443-474, CP:495-503 |
| `dfi_odt` | `r_odt_on` (the formatters' ODT flops are constant 0) | one OR | GC:1408-1416 |
| `dfi_cke`, `dfi_reset_n` | the init sequencer's flops | none (replication to every rank and phase) | GC:535, GC:865-866 |
| `dfi_wrdata_en` | the launch delay line `r_age`, the counter `r_owed`, the write-data FIFO's valid | the tap select at `t_phy_wrlat`, the owed-burst decode, the AND with the FIFO's valid, the gear mask | WS:79-101, DP:251 |
| `dfi_wrdata`, `dfi_wrdata_mask` at `t_phy_wrdata` 0 | none: the write-data FIFO's array, read through its head mux | the strobe inversion and the drive gate on the mask | WS:112-113, GC:1438-1440 |
| `dfi_wrdata`, `dfi_wrdata_mask` at `t_phy_wrdata` 1 to 3 (the board programs 1) | the offset stage's delay line | the tap mux | GC:1426-1445 |
| `dfi_rddata_en` | the enable delay line `r_age`, the counter `r_outstanding`, the read fire flop | the tap select at `t_rddata_en`, the admit term, the gear mask | RA:109-135, DP:252 |
| `dfi_wrdata_cs_n`, `dfi_rddata_cs_n` | none (constants) | none | GC:1298-1300 |

: Table 13.10: What drives each DFI output pin group

In the other direction `dfi_rddata` is not registered in the plane: the
aligner passes it to the read-return FIFO's write port in the same cycle
(RA:179, DP:263), and `dfi_rddata_valid` reaches the FIFO's write enable
through the credit and outstanding gates (RA:168-178). The write-leveling
inputs enter 3-flop synchronizers (DP:478-489) and `dfi_init_complete` sets a
sticky flop (DC:402-405).

On the board the command arrives through the fall-through when the command
FIFO is empty, so the formatter flops are also the first flops after the
scheduler plane's command output on that path (DC:339-344).

## Interfaces

| Group | Signals | Domain | Neighbour | Source |
|---|---|---|---|---|
| Clocks | `ctl_clk` = `aclk`, `ctl_rstn` = `aresetn`; `dfi_clk`, `dfi_rstn` | both | core; the top synchronizes each reset (GT:322-346) | GC:1335-1336, GC:1350-1351 |
| Command in | `cmd_valid_i`, `cmd_ready_o`, `cmd_data_i` [56:0] | ctl | scheduler plane command stream | GC:1337-1339 |
| Write data in | `wd_valid_i`, `wd_ready_o`, `wd_data_i` = `{last, strb, data}` [288:0] | ctl | store write-data drain | GC:1340-1342 |
| Read data out | `rd_valid_o`, `rd_ready_i`, `rd_data_o` = `{last, resp, data}` [258:0] | ctl | axi4-plane read return ring | GC:1343-1345 |
| Init | `init_start_i`, `init_complete_o` | ctl | init sequencer | GC:1346-1347 |
| Read busy | `rd_ret_busy_o` | dfi, combinational (two flops in the scheduler plane; unread in gabbro) | scheduler plane | GC:1348 |
| Lost beat | `rd_beat_lost_o` | ctl | Ocelus plane (not built on the board) | GC:1349 |
| Configuration | `memtype_i` (constant DDR3), `rd_phase_i`, `wr_phase_i`, `t_phy_wrlat_i`, `t_rddata_en_i`, `gear_i`, `n_subcmd_i`, `sub_col_stride_i`, `sub_phase_stride_i` | static | top CSRs, core | GC:1352-1360 |
| Write leveling, controller side | `wl_req_cs_n_i`, `wl_wrlvl_cs_n_i`, `wl_strobe_i`, `wl_ack_cs_n_o`, `wl_prime_dq_o` | ctl | training plane | GC:1377-1381 |

: Table 13.11: DFI plane interfaces toward the controller

The plane has no `row_phase` port: the row phase is in the command word.

| DFI signal | Direction | Width at gabbro's geometry | Driven by | Source |
|---|---|---|---|---|
| `dfi_address_o` | out | 60 (15 per phase) | plane | GC:367, GC:1361 |
| `dfi_bank_o` | out | 12 (3 per phase) | plane | GC:368, GC:1362 |
| `dfi_cas_n_o`, `dfi_ras_n_o`, `dfi_we_n_o` | out | 4 each | plane | GC:369-371, GC:1363-1365 |
| `dfi_cs_n_o` | out | 4 | plane | GC:372, GC:1366 |
| `dfi_odt_o` | out | 4 | plane (0) ORed with the core's static ODT | GC:373, GC:1416 |
| `dfi_cke_o` | out | 4 | init sequencer | GC:375, GC:535 |
| `dfi_reset_n_o` | out | 1 | init sequencer | GC:376, GC:865 |
| `dfi_wrdata_o` | out | 256 | plane, through the core's offset stage | GC:377, GC:1437-1445 |
| `dfi_wrdata_en_o` | out | 4 | plane | GC:378, GC:1369 |
| `dfi_wrdata_mask_o` | out | 32 | plane, through the core's offset stage | GC:379, GC:1437-1445 |
| `dfi_rddata_en_o` | out | 4 | plane | GC:380, GC:1371 |
| `dfi_wrdata_cs_n_o`, `dfi_rddata_cs_n_o` | out | 4 each | constant 0 | GC:382-383, GC:1299-1300 |
| `dfi_rddata_i` | in | 256 | PHY | GC:384, GC:1372 |
| `dfi_rddata_valid_i` | in | 4 | PHY | GC:385, GC:1373 |
| `dfi_init_start_o` | out | 1 | plane | GC:386, GC:1374 |
| `dfi_init_complete_i` | in | 1 | PHY | GC:387, GC:1375 |
| `dfi_phylvl_req_cs_n_o` | out | 1 | plane (leveling crossing) | GC:389, GC:1382 |
| `dfi_phylvl_ack_cs_n_i` | in | 1 | PHY | GC:390, GC:1383 |
| `dfi_phy_wrlvl_cs_n_o` | out | 1 | plane (leveling crossing) | GC:391, GC:1384 |
| `dfi_wrlvl_strobe_o` | out | 1 | plane (leveling crossing) | GC:392, GC:1385 |
| `dfi_prime_dq_i` | in | 1 | PHY | GC:393, GC:1386 |

: Table 13.12: DFI 3.1 pin list of `gabbro_core`

`gabbro_core` has no `dfi_ctrlupd`, `dfi_phyupd`, `dfi_dram_clk_disable` or
`dfi_lp_ctrl` ports.

## CSR fields that drive the plane

| Register | Offset | Field | Bits | Reset | Drives | Source |
|---|---|---|---|---|---|---|
| `DFI_PHASE` | 0x060 | `rd_phase` | 2:0 | 0 | `rd_phase_i`, clamped to the build's last phase | RDL:216, GT:648-651, GT:785 |
| `DFI_PHASE` | 0x060 | `wr_phase` | 6:4 | 0 | `wr_phase_i`, clamped | RDL:217, GT:649-652, GT:786 |
| `DFI_PHASE` | 0x060 | `gear_ratio` | 8:7 | read-only, driven by the build: 2 on the board | nothing: it reports the build's `log2(DFI_RATE)`, the constant `gear_i` takes | RDL:221, GT:128, GT:541, GT:795 |
| `DFI_PHASE` | 0x060 | `bl` | 12:9 | 8 | `bl_i`: the run-time sub-command count and strides | RDL:222, GT:796, GC:441-450 |
| `DFI_PHASE` | 0x060 | `row_phase` | 15:13 | 0 | `row_phase_i`, clamped; packed into the command word | RDL:230, GT:650-653, GT:787, GC:506 |
| `PHY_TIMING` | 0x064 | `t_phy_wrlat` | 7:0 | 1 | `t_phy_wrlat_i`; also the top's tRTW floor | RDL:259, GT:791, GT:626-632 |
| `PHY_TIMING` | 0x064 | `t_rddata_en` | 15:8 | 6 | `t_rddata_en_i`; also the top's tRTW floor | RDL:260, GT:792, GT:626 |
| `PHY_TIMING` | 0x064 | `memtype` | 16 | 0, read-only constant | nothing: the core's memtype is the constant `MEMTYPE_DDR3` | RDL:261, GC:397 |
| `PHY_TIMING` | 0x064 | `t_phy_wrdata` | 25:24 | 0 | `t_phy_wrdata_i`: the write-data offset tap | RDL:264, GT:793, GC:1437-1445 |
| `PHY_TIMING` | 0x064 | `odt_static` | 28 | 1 | `odt_static_i`: static ODT after init | RDL:266, GT:794, GC:1400 |
| `SCHED_POLICY` | 0x068 | `dual_issue` | 12 | 1 (0 until MC-063) | `dual_issue_en_i`: the row lane, under the phase rule above; inert at reset because the three phases reset equal | RDL:508, GT:788, GC:518-521 |
| `WRLVL_*`, `MR1` bit 7 | | | | | the leveling pins, through the training plane | chapter 12 |

: Table 13.13: CSR fields of the DFI plane and the core's DFI-side stages

The phase fields are 3 bits since the register convergence of 2026-12-28,
the layout of the pumice, scoria and granite maps (they were 2 bits). The
core's phase ports are `PHW` bits, 2 on the 4-phase board build, so a value
above `DFI_RATE` - 1 is not legal (RDL:200-205). The top clamps such a value
to the build's last phase; it never wraps (GT:638-654).

The register file states that the reset values of `rd_phase`, `wr_phase`,
`t_phy_wrlat` and `t_rddata_en` are placeholders, not values derived for the
Genesys2 PHY (RDL:205-208, RDL:238-242). On the rig the host programs them
before traffic: `rd_phase` 2, `wr_phase` 3, `t_rddata_en` 0, `t_phy_wrlat`
equal to the rig's command delay, `t_phy_wrdata` 1, `odt_static` 1
(HD:32, HD:136-145).

## Measured

- **Board-proven.** The command path, the write-data path with the offset
  stage at tap 1, the read path, the static ODT stage and the same-clock
  form of `u_cdc` carry every command and every data word of every Genesys2
  run; the board results of the controller as a whole are in chapter 18.
- **Not run on a board.** The asynchronous form of `u_cdc` (`DFI_CDC_EN` 1:
  the board builds `DFI_CDC_EN` 0), the write-leveling crossing (the board
  leaves its pins open or tied, CM:788-792; chapter 12), the init handshake
  against a PHY that has one (the board ties it off, CH:592-594), and the
  `t_phy_wrdata` taps other than 1.

The book has no measurement of the plane alone. The alignment values above
are the host's derivation for the Genesys2 PHY (HD:32-57), recorded in the
closed gabbro TASK-001
(`vault/tracking/projects/components/mem-ctrl-ip/perf-efficient-ip/gabbro-ddr3-lpddr3/task/closed/TASK-001.md`),
not a characterization of the plane. The plane's area in the 2026-12-04
Genesys2 build is 1,045 LUT (406 of them LUT RAM) and 225 flops, of which
`u_cdc` is 878 LUT and 41 flops and `u_cmd` is 121 LUT and 99 flops
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/fpga/reports/utilization_hier.txt:100-102`;
chapter 18).

## Open questions and stale comments

Open questions and suspected defects:

1. **The same-clock read FIFO is 4 deep against 32 outstanding reads.** The
   plane and the aligner both state the sizing contract: the read FIFO must
   cover every read that can be in flight, `RD_RET_DEPTH x BL_WORDS`, because
   `dfi_rddata_valid` cannot be refused (DP:56-63, RA:266-272). With the
   crossing off gabbro builds it 4 deep (GC:1290-1291) with
   `RD_MAX_OUTSTANDING` 32 (GC:1323). The same-clock FIFO drains into the
   read return ring every cycle the ring is ready, and the core's comment
   points at granite's core for the measurements behind the depth
   (GC:1288-1289); nothing in gabbro's own files shows the bound that makes 4
   sufficient. The detector for a lost beat, `rd_beat_lost_o`, goes only to
   the Ocelus plane (GC:1573), which the rig does not build (`HAS_MON` 0,
   CM:89), so a loss on the board would not be reported. The simulation
   assertion at RA:350-355 does cover it in DV.
2. **`CMD_FALLTHRU` is inert on the default build.** It is 1 in every gabbro
   build (GP:88) but acts only in the same-clock form (DC:339-344,
   DC:58-64). On a `DFI_CDC_EN` 1 build it does nothing. Should the core
   pass `GABBRO_DFI_CMD_FALLTHRU && !DFI_CDC_EN` so the parameter states
   what is built? (The same question is open on granite.)
3. **The init handshake is sticky.** `pinit_start_o` and `init_complete_o`
   never fall after they first rise (DC:276-279, DC:307-310, DC:398-405;
   "init is monotonic (once)", DC:20-22). A run-time
   `CTRL.init_force_restart` therefore cannot raise `dfi_init_start` to the
   PHY a second time or wait for a new `dfi_init_complete`. This does not
   matter on the rig, whose PHY has no handshake (CH:592-594). Is it
   acceptable for a PHY that has one?
4. **`dfi_cke_o` and `dfi_reset_n_o` are `aclk` levels on a `dfi_clk` bus.**
   The core says so and asks a split-clock integration to treat them as
   quasi-static (GC:42-46). The static ODT stage beside them is
   synchronized (GC:1401-1407). Should CKE and RESET# be, for a
   `DFI_CDC_EN` 1 build?
5. **Quasi-static CSR inputs into `dfi_clk` logic.** `rd_phase_i`,
   `wr_phase_i`, `t_phy_wrlat_i`, `t_rddata_en_i`, `t_phy_wrdata_i` and the
   run-time sub-command values are `aclk` CSR values read by `dfi_clk`
   logic with no synchronizer (GC:1353-1360, GC:1438). They are safe only if
   changed while the controller is idle. `row_phase_i` does not have this
   exposure: it crosses inside the command word.
6. **`w_sub_phase_stride` truncates.** The core computes
   `PHW'(w_bl_pumice)` (GC:449). With `bl` 8, `w_bl_pumice` is 4 and `PHW`
   is 2 bits, so the value is 0. It is read only for sub-commands 1 and up
   (CP:298-299), and gabbro builds one (`N_SUBCMD` 1), so nothing reads it
   today.
7. **`rd_ret_busy_o` is a combinational `dfi_clk` decode fed to an `aclk`
   synchronizer, and nothing reads it.** The aligner drives it as
   `r_outstanding != 0` with no output flop (RA:183), the plane passes it out
   unsynchronized (DP:412), and the scheduler plane puts two `aclk` flops on
   it (SP:1085-1094). On a `DFI_CDC_EN` 1 build that is a multi-bit decode
   into a synchronizer, which can pass a glitch. It has no effect today: the
   only reader is the refresh hold under `REF_WAIT_RD_RETURN`, which gabbro
   leaves 0 (`common-ip/rtl/fub/mc_cmd_arb_bank.sv:213`, `:1729`), although
   `r_rd_pipe_busy` is still built from it (`:1706-1711`). Should the port be
   registered in the aligner, or removed from gabbro's wiring until a reader
   exists? On the board the two clocks are one net and the question does not
   arise.
8. **Several DFI outputs are combinational at the plane's edge.** The
   command pins pass a rotate and a merge after the formatter flops
   (CP:443-503); `dfi_wrdata_en` and `dfi_rddata_en` are decodes of counters
   and delay-line taps (WS:97-101, RA:122-135, DP:251-252); at
   `t_phy_wrdata` 0 `dfi_wrdata` is the FIFO's mux read with no flop
   (WS:112, GC:1438-1440); and `dfi_rddata` goes from the pins into the
   read FIFO's write port unregistered (RA:179, DP:263). The board closes
   timing with these as they are and programs `t_phy_wrdata` 1, which puts a
   flop on the data pins. Is an output register per pin group wanted for a
   PHY with tighter input timing, and if so which latency fields absorb the
   added cycle?
9. **The write-leveling synchronizers are built on a one-clock build.** The
   five cells have no `DFI_CDC_EN` branch (DP:460-505), so the board's RTL
   carries 12 synchronizer flops (four 3-flop cells at `NUM_CS` 1) and a
   pulse synchronizer whose pins it leaves open or tied (CM:784-792).
   Harmless; should they follow `DFI_CDC_EN`, or a leveling option, so the
   board does not build them?
10. **The reset `t_wlo` does not cover this crossing.** The strobe takes 4
    cycles through the pulse synchronizer and the prime DQ bit 3 cycles
    back (DP:484-505), on top of the output flop in the training plane.
    `WRLVL_TIMING1.t_wlo` resets to 2 cycles (RDL:462), so at reset the
    training plane samples before the answer to its strobe can have
    returned. The detail and the cycle count are in chapter 12, open
    question 10. Suspected defect in the reset value; found by reading, not
    simulated, and no board exercises it.

Stale or contradicting comments (the RTL wins):

- CF:4-8, CF:21-42 and CF:108 describe the formatter as the DFI 2.1, DDR2
  and LPDDR2 formatter with the DDR2 truth table. The module decodes DDR3
  commands under `memtype_i == MEMTYPE_DDR3` (CF:138), including ZQCL and
  ZQCS (CF:233-246), and its second branch is `MEMTYPE_LPDDR3` (CF:390).
- CF:17-19 says "v1 places the issued command on phase 0". The formatter
  places RD and WR on their phases (CF:371-378).
- CP:144 is the first line of a port comment ("Direction-turnaround pacing
  ... Driven from the") with no port under it; the pacing it described was
  removed (CP:204-228).
- CP:573 prints a message tagged with another controller's name; the module
  is the common DFI 3.1 command path.
- CP:222-227 names the scheduler's timers by the modules of the controller
  the command path was first written for. In gabbro they are the BANK_PICK
  core's and the scheduler plane's (chapter 9).
- DP:8-9 says the plane holds "async gaxi FIFOs only". With `DFI_CDC_EN` 0
  the FIFOs are synchronous (DC:312-405), and the write-leveling crossing
  uses flop-chain and pulse synchronizers (DP:460-505).
- DP:493-497 says tWLO "is orders of magnitude longer than this crossing".
  The reset value of `WRLVL_TIMING1.t_wlo` is 2 cycles (RDL:462) and the
  crossing is 4 cycles out and 3 back (open question 10).
- HD:50-53 says the harness carries a fixed one-cycle register on the write
  data (`WRDATA_LAG` 1) and that the plane has no `tphy_wrdata` knob. The
  harness dropped that register for the `PHY_TIMING.t_phy_wrdata` CSR on
  2026-12-03 (CH:44-47), and the host programs tap 1 (HD:119, HD:144).
- DP:27, CP:68, DC:25, WS:24 and RA:33 point at a micro-architecture
  document named for another controller; the gabbro description is this
  chapter and the common MAS chapter 8.
- DC:8 says "the DFI 2.1 plane". The same block is the DFI 3.1 plane's
  crossing (DP:268).
- DC:31-33 gives the payload orders as `{data, strb, last}` and
  `{data, resp, last}`; the plane packs `{last, strb, data}` and
  `{last, resp, data}` (DP:125-126, DP:258, DP:263).
- GC:1424-1425 says tap 0 is "the DFI 2.1 contract, every existing gabbro
  cell". The rig's host programs tap 1 (HD:119, HD:144).
- CM:48-50 says the CSR reset values "ARE the Genesys2 board point". The
  register file calls the `DFI_PHASE` and `PHY_TIMING` resets placeholders
  (RDL:205-208, RDL:238-242), and the host reprograms them (HD:136-145).
