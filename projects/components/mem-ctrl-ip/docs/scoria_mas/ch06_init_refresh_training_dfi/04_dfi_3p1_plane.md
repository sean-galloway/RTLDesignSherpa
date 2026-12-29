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


# The DFI 3.1 plane, `mc_dfi_3p1_plane`, and the DFI-side stages

scoria builds the DFI 3.1 plane `mc_dfi_3p1_plane` as `u_dfi_plane` in
`scoria_core`
(`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:1472-1550`). The
plane carries the scheduler's command stream, the store's write data and the
DRAM's read data between the controller clock `aclk` and the PHY clock
`dfi_clk`, and turns each command into DFI pins. Behind the plane,
`scoria_core` itself holds two small DFI-side stages: the static ODT and the
`tphy_wrdata` write-data offset. This chapter covers the plane, each of its
children, the two stages and the pins the core drives directly.

Short path names used in this chapter (paths are relative to
`projects/components/mem-ctrl-ip/`):

- SC = `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv`
- ST = `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_top.sv`
- PKG = `research-ip/scoria-ddr3-lpddr3/rtl/includes/scoria_pkg.sv`
- RDL = `research-ip/scoria-ddr3-lpddr3/rtl/macro/scoria_csr.rdl`
- DP = `common-ip/rtl/macro/mc_dfi_3p1_plane.sv`
- DC = `common-ip/rtl/fub/mc_dfi_cdc.sv`
- CP = `common-ip/rtl/fub/mc_dfi_3p1_cmd_path.sv`
- CF = `common-ip/rtl/fub/mc_xddr3_dfi_cmd_formatter.sv`
- WS = `common-ip/rtl/fub/mc_dfi_wr_serializer.sv`
- RA = `common-ip/rtl/fub/mc_dfi_rd_aligner.sv`
- SP = `common-ip/rtl/macro/mc_scheduler_plane.sv`
- AB = `common-ip/rtl/fub/mc_cmd_arb_bank.sv`
- CM = `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/rtl/scoria_char_macro.sv` (a repository-root path)

## Block diagram

### Figure 14.1: scoria DFI 3.1 plane u_dfi_plane and the two scoria_core stages behind it: write data on the left, the command in the centre, read data back up the right

![scoria DFI 3.1 plane u_dfi_plane and the two scoria_core stages behind it: write data on the left, the command in the centre, read data back up the right](../assets/graphviz/65_scoria_dfi_plane.png)

**Source:** [65_scoria_dfi_plane.dot](../assets/graphviz/65_scoria_dfi_plane.dot)

Three flows run through the plane. Write data enters top left from the
record store's commit stream, waits in the write-data FIFO, and is launched
by the write serializer; the write-data offset stage in `scoria_core` then
delays the data and mask. The command enters top centre from the scheduler
plane (the heavy edges), passes the command FIFO and the command path, and
leaves through the static ODT stage. Read data climbs in green on the right:
the read aligner drives the enable down, captures the returning words and
pushes them into the read-return FIFO, which the axi4-plane drains. The
fourth column is the write-leveling crossing for the training plane. The
dashed edges from the command path are the write and read fire strobes.

The figures in this chapter are drawn for the same-clock build
(`DFI_CDC_EN` 0) at the Genesys2 parameter values of `scoria_pkg`, and each
carries a note for the two-clock default.

## Instance and parameters

`scoria_core`'s own defaults and the Genesys2 values of `scoria_pkg`
(PKG:40-50) give different plane parameters, so the table lists both. The
Genesys2 rig passes the geometry and `DFI_CDC_EN` 0 and leaves the FIFO depth
parameters at their defaults (CM:357-377).

| Plane parameter | Expression in scoria_core | Core defaults | Genesys2 values | Source |
|---|---|---|---|---|
| `NUM_RANKS`, `NUM_CS` | `NUM_RANKS`, `NUM_CS` | 1, 1 | 1, 1 | SC:1473-1474 |
| `NUM_BANKS` | `NUM_BANKS` | 8 | 8 | SC:1475 |
| `ROW_WIDTH` | `ROW_WIDTH` | 14 | 15 | SC:1476 |
| `COL_WIDTH` | `COL_WIDTH` | 10 | 10 | SC:1477 |
| `DFI_RATE` | `DFI_RATE` | 2 | 4 | SC:1478, SC:117 |
| `DRAM_BEAT_WIDTH` | `DRAM_BEAT_WIDTH` | 64 | 64 | SC:1479, SC:118 |
| `DFI_BEATS_PER_BURST` | `BL_PUMICE` = `DRAM_BL >> BL_SHIFT` | 8 | 4 | SC:1480, SC:187-189 |
| `N_SUBCMD` | `(DFI_RATE > BL_PUMICE) ? DFI_RATE / BL_PUMICE : 1` | 1 | 1 | SC:1481, SC:194 |
| `SUB_COL_STRIDE` | `DRAM_BL` | 8 | 8 | SC:1482, SC:195 |
| `SUB_PHASE_STRIDE` | `(N_SUBCMD > 1) ? DFI_RATE / N_SUBCMD : 1` | 1 | 1 | SC:1483, SC:196 |
| `SUBW_MAX` | `$clog2(N_SUBCMD + 1)` | 1 | 1 | SC:1484, SC:540 |
| `BURST_WORDS` | `(BL_PUMICE >= DFI_RATE) ? BL_PUMICE / DFI_RATE : 1` | 4 | 1 | SC:1485, SC:193 |
| `RD_EN_CYC` | `(BL_PUMICE + DFI_RATE - 1) / DFI_RATE` | 4 | 1 | SC:1486, SC:199 |
| `RD_MAX_OUTSTANDING` | `RD_RET_DEPTH` | 32 | 32 | SC:1487, SC:127 |
| `RD_FIFO_DEPTH` | `DFI_RD_FIFO_EFF` | 128 | 4 | SC:1488, SC:1453-1454 |
| `WD_FIFO_DEPTH` | `DFI_WD_FIFO_EFF` | 32 | 32 | SC:1489, SC:1455-1457 |
| `CMD_FIFO_DEPTH` | `DFI_CMD_FIFO_EFF` | 32 | 32 | SC:1490, SC:1458-1459 |
| `DFI_CDC_EN` | `DFI_CDC_EN` | 1 | 0 | SC:1491, SC:166, CM:370 |
| `DUAL_ISSUE` | `DUAL_ISSUE` | 1 | 1 | SC:1492, SC:142 |
| `CMD_HISTORY_EN` | `CMD_HISTORY_EN` | 0 | 0 | SC:1493, ST:83 |
| `HIST_T_RFC`, `HIST_T_RTW`, `HIST_T_WTR` | the core's `HIST_T_*_CORE` | used only with `CMD_HISTORY_EN` | the same | SC:1494-1496 |

: Table 14.1: Parameters of `u_dfi_plane`

The Genesys2 column follows from `DRAM_DEVICE_WIDTH` 32 against
`DRAM_BEAT_WIDTH` 64: `BL_SHIFT` is 1, so a JEDEC burst of 8 device beats is
4 per-phase beats and fills exactly one DFI word of 4 phases. With the core
defaults (device width equal to the beat width, `DFI_RATE` 2) a burst of 8 is
4 DFI words.

scoria does not pass these plane parameters, so they keep the plane's
defaults: `CMD_FALLTHRU` 0 (DP:73), `N_FLOP_CROSS` 2 (DP:65), `USE_JOHNSON` 0
(DP:69), and `HIST_T_RCD`, `HIST_T_RP`, `HIST_T_RAS` 0 (DP:96-102). A command
therefore always passes through the command FIFO.

| Derived width | Expression | Core defaults | Genesys2 values | Source |
|---|---|---|---|---|
| DFI word `DFI_DATA_WIDTH` | `DRAM_BEAT_WIDTH * DFI_RATE` | 128 | 256 | SC:201 |
| `DFI_STRB_WIDTH` | `DW / 8` | 16 | 32 | SC:211 |
| Phase index `PHW` | `$clog2(DFI_RATE)`, at least 1 | 1 | 2 | SC:209 |
| `DFI_ADDR_BUS_W` | `ROW_WIDTH * DFI_RATE` | 28 | 60 | SC:214 |
| `DFI_BANK_BUS_W` | `BKW * DFI_RATE` | 6 | 12 | SC:215 |
| `DFI_CTRL_BUS_W`, `DFI_CS_BUS_W` | `DFI_RATE`, `NUM_RANKS * DFI_RATE` | 2, 2 | 4, 4 | SC:216-217 |
| Command word `CMD_DW` | op 5 + rank 1 + bank 3 + row + col + AP 1, plus the row lane `PHW` + 2 + bank 3 + row | 34 + 20 = 54 | 35 + 22 = 57 | SC:537-538, `common-ip/rtl/includes/mc_common_pkg.sv:59` |
| Write-data word `WD_DW` | data + strobes + last | 145 | 289 | DP:125 |
| Read-data word `RD_DW` | data + resp 2 + last | 131 | 259 | DP:126 |

: Table 14.2: Derived widths

| Instance path | Module | Built |
|---|---|---|
| `u_dfi_plane` | `mc_dfi_3p1_plane` | always (SC:1472) |
| `u_dfi_plane.u_cdc` | `mc_dfi_cdc` | always (DP:268-309); `g_async` or `g_sync` by `DFI_CDC_EN` |
| `u_dfi_plane.u_cmd` | `mc_dfi_3p1_cmd_path` | always (DP:316-362) |
| `u_dfi_plane.u_cmd.g_sub[0].u_fmt` | `mc_xddr3_dfi_cmd_formatter` | always; one per `N_SUBCMD`, which is 1 (CP:281-339) |
| `u_dfi_plane.u_cmd.g_row2.u_fmt_row2` | `mc_xddr3_dfi_cmd_formatter` | `DUAL_ISSUE` 1 (CP:359-477) |
| `u_dfi_plane.u_cmd` history checker | DV scoreboard | `CMD_HISTORY_EN` only (CP:531-550); not built by default |
| `u_dfi_plane.u_wr` | `mc_dfi_wr_serializer` | always (DP:367-385), `HAS_DBI` 0 |
| `u_dfi_plane.u_rd` | `mc_dfi_rd_aligner` | always (DP:391-423), `HAS_CAL_CAPTURE` 0, `HAS_DBI` 0 |
| `u_dfi_plane.g_lost_sync.u_lost_sync` | `sync_pulse` | `DFI_CDC_EN` 1 (DP:426-434) |
| `u_wl_req_sync`, `u_wl_mode_sync`, `u_wl_ack_sync`, `u_wl_dq_sync` | `cdc_synchronizer`, 3 flops | always (DP:460-491) |
| `u_wl_strobe_sync` | `sync_pulse` | always (DP:498-505) |

: Table 14.3: Every instance in the DFI plane

## `u_cdc`, the crossing

### Figure 14.2: scoria DFI crossing u_cdc (mc_dfi_cdc): four FIFOs and the init handshake

![scoria DFI crossing u_cdc (mc_dfi_cdc): four FIFOs and the init handshake](../assets/graphviz/66_scoria_dfi_cdc.png)

**Source:** [66_scoria_dfi_cdc.dot](../assets/graphviz/66_scoria_dfi_cdc.dot)

Each column is one crossing, controller side at the top and PHY side at the
bar. From the left: the write-data FIFO and the staged-burst token FIFO
beside it, the command FIFO, the two init handshake flops, and the
read-return FIFO in green. The figure is the same-clock form; the note gives
the two-clock form.

`mc_dfi_cdc` has two forms, chosen by `DFI_CDC_EN` (DC:128, DC:312).

**`DFI_CDC_EN` 1 (the core default), `g_async`.** `aclk` and `dfi_clk` are
independent. Five `gaxi_fifo_async` cross them: command, write data, the
staged-burst token, read data, and one 1-bit token FIFO for each direction
of the init handshake (DC:128-310). The pointers are Gray coded with
`N_FLOP_CROSS` 2 synchronizer flops. The token FIFO is twice the write-data
depth (DC:212-216).

**`DFI_CDC_EN` 0, `g_sync`.** `aclk` and `dfi_clk` must be the same net. The
same FIFOs are `gaxi_fifo_sync` at the same depths, except the token FIFO,
which is the write-data depth (DC:366-369); the init handshake is two sticky
flops with no FIFO (DC:312-408). The PHY-side flops are clocked by `dfi_clk`
and read controller-domain signals directly, which is legal only on one
clock (DC:46-57).

Four behaviours are common to both forms.

- **The write-data FIFO accepts only when the token FIFO can too**
  (DC:187, DC:348). One token is pushed per burst, on the burst's last word.
  In the two-clock form the push is one `aclk` cycle after the last word
  (DC:189-192), so the token can never resolve on `dfi_clk` ahead of its
  data (DC:105-113). In the same-clock form it is pushed in the same cycle
  (DC:349).
- **The command FIFO's write side is expected never to stall.** A stall
  there is downstream of the scheduler's timing counters. The two-clock form
  counts stall cycles in `r_cmd_stall_cnt` for DV and prints the total at
  the end of a Verilator run (DC:149-176). The counter has no port.
- **The init handshake is sticky.** `pinit_start_o` sets on a rising
  `init_start_i` and `init_complete_o` sets on a rising (two-clock) or high
  (same-clock) `pinit_complete_i`; both clear only at reset (DC:250-310,
  DC:397-405).
- **The read-return FIFO has no way to hold the PHY off.** Its sizing is in
  the FIFO depth section below.

With `CMD_FALLTHRU` 0 the same-clock head select (DC:339-344) reduces to the
FIFO head.

## FIFO depths

`scoria_core` derives the three depths from its parameters (SC:1453-1459).

| FIFO | Rule | Core defaults (`DFI_CDC_EN` 1) | Genesys2 values (`DFI_CDC_EN` 0) |
|---|---|---|---|
| Read return | `DFI_RD_FIFO_DEPTH` when it is above 0 and `DFI_CDC_EN` is 0; otherwise `RD_RET_DEPTH * BURST_WORDS` | 32 x 4 = 128 | 4 |
| Write data | `DFI_WD_FIFO_DEPTH` when `DFI_CDC_EN` is 0 or the depth is at least `CMD_DELAY_EFF + 1 + BURST_WORDS`; otherwise that need rounded up to a power of 2 | need 13 + 1 + 4 = 18; 32 | 32 |
| Staged-burst token | twice the write-data depth (two-clock), the write-data depth (same-clock) | 64 | 32 |
| Command | `DFI_CMD_FIFO_DEPTH` when `DFI_CDC_EN` is 0 or the depth is at least 32; otherwise 32 | 32 | 32 |
| Init tokens | `TOK_DEPTH` 4 each, two-clock form only | 4 | not built |

: Table 14.4: FIFO depths

`CMD_DELAY_EFF` is `5 + 2 * BURST_WORDS` when `CMD_DELAY` is 0 (SC:541): 13
at the core defaults and 7 at the Genesys2 values. It is the number of
cycles the scheduler plane holds a write command behind its data, so the
write-data FIFO has to hold that lead plus one burst (SC:1451-1452).

In the two-clock form the read-return FIFO holds every read the aligner can
have outstanding (`RD_RET_DEPTH` reads of `BURST_WORDS` words). In the
same-clock form the core uses `DFI_RD_FIFO_DEPTH`, 4 by default, against the
same 32 outstanding reads (open question 4).

## `u_cmd`, the command path

### Figure 14.3: scoria DFI command path u_cmd (mc_dfi_3p1_cmd_path): the main command and the row lane, each placed on its phase and merged into one DFI word

![scoria DFI command path u_cmd (mc_dfi_3p1_cmd_path): the main command and the row lane, each placed on its phase and merged into one DFI word](../assets/graphviz/67_scoria_dfi_cmd_path.png)

**Source:** [67_scoria_dfi_cmd_path.dot](../assets/graphviz/67_scoria_dfi_cmd_path.dot)

The command word enters top centre and is unpacked into the main command and
the row lane. The left column is the issue gate and the fire flops. The
centre column is the main formatter; the right column is the row-lane
formatter. Both formatters register their outputs, and the rotate-and-merge
below them is combinational, so the command pins are logic after flops. The
note gives the LPDDR3 behaviour.

### The command word

The scheduler plane's command is packed into one word (SC:639-646). With
`DUAL_ISSUE` 1 it is, from the top bit down: `row_phase`, the lane's ACT
flag, the lane's PRE flag, the lane bank, the lane row, then the main
command's auto-precharge flag, column, row, bank, rank and operation. The
command path unpacks it in the same order (CP:185-202). The row phase rides
in the word so that it is the value that was current when the scheduler
issued the command.

### The issue gate

A command is taken from the FIFO when the gate is open: a read needs a free
tracking slot in the aligner and a write needs a staged-burst token
(CP:229-241). Nothing else holds a command; the path does no JEDEC timing.
Both holds are meant never to act: the aligner tracks `RD_RET_DEPTH` reads,
and the scheduler plane delays writes by `CMD_DELAY_EFF` so the data leads.
`cmd_ready_o` to the FIFO is the gate (CP:517-524), and an accepted write
pops its token in the same cycle (CP:524).

`r_wr_held_cnt` counts cycles a write was held for its token. It is
simulation-only (CP:555-575).

### The two formatters and the merge

The main command goes to `g_sub[0].u_fmt` (CP:281-339). With `N_SUBCMD` 1
there is one such formatter, and the runtime sub-command count and strides
(`n_subcmd_i`, `sub_col_stride_i`, `sub_phase_stride_i`) select nothing
beyond it. The formatter places a read on `rd_phase_i`, a write on
`wr_phase_i` and every other command on phase 0 (CP:259-267, CF:371-378).
With `DUAL_ISSUE` 1 a main operation of `OP_NOP` drives nothing, so a word
that carries only a lane command issues only the lane (CP:292-295).

The row lane goes to `g_row2.u_fmt_row2` (CP:388-420): an ACT with the lane
bank and row, or a PRE with the lane bank, on phase 0.

Each formatter's word is then rotated toward higher phases by an amount
registered beside the formatter's flops (CP:371-381, CP:443-476):

- the main word by `row_phase` when the memory type is DDR3 and the
  operation is not a read or write, otherwise by 0;
- the lane word by `row_phase`.

So under DDR3 every non-column command (ACT, PRE, REF, MRS, ZQCS, and the
lane's ACT or PRE) lands on `DFI_PHASE.row_phase`, and a column keeps its
own phase. The two rotated words are merged: the active-low controls are
ANDed and the address, bank and ODT are ORed (CP:495-513).

The fire strobes `wr_fire_o` and `rd_fire_o` are flops, set the cycle after
a write or read is accepted (CP:582-592). That is the cycle the formatter's
flops hold the command, so a fire strobe is aligned with its command at the
pins.

### The row lane enable

The lane carries a command only when the scheduler plane's row lane is
enabled. `scoria_core` enables it with `w_dual_en` (SC:570-573, SC:1194),
which needs all of:

- the build has the lane (`DUAL_ISSUE` 1);
- `SCHED_POLICY.dual_issue` is set (`common-ip/regs/mc_sched_csr.rdl:107`, instance RDL:711-717, ST:539; reset 1 since memory-controllers MC-063, 0 before);
- the memory type is DDR3;
- `row_phase` differs from both `rd_phase` and `wr_phase`;
- one column command per DFI word (`w_n_subcmd` is 1).

The phase condition is load bearing: an ACT merged onto the write's phase
would AND its control pins with the write's and decode as a different
command (SC:566-569). The path also asserts at elaboration that `DUAL_ISSUE`
needs `DFI_RATE` above 1 (CP:607-619).

### LPDDR3

With `PHY_TIMING.memtype` 1 the main formatter drives the LPDDR CA word
instead of the DDR3 pins, the main rotation is 0 (CP:371-381) and the lane
formatter's output is masked to idle (CP:426-436). `w_dual_en` is false, so
the scheduler sends no lane command either.

## The command formatter

### Figure 14.4: scoria command formatter (mc_xddr3_dfi_cmd_formatter): one operation in, one registered DFI command word out, DDR3 or LPDDR3 by memtype

![scoria command formatter (mc_xddr3_dfi_cmd_formatter): one operation in, one registered DFI command word out, DDR3 or LPDDR3 by memtype](../assets/graphviz/74_scoria_cmd_formatter.png)

**Source:** [74_scoria_cmd_formatter.dot](../assets/graphviz/74_scoria_cmd_formatter.dot)

The operation enters top centre and feeds three decodes: the DDR3 truth
table in the centre, the LPDDR CA word on the left and the phase select on
the right. The phase pack builds the whole DFI word from one of the two
decodes, chosen by `memtype_i`, and the output registers hold it. The
formatter is always ready.

The DDR3 decode is active only while `memtype_i` is DDR3 and the command is
valid (CF:128-138). The chip select is low for the addressed rank only
(CF:118-126).

| Operation | RAS# | CAS# | WE# | Bank pins | Address pins | Source |
|---|---|---|---|---|---|---|
| `OP_ACT` | 0 | 1 | 1 | bank | row | CF:147-153 |
| `OP_RD` | 1 | 0 | 1 | bank | column, A10 0 | CF:155-162 |
| `OP_RDA` | 1 | 0 | 1 | bank | column, A10 1 | CF:164-172 |
| `OP_WR` | 1 | 0 | 0 | bank | column, A10 0 | CF:174-180 |
| `OP_WRA` | 1 | 0 | 0 | bank | column, A10 1 | CF:182-189 |
| `OP_PRE` | 0 | 1 | 0 | bank | 0 (A10 0) | CF:191-197 |
| `OP_PREA` | 0 | 1 | 0 | 0 | A10 1 | CF:199-205 |
| `OP_REF` | 0 | 0 | 1 | 0 | 0 | CF:207-211 |
| `OP_MRS` | 0 | 0 | 0 | MR index (from the bank field) | MR value (from the row field) | CF:213-225 |
| `OP_ZQCL` | 1 | 1 | 0 | 0 | A10 1 | CF:233-239 |
| `OP_ZQCS` | 1 | 1 | 0 | 0 | A10 0 | CF:241-246 |
| any other, including `OP_REFPB` | deselected | | | | | CF:248-251 |

: Table 14.5: The DDR3 command decode

The formatter's ODT output is always 0 (CF:136, CF:388); the ODT pin is
driven by the static ODT stage below.

For LPDDR3 the formatter builds a 20-bit CA word, the ten CA pins' rising
edge values in bits 9:0 and falling edge values in bits 19:10 (CF:262-353).
It encodes ACT, RD and WR (with auto-precharge), PRE, PREA, REF, per-bank
REF and the mode-register write; any other operation, including both ZQ
operations, encodes as NOP (CF:346-349). The phase pack places the CA word
on `dfi_address[19:0]` of the DFI word and asserts the chip select on phase
0 for a valid non-NOP command (CF:390-397). The RAS, CAS, WE and bank pins
stay idle.

The outputs are flops (CF:414-434), so a command reaches the pins one
`dfi_clk` cycle after the command path accepts it.

## `u_wr`, the write path, and the write-data offset stage

### Figure 14.5: scoria DFI write-data path: the staged burst, the launch t_phy_wrlat after the write fire and the tphy_wrdata offset, with the static ODT on the right

![scoria DFI write-data path: the staged burst, the launch t_phy_wrlat after the write fire and the tphy_wrdata offset, with the static ODT on the right](../assets/graphviz/68_scoria_dfi_wr_path.png)

**Source:** [68_scoria_dfi_wr_path.dot](../assets/graphviz/68_scoria_dfi_wr_path.dot)

Write data enters top left and waits in the write-data FIFO; the token FIFO
beside it tells the command path that a whole burst is staged. The write
fire enters top centre and runs down the launch delay line to the owed-burst
counter. The drive box pops the FIFO whenever a burst is owed and a word is
there. Data and mask then pass the offset stage; the enable goes to the pins
undelayed. The static ODT is the separate column on the right.

`mc_dfi_wr_serializer` has no state machine (WS:64-74). It keeps a shift
register of write fires (`r_age`, 32 bits) and a 3-bit count of bursts that
are due and not yet finished (`r_owed`) (WS:75-95, WS:121-129).

1. A write fire matures `t_phy_wrlat_i` cycles later; a value of 0 matures
   in the fire cycle itself (WS:79-89).
2. A matured fire adds one to the owed count (WS:95).
3. While the owed count is not 0 and the FIFO has a word, the serializer
   drives: it pops the FIFO, presents the FIFO head as `dfi_wrdata`, the
   inverted strobes as `dfi_wrdata_mask`, and all phases of `dfi_wrdata_en`
   (WS:97-101, WS:112-113).
4. A driven word marked last subtracts one from the owed count
   (WS:117-127).

The data and mask are combinational from the FIFO head; only the launch
timing comes from flops. The plane ANDs the enable with the gear mask
(DP:239-252).

The write fire is aligned with the command at the pins, so `dfi_wrdata_en`
rises `PHY_TIMING.t_phy_wrlat` cycles after the write command's DFI word
(reset 1, RDL:301, ST:680).

### Figure 14.6: scoria write-data offset stage in scoria_core: a 3-stage delay line and the t_phy_wrdata tap, with the enable undelayed

![scoria write-data offset stage in scoria_core: a 3-stage delay line and the t_phy_wrdata tap, with the enable undelayed](../assets/graphviz/75_scoria_dfi_wrdata_offset.png)

**Source:** [75_scoria_dfi_wrdata_offset.dot](../assets/graphviz/75_scoria_dfi_wrdata_offset.dot)

The data and mask enter top centre and shift down a three-stage delay line;
the tap select picks the plane's own output or one of the three stages. The
enable on the left bypasses the stage.

This stage is in `scoria_core`, on `dfi_clk`, after the plane
(SC:1579-1602). The plane's `dfi_wrdata` and `dfi_wrdata_mask` shift through
`r_wrdata_dly` and `r_wrmask_dly`, three stages deep, every cycle
(SC:1583-1593). The flops have no reset: only cycles that an enable marked
are used by the PHY (SC:1582). `PHY_TIMING.t_phy_wrdata` (2 bits, reset 0;
RDL:309, ST:682) selects the tap: 0 is the plane's output with no flop, and
1, 2 or 3 is that many cycles late (SC:1594-1602). `dfi_wrdata_en_o` is
connected straight from the plane (SC:1532), so the data trails its enable
by `t_phy_wrdata` cycles, which is the DFI 3.1 `tphy_wrdata` parameter.

## `u_rd`, the read path

### Figure 14.7: scoria DFI read-data path u_rd (mc_dfi_rd_aligner): the enable goes down the left and the data comes back up the right

![scoria DFI read-data path u_rd (mc_dfi_rd_aligner): the enable goes down the left and the data comes back up the right](../assets/graphviz/69_scoria_dfi_rd_path.png)

**Source:** [69_scoria_dfi_rd_path.dot](../assets/graphviz/69_scoria_dfi_rd_path.dot)

The read fire enters top left, is admitted against the outstanding-read
count, and runs down the enable delay line to the enable drive. The capture
box on the right takes each valid word from the PHY, gated by a credit, and
pushes it into the read-return FIFO; the green path climbs to the
axi4-plane. The status outputs are in the centre.

`mc_dfi_rd_aligner` also has no state machine.

- **Admission.** `r_outstanding` counts reads admitted and not yet fully
  captured. A read fire is admitted while the count is below
  `MAX_OUTSTANDING` (`RD_RET_DEPTH`, 32); the same condition is the
  aligner's ready to the issue gate (RA:109-112, RA:251-258).
- **Enable.** Admitted fires shift through `r_age`. `dfi_rddata_en` is high
  on every phase in each cycle that an admitted fire is `t_rddata_en_i` to
  `t_rddata_en_i + EN_CYC - 1` cycles old (RA:114-140). `EN_CYC` is
  `RD_EN_CYC_CORE`: 4 at the core defaults and 1 at the Genesys2 values. The
  plane ANDs the enable with the gear mask (DP:239-252).
- **Capture.** A word is valid when any bit of `dfi_rddata_valid` is high, a
  credit is available and a read is outstanding (RA:168-169, RA:178). The
  credit gains one per enabled cycle, including the present one, and loses
  one per captured word (RA:162-175), so a valid before the enable window
  opens is not captured. The data passes straight from the pins to the FIFO
  with response OKAY (RA:179-180). The word counter marks the
  `BL_WORDS`-th word (`BURST_WORDS`) of each read as last and retires the
  read (RA:176, RA:181, RA:259-262).
- **Loss.** `dfi_rddata_valid` cannot be held off. A valid word with the
  FIFO full is lost; `err_beat_lost_o` reports it (RA:358) and a simulation
  assertion fails (RA:350-355).

The read-enable window opens `PHY_TIMING.t_rddata_en` cycles after the read
command's DFI word (reset 6, RDL:302, ST:681). `scoria_top` floors the
read-to-write gap it gives the scheduler on the same window width
(`RD_EN_CYC_TOP`, ST:193-196, ST:442-453).

The plane ties the aligner's calibration and MRR inputs off (DP:418-419).

### The two status outputs

`rd_beat_lost_o` goes to the Ocelus plane's `ev_rd_beat_lost_i` (SC:1512,
SC:1647). With `DFI_CDC_EN` 1 the pulse crosses to `aclk` through a
`sync_pulse`; with 0 it is a wire (DP:426-437).

`rd_ret_busy_o` is the aligner's "a read is outstanding", a combinational
decode of a `dfi_clk` counter (RA:183). It goes to the scheduler plane
(SC:1511, SC:1345), which synchronizes it through two flops (SP:1085-1094)
and passes it to the pick core. There it is read only under
`REF_WAIT_RD_RETURN` (AB:1712-1719, AB:1735), a pick-core parameter that
defaults to 0 (AB:213) and that the scheduler plane does not set. So the
signal has no effect in scoria.

## The write-leveling crossing

### Figure 14.8: scoria write-leveling crossing in u_dfi_plane: levels through 3-flop synchronizers and the strobe through a pulse synchronizer

![scoria write-leveling crossing in u_dfi_plane: levels through 3-flop synchronizers and the strobe through a pulse synchronizer](../assets/graphviz/70_scoria_dfi_wrlvl_cdc.png)

**Source:** [70_scoria_dfi_wrlvl_cdc.dot](../assets/graphviz/70_scoria_dfi_wrlvl_cdc.dot)

Three columns, controller side at the top and DFI pins at the bar: the
request and mode levels on the left, the strobe pulse in the centre, and the
answer in green on the right.

The training plane's leveling signals cross here (DP:441-505).

- The request and mode levels, active low per chip select, are inverted,
  passed through a 3-flop `cdc_synchronizer` on `dfi_clk` and inverted
  again, so the pins read "not asserted" at reset (DP:455-473).
- The acknowledge crosses the other way through the same arrangement, and
  the prime DQ level through a 3-flop synchronizer without inversion
  (DP:478-491).
- The strobe is a one-cycle pulse, carried by a `sync_pulse` (a toggle and
  an edge detector), which gives one `dfi_clk` pulse per `aclk` pulse
  (DP:498-505).

These five cells have no `DFI_CDC_EN` branch: a same-clock build has the
same flops, as fixed delays. On the Genesys2 rig the leveling pins are not
connected (CM:474-481).

## The static ODT stage

### Figure 14.9: scoria static ODT stage in scoria_core: the CSR level gated by init done, registered into dfi_clk and ORed over the plane's ODT

![scoria static ODT stage in scoria_core: the CSR level gated by init done, registered into dfi_clk and ORed over the plane's ODT](../assets/graphviz/78_scoria_dfi_static_odt.png)

**Source:** [78_scoria_dfi_static_odt.dot](../assets/graphviz/78_scoria_dfi_static_odt.dot)

The CSR level and `init_done` meet in the gate at the top; the result is
registered into `dfi_clk` and ORed with the plane's ODT, which is constant 0.
The figure shows the one-flop form; the note gives the synchronizer form.

The stage is in `scoria_core` (SC:1556-1577).

1. `w_odt_on_src` is `odt_static_i & init_done_o` (SC:1561).
   `PHY_TIMING.odt_static` resets to 1 (RDL:311, ST:683). ODT is therefore
   low through power-up and the init MRS chain, and low again from the cycle
   an init restart drops `init_done`.
2. With `DFI_CDC_EN` 1 the level passes a 3-flop `cdc_synchronizer` on
   `dfi_clk` (SC:1562-1568). With 0 it passes one flop, `r_odt_on`, reset 0
   (SC:1569-1576).
3. `dfi_odt_o` is the plane's ODT ORed with the level on every rank and
   phase (SC:1577).

The ODT is a level, not a per-write window: once init is done it stays high
through reads, writes and idle cycles.

## Pins that bypass the plane

| Pin | Driven from | Clock domain | Source |
|---|---|---|---|
| `dfi_cke_o` | the init sequencer's `cke_o`, copied to every rank and phase | `aclk` | SC:660, SC:1000 |
| `dfi_reset_n_o` | the init sequencer's `dram_reset_n_o` | `aclk` | SC:999 |
| `dfi_wrdata_cs_n_o` | constant 0 | none | SC:1463 |
| `dfi_rddata_cs_n_o` | constant 0 | none | SC:1464 |

: Table 14.6: DFI pins driven outside the plane

CKE and RESET# are `aclk` levels presented on a bus that is otherwise on
`dfi_clk`. They change only during init (SC:81-83). The two data chip
selects are constant 0, which selects rank 0; a multi-rank build would have
to drive them from the granted command's rank (SC:1461-1462).

`dfi_init_start_o` is the plane's sticky start flop (DP:311) and
`dfi_init_complete_i` enters the plane's crossing (SC:1537-1538). The init
sequencer raises `w_init_start` and waits for `w_init_complete` (SC:1015-1016,
SC:1509-1510). On the Genesys2 rig the PHY has no init handshake:
`dfi_init_complete_i` is tied high and `dfi_init_start_o` is open
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/rtl/scoria_char_harness.sv:445-447`,
a repository-root path).

## Gear and burst length: the runtime framing inputs

Two values describe the PHY's framing: the gear (log2 of the active phases
per DFI cycle) and `DFI_PHASE.bl` (the JEDEC burst length, reset 8; RDL:275,
ST:685). The gear is the build's: `scoria_top` drives `gear_i` with the
constant `GEAR_RATIO` = log2(`DFI_RATE`) (ST:197-199, ST:684), and the
read-only field `DFI_PHASE.gear_ratio` reports the same constant (RDL:255-264,
ST:307-308). Until the register convergence of 2026-12-28 the field was
read / write with reset 2 and drove `gear_i` itself; no host or test wrote
it, and the PHY's gear is fixed by the build, so it took the form pumice and
granite have.

`scoria_core` derives three values from them (SC:549-564):

- `w_bl_pumice` = `bl_i >> BL_SHIFT`, the burst in per-phase beats;
- `w_active_rate` = `1 << gear_i`;
- `w_n_subcmd` = `w_active_rate / w_bl_pumice` when the active rate exceeds
  the burst, otherwise 1; `w_sub_col_stride` = `bl_i`; `w_sub_phase_stride`
  = `w_bl_pumice` cast to `PHW` bits.

`w_n_subcmd` also gates the row lane (above). In the plane the three go to
the command path, where with the build's `N_SUBCMD` 1 only sub-command 0
exists, so the two strides select nothing.

The plane uses `gear_i` once more: it masks the two enable buses to the
active phases, `phase p active when p < (1 << gear_i)` (DP:236-252). With
`gear_i` equal to log2 of the build's `DFI_RATE`, which `scoria_top` now
guarantees, the mask is all ones. The mask's width is
`$clog2(DFI_RATE) + 1` bits (DP:239-241); open question 1 records what that
did to a `DFI_RATE` 2 build while the gear came from the register.

`scoria_top` clamps the three phase fields to the build's last phase before
they reach the core (ST:455-467).

## Registered and combinational boundaries

| Boundary | Form | Source |
|---|---|---|
| Scheduler plane to command FIFO | FIFO write; a command always passes the FIFO | DC:131-147, DC:325-344 |
| Command FIFO to formatter | combinational: unpack and gate | CP:185-241 |
| Formatter to pins | flops, then the combinational rotate and merge | CF:414-434, CP:443-513 |
| Store to write-data FIFO | FIFO write | DC:194-210, DC:351-364 |
| Write-data FIFO to `dfi_wrdata` | combinational from the FIFO head at `t_phy_wrdata` 0; 1 to 3 flops otherwise | WS:112-113, SC:1594-1602 |
| `dfi_wrdata_en` | combinational from the owed count and the FIFO's valid | WS:97-101 |
| `dfi_rddata_en` | combinational from the delay-line flops | RA:126-135 |
| `dfi_rddata` to read-return FIFO | combinational from the pins | RA:178-181 |
| Read-return FIFO to the axi4-plane | FIFO read | DC:381-395 |
| `dfi_odt` | one flop or a 3-flop synchronizer, then an OR | SC:1562-1577 |
| Leveling pins | 3-flop synchronizers, pulse synchronizer | DP:460-505 |

: Table 14.7: Boundaries of the DFI plane and the two stages

## Interfaces

| Group | Signals | Neighbour | Source |
|---|---|---|---|
| Controller clock, reset | `ctl_clk` = `aclk`, `ctl_rstn` = `aresetn` | core | SC:1498-1499 |
| PHY clock, reset | `dfi_clk`, `dfi_rstn` | core ports; `scoria_top` synchronizes the reset per domain | SC:1513-1514, ST:246-270 |
| Command | `cmd_valid_i`, `cmd_ready_o`, `cmd_data_i` [`CMD_DW`] | scheduler plane | SC:1500-1502, SC:1360-1361 |
| Write data | `wd_valid_i`, `wd_ready_o`, `wd_data_i` {last, strobes, data} | record store commit stream | SC:1503-1505, SC:893-894 |
| Read data | `rd_valid_o`, `rd_ready_i`, `rd_data_o` {last, resp, data} | axi4-plane | SC:1506-1508, SC:752-753 |
| Init handshake | `init_start_i`, `init_complete_o` | init sequencer | SC:1509-1510 |
| Status | `rd_ret_busy_o`, `rd_beat_lost_o` | scheduler plane; Ocelus plane | SC:1511-1512 |
| Configuration | `memtype_i`, `rd_phase_i`, `wr_phase_i`, `t_phy_wrlat_i`, `t_rddata_en_i`, `gear_i`, `n_subcmd_i`, `sub_col_stride_i`, `sub_phase_stride_i` | CSR block, core framing logic | SC:1515-1523 |
| DFI command pins | `dfi_address_o`, `dfi_bank_o`, `dfi_cas_n_o`, `dfi_ras_n_o`, `dfi_we_n_o`, `dfi_cs_n_o`; `dfi_odt_o` through the static ODT stage | PHY | SC:1524-1530, SC:1577 |
| DFI write pins | `dfi_wrdata_en_o`; `dfi_wrdata_o`, `dfi_wrdata_mask_o` through the offset stage | PHY | SC:1531-1533, SC:1594-1602 |
| DFI read pins | `dfi_rddata_en_o`, `dfi_rddata_i`, `dfi_rddata_valid_i` | PHY | SC:1534-1536 |
| DFI init pins | `dfi_init_start_o`, `dfi_init_complete_i` | PHY | SC:1537-1538 |
| Leveling, controller side | `wl_req_cs_n_i`, `wl_wrlvl_cs_n_i`, `wl_strobe_i`, `wl_ack_cs_n_o`, `wl_prime_dq_o` | training plane | SC:1540-1544 |
| Leveling pins | `dfi_phylvl_req_cs_n_o`, `dfi_phylvl_ack_cs_n_i`, `dfi_phy_wrlvl_cs_n_o`, `dfi_wrlvl_strobe_o`, `dfi_prime_dq_i` | PHY | SC:1545-1549 |

: Table 14.8: Interfaces of `u_dfi_plane`

The configuration inputs are `aclk` CSR values read by `dfi_clk` logic with
no synchronizer (open question 3).

## CSR fields that drive the plane and the stages

| Register | Offset | Field | Bits | Reset | Drives | Source |
|---|---|---|---|---|---|---|
| `DFI_PHASE` | 0x060 | `rd_phase` | 2:0 | 0 | `rd_phase_i`, clamped | RDL:253, ST:677 |
| `DFI_PHASE` | 0x060 | `wr_phase` | 6:4 | 0 | `wr_phase_i`, clamped | RDL:254, ST:678 |
| `DFI_PHASE` | 0x060 | `gear_ratio` | 8:7 | read-only, driven by the build: 2 at `DFI_RATE` 4 | nothing: it reports `GEAR_RATIO`, the constant `gear_i` takes | RDL:264, ST:199, ST:308, ST:684 |
| `DFI_PHASE` | 0x060 | `bl` | 12:9 | 8 | `bl_i`, the framing | RDL:275, ST:685 |
| `DFI_PHASE` | 0x060 | `row_phase` | 15:13 | 0 | `row_phase_i`, clamped; rides in the command word | RDL:277, ST:679 |
| `PHY_TIMING` | 0x064 | `t_phy_wrlat` | 7:0 | 1 | `t_phy_wrlat_i` | RDL:301, ST:680 |
| `PHY_TIMING` | 0x064 | `t_rddata_en` | 15:8 | 6 | `t_rddata_en_i` | RDL:302, ST:681 |
| `PHY_TIMING` | 0x064 | `memtype` | 16 | 0 | `memtype_i` | RDL:303, ST:426 |
| `PHY_TIMING` | 0x064 | `t_phy_wrdata` | 25:24 | 0 | the offset stage's tap | RDL:309, ST:682 |
| `PHY_TIMING` | 0x064 | `odt_static` | 28 | 1 | the static ODT stage | RDL:311, ST:683 |
| `SCHED_POLICY` | 0x068 | `dual_issue` | 12 | 1 | `dual_issue_en_i`, one term of `w_dual_en` | `mc_sched_csr.rdl:107`, RDL:711-717, ST:539 |

: Table 14.9: CSR fields of the DFI plane and the two stages

With the reset values the two column phases and the row phase are all 0, so
`w_dual_en` is false until software moves `row_phase` off the column phases.
`SCHED_POLICY.dual_issue` resets to 1 since memory-controllers MC-063 (0
before), so the phase condition is the only thing that keeps the lane off
at reset.

## Verification

scoria's top-level tests build the core at `DFI_RATE` 4 with `DRAM_BL` 8
(`research-ip/scoria-ddr3-lpddr3/dv/tests/top/test_scoria_core.py`, line 65
of that file) and drive `gear_i` 2
(`research-ip/scoria-ddr3-lpddr3/dv/tbclasses/scoria_core_tb.py`, line 364).
The command path and the formatter have unit tests in the common-ip suite
(`common-ip/dv/tests/fub/test_mc_dfi_3p1_cmd_path.py`,
`common-ip/dv/tests/fub/test_mc_xddr3_dfi_cmd_formatter.py`).

## Open questions

Found by reading the RTL; none is confirmed by a simulation.

1. **Closed 2026-12-28: a `DFI_RATE` 2 build at the reset `gear_ratio`
   masked both enables off.** The plane computes the active rate as
   `RATEW'(1) << gear_i` with `RATEW` = `$clog2(DFI_RATE) + 1` (DP:239-241).
   With `DFI_RATE` 2 that is 2 bits, and the register's reset of 2 shifted
   the 1 out, so the active rate read 0, no phase was active (DP:243-247),
   and `dfi_wrdata_en_o` and `dfi_rddata_en_o` were 0 (DP:250-252) until
   software wrote `gear_ratio` 1. `DFI_RATE` 2 is the default of
   `scoria_core`, `scoria_top` and `scoria_top_geared` (SC:117, ST:43).
   `gear_i` is now the build's log2(`DFI_RATE`) (ST:197-199, ST:684) and the
   field is read-only (RDL:255-264), so the case cannot arise through
   `scoria_top`. A direct instance of `scoria_core` still takes `gear_i`
   from its parent.
2. **`w_sub_phase_stride` truncates.** It is `PHW'(w_bl_pumice)`
   (SC:563): 4 cast to 2 bits is 0 at the Genesys2 values, and 8 cast to 1
   bit is 0 at the core defaults. It has no effect while `N_SUBCMD` is 1,
   since only sub-command 0 is built. A build with `N_SUBCMD` above 1 would
   need the stride `DFI_RATE / N_SUBCMD` (SC:196), which the runtime
   expression does not compute.
3. **`aclk` CSR values are read on `dfi_clk` with no synchronizer.**
   `memtype_i`, `rd_phase_i`, `wr_phase_i`, `t_phy_wrlat_i`,
   `t_rddata_en_i`, `gear_i`, `n_subcmd_i` and the strides enter the plane's
   `dfi_clk` logic directly (SC:1515-1523), and `t_phy_wrdata_i` the offset
   stage (SC:1595). In a two-clock build they are safe only if software
   changes them while no command is in flight. Nothing in the RTL enforces
   that. `dfi_cke_o` and `dfi_reset_n_o` are `aclk` levels on the DFI bus in
   the same way (SC:81-83).
4. **Same-clock read-return FIFO of 4 against 32 outstanding reads.** With
   `DFI_CDC_EN` 0 the read-return FIFO is `DFI_RD_FIFO_DEPTH`, 4
   (SC:1453-1454), while the aligner admits `RD_RET_DEPTH` 32 reads
   (SC:1487). A full FIFO loses a beat (RA:266-272, RA:358). The depth is
   safe only if the axi4-plane always drains the FIFO at least as fast as
   the PHY fills it; that argument is not in the files read for this
   chapter. The aligner's own comment gives the sizing contract as "return
   FIFO >= reads-in-flight x BL_WORDS" (RA:268-270), which the two-clock
   form meets and the same-clock form does not.
5. **The init handshake is sticky.** `pinit_start_o` and `init_complete_o`
   clear only at reset (DC:276-279, DC:307-310, DC:398-405). After the first
   init, a run-time init restart sees `init_complete` already high and the
   PHY sees no new `dfi_init_start` edge. DC:20-22 says so ("init is
   monotonic (once); leveling re-runs are future work"). Is a restart that
   does not re-handshake with the PHY the intended behaviour?
6. **`rd_ret_busy` has no reader.** The aligner's busy level is synchronized
   in the scheduler plane (SP:1085-1094) and used in the pick core only
   under `REF_WAIT_RD_RETURN`, which is 0 (AB:213, AB:1735). The two
   synchronizer flops and the wire carry nothing in scoria.
7. **The data chip selects are constant 0.** `dfi_wrdata_cs_n_o` and
   `dfi_rddata_cs_n_o` (SC:1463-1464) are correct for one rank only; the
   core has `NUM_RANKS` and `NUM_CS` parameters that allow more.
8. **The write-leveling synchronizers ignore `DFI_CDC_EN`.** A same-clock
   build keeps all five cells (DP:460-505), which add three or four cycles
   each way to the leveling round trip (the training plane chapter, open
   question 7).
9. **LPDDR3 through this plane is not exercised by scoria's own tests.** The
   CA word path (CF:262-353, CF:390-397), the lane mask (CP:426-436) and the
   `memtype` term of `w_dual_en` are built in every scoria build. No test
   under `research-ip/scoria-ddr3-lpddr3/dv/tests/top/` was found that sets
   the memory type to LPDDR3. The ZQ operations encode as NOP on the CA bus
   (CF:346-349), and the comment at CF:334-338 says only MR0 to MR7 are
   reachable through the init path while the code two lines above takes the
   index from the row field (CF:278-283); the two do not agree.
10. **Stale comments.** DP:110-115 says scoria sets `RD_EN_CYC` to
    `ceil(DRAM_BL / DFI_RATE)`; the core passes `(BL_PUMICE + DFI_RATE - 1) /
    DFI_RATE` (SC:199). DP:117-121 describes `DUAL_ISSUE` 0 as scoria's
    setting; scoria passes its own `DUAL_ISSUE`, default 1 (SC:1492). DC:8-12
    says all traffic crosses "ONLY through gaxi_fifo_async"; the same-clock
    form and the leveling synchronizers do not. DC:48-49 and DC:14-15 name
    other boards and `pumice_dfi_cdc`. CP:573 prints the tag
    "PUMICE_DFI_CMD_PATH". CF:108, CF:262 and CF:391-399 say "DDR2" and
    "LPDDR2" in a module that decodes DDR3 and is selected by
    `MEMTYPE_LPDDR3`. RA:58 names `pumice_dfi_cmd_path` and RA:269 names
    `pumice_rd_return_ring`. The RDL text for `PHY_TIMING` and `DFI_PHASE`
    (RDL:246-252, RDL:284-299) describes an a7ddrphy board and an older host
    program.
