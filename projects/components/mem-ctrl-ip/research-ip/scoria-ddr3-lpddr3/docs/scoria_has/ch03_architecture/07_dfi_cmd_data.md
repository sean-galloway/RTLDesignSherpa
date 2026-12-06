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

# DFI 3.1 Command and Data Paths

`mc_dfi_3p1_plane` (`common-ip/rtl/macro/mc_dfi_3p1_plane.sv`) holds the one
controller-to-PHY crossing and the `dfi_clk` side of the command, write and
read paths. Built and wired in scoria (`scoria_core.sv:1218-1296`); extracted from scoria's own DFI plane
in the 2026-10-10 common reorganization and shared with gabbro. Its datapath
blocks (`mc_dfi_cdc`, `mc_dfi_wr_serializer`, `mc_dfi_rd_aligner`) are the
ones `mc_dfi_2p1_plane` uses for pumice; the command path and the v3.1
surface are the DDR3 parts. Microarchitecture: common MAS chapter 8.

## The crossing

`mc_dfi_cdc` (`mc_dfi_3p1_plane.sv:269`) is three async gaxi FIFOs (command,
write data, read data), one FIFO word per DFI cycle, so the paths are
bubble-free. Everything above runs on `aclk`, everything below on `dfi_clk`.

## Command path and formatter

`mc_dfi_3p1_cmd_path` (`:317`) places each command on its DFI phase and drives
the pins through `mc_xddr3_dfi_cmd_formatter` (`mc_dfi_3p1_cmd_path.sv:306`).
With `DUAL_ISSUE` a second formatter (`:388`) drives the row lane: an ACT or
PRE to another bank on the `DFI_PHASE.row_phase` phase of the same DFI word as
a column command. The two buses merge by AND on the active-low controls and OR
on address, bank and ODT. Scoria enables the lane at run time only when
`SCHED_POLICY.dual_issue` is set (reset 0), memtype is DDR3, `row_phase`
differs from both column phases, and one column command fills a DFI word
(`scoria_core.sv:446-453`): an ACT AND-merged onto a WR phase would decode as
MRS.

The formatter's DDR3 encodings (`mc_xddr3_dfi_cmd_formatter.sv:143-247`):

| Command | RAS# CAS# WE# | Address | Note |
|--------------|-----------|----------------------------------------------------|---------------|
| ACT | 0 1 1 | row | |
| RD / RDA | 1 0 1 | column; A10 = auto precharge | A12 not driven (below) |
| WR / WRA | 1 0 0 | column; A10 = auto precharge | A12 not driven (below) |
| PRE / PREA | 0 1 0 | A10 = 0 one bank / 1 all banks | |
| REF | 0 0 1 | | |
| MRS | 0 0 0 | BA = MR index; A = operand, carried on the row field so bit 10 and above survive | |
| ZQCL / ZQCS | 1 1 0 | A10 = 1 long / 0 short | the free DDR2 slot |

: DDR3 command encodings in the formatter

For LPDDR3 (`memtype` LPDDR3) the formatter packs the 10-bit CA bus over two
edges onto `dfi_address` instead; RAS#, CAS# and WE# stay idle. Self-refresh,
power-down and DPD fall to the default arm and are driven as NOP.

## BL8, BC4 and A12

The controller runs BL8: every column command moves 8 device beats, one DFI
word at 1:4 gearing. **MR0 must be programmed `BL = 00` (fixed BL8).** The
formatter places the column on the low address bits and sets A10 for auto
precharge; it never drives A12 (`mc_xddr3_dfi_cmd_formatter.sv:155-189`), so
A12 is 0 on every column command. With fixed BL8 the device ignores A12. With
on-the-fly mode (`BL = 01`) A12 = 0 means **BC4**, and every read and write
would be chopped to 4 beats while the data paths still move 8: half of every
write lost, half of every read garbage. Nothing in the RTL guards against
programming it; the mode register even decodes OTF as BL8
(`mc_xddr3_mode_register.sv:142`). Driving A12 from a per-command chop bit is
MC-037 (Chapter 3.8), Planned and under review.

Fixed BC4 (`BL = 10`) is not supported either: the data paths and the AXI
split assume 8 beats per column command.

## ODT

The formatter's per-phase ODT is constant 0 (`mc_xddr3_dfi_cmd_formatter.sv:136`).
Scoria holds ODT high statically once init is done
(`PHY_TIMING.odt_static & init_done`, reset 1), synchronized into `dfi_clk`
(one register when `DFI_CDC_EN = 0`) and ORed with the plane's ODT so a later
per-command ODT keeps control (`scoria_core.sv:1302-1323`), as
`gabbro_core.sv:1466-1488`. With ODT held
high on a single rank the device applies RTT_NOM when idle and switches to
RTT_WR (dynamic ODT, MR2) for each write it receives; no controller logic is
needed for that switch. A multi-rank build would need per-command ODT to
terminate the non-target rank, which is not planned.

## Write data path

On the write-fire strobe, `mc_dfi_wr_serializer` drains the burst from the
write CAM and drives `dfi_wrdata_en` `t_phy_wrlat` cycles after the command,
with data and mask. DFI 3.1 adds `tphy_wrdata`, the offset from `wrdata_en` to
the data; scoria carries gabbro's write-data offset stage for it, a
three-deep delay line on data and mask tapped by `PHY_TIMING.t_phy_wrdata`
(0 = data with its enable; the k7ddrphy wants 1) with the enable undelayed
(`scoria_core.sv:1325-1348`, as `gabbro_core.sv:1489-1516`). `t_phy_wrlat` is derived
from WL = AL + CWL and the PHY's latency and programmed in `DFI_PHASE` /
`PHY_TIMING`.

## Read data path

`mc_dfi_rd_aligner` raises `dfi_rddata_en` `t_rddata_en` cycles after a read
command and captures `dfi_rddata` while `dfi_rddata_valid` is high. The PHY's
valid is fire-and-forget (no back-pressure), so the read FIFO is sized for
every read in flight. Captured words return to the return ring in issue order.
`t_rddata_en` is derived from RL = AL + CL. The read-enable window is one
read's DQ occupancy in DFI cycles, `(BL_PUMICE + DFI_RATE - 1) / DFI_RATE`
(`scoria_core.sv:176`, passed at `:1232`), gabbro's derivation: on the Genesys 2
a BL8 burst on the 32-bit DQ is one 4-phase cycle. The pre-TASK-010
`ceil(DRAM_BL / DFI_RATE)` double-counted it (`scoria_core.sv:66-69`).
`scoria_top` floors `tRTW` on the same window (`scoria_top.sv:173-178`,
`:374-388`).

## Wire-level checking

`CMD_HISTORY_EN` arms `mc_cmd_history_checker` on the DFI wire inside the
command path (`mc_dfi_3p1_cmd_path.sv:532`): an independent JEDEC same-bank
sequencing audit on the commands actually driven. DV only; zero cost when off.
