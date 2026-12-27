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

This chapter covers `u_dfi_plane`, the one `mc_dfi_3p1_plane` that
`gabbro_core` instantiates, and the two small DFI-side stages `gabbro_core`
adds after it: the static ODT stage and the write-data offset stage. It lists
what gabbro builds of the plane, every child down to the leaf FIFOs, the FIFO
depths gabbro chooses, the phase and latency knobs, and the DFI pin list. How
the shared plane works inside is in the common MAS
([common MAS chapter 8, the DFI 3.1 plane](../../../common-ip/docs/common_mas/ch08_dfi_3p1_plane/01_mc_dfi_3p1_plane.md)).

granite builds `mc_dfi_2p1_plane`. gabbro's plane reuses three of the same
leaf blocks (the crossing `mc_dfi_cdc`, the write serializer and the read
aligner) and differs in the command path, the DDR3 command formatter, the
way the row lane is placed, the write-leveling crossing, and the ODT, CKE,
RESET# and write-data-offset handling. Every value below is read from the
gabbro tree; none is carried from the granite MAS.

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`, read at commit 2d1b29b3e with the
uncommitted working-tree changes applied (the documented tree,
[Document information](../ch00_front_matter/00_document_info.md)). Paths that
start `rtl/` or `projects/` are repository-root paths.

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
  same-clock FIFOs when the two are one net (DC:46-57);
- turn each command word into DDR3 command-bus signals on the right DFI
  phase: a column on the read or write phase, every other command and the
  row lane on the row phase (CP:259-267, CP:359-493, CF:128-253);
- drive write data `t_phy_wrlat` DFI cycles after each WR (WS:84-101);
- open the read-enable window `t_rddata_en` cycles after each RD and capture
  the returned words (RA:114-135, RA:162-183);
- carry the write-leveling request, mode, strobe, acknowledge and prime DQ
  bit between the two clocks (DP:441-505).

It also carries the PHY init handshake for the init sequencer (chapter 9).

Two things the DFI pin bus needs are not the plane's: CKE and RESET# come
from the init sequencer (Section "CKE, RESET# and the data-phase chip
selects"), and ODT and the DFI 3.1 write-data offset are stages in
`gabbro_core` behind the plane (Sections "ODT" and "The write-data offset
stage").

## Instance and parameters

The instance is `gabbro_core.u_dfi_plane` (GC:1425-1504). The module file is
DP. The core's parameter defaults are the Genesys2 geometry (GP:31-41); the
rig changes only `DFI_CDC_EN` (CM:668-687).

| Parameter | Value in gabbro | Evaluated | Source |
|---|---|---|---|
| `NUM_RANKS` | `NUM_RANKS` | 1 | GC:1426, GP:31 |
| `NUM_CS` | `NUM_CS` = `NUM_RANKS` | 1 | GC:1427, GC:62 |
| `NUM_BANKS` | `NUM_BANKS` | 8 | GC:1428, GP:32 |
| `ROW_WIDTH` | `ROW_WIDTH` | 15 | GC:1429, GP:33 |
| `COL_WIDTH` | `COL_WIDTH` | 10 | GC:1430, GP:34 |
| `DFI_RATE` | `DFI_RATE` | 4 | GC:1431, GP:35 |
| `DRAM_BEAT_WIDTH` | `DRAM_BEAT_WIDTH` | 64 | GC:1432, GP:39 |
| `DFI_BEATS_PER_BURST` | `BL_PUMICE` = `DRAM_BL >> BL_SHIFT` | 8 >> 1 = 4 | GC:1433, GC:156-158 |
| `N_SUBCMD` | `N_SUBCMD` | 1 (`DFI_RATE` 4 is not above `BL_PUMICE` 4) | GC:1434, GC:161 |
| `SUB_COL_STRIDE` | `SUB_COL_STRIDE` = `DRAM_BL` | 8 | GC:1435, GC:162 |
| `SUB_PHASE_STRIDE` | `SUB_PHASE_STRIDE` | 1 | GC:1436, GC:163 |
| `SUBW_MAX` | `$clog2(N_SUBCMD + 1)` | 1 | GC:1437, GC:398 |
| `BURST_WORDS` | `BL_PUMICE / DFI_RATE` | 4 / 4 = 1 | GC:1438, GC:160 |
| `RD_EN_CYC` | `RD_EN_CYC_CORE` = `(BL_PUMICE + DFI_RATE - 1) / DFI_RATE` | (4 + 3) / 4 = 1 | GC:1439, GC:173 |
| `RD_MAX_OUTSTANDING` | `RD_RET_DEPTH` | 32 | GC:1440, GC:71 |
| `RD_FIFO_DEPTH` | `DFI_RD_FIFO_EFF` | 32 with the crossing, 4 on the rig | GC:1441, GC:1407-1408 |
| `WD_FIFO_DEPTH` | `DFI_WD_FIFO_EFF` | 16 | GC:1442, GC:1409-1411 |
| `CMD_FIFO_DEPTH` | `DFI_CMD_FIFO_EFF` | 32 with the crossing, 4 on the rig | GC:1443, GC:1412-1413 |
| `DFI_CDC_EN` | `DFI_CDC_EN` | 1 by default, 0 on the rig | GC:1444, GC:93, CM:681 |
| `CMD_FALLTHRU` | `GABBRO_DFI_CMD_FALLTHRU` | 1 | GC:1445, GP:88 |
| `DUAL_ISSUE` | `DUAL_ISSUE` | 1 | GC:1446, GC:84 |
| `CMD_HISTORY_EN` | 0 | no command-history checker | GC:1447 |
| `HIST_T_RFC`, `HIST_T_RTW`, `HIST_T_WTR` | 0 | unused with the checker off | GC:1448-1450 |
| `N_FLOP_CROSS` | not set | plane default 2 | DP:65 |
| `USE_JOHNSON` | not set | plane default 0 (Gray pointers) | DP:69 |

: Table 12.1: Parameters of `u_dfi_plane`

`BL_SHIFT` is `$clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH)` = `$clog2(64 / 32)`
= 1 (GC:156-157): one DFI phase carries 64 bits over the 32-bit DQ bus, two
device beats. A BL8 burst is therefore 4 DFI phases, one DFI word.

The widths that follow:

| Derived value | Expression | Evaluated | Source |
|---|---|---|---|
| `DFI_DATA_WIDTH` | `DRAM_BEAT_WIDTH * DFI_RATE` | 256 | DP:76, GC:175 |
| `DFI_STRB_WIDTH` | `DFI_DATA_WIDTH / 8` | 32 | DP:77 |
| `DFI_EN_WIDTH`, `DFI_VALID_WIDTH` | `DFI_RATE` | 4 | DP:78-79 |
| `DFI_ADDR_BUS_W` | `ROW_WIDTH * DFI_RATE` | 60 | DP:84, GC:188 |
| `DFI_BANK_BUS_W` | `$clog2(NUM_BANKS) * DFI_RATE` | 12 | DP:85, GC:189 |
| `DFI_CTRL_BUS_W` | `1 * DFI_RATE` | 4 | DP:86, GC:190 |
| `DFI_CS_BUS_W` | `NUM_RANKS * DFI_RATE` | 4 | DP:87, GC:191 |
| `PHW` | `$clog2(DFI_RATE)` | 2 | DP:90, GC:183 |
| `CMD_DW` | op 5 + rank 1 + bank 3 + row 15 + col 10 + ap 1, plus the lane's phase 2 + act 1 + pre 1 + bank 3 + row 15 | 35 + 22 = 57 | DP:123-124, GC:395-396, `common-ip/rtl/includes/mc_common_pkg.sv:76-78` |
| `WD_DW` | `1 + DFI_STRB_WIDTH + DFI_DATA_WIDTH` | 289 | DP:125 |
| `RD_DW` | `1 + 2 + DFI_DATA_WIDTH` | 259 | DP:126 |

: Table 12.2: Derived widths at gabbro's geometry

## Hierarchy

| Instance path | Module | File | Built in gabbro |
|---|---|---|---|
| `u_dfi_plane` | `mc_dfi_3p1_plane` | DP | Yes, always (GC:1425) |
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
| `gabbro_core.g_odt_sync.u_odt_sync` | `cdc_synchronizer` (3 flops, 1 bit) | `rtl/cdc/cdc_synchronizer.sv` | Only when `DFI_CDC_EN` = 1 (GC:1518-1524); one flop `r_odt_on` on the rig (GC:1525-1532) |
| `gabbro_core` write-data offset line | `r_wrdata_dly`, `r_wrmask_dly` (3 stages) | GC | Yes, always (GC:1543-1562) |

: Table 12.3: Every instance in gabbro's DFI plane and the core's DFI-side stages

The write-leveling synchronizers have no `DFI_CDC_EN` branch: they are built
on the same-clock rig too (DP:460-505).

### `u_cdc`, the crossing

`mc_dfi_cdc` is the only command and data crossing between `aclk` and
`dfi_clk`. In the default form (`g_async`) it holds six asynchronous FIFOs:
commands, write data, the write-burst-staged token, read data, and one token
each for init start and init complete (DC:131-310). The staged token for a
write burst is pushed one controller cycle after the burst's last data word,
so the token can never lead its data through two independent synchronizers
(DC:105-113, DC:185-192); the token FIFO is twice the write-data depth
(DC:213-216).

In the same-clock form (`g_sync`, the rig) the four data FIFOs are
synchronous at the same depths, clocked by `ctl_clk`; the token FIFO is the
write-data depth, pushed in the same cycle as the last word; and the init
levels are plain sticky flops (DC:312-405). With `CMD_FALLTHRU` 1 a command
that finds the command FIFO empty is offered to the command path in its own
cycle and, if taken, is never written (DC:339-344). `CMD_FALLTHRU` acts only
in this form; the asynchronous form does not read it.

The asynchronous form counts the cycles the command FIFO's write side
stalls (`r_cmd_stall_cnt`, DC:158-176). The counter is plain RTL, not under a
simulation guard; only its end-of-run print is (DC:173-176). A non-zero
count means a sizing defect (DC:149-157).

### `u_cmd`, the command path

`mc_dfi_3p1_cmd_path` runs on `dfi_clk`. It unpacks the command word
(CP:185-202), decides whether the command may be accepted, and drives the
formatters.

It enforces no JEDEC timing. The only holds are structural (CP:229-241): a
read waits for a free slot in the read aligner (`rd_op_ready_i`), and a write
waits for its burst's staged token (`wr_op_ready_i`). Every spacing comes
from the scheduler. This is why the core clamps tCCD to at least
`BURST_WORDS` before the scheduler sees it (GC:423-426): the command path
does not pace columns.

On accept it pops the command FIFO, pops the staged token with a write
(CP:519-524), and one cycle later pulses `wr_fire_o` or `rd_fire_o`
(CP:582-592). The one-cycle register lines the fire strobes up with the
formatter's registered outputs.

A simulation-only counter records the cycles a write sat at the head of the
command FIFO without its data staged (`r_wr_held_cnt`, CP:555-575). The
design intent is that it stays 0 (CP:173-178).

### `u_cmd.g_sub[0].u_fmt` and `u_cmd.g_row2.u_fmt_row2`, the formatters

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
| any other | high | high | high | high | 0 | 0 | CF:248-251 |

: Table 12.4: DDR3 command encoding in `mc_xddr3_dfi_cmd_formatter`

Chip select is low for the addressed rank only (CF:118-126, CF:140). The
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

With the crossing on, a `sync_pulse` carries the aligner's lost-beat pulse
from `dfi_clk` to `ctl_clk` (DP:426-434). On the rig it is a wire
(DP:435-437). The pulse leaves the plane as `rd_beat_lost_o` and feeds the
Ocelus plane's `ev_rd_beat_lost_i` (GC:1466, GC:1690).

### The write-leveling crossing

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

: Table 12.5: The write-leveling crossing

The `ctl_clk` side is the training plane (GC:1494-1498, chapter 11). The rig
leaves all five pins unconnected or tied inactive (CM:788-792).

## FIFO depths and the `DFI_CDC_EN` choice

gabbro derives each FIFO depth from `DFI_CDC_EN` with the same expressions as
granite (GC:1405-1413):

- **Read return.** `DFI_RD_FIFO_DEPTH` (4) when the crossing is off and the
  parameter is above 0; otherwise `RD_RET_DEPTH x BURST_WORDS` = 32 x 1 = 32
  (GC:1407-1408).
- **Write data.** The need is `CMD_DELAY_EFF + 1 + BURST_WORDS`. With
  `CMD_DELAY` 0, `CMD_DELAY_EFF` is `5 + 2 x BURST_WORDS` = 7 (GC:399,
  GC:72), so the need is 7 + 1 + 1 = 9. The given depth 16 covers it, so the
  depth is 16 in both forms (GC:1409-1411).
- **Command.** `DFI_CMD_FIFO_DEPTH` (4) when the crossing is off; 32 with the
  crossing on, since 4 is below 32 (GC:1412-1413).

| Build | `DFI_CDC_EN` | Read FIFO | Write-data FIFO | Staged-token FIFO | Command FIFO | Source |
|---|---|---|---|---|---|---|
| `gabbro_core` / `gabbro_top_geared` defaults | 1 | 32 | 16 (need 9) | 32 | 32 | GC:93, GC:130-134, GT:74, GT:97-99, DC:215 |
| Genesys2 rig | 0 | 4 | 16 | 16 | 4 | CM:681, CM:691-692, DC:368 |

: Table 12.6: DFI FIFO depths per build

The rig ties `dfi_clk` and `dfi_rstn` to the controller clock and reset
(CM:691-692), which is what makes the same-clock form legal (DC:54-56).

The core does not justify the three same-clock depths in its own text; it
points at granite's core for the measurements behind them (GC:1405-1406).
See the open questions.

## Command word and phase placement

### The command word

The scheduler's command reaches the plane as one word (GC:497-504). With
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

: Table 12.7: The DFI command word at gabbro's geometry (GC:498-499, CP:191, CP:199)

The row phase travels with the command through the command FIFO, so the
plane needs no separate row-phase port (CP:46-47).

### Where each command lands

| Command | DFI phase | How | Source |
|---|---|---|---|
| RD, RDA | `rd_phase_i` | the formatter's own placement | CP:263, CF:374, CF:401-407 |
| WR, WRA | `wr_phase_i` | the formatter's own placement | CP:264, CF:375 |
| ACT, PRE, PREA, REF, MRS, ZQCL, ZQCS as the main command | `row_phase` | the formatter places it on phase 0; the command path rotates sub 0's registered output by `row_phase` | CP:371-381, CP:443-459 |
| the row lane's ACT or PRE | `row_phase` | `u_fmt_row2` places it on phase 0; its output is always rotated by `row_phase` | CP:379, CP:461-474 |

: Table 12.8: Phase placement of every command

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
register set (GC:505-509, CP:61-63).

The command path does not check this. `gabbro_core` does, in the enable it
gives the scheduler (GC:510-513):

`w_dual_en = DUAL_ISSUE && dual_issue_en_i && (row_phase_i != rd_phase_i) && (row_phase_i != wr_phase_i) && (w_n_subcmd == 1)`

`dual_issue_en_i` is `SCHED_POLICY.dual_issue` (GT:785). The last term keeps
the lane off when more than one column command is packed into a DFI word,
since a packed sub-command could land on the row phase. `w_n_subcmd` is the
run-time count derived from `DFI_PHASE.bl` and the gear (GC:433-442): with
`bl` 8 and gear 2 it is 1, because the active rate 4 is not above
`bl >> BL_SHIFT` = 4.

When `w_dual_en` is 0 the scheduler's row lane is disabled (GC:1182), so the
lane formatter stays idle. The row phase still applies to every
non-column main command.

The scheduler, not this plane, keeps the lane off the main command's bank
and applies tRRD, tFAW, tRFC and tZQCS to it (CP:63-65; chapter 8).

On the rig the host programs `rd_phase` 2 and `wr_phase` 3 (HD:32), which
leaves `row_phase` 0 or 1 legal for the lane (GP:105-107).

### Gear

`gear_i` selects how many of the `DFI_RATE` phases are active:
`1 << gear_i` (DP:239-247). The top drives it with the build constant
`log2(DFI_RATE)` = 2 (GT:124-126, GT:790), so all four phases are active and
the enable masks are all ones (DP:249-252). `DFI_PHASE.gear_ratio` is a
read-only constant 2 in the register file (RDL:220); it does not drive the
core.

## Write data: `t_phy_wrlat` and the write-data offset stage

A write's data is staged ahead of its command. The store hands each burst to
the plane's write-data FIFO when the scheduler commits the write (chapter 7),
and the scheduler releases the command `CMD_DELAY_EFF` cycles later
(chapter 8). The command path accepts the WR only when the burst's token is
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

DFI 3.1 allows the data to trail its enable by `tphy_wrdata`. The serializer
drives both in the same cycle, so `gabbro_core` adds a delay line behind the
plane, on `dfi_clk` (GC:1535-1562):

- three stages of `dfi_wrdata` and `dfi_wrdata_mask`, with no reset
  (GC:1543-1553);
- `t_phy_wrdata_i` selects the tap: 0 is the plane's output unregistered,
  1 to 3 are the first to third stage (GC:1554-1562);
- `dfi_wrdata_en_o` is not delayed (GC:1486): it leaves the plane directly.

So a burst's data lands exactly `t_phy_wrdata` cycles after each of its
enable cycles. The field is quasi-static: it is an `aclk` CSR read by
`dfi_clk` logic and must not change during traffic (GC:1542).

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
5. the word crosses to `aclk` and leaves on `rd_valid_o` to the AXI4 plane's
   read return ring (GC:1460-1462, chapter 6).

`t_rddata_en` values above 32 never open the window: the delay line is 31
cycles plus `EN_CYC` deep (RA:119-120, RA:129-132).

`RD_EN_CYC` is set explicitly. The plane's default would be `BL_WORDS`, which
the plane itself calls wrong when a DFI phase carries more than one device
beat (DP:108-116). gabbro computes it from the burst length in DFI phases:
`(BL_PUMICE + DFI_RATE - 1) / DFI_RATE` = 1 (GC:164-173). Two cycles would
mint a second capture credit per read, and the next read's word would be
taken a cycle early (GC:168-172). The top repeats the same derivation for
its tRTW floor (GT:239-246).

`rd_ret_busy_o` is high while any read is outstanding in the aligner
(RA:183). It is a `dfi_clk` level; the scheduler plane synchronizes it
through two flops before use (GC:1465, GC:1303, SP:1061-1070). The core's
restart-quiesce logic does not use it and counts reads to their return on
`aclk` instead (GC:1013-1017).

The top keeps tRTW at or above `t_rddata_en + RD_EN_CYC - t_phy_wrlat`,
clamped to 0 and 255, so a read's data has left the DQ bus before a write's
arrives (GT:614-634).

## The init handshake

The init sequencer's `dfi_init_start` level enters the plane as
`init_start_i`, and the PHY's `dfi_init_complete` returns as
`init_complete_o` (GC:1463-1464, GC:1491-1492). Across the crossing each
level travels as a one-bit token pushed on its rising edge and sets a sticky
flop on the far side (DC:250-310); in the same-clock form each is a sticky
flop directly (DC:397-405). Both are sticky until reset: once set, neither
falls again.

The rig's PHY has no init handshake. The harness ties `dfi_init_complete_i`
high and leaves `dfi_init_start_o` open (CH:592-594), so the init sequencer
starts at reset release.

## ODT

The plane's `dfi_odt_o` is the formatters' ODT, which is 0 for every command
(CF:136, CP:499). `gabbro_core` takes it as `w_plane_dfi_odt` and ORs a
static level over it (GC:1419-1421, GC:1484, GC:1533):

- the source is `odt_static_i & init_done_o` (GC:1517): ODT is low through
  power-up and the init MRS chain, high from `init_done`, and low again from
  the cycle a run-time restart drops `init_done`;
- with the crossing on, the level is synchronized into `dfi_clk` by a 3-flop
  `cdc_synchronizer` (GC:1518-1524); on a same-clock build it is one
  `dfi_clk` flop (GC:1525-1532);
- the result drives every rank and every phase:
  `dfi_odt_o = w_plane_dfi_odt | {DFI_CS_BUS_W{w_odt_on}}` (GC:1533).

`odt_static_i` is `PHY_TIMING.odt_static`, reset 1 (RDL:262, GT:789). Static
ODT is what makes the DRAM's MR1 RTT_nom and MR2 RTT_WR settings act
(GC:271-274). gabbro has no per-command (dynamic) ODT: the OR is there so
that a later one could take control (GC:1514-1515).

## CKE, RESET# and the data-phase chip selects

These DFI pins are driven by `gabbro_core`, outside the plane:

| Pin | Driver | Clock | Source |
|---|---|---|---|
| `dfi_cke_o` | the init sequencer's `cke_o`, replicated to every rank and phase | `aclk` level | GC:527, GC:1033 |
| `dfi_reset_n_o` | the init sequencer's `dram_reset_n_o` | `aclk` level | GC:1032 |
| `dfi_wrdata_cs_n_o` | constant 0 (rank 0 selected) | none | GC:1415-1416 |
| `dfi_rddata_cs_n_o` | constant 0 (rank 0 selected) | none | GC:1415-1417 |

: Table 12.9: DFI pins driven outside the plane

CKE and RESET# are not synchronized into `dfi_clk`. They move only during
init, and a split-clock integration must treat them as quasi-static levels
(GC:40-44). On the rig the two clocks are one net.

## Interfaces

| Group | Signals | Domain | Neighbour | Source |
|---|---|---|---|---|
| Clocks | `ctl_clk` = `aclk`, `ctl_rstn` = `aresetn`; `dfi_clk`, `dfi_rstn` | both | core; the top synchronizes each reset (GT:320-344) | GC:1452-1453, GC:1467-1468 |
| Command in | `cmd_valid_i`, `cmd_ready_o`, `cmd_data_i` [56:0] | ctl | scheduler plane command stream | GC:1454-1456 |
| Write data in | `wd_valid_i`, `wd_ready_o`, `wd_data_i` = `{last, strb, data}` [288:0] | ctl | store write-data drain | GC:1457-1459 |
| Read data out | `rd_valid_o`, `rd_ready_i`, `rd_data_o` = `{last, resp, data}` [258:0] | ctl | AXI4 plane read return ring | GC:1460-1462 |
| Init | `init_start_i`, `init_complete_o` | ctl | init sequencer | GC:1463-1464 |
| Read busy | `rd_ret_busy_o` | dfi (synchronized in the scheduler plane) | scheduler plane | GC:1465 |
| Lost beat | `rd_beat_lost_o` | ctl | Ocelus plane | GC:1466 |
| Configuration | `memtype_i` (constant DDR3), `rd_phase_i`, `wr_phase_i`, `t_phy_wrlat_i`, `t_rddata_en_i`, `gear_i`, `n_subcmd_i`, `sub_col_stride_i`, `sub_phase_stride_i` | static | top CSRs, core | GC:1469-1477 |
| Write leveling, controller side | `wl_req_cs_n_i`, `wl_wrlvl_cs_n_i`, `wl_strobe_i`, `wl_ack_cs_n_o`, `wl_prime_dq_o` | ctl | training plane | GC:1494-1498 |

: Table 12.10: DFI plane interfaces toward the controller

The plane has no `row_phase` port: the row phase is in the command word.

| DFI signal | Direction | Width at gabbro's geometry | Driven by | Source |
|---|---|---|---|---|
| `dfi_address_o` | out | 60 (15 per phase) | plane | GC:359, GC:1478 |
| `dfi_bank_o` | out | 12 (3 per phase) | plane | GC:360, GC:1479 |
| `dfi_cas_n_o`, `dfi_ras_n_o`, `dfi_we_n_o` | out | 4 each | plane | GC:361-363, GC:1480-1482 |
| `dfi_cs_n_o` | out | 4 | plane | GC:364, GC:1483 |
| `dfi_odt_o` | out | 4 | plane (0) ORed with the core's static ODT | GC:365, GC:1533 |
| `dfi_cke_o` | out | 4 | init sequencer | GC:367, GC:527 |
| `dfi_reset_n_o` | out | 1 | init sequencer | GC:368, GC:1032 |
| `dfi_wrdata_o` | out | 256 | plane, through the core's offset stage | GC:369, GC:1554-1562 |
| `dfi_wrdata_en_o` | out | 4 | plane | GC:370, GC:1486 |
| `dfi_wrdata_mask_o` | out | 32 | plane, through the core's offset stage | GC:371, GC:1554-1562 |
| `dfi_rddata_en_o` | out | 4 | plane | GC:372, GC:1488 |
| `dfi_wrdata_cs_n_o`, `dfi_rddata_cs_n_o` | out | 4 each | constant 0 | GC:374-375, GC:1416-1417 |
| `dfi_rddata_i` | in | 256 | PHY | GC:376, GC:1489 |
| `dfi_rddata_valid_i` | in | 4 | PHY | GC:377, GC:1490 |
| `dfi_init_start_o` | out | 1 | plane | GC:378, GC:1491 |
| `dfi_init_complete_i` | in | 1 | PHY | GC:379, GC:1492 |
| `dfi_phylvl_req_cs_n_o` | out | 1 | plane (leveling crossing) | GC:381, GC:1499 |
| `dfi_phylvl_ack_cs_n_i` | in | 1 | PHY | GC:382, GC:1500 |
| `dfi_phy_wrlvl_cs_n_o` | out | 1 | plane (leveling crossing) | GC:383, GC:1501 |
| `dfi_wrlvl_strobe_o` | out | 1 | plane (leveling crossing) | GC:384, GC:1502 |
| `dfi_prime_dq_i` | in | 1 | PHY | GC:385, GC:1503 |

: Table 12.11: DFI 3.1 pin list of `gabbro_core`

`gabbro_core` has no `dfi_ctrlupd`, `dfi_phyupd`, `dfi_dram_clk_disable` or
`dfi_lp_ctrl` ports.

## CSR fields that drive the plane

| Register | Offset | Field | Bits | Reset | Drives | Source |
|---|---|---|---|---|---|---|
| `DFI_PHASE` | 0x060 | `rd_phase` | 1:0 | 0 | `rd_phase_i`, clamped to the build's last phase | RDL:216, GT:645-648, GT:782 |
| `DFI_PHASE` | 0x060 | `wr_phase` | 5:4 | 0 | `wr_phase_i`, clamped | RDL:218, GT:646-649, GT:783 |
| `DFI_PHASE` | 0x060 | `gear_ratio` | 8:7 | 2, read-only constant | nothing: `gear_i` is the build's `log2(DFI_RATE)` | RDL:220, GT:126, GT:790 |
| `DFI_PHASE` | 0x060 | `bl` | 12:9 | 8 | `bl_i`: the run-time sub-command count and strides | RDL:221, GT:791, GC:433-442 |
| `DFI_PHASE` | 0x060 | `row_phase` | 14:13 | 0 | `row_phase_i`, clamped; packed into the command word | RDL:229, GT:647-650, GT:784, GC:498 |
| `PHY_TIMING` | 0x064 | `t_phy_wrlat` | 7:0 | 1 | `t_phy_wrlat_i`; also the top's tRTW floor | RDL:255, GT:786, GT:623-629 |
| `PHY_TIMING` | 0x064 | `t_rddata_en` | 15:8 | 6 | `t_rddata_en_i`; also the top's tRTW floor | RDL:256, GT:787, GT:623 |
| `PHY_TIMING` | 0x064 | `memtype` | 16 | 0, read-only constant | nothing: the core's memtype is the constant `MEMTYPE_DDR3` | RDL:257, GC:389 |
| `PHY_TIMING` | 0x064 | `t_phy_wrdata` | 25:24 | 0 | `t_phy_wrdata_i`: the write-data offset tap | RDL:260, GT:788, GC:1554-1562 |
| `PHY_TIMING` | 0x064 | `odt_static` | 28 | 1 | `odt_static_i`: static ODT after init | RDL:262, GT:789, GC:1517 |
| `SCHED_POLICY` | 0x068 | `dual_issue` | 12 | 0 | `dual_issue_en_i`: the row lane, under the phase rule above | RDL:511, GT:785, GC:510-513 |
| `WRLVL_*`, `MR1` bit 7 | | | | | the leveling pins, through the training plane | chapter 11 |

: Table 12.12: CSR fields of the DFI plane and the core's DFI-side stages

The phase fields are 2 bits. A build at another `DFI_RATE` takes a value
past its last phase clamped to the last phase, never wrapped (GT:635-650).

The register file states that the reset values of `rd_phase`, `wr_phase`,
`t_phy_wrlat` and `t_rddata_en` are placeholders, not values derived for the
Genesys2 PHY (RDL:207-210, RDL:237-241). On the rig the host programs them
before traffic: `rd_phase` 2, `wr_phase` 3, `t_rddata_en` 0, `t_phy_wrlat`
equal to the rig's command delay, `t_phy_wrdata` 1, `odt_static` 1
(HD:32, HD:136-145).

## Measured

This book cites no measurement of the plane taken on gabbro. The alignment
values above are the host's derivation for the Genesys2 PHY (HD:32-57),
recorded in the closed gabbro TASK-001
(`vault/tracking/projects/components/mem-ctrl-ip/perf-efficient-ip/gabbro-ddr3-lpddr3/task/closed/TASK-001.md`),
not a characterization of the plane. Area, timing and the board results of
the controller as a whole are in chapter 17.

## Open questions and stale comments

Open questions and suspected defects:

1. **The same-clock read FIFO is 4 deep against 32 outstanding reads.** The
   plane and the aligner both state the sizing contract: the read FIFO must
   cover every read that can be in flight, `RD_RET_DEPTH x BL_WORDS`, because
   `dfi_rddata_valid` cannot be refused (DP:56-63, RA:266-272). With the
   crossing off gabbro builds it 4 deep (GC:1407-1408) with
   `RD_MAX_OUTSTANDING` 32 (GC:1440). The same-clock FIFO drains into the
   read return ring every cycle the ring is ready, and the core's comment
   points at granite's core for the measurements behind the depth
   (GC:1405-1406); nothing in gabbro's own files shows the bound that makes 4
   sufficient. The detector for a lost beat, `rd_beat_lost_o`, goes only to
   the Ocelus plane (GC:1690), which the rig does not build (`HAS_MON` 0,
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
   quasi-static (GC:40-44). The static ODT stage beside them is
   synchronized (GC:1518-1524). Should CKE and RESET# be, for a
   `DFI_CDC_EN` 1 build?
5. **Quasi-static CSR inputs into `dfi_clk` logic.** `rd_phase_i`,
   `wr_phase_i`, `t_phy_wrlat_i`, `t_rddata_en_i`, `t_phy_wrdata_i` and the
   run-time sub-command values are `aclk` CSR values read by `dfi_clk`
   logic with no synchronizer (GC:1470-1477, GC:1555). They are safe only if
   changed while the controller is idle. `row_phase_i` does not have this
   exposure: it crosses inside the command word.
6. **`w_sub_phase_stride` truncates.** The core computes
   `PHW'(w_bl_pumice)` (GC:441). With `bl` 8, `w_bl_pumice` is 4 and `PHW`
   is 2 bits, so the value is 0. It is read only for sub-commands 1 and up
   (CP:298-299), and gabbro builds one (`N_SUBCMD` 1), so nothing reads it
   today.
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
  core's and the scheduler plane's (chapter 8).
- DP:8-9 says the plane holds "async gaxi FIFOs only". With `DFI_CDC_EN` 0
  the FIFOs are synchronous (DC:312-405), and the write-leveling crossing
  uses flop-chain and pulse synchronizers (DP:460-505).
- DP:27, CP:68, DC:25, WS:24 and RA:33 point at a micro-architecture
  document named for another controller; the gabbro description is this
  chapter and the common MAS chapter 8.
- DC:8 says "the DFI 2.1 plane". The same block is the DFI 3.1 plane's
  crossing (DP:268).
- DC:31-33 gives the payload orders as `{data, strb, last}` and
  `{data, resp, last}`; the plane packs `{last, strb, data}` and
  `{last, resp, data}` (DP:125-126, DP:258, DP:263).
- GC:1541-1542 says tap 0 is "the DFI 2.1 contract, every existing gabbro
  cell". The rig's host programs tap 1 (HD:119, HD:144).
- CM:48-50 says the CSR reset values "ARE the Genesys2 board point". The
  register file calls the `DFI_PHASE` and `PHY_TIMING` resets placeholders
  (RDL:207-210, RDL:237-241), and the host reprograms them (HD:136-145).
