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

# The Training Plane, `u_train_plane` (`mc_training_plane`)

This chapter covers `u_train_plane`, the one `mc_training_plane` that
`granite_core` instantiates. It holds the two LPDDR2 maintenance clients, ZQ
calibration and DQ calibration, and passes their commands to the scheduler's
maintenance channel. It lists what granite builds of the plane, every child,
the interfaces and the CSR fields. How the shared plane works inside is in the
common MAS
([common MAS chapter 5, the training plane](../../../common-ip/docs/common_mas/ch05_training_plane/01_mc_training_plane.md)).

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`, read at commit acdf31cdd with the memory-controllers MC-058 change set applied (the documented tree, [Document information](../ch00_front_matter/00_document_info.md)). For
`granite_core.sv`, `granite_top_geared.sv` and `mc_cmd_arb_bank.sv` the line
numbers are those of the committed file. Paths that start `rtl/` or
`projects/` are repository-root paths.

Short path names used in this chapter:

- GC = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv`
- GT = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv`
- RDL = `perf-efficient-ip/granite-ddr2-lpddr2/regs/granite_csr.rdl`
- TP = `common-ip/rtl/macro/mc_training_plane.sv`
- TS = `common-ip/rtl/macro/mc_training_shell.sv`
- ZQ = `common-ip/rtl/fub/mc_lpddr2_zq_ctrl.sv`
- DQ = `common-ip/rtl/fub/mc_lpddr2_dq_cal.sv`
- AB = `common-ip/rtl/fub/mc_cmd_arb_bank.sv`
- RA = `common-ip/rtl/fub/mc_dfi_rd_aligner.sv`
- CT = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv`

## Purpose in granite

The training plane does the LPDDR2 work that has to run after init:

- periodic ZQ short calibration, sent as MRW to MR10 (ZQ:31, ZQ:67-68, ZQ:193);
- a one-shot DQ calibration that reads MR32 and MR40 with two MRR commands and
  captures what the device returns (DQ:31-32, DQ:231-254).

Neither client drives the DRAM itself. Each raises a request on a slot of a
small maintenance shell. The shell sends one request at a time to the
scheduler's maintenance port, and the scheduler issues it (GC:1238-1246).

The plane does nothing on DDR2. Both clients run only when `memtype_i` is
LPDDR2 and `init_done_i` is high (ZQ:92, DQ:102). On a DDR2-only build
(`HAS_LPDDR2` 0) both clients are not built at all (Section 10.3).

## Instance and parameters

The instance is `granite_core.u_train_plane` (GC:1268-1311). The module file
is TP.

| Parameter | Value in granite | Source |
|---|---|---|
| `NUM_SLOTS` | 2 | GC:1269 |
| `BKW` | `BKW` = `$clog2(NUM_BANKS)` = 3 | GC:1270, GC:166 |
| `ROW_WIDTH` | `ROW_WIDTH` (14 core default, 13 on the Nexys A7 rig) | GC:1271, GC:33, CT:29 |
| `EXTRA_WIDTH` | 1 (the MRR flag) | GC:1272 |
| `CAL_DATA_WIDTH` | `DFI_DATA_WIDTH` = `DRAM_BEAT_WIDTH * DFI_RATE` | GC:1273, GC:159 |
| `HAS_LP_ZQ` | `HAS_LPDDR2` | GC:1274 |
| `HAS_LP_DQ_CAL` | `HAS_LPDDR2` | GC:1275 |

: Table 10.1: Parameters of `u_train_plane`

`HAS_LPDDR2` is 1 in `granite_core` and `granite_top_geared` (GC:87, GT:46).
The Nexys A7 rig sets it to 0 (CT:536). So the shipped board bitstreams
contain no ZQ or DQ-calibration logic. The DV build that exercises the plane
is `perf-efficient-ip/granite-ddr2-lpddr2/dv/tests/top/test_granite_lpddr2_dq_cal.py`,
run at the `granite_top_geared` defaults with memtype LPDDR2 (lines 10-11 of
that file).

With the rig's `DRAM_BEAT_WIDTH` 32 and `DFI_RATE` 2, `CAL_DATA_WIDTH` is 64
(CT:219-228). It is 128 at the core defaults (GC:35-36).

## Hierarchy

| Instance path | Module | File | Built in granite |
|---|---|---|---|
| `u_train_plane` | `mc_training_plane` | TP | Yes, always (GC:1268) |
| `u_train_plane.g_zq.u_zq` | `mc_lpddr2_zq_ctrl` | ZQ | Only when `HAS_LPDDR2` = 1 (TP:121-143) |
| `u_train_plane.g_no_zq` | tie-offs | TP | When `HAS_LPDDR2` = 0 (TP:144-154) |
| `u_train_plane.g_dq_cal.u_lp_cal` | `mc_lpddr2_dq_cal` | DQ | Only when `HAS_LPDDR2` = 1 (TP:158-189) |
| `u_train_plane.g_no_dq_cal` | tie-offs | TP | When `HAS_LPDDR2` = 0 (TP:190-204) |
| `u_train_plane.u_shell` | `mc_training_shell` | TS | Yes, always (TP:290-319) |
| `u_train_plane.u_shell.u_expect_sync` | `sync_pulse` (3 stages) | `rtl/cdc/sync_pulse.sv` | Yes, always (TS:90-97) |
| `u_train_plane.u_shell.u_data_sync` | `cdc_synchronizer` (3 flops, `CAL_DATA_WIDTH` bits) | `rtl/cdc/cdc_synchronizer.sv` | Yes, always (TS:99-104) |
| `u_train_plane.u_shell.u_valid_sync` | `sync_pulse` (3 stages) | `rtl/cdc/sync_pulse.sv` | Yes, always (TS:106-113) |

: Table 10.2: Every instance in granite's training plane

The plane's own logic, outside the children, is the slot-ownership register
(TP:229-252) and the slot map (TP:258-283).

With `HAS_LPDDR2` 0 the shell is still built, but every slot request is 0, so
`trn_cmd_req_o` stays 0 and the synchronizers have constant inputs (TS:74;
TP:144-154, TP:190-204). Synthesis removes almost all of it.

### `g_zq.u_zq`, the ZQ controller

This block counts down `CAL_ZQ_INTERVAL` cycles and then asks for a ZQ short
calibration (ZQ:111-127). It runs only when `CAL_CTRL.zq_en` is 1, init is
done, the memory is LPDDR2 and the interval is not 0 (ZQ:92). With the CSR
resets (`zq_en` 0, interval 0) it never runs.

The request is an MRW to MR10 with OP `0x56` (ZQCS) or `0xAB` (ZQCL)
(ZQ:67-68, ZQ:193). After the grant it holds `cal_busy_o` (granite's
`zq_busy_o`) for `t_zqcs` or `t_zqcl` cycles (ZQ:128-147, ZQ:187). With
`zq_defer_en` 1 and demand pending, the request waits in `ZQ_DEFER`. A
deferral that ends after any wait, or that reaches `zq_overdue_max`, asks for
ZQCL instead of ZQCS (ZQ:148-168). `obs_overdue_o` and `obs_zqcs_total_o`
report on it (ZQ:186-191). The `zq_is_zqcl_o` output is left open (TP:139).

`demand_i` is `|w_wr_sch_v || |w_rd_sch_v`, any store slot ready to schedule
(GC:1281).

### `g_dq_cal.u_lp_cal`, the DQ calibration

This block runs once per `CAL_CTRL.cal_start` pulse (DQ:132-140). It requests
an MRR of MR32, arms the DFI plane's capture with a one-cycle `cal_expect`,
waits for the captured word, waits `t_mrr` cycles, then does the same for
MR40 (DQ:141-205). The two captured words go to `CAL_MRR32_DATA` and
`CAL_MRR40_DATA` (GT:448-449). `cal_done` and `cal_err` are sticky until the
next `cal_start` (DQ:132-136). `cal_abort` returns the FSM to idle but does
not clear them (DQ:123-127).

Each data wait has a timeout of `t_readout` cycles, counted from the cycle
after the grant (DQ:141-146, DQ:153-166). `CAL_TRAIN_TIMING.t_readout` resets
to 0 (RDL:543), and with 0 the first wait cycle already sees the timeout
expired. Unless the data arrives in that same cycle, which it cannot (the MRR
has not reached the DRAM yet), calibration ends at once with `cal_err` = 1.
Software must program `t_readout` before writing `cal_start`.

A second request waits while the previous MRR is in flight: `MRR_FLIGHT` is
96 cycles from the grant, or until the data arrives (DQ:213-222, DQ:237,
DQ:245). `cal_quiet_o` covers both the busy FSM and that flight window
(DQ:257).

The command is `OP_MRS` with `cmd_mrr_o` = 1 and the row `{4'd0, MA, 8'd0}`
(DQ:103-105, DQ:226-229). MA 32 and 40 need row bit 13, so DQ calibration also
needs `ROW_WIDTH` of 14 or more.

### The slot-ownership register

Only one client may own the shell at a time (TP:205-252; memory-controllers
BUG-015). A free shell is taken by ZQ if ZQ requests and DQ calibration is
quiet, else by DQ calibration if it requests and ZQ is not busy (TP:247-249).
Ownership is released on the owner's grant or when it drops its request, and
the next owner is chosen a cycle later (TP:236-246). Only the owner's request
reaches the shell (TP:232-233).

### The slot map

With `NUM_SLOTS` 2, ZQ is slot 0 and DQ calibration slot 1 (TP:259-268). The
extra bit is 0 for slot 0 and 1 for slot 1, so the extra bit that reaches the
scheduler is the MRR flag (TP:264-266, TP:321). Slot 1's op is always
`OP_MRS` (TP:261).

### `u_shell`, the training shell

The shell picks the lowest requesting slot, fixed priority (TS:64-72), drives
one request to the scheduler (TS:74-78) and returns the grant to the chosen
slot (TS:80-85). It also carries the calibration sideband between `mc_clk` and
`dfi_clk`:

- `u_expect_sync` carries the `cal_expect` pulse from `mc_clk` to `dfi_clk`
  (TS:90-97);
- `u_data_sync` carries the captured word back as a 3-flop multi-bit
  synchronizer (TS:99-104);
- `u_valid_sync` carries the capture strobe back to `mc_clk` (TS:106-113).

The shell has no `DFI_CDC_EN` parameter. It uses the synchronizers in every
build, including the same-clock builds where `dfi_clk` is the `mc_clk` net.
That only adds latency.

The data bus crosses through plain flops. That is safe only because the
aligner holds the captured word until the next arm (RA:226-243), and the valid
pulse reaches `mc_clk` after the data has settled.

## How the commands reach the scheduler

The shell's output is the scheduler plane's maintenance channel:

| Training plane | Scheduler plane port | Meaning | Source |
|---|---|---|---|
| `trn_cmd_req_o` -> `w_trn_req` | `maint_req_i` | a client wants the bus | GC:1292, GC:1238 |
| `trn_cmd_grant_i` <- `w_trn_grant` | `maint_grant_o` | the command fired | GC:1293, GC:1239 |
| `trn_cmd_op_o` | `maint_op_i` | `OP_MRS` (MRW or MRR) | GC:1294, GC:1240 |
| `trn_cmd_bank_o` | `maint_bank_i` | 0 | GC:1295, GC:1241 |
| `trn_cmd_row_o` | `maint_row_i` | `{MA, OP}` | GC:1296, GC:1242 |
| - | `maint_col_i` | tied `'0` | GC:1243 |
| `trn_cmd_mrr_o` -> `w_trn_mrr` | `maint_extra_i` | 1 = MRR | GC:1297, GC:1244 |
| `cal_busy_o` -> `w_cal_busy` | `maint_busy_i` | a client is active | GC:1303, GC:1245 |
| `zq_busy_o` | `maint_hold_i` | ZQ hold after the grant | GC:1308, GC:1246 |

: Table 10.3: Training plane to scheduler maintenance channel

In `mc_cmd_arb_bank` a maintenance request claims the bus the way an all-bank
refresh does:

- the request blocks demand to every bank (AB:810-814);
- if any bank is open, the override first closes it with a PRE
  (AB:1804-1809);
- once no bank is open and the bus is safe, the maintenance command itself
  becomes the override (AB:1810-1816).

Refresh outranks maintenance (AB:1778-1800). `maint_grant_o` pulses when the
maintenance command fires (AB:2276-2279). After the grant the bus stays quiet
while `maint_hold_i` is high, plus two cycles (AB:816-826). `maint_busy_i`
also blocks demand while a client is active (AB:951, AB:969, AB:2002).

The scheduler's own ZQ request is not used: granite builds the scheduler with
`HAS_ZQ` 0 and ties `zq_req_i` and `t_zqcs_i` to 0 (GC:1072, GC:1260-1262).
All ZQ in granite comes through the maintenance channel.

## The calibration sideband to the DFI plane

| Signal | Direction | Domain | Connects to | Source |
|---|---|---|---|---|
| `cal_expect_o` -> `w_cal_expect` | training to DFI | `dfi_clk` (after `u_expect_sync`) | DFI plane `cal_expect_i`, read aligner arm | GC:1300, GC:1411 |
| `cal_data_i` <- `w_cal_data` | DFI to training | `dfi_clk`, synchronized in the shell | DFI plane `cal_data_o` | GC:1301, GC:1412 |
| `cal_valid_i` <- `w_cal_valid` | DFI to training | `dfi_clk`, synchronized in the shell | DFI plane `cal_valid_o` | GC:1302, GC:1413 |

: Table 10.4: Calibration sideband

The DFI plane builds the capture only when `HAS_CAL_CAPTURE` is 1, which
granite sets to `HAS_LPDDR2` (GC:1358). The aligner captures the first valid
beat inside the MRR's own enable window while no demand read is outstanding
(RA:193-249; chapter 11).

## Interfaces

| Group | Signals | Neighbour | Source |
|---|---|---|---|
| Clocks | `mc_clk` = `aclk`, `mc_rst_n`; `dfi_clk`, `dfi_rstn` | core | GC:1277-1278, GC:1298-1299 |
| Enables | `init_done_i` (from the init plane), `memtype_i`, `demand_i` | init plane, top, store | GC:1279-1281 |
| ZQ controls | `zq_en_i`, `zq_defer_en_i`, `zq_interval_i`, `t_zqcs_i`, `t_zqcl_i`, `zq_overdue_max_i` | top CSRs | GC:1282-1287 |
| DQ-cal controls | `cal_start_i`, `cal_abort_i`, `t_mrr_i`, `t_readout_i` | top CSRs | GC:1288-1291 |
| Maintenance channel | Table 10.3 | scheduler plane | GC:1292-1297 |
| Sideband | Table 10.4 | DFI plane | GC:1300-1302 |
| Status | `cal_busy_o`, `cal_done_o`, `cal_err_o`, `mrr32_data_o`, `mrr40_data_o`, `zq_busy_o`, `zq_overdue_o`, `zqcs_total_o` | core outputs, Ocelus plane | GC:1303-1310 |

: Table 10.5: Training plane interfaces

`cal_err_o` and `zq_overdue_o` also feed the Ocelus plane as the `CAL_ERR`
and `ZQ_OVERDUE` error events (GC:1533-1534; chapters 12 and 13).

## CSR fields that drive the plane

| Register | Offset | Field | Bits | Reset | Drives | Source |
|---|---|---|---|---|---|---|
| `CAL_CTRL` | 0x0A0 | `zq_en` | 0 | 0 | `zq_en_i` | RDL:519, GT:622 |
| `CAL_CTRL` | 0x0A0 | `zq_defer_en` | 1 | 0 | `zq_defer_en_i` | RDL:519, GT:623 |
| `CAL_CTRL` | 0x0A0 | `cal_start` | 4 | 0, single pulse | `cal_start_i` | RDL:519, GT:631 |
| `CAL_CTRL` | 0x0A0 | `cal_abort` | 5 | 0, single pulse | `cal_abort_i` | RDL:519, GT:632 |
| `CAL_CTRL` | 0x0A0 | `zq_overdue_max` | 28:16 | 0 | `zq_overdue_max_i` | RDL:519, GT:627 |
| `CAL_ZQ_INTERVAL` | 0x0A4 | `VAL` | 31:0 | 0 | `zq_interval_i` | RDL:527, GT:624 |
| `CAL_ZQ_TIMING` | 0x0A8 | `t_zqcs` | 15:0 | 0 | `t_zqcs_i` | RDL:536, GT:625 |
| `CAL_ZQ_TIMING` | 0x0A8 | `t_zqcl` | 31:16 | 0 | `t_zqcl_i` | RDL:536, GT:626 |
| `CAL_TRAIN_TIMING` | 0x0AC | `t_mrr` | 15:0 | 2 | `t_mrr_i` | RDL:545, GT:633 |
| `CAL_TRAIN_TIMING` | 0x0AC | `t_readout` | 31:16 | 0 | `t_readout_i` | RDL:545, GT:634 |
| `CAL_MRR32_DATA[4]` | 0x0B0 | `VAL` | 31:0 each | hw | from `mrr32_data_o` | RDL:555, GT:448 |
| `CAL_MRR40_DATA[4]` | 0x0E0 | `VAL` | 31:0 each | hw | from `mrr40_data_o` | RDL:565, GT:449 |
| `CAL_STATUS` | 0x0F0 | `zq_busy`, `cal_busy`, `cal_done`, `cal_err`, `zq_overdue` | 0-4 | hw | from the status outputs | RDL:579, GT:403-407 |
| `CAL_STATUS` | 0x0F0 | `zqcs_total` | 31:16 | hw | from `zqcs_total_o` | RDL:579, GT:408 |
| `PHY_TIMING` | 0x064 | `memtype` | 16 | 0 (DDR2) | `memtype_i` (run gate) | RDL:334, GT:476-477 |

: Table 10.6: CSR fields of the training plane

`cal_start` and `cal_abort` are single-pulse fields: a write of 1 gives one
cycle of 1 (GT:628-632). `CAL_MRR32_DATA` and `CAL_MRR40_DATA` slice the
`CAL_DATA_WIDTH`-bit captured word into 32-bit registers (GT:447-449); four
registers cover 128 bits.

## Defects, stale comments and open questions

RTL defect:

- `granite_core` declares the output `cal_busy_o` (GC:241) but never drives
  it. The training plane's `cal_busy_o` goes to the local net `w_cal_busy`
  (GC:1303), which feeds only the scheduler's `maint_busy_i` (GC:1245). The top
  connects the core's `cal_busy_o` to `CAL_STATUS.cal_busy` (GT:404, GT:637),
  so that field reads an undriven net. The likely fix is
  `assign cal_busy_o = w_cal_busy;` in GC.

Stale comment:

- DQ:127 says sticky done and error are cleared by soft reset. In granite
  `CTRL.soft_reset` is not wired (section 9.11). Only a reset or
  the next `cal_start` clears them (DQ:132-136). The `CAL_STATUS` description
  in the RDL says the same (RDL:569).

Open questions:

1. `CAL_TRAIN_TIMING.t_readout` resets to 0, which makes every
   calibration fail at once until software programs it (Section 10.3.2). Should
   the reset be a working value?
2. LPDDR2 needs `ROW_WIDTH` of at least 14 for the MR10, MR32, MR40 and MR63
   addresses (Section 10.3.2; section 9.5). Nothing checks this at
   elaboration. Should the core assert it when `HAS_LPDDR2` is 1?
