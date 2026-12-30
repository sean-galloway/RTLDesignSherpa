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

This chapter covers `u_train_plane`, the one `mc_training_plane` that each of
the two DDR2 / LPDDR2 controller cores, `granite_core` and `pumice_core`,
instantiates. It holds the two LPDDR2 maintenance clients, ZQ calibration and
DQ calibration, and passes their commands to the scheduler's maintenance
channel. It lists what the cores build of the plane, every child, the
interfaces and the CSR fields. The generic shell contract and the DDR3
clients are in
([the training shell chapter](../ch_training_plane_shell/01_training_plane_shell.md)).

## Block diagram

### Figure TR.1: The DDR2 / LPDDR2 training plane: two LPDDR2 maintenance clients, the slot-ownership register, the fixed-priority slot select, and the calibration sideband to and from the DFI plane

![The DDR2 / LPDDR2 training plane: two LPDDR2 maintenance clients, the slot-ownership register, the fixed-priority slot select, and the calibration sideband to and from the DFI plane](../assets/graphviz/training_plane.png)

**Source:** [training_plane.dot](../assets/graphviz/training_plane.dot)

The figure draws the plane with `HAS_LPDDR2` 1, the default of both cores. The
two clients at the top, the ZQ controller and the DQ calibration, are dashed
because they are built only then. **Both Nexys A7 board builds set
`HAS_LPDDR2` 0 and build neither client** (granite: CT:536; pumice: DT:348-352);
what is left on the boards is the ownership register and the shell with
constant inputs.

Read it top to bottom. The CSRs and the run gate are across the top. Each
client raises a request; the slot-ownership register (the wide registered box)
lets only one client's request through; the slot select of the shell (the
trapezium) picks the lowest requesting slot and drives the scheduler plane's
maintenance port at the bottom left, with the grant coming back on the same
edge. On the right is the calibration sideband: the DQ calibration's
`cal_expect` pulse goes down through a pulse synchronizer to the DFI plane's
read aligner, and the captured MRR word comes back up, green, through the
data and valid synchronizers.

The registered boundaries are the two clients' output flops, the ownership
register and the three synchronizers. The maintenance request that reaches
the scheduler is combinational from the owner's flopped request, through the
slot select.

## About this chapter

This chapter is shared by the granite book and the pumice book. Both cores
instantiate `mc_training_plane` with the same parameter list, and every
parameter resolves to the same value in both, on the Nexys A7 board builds and
at the core defaults, so the block is documented once (the Micro Architect,
2026-12-27). The comparison was made from the RTL; the evidence, and
everything that is specific to one core, is in
[Per controller](#per-controller). gabbro builds a different module
(`mc_xddr3_training_plane`) and has its own chapter; andesite and diorite build `mc_xddr4_training_plane` (see [the DDR4 training plane chapter](../ch_xddr4_training_plane/01_xddr4_training_plane.md)). Neither DDR4 core builds `mc_training_plane`.

The chapter has a different chapter number in each book, so its figures,
tables and sections are numbered `TR.n` in this source; each book's build
replaces `TR.` with that book's chapter number, as it does for the other
shared chapters.

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`; paths that start `rtl/` or `projects/` are
repository-root paths. Every file is read at commit ae51a748f with the fixes
of 2026-12-27 applied.

Short path names used in this chapter:

- TP = `common-ip/rtl/macro/mc_training_plane.sv`
- TS = `common-ip/rtl/macro/mc_training_shell.sv`
- ZQ = `common-ip/rtl/fub/mc_lpddr2_zq_ctrl.sv`
- DQ = `common-ip/rtl/fub/mc_lpddr2_dq_cal.sv`
- AB = `common-ip/rtl/fub/mc_cmd_arb_bank.sv`
- RA = `common-ip/rtl/fub/mc_dfi_rd_aligner.sv`
- GC = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv`
- GT = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv`
- GR = `perf-efficient-ip/granite-ddr2-lpddr2/regs/granite_csr.rdl`
- CT = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv`
- PC = `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv`
- PT = `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top.sv`
- PR = `research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl`
- DT = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/ddr2_char_top.sv`
- DM = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/rtl/ddr2_char_macro.sv`

Where a sentence cites a core line for a fact that is the same in both cores,
the two citations are given as "GC:n; PC:m".

## Purpose

The training plane does the LPDDR2 work that has to run after init:

- periodic ZQ short calibration, sent as MRW to MR10 (ZQ:31, ZQ:67-68, ZQ:193);
- a one-shot DQ calibration that reads MR32 and MR40 with two MRR commands and
  captures what the device returns (DQ:31-32, DQ:231-254).

Neither client drives the DRAM itself. Each raises a request on a slot of a
small maintenance shell. The shell sends one request at a time to the
scheduler's maintenance port, and the scheduler issues it (GC:998-1006;
PC:1328-1336).

The plane does nothing on DDR2. Both clients run only when `memtype_i` is
LPDDR2 and `init_done_i` is high (ZQ:92, DQ:102). On a DDR2-only build
(`HAS_LPDDR2` 0), which is what both board builds are, neither client is built
at all (Section TR.5).

The LPDDR2 function of this plane is simulated only, on both controllers.
Board work on it waits for an LPDDR2 board.

## Instance and parameters

The instance is `u_train_plane` in each core: `granite_core.u_train_plane`
(GC:1028-1072) and `pumice_core.u_train_plane` (PC:1360-1404). The module file
is TP. The two instance statements are the same text, parameter list and port
list (Section TR.10).

| Parameter | Value passed | Resolved value, both cores | Source (granite; pumice) |
|---|---|---|---|
| `NUM_SLOTS` | 2 | 2 | GC:1029; PC:1361 |
| `BKW` | `BKW` = `$clog2(NUM_BANKS)` | 3 | GC:1030, GC:161; PC:1362, PC:266 |
| `ROW_WIDTH` | `ROW_WIDTH` | 13 on the Nexys A7 boards, 14 at the core default | GC:1031, GC:37, CT:29; PC:1363, PC:52, DT:37 |
| `EXTRA_WIDTH` | 1 (the MRR flag) | 1 | GC:1032; PC:1364 |
| `CAL_DATA_WIDTH` | `DFI_DATA_WIDTH` = `DRAM_BEAT_WIDTH * DFI_RATE` | 64 on the boards (32 x 2), 128 at the core default (64 x 2) | GC:1033, GC:154; PC:1365, PC:259 |
| `HAS_LP_ZQ` | `HAS_LPDDR2` | 0 on the boards, 1 at the core default | GC:1034, GC:83; PC:1366, PC:106 |
| `HAS_LP_DQ_CAL` | `HAS_LPDDR2` | 0 on the boards, 1 at the core default | GC:1035; PC:1367 |

: Table TR.1: Parameters of `u_train_plane`

`HAS_LPDDR2` is 1 by default in both cores and both tops. Each board top sets
it to 0, so the shipped board bitstreams contain no ZQ or DQ-calibration
logic. The pumice board top builds the clients when the build defines
`CHAR_LPDDR2` (DT:348-352); the granite board top has no such switch
(CT:536). The simulation builds that exercise the plane with the clients are
`perf-efficient-ip/granite-ddr2-lpddr2/dv/tests/top/test_granite_lpddr2_dq_cal.py`
and `research-ip/pumice-ddr2-lpddr2/dv/tests/top/test_pumice_lpddr2_dq_cal.py`.

## Hierarchy

| Instance path | Module | File | Built |
|---|---|---|---|
| `u_train_plane` | `mc_training_plane` | TP | Yes, always (GC:1028; PC:1360) |
| `u_train_plane.g_zq.u_zq` | `mc_lpddr2_zq_ctrl` | ZQ | Only when `HAS_LPDDR2` = 1 (TP:121-143) |
| `u_train_plane.g_no_zq` | tie-offs | TP | When `HAS_LPDDR2` = 0 (TP:144-154) |
| `u_train_plane.g_dq_cal.u_lp_cal` | `mc_lpddr2_dq_cal` | DQ | Only when `HAS_LPDDR2` = 1 (TP:158-189) |
| `u_train_plane.g_no_dq_cal` | tie-offs | TP | When `HAS_LPDDR2` = 0 (TP:190-204) |
| `u_train_plane.u_shell` | `mc_training_shell` | TS | Yes, always (TP:290-319) |
| `u_train_plane.u_shell.u_expect_sync` | `sync_pulse` (3 stages) | `rtl/cdc/sync_pulse.sv` | Yes, always (TS:90-97) |
| `u_train_plane.u_shell.u_data_sync` | `cdc_synchronizer` (3 flops, `CAL_DATA_WIDTH` bits) | `rtl/cdc/cdc_synchronizer.sv` | Yes, always (TS:99-104) |
| `u_train_plane.u_shell.u_valid_sync` | `sync_pulse` (3 stages) | `rtl/cdc/sync_pulse.sv` | Yes, always (TS:106-113) |

: Table TR.2: Every instance in the training plane

The plane's own logic, outside the children, is the slot-ownership register
(TP:229-252) and the slot map (TP:258-283).

With `HAS_LPDDR2` 0 the shell is still built, but every slot request is 0, so
`trn_cmd_req_o` stays 0 and the synchronizers have constant inputs (TS:74;
TP:144-154, TP:190-204). What synthesis keeps of it on each board is in that
book's area chapter.

### `g_zq.u_zq`, the ZQ controller

#### Figure TR.2: Inside the LPDDR2 ZQ controller (mc_lpddr2_zq_ctrl): interval, hold and defer timers around a four-state machine, with every output flopped

![Inside the LPDDR2 ZQ controller (mc_lpddr2_zq_ctrl): interval, hold and defer timers around a four-state machine, with every output flopped](../assets/graphviz/training_zq_ctrl.png)

**Source:** [training_zq_ctrl.dot](../assets/graphviz/training_zq_ctrl.dot)

Not built in either board build (`HAS_LPDDR2` 0). Inputs are across the top:
the timing CSRs, the run gate, the policy inputs (`demand_i` and
`zq_defer_en`) and the grant, which arrives combinationally from the scheduler
through the shell. The timers (interval, hold, defer count) are on the left
and the state register is in the centre. Under it, the op choice
(`r_is_zqcl`), the output registers and the telemetry counters. Every output
of the block is a flop (ZQ:175-195), so the request and `cal_busy` appear one
cycle after the state that causes them.

This block counts down `CAL_ZQ_INTERVAL` cycles and then asks for a ZQ short
calibration (ZQ:111-127). It runs only when `CAL_CTRL.zq_en` is 1, init is
done, the memory is LPDDR2 and the interval is not 0 (ZQ:92). With the CSR
resets (`zq_en` 0, interval 0) it never runs.

The request is an MRW to MR10 with OP `0x56` (ZQCS) or `0xAB` (ZQCL)
(ZQ:67-68, ZQ:193). After the grant it holds `cal_busy_o` (the plane's
`zq_busy_o`) for `t_zqcs` or `t_zqcl` cycles (ZQ:128-147, ZQ:187). With
`zq_defer_en` 1 and demand pending, the request waits in `ZQ_DEFER`. A
deferral that ends after any wait, or that reaches `zq_overdue_max`, asks for
ZQCL instead of ZQCS (ZQ:148-165). `obs_overdue_o` and `obs_zqcs_total_o`
report on it (ZQ:188-189). The `zq_is_zqcl_o` output is left open (TP:139).

`demand_i` is `(|w_wr_sch_v) || (|w_rd_sch_v)` in both cores (GC:1041;
PC:1373); what those two vectors mean in each store is in Section TR.10. In
granite it is constant 0, so `ZQ_DEFER` is never entered there (open
question 4).

### `g_dq_cal.u_lp_cal`, the DQ calibration

#### Figure TR.3: Inside the LPDDR2 DQ calibration (mc_lpddr2_dq_cal): an eight-state machine that issues the MR32 / MR40 mode-register reads, waits out the read flight time and stores the two captured words

![Inside the LPDDR2 DQ calibration (mc_lpddr2_dq_cal): an eight-state machine that issues the MR32 / MR40 mode-register reads, waits out the read flight time and stores the two captured words](../assets/graphviz/training_dq_cal.png)

**Source:** [training_dq_cal.dot](../assets/graphviz/training_dq_cal.dot)

Not built in either board build (`HAS_LPDDR2` 0). The control pulses, the
timing CSRs and the grant are across the top; the captured word enters at the
top left and runs, green, down to the result registers. The state register is
in the centre with its two timers above it (`r_timeout` for the readout,
`r_timer` for `t_mrr`). To its right is the MRR-in-flight counter `r_flight`,
96 cycles from a grant. The request, the row and `cal_expect` are an
`always_comb` on the state and `r_flight` (DQ:231-254), so they are not
registered in this block; the results (`cal_done`, `cal_err`, the two words)
are flops.

This block runs once per `CAL_CTRL.cal_start` pulse (DQ:132-140). It requests
an MRR of MR32, arms the DFI plane's capture with a one-cycle `cal_expect`,
waits for the captured word, waits `t_mrr` cycles, then does the same for
MR40 (DQ:142-200). The two captured words go to `CAL_MRR32_DATA` and
`CAL_MRR40_DATA` (GT:455-456; PT:327-328). `cal_done` and `cal_err` are sticky
until the next `cal_start` (DQ:132-136). `cal_abort` returns the FSM to idle
but does not clear them (DQ:123-129).

Each data wait has a timeout of `t_readout` cycles. The count is loaded at
the grant and starts two cycles after it, when the one-cycle `cal_expect`
state is over (DQ:142-151, DQ:153-166). `CAL_TRAIN_TIMING.t_readout` resets
to 0 in both register blocks (GR:524; PR:582), and with 0 the first wait
cycle already sees the timeout expired. Unless the data arrives in that same
cycle, which it cannot (the MRR has not reached the DRAM yet), calibration
ends at once with `cal_err` = 1. Software must program `t_readout` before
writing `cal_start`.

A second request waits while the previous MRR is in flight: `MRR_FLIGHT` is
96 cycles from the grant, or until the data arrives (DQ:213-222, DQ:237,
DQ:245). The block has two busy outputs. `cal_busy_o` is high while the FSM
is out of idle (DQ:256); the plane passes it out as `dq_cal_busy_o`
(TP:185, TP:327), which each core drives onto `CAL_STATUS.cal_busy`.
`cal_quiet_o` covers both the busy FSM and the flight window (DQ:257); it is
the term the ownership register and the scheduler see.

The command is `OP_MRS` with `cmd_mrr_o` = 1 and the row `{4'd0, MA, 8'd0}`
(DQ:105-107, DQ:227-229). MA 32 and 40 need row bit 13, so DQ calibration also
needs `ROW_WIDTH` of 14 or more.

### The slot-ownership register

The ownership register is the wide registered box of Figure TR.1.

Only one client may own the shell at a time (TP:207-252; memory-controllers
BUG-015). A free shell is taken by ZQ if ZQ requests and DQ calibration is
quiet, else by DQ calibration if it requests and ZQ is not busy (TP:247-249).
Ownership is released on the owner's grant or when it drops its request, and
the next owner is chosen a cycle later (TP:238-250). Only the owner's request
reaches the shell (TP:231-232).

### The slot map

The slot map is wiring between the ownership register and the shell (the arrow "the owner's request only" in Figure TR.1); it has no state and no figure of its own.

With `NUM_SLOTS` 2, ZQ is slot 0 and DQ calibration slot 1 (TP:259-268). The
extra bit is 0 for slot 0 and 1 for slot 1, so the extra bit that reaches the
scheduler is the MRR flag (TP:264-266, TP:321). Slot 1's op is always
`OP_MRS` (TP:261).

### `u_shell`, the training shell

#### Figure TR.4: The training shell (mc_training_shell): fixed-priority slot select, payload mux and grant decode, and the three calibration synchronizers

![The training shell (mc_training_shell): fixed-priority slot select, payload mux and grant decode, and the three calibration synchronizers](../assets/graphviz/training_shell.png)

**Source:** [training_shell.dot](../assets/graphviz/training_shell.dot)

The figure draws the shell's function with live clients; in both board builds
both slot requests are 0 and the block is inert. The left column is the
maintenance request: the slot requests enter at the top, the slot select
picks the lowest requesting slot, and the payload mux drives the selected
slot's command to the scheduler plane, with the grant decoded back to that
slot only. All of it is combinational. The centre column is the `cal_expect`
pulse going down through `u_expect_sync` into `dfi_clk`. The right column is
the captured word coming back up, green, through `u_data_sync` and
`u_valid_sync` into `aclk`.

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
build, including the same-clock builds where `dfi_clk` is the `mc_clk` net
(both boards). That only adds latency.

The data bus crosses through plain flops: `u_data_sync` is a 3-flop
`cdc_synchronizer` per bit with no handshake and no gray coding (TS:99-104).
That is safe only because the aligner holds the captured word until the next
arm (RA:223-242), and the valid pulse reaches `mc_clk` after the data has
settled. See open question 3.

## How the commands reach the scheduler

The shell's output is the scheduler plane's maintenance channel. The net names
are the same in both cores.

| Training plane | Scheduler plane port | Meaning | Source (granite; pumice) |
|---|---|---|---|
| `trn_cmd_req_o` -> `w_trn_req` | `maint_req_i` | a client wants the bus | GC:1052, GC:998; PC:1384, PC:1328 |
| `trn_cmd_grant_i` <- `w_trn_grant` | `maint_grant_o` | the command fired | GC:1053, GC:999; PC:1385, PC:1329 |
| `trn_cmd_op_o` | `maint_op_i` | `OP_MRS` (MRW or MRR) | GC:1054, GC:1000; PC:1386, PC:1330 |
| `trn_cmd_bank_o` | `maint_bank_i` | 0 | GC:1055, GC:1001; PC:1387, PC:1331 |
| `trn_cmd_row_o` | `maint_row_i` | `{MA, OP}` | GC:1056, GC:1002; PC:1388, PC:1332 |
| - | `maint_col_i` | tied `'0` | GC:1003; PC:1333 |
| `trn_cmd_mrr_o` -> `w_trn_mrr` | `maint_extra_i` | 1 = MRR | GC:1057, GC:1004; PC:1389, PC:1334 |
| `cal_busy_o` -> `w_cal_busy` | `maint_busy_i` | a client is active: ZQ busy, or the DQ calibration or its MRR flight (`zq_busy_o || w_lp_quiet`, TP:326) | GC:1063, GC:1005; PC:1395, PC:1335 |
| `zq_busy_o` | `maint_hold_i` | ZQ hold after the grant | GC:1069, GC:1006; PC:1401, PC:1336 |

: Table TR.3: Training plane to scheduler maintenance channel

Both cores build the scheduler plane around the same pick core,
`mc_cmd_arb_bank`. In it a maintenance request claims the bus the way an
all-bank refresh does:

- the request blocks demand to every bank (AB:810-814);
- if any bank is open, the override first closes it with a PRE
  (AB:1804-1809);
- once no bank is open and the bus is safe, the maintenance command itself
  becomes the override (AB:1810-1816).

Refresh outranks maintenance (AB:1778-1800). `maint_grant_o` pulses when the
maintenance command fires (AB:2276-2279). After the grant the bus stays quiet
while `maint_hold_i` is high, plus two cycles (AB:816-826). `maint_busy_i`
also blocks demand while a client is active (AB:951, AB:969, AB:2002). The
two cores build the pick core's override stage differently (combinational in
granite, registered in pumice); see Section TR.10.

The scheduler's own ZQ request is not used: both cores build the scheduler
with `HAS_ZQ` 0 and tie `zq_req_i` and `t_zqcs_i` to 0 (GC:773,
GC:1020-1022; PC:1340-1342). All ZQ comes through the maintenance channel.

## The calibration sideband to the DFI plane

| Signal | Direction | Domain | Connects to | Source (granite; pumice) |
|---|---|---|---|---|
| `cal_expect_o` -> `w_cal_expect` | training to DFI | `dfi_clk` (after `u_expect_sync`) | DFI plane `cal_expect_i`, read aligner arm | GC:1060, GC:1172; PC:1392, PC:1481 |
| `cal_data_i` <- `w_cal_data` | DFI to training | `dfi_clk`, synchronized in the shell | DFI plane `cal_data_o` | GC:1061, GC:1173; PC:1393, PC:1482 |
| `cal_valid_i` <- `w_cal_valid` | DFI to training | `dfi_clk`, synchronized in the shell | DFI plane `cal_valid_o` | GC:1062, GC:1174; PC:1394, PC:1483 |

: Table TR.4: Calibration sideband

The DFI plane builds the capture only when `HAS_CAL_CAPTURE` is 1, which both
cores set to `HAS_LPDDR2` (GC:1119; PC:1426). The aligner captures the first
valid beat inside the MRR's own enable window while no demand read is
outstanding (RA:193-249; the DFI plane chapter of each book).

## Interfaces

| Group | Signals | Neighbour | Source (granite; pumice) |
|---|---|---|---|
| Clocks | `mc_clk` = `aclk`, `mc_rst_n` = `aresetn`; `dfi_clk`, `dfi_rstn` | core | GC:1037-1038, GC:1058-1059; PC:1369-1370, PC:1390-1391 |
| Enables | `init_done_i` (from the init plane), `memtype_i`, `demand_i` | init plane, top, store | GC:1039-1041; PC:1371-1373 |
| ZQ controls | `zq_en_i`, `zq_defer_en_i`, `zq_interval_i`, `t_zqcs_i`, `t_zqcl_i`, `zq_overdue_max_i` | top CSRs | GC:1042-1047; PC:1374-1379 |
| DQ-cal controls | `cal_start_i`, `cal_abort_i`, `t_mrr_i`, `t_readout_i` | top CSRs | GC:1048-1051; PC:1380-1383 |
| Maintenance channel | Table TR.3 | scheduler plane | GC:1052-1057; PC:1384-1389 |
| Sideband | Table TR.4 | DFI plane | GC:1060-1062; PC:1392-1394 |
| Status | `cal_busy_o` (to the scheduler only, Table TR.3), `dq_cal_busy_o`, `cal_done_o`, `cal_err_o`, `mrr32_data_o`, `mrr40_data_o`, `zq_busy_o`, `zq_overdue_o`, `zqcs_total_o` | core outputs, Ocelus plane | GC:1063-1071; PC:1395-1403 |

: Table TR.5: Training plane interfaces

The plane has two busy outputs (TP:78-79). `cal_busy_o` says that
maintenance owns the bus: the ZQ hold, or the DQ calibration together with
its MRR flight window (TP:326). It goes only to the scheduler's
`maint_busy_i`, on the local net `w_cal_busy` of each core. `dq_cal_busy_o`
is the DQ calibration's own busy, high from `cal_start` until the FSM is back
in idle (TP:327; DQ:256). Each core takes it on `w_dq_cal_busy` and drives
its output `cal_busy_o` from it (GC:437-438, GC:1064; PC:684-685, PC:1396),
and each top connects that output to `CAL_STATUS.cal_busy` (GT:407, GT:656;
PT:331, PT:636). So `CAL_STATUS.cal_busy` reads 1 while a DQ calibration
runs and does not rise for a ZQ calibration, which has its own field,
`CAL_STATUS.zq_busy`. With `HAS_LPDDR2` 0 both busy outputs are constant 0
(TP:149, TP:194-195).

The DQ-calibration tests of both controllers run the shared checks in
`research-ip/pumice-ddr2-lpddr2/dv/tbclasses/lpddr2_cal_checks.py`, which
read `CAL_STATUS.cal_busy` through the register port while a calibration
runs and fail if it reads 0 (lines 279-280 of that file).

`cal_err_o` and `zq_overdue_o` also feed the Ocelus plane as the `CAL_ERR`
and `ZQ_OVERDUE` error events (GC:1297-1298; PC:1596-1597).

## CSR fields that drive the plane

The register names, offsets, field positions and reset values are the same in
the two register blocks. Only the RDL line numbers and the file that wires
them differ: granite wires the CSRs in `granite_top_geared`, pumice in
`pumice_top`.

| Register | Offset | Field | Bits | Reset | Drives | Source (granite; pumice) |
|---|---|---|---|---|---|---|
| `CAL_CTRL` | 0x0A0 | `zq_en` | 0 | 0 | `zq_en_i` | GR:491, GT:641; PR:549, PT:621 |
| `CAL_CTRL` | 0x0A0 | `zq_defer_en` | 1 | 0 | `zq_defer_en_i` | GR:492, GT:642; PR:550, PT:622 |
| `CAL_CTRL` | 0x0A0 | `cal_start` | 4 | 0, single pulse | `cal_start_i` | GR:494, GT:650; PR:552, PT:630 |
| `CAL_CTRL` | 0x0A0 | `cal_abort` | 5 | 0, single pulse | `cal_abort_i` | GR:495, GT:651; PR:553, PT:631 |
| `CAL_CTRL` | 0x0A0 | `zq_overdue_max` | 28:16 | 0 | `zq_overdue_max_i` | GR:497, GT:646; PR:555, PT:626 |
| `CAL_ZQ_INTERVAL` | 0x0A4 | `VAL` | 31:0 | 0 | `zq_interval_i` | GR:506, GT:643; PR:564, PT:623 |
| `CAL_ZQ_TIMING` | 0x0A8 | `t_zqcs` | 15:0 | 0 | `t_zqcs_i` | GR:514, GT:644; PR:572, PT:624 |
| `CAL_ZQ_TIMING` | 0x0A8 | `t_zqcl` | 31:16 | 0 | `t_zqcl_i` | GR:515, GT:645; PR:573, PT:625 |
| `CAL_TRAIN_TIMING` | 0x0AC | `t_mrr` | 15:0 | 2 | `t_mrr_i` | GR:523, GT:652; PR:581, PT:632 |
| `CAL_TRAIN_TIMING` | 0x0AC | `t_readout` | 31:16 | 0 | `t_readout_i` | GR:524, GT:653; PR:582, PT:633 |
| `CAL_MRR32_DATA[4]` | 0x0B0 | `VAL` | 31:0 each | hw | from `mrr32_data_o` | GR:533, GT:455; PR:591, PT:327 |
| `CAL_MRR40_DATA[4]` | 0x0E0 | `VAL` | 31:0 each | hw | from `mrr40_data_o` | GR:543, GT:456; PR:601, PT:328 |
| `CAL_STATUS` | 0x0F0 | `zq_busy`, `cal_busy`, `cal_done`, `cal_err`, `zq_overdue` | 0-4 | hw | from the status outputs; `cal_busy` is the plane's `dq_cal_busy_o` | GR:552-556, GT:406-410; PR:610-614, PT:330-334 |
| `CAL_STATUS` | 0x0F0 | `zqcs_total` | 31:16 | hw | from `zqcs_total_o` | GR:558, GT:411; PR:616, PT:335 |
| `PHY_TIMING` | 0x064 | `memtype` | 16 | 0 (DDR2) | `memtype_i` (run gate) | GR:315, GT:484; PR:299, PT:373-374 |

: Table TR.6: CSR fields of the training plane

`cal_start` and `cal_abort` are single-pulse fields: a write of 1 gives one
cycle of 1 (GR:494-495; PR:552-553; PT:627-631). `CAL_MRR32_DATA` and
`CAL_MRR40_DATA` slice the `CAL_DATA_WIDTH`-bit captured word into 32-bit
registers; four registers cover 128 bits, and on the boards (64 bits) the
upper two read 0 (the loop is GT:454-457; PT:326-329, over the default of 0
at GT:402; PT:234).

## Per controller

The comparison behind the sharing decision, made at commit ae51a748f with
the fixes of 2026-12-27 applied:

- The two instance statements were extracted (GC:1028-1072, PC:1360-1404)
  and compared as text. They are identical: the same seven
  parameter expressions and the same 35 port connections on the same net
  names.
- Each parameter expression was then resolved through the board build's
  chain. The values are in Table TR.7.

| Parameter | granite: value and chain | pumice: value and chain |
|---|---|---|
| `NUM_SLOTS` | 2, constant (GC:1029) | 2, constant (PC:1361) |
| `BKW` | 3: `$clog2(NUM_BANKS)` (GC:161), `NUM_BANKS` 8 (GC:36; `granite_char_macro.sv:45`, passed at `:713`; GT:521) | 3: `$clog2(NUM_BANKS)` (PC:266), `NUM_BANKS` 8 (PC:51; DM:100, passed at DM:566) |
| `ROW_WIDTH` | 13: CT:29, passed CT:628, `granite_char_harness.sv:698`, `granite_char_macro.sv:714`, GT:521. Core default 14 (GC:37) | 13: DT:37, passed DT:361, `ddr2_char_harness.sv:762`, DM:567, `pumice_top_geared.sv:429`, PT:441. Core default 14 (PC:52) |
| `EXTRA_WIDTH` | 1, constant (GC:1032) | 1, constant (PC:1364) |
| `CAL_DATA_WIDTH` | 64: `DRAM_BEAT_WIDTH` 32 (CT:219) x `DFI_RATE` 2 (CT:227), GC:154. Core default 128 (GC:39-40) | 64: `DRAM_BEAT_WIDTH` 32 (DT:240) x `DFI_RATE` 2 (DT:245), PC:259. Core default 128 (PC:54-55) |
| `HAS_LP_ZQ`, `HAS_LP_DQ_CAL` | 0: `HAS_LPDDR2` 1'b0 at CT:536, passed `granite_char_harness.sv:705`, `granite_char_macro.sv:723`, GT:531. Core default 1 (GC:83) | 0: `HAS_LPDDR2` 1'b0 at DT:351 (1 only under `CHAR_LPDDR2`, DT:348-349), passed `ddr2_char_harness.sv:748`, DM:558, `pumice_top_geared.sv:408`, PT:467. Core default 1 (PC:106) |

: Table TR.7: The training plane's parameters resolved on each board build

The granite 1:4 board variant (`GRANITE_DFI4` or `GRANITE_DFI4_100`, CT:74-78, CT:221-225) sets `DFI_RATE` 4
and so `CAL_DATA_WIDTH` 128; it is a build variant, not the shipped board
point, and pumice has no counterpart. `granite_char_harness.sv`,
`granite_char_macro.sv` and `ddr2_char_harness.sv` are the files of those
names under `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/` (`targets/granite/rtl/`
and `build-perf/rtl/`); `pumice_top_geared.sv` is beside PT.

What is specific to each core:

| Item | granite | pumice |
|---|---|---|
| Instance | `granite_core.u_train_plane` (GC:1028-1072) | `pumice_core.u_train_plane` (PC:1360-1404) |
| File that wires the CSRs | `granite_top_geared` (GT:641-660) | `pumice_top` (PT:621-641); `pumice_top_geared` only passes parameters through |
| Register block | `granite_csr.rdl` (GR) | `pumice_csr.rdl` (PR); same names, offsets, fields and resets |
| Board switch for the clients | none: `HAS_LPDDR2` is the constant 0 (CT:536) | `CHAR_LPDDR2` builds them (DT:348-352) |
| `demand_i` | `(|w_wr_sch_v) || (|w_rd_sch_v)` (GC:1041): the per-bank FIFO store's schedulable vectors. Both vectors are tied to 0 on the FIFO store (GC:701, GC:708), so `demand_i` is constant 0 (open question 4) | `(|w_wr_sch_v) || (|w_rd_sch_v)` (PC:1373): the record store's schedulable vectors (the pumice record-store chapter) |
| Pick core's override stage | combinational: granite builds `REC_LOCK` 0 (`CFG_REC_LOCK`, GC:789), so a maintenance override fires in the cycle its condition holds (`common-ip/rtl/macro/mc_scheduler_plane.sv:211`, default 0; the generate is AB:1845) | registered: pumice builds `REC_LOCK` 1 (PC:1097, `CFG_REC_LOCK`), so the maintenance override is decided one cycle ahead and fires a cycle after its condition holds, re-checking `w_maint_safe`, `w_maint_col_ok` and `maint_req_i` live (AB:1819-1835, AB:1881-1892, AB:2061) |
| Scheduler `HAS_ZQ` | passed as 0 (GC:773) | not passed; the scheduler plane's default is 0 (`common-ip/rtl/macro/mc_scheduler_plane.sv:65`) |
| Board logic left with `HAS_LPDDR2` 0 | 200 FF (the granite book's area chapter) | in the pumice book's area chapter; `pumice_core` records a saving of 231 LUT / 518 FF for the whole `HAS_LPDDR2` 0 build (PC:102-105) |

: Table TR.8: What differs between the two cores around the training plane

## Stale comments and open questions

Stale comment:

- DQ:127 says sticky done and error are cleared by soft reset. In both
  controllers `CTRL.soft_reset` is not wired (the CSR map chapter of each book). Only a
  reset or the next `cal_start` clears them (DQ:132-136).

Open questions:

1. `CAL_TRAIN_TIMING.t_readout` resets to 0 in both register blocks (GR:524;
   PR:582). The consequence is that a DQ calibration started before software
   programs the field ends at once with `cal_err` = 1 (DQ:159-162; Section
   TR.5.2).
2. LPDDR2 needs `ROW_WIDTH` of at least 14 for the MR32, MR40 and MR63
   addresses (Section TR.5.2; the init plane chapter of each book): the ZQ controller and
   the DQ calibration build an 18-bit row `{4'd0, MA, OP}` (ZQ:193,
   DQ:105-107) that the plane truncates to `ROW_WIDTH` (TP:263), and the init
   sequencer's `mrw_row` does the same
   (`common-ip/rtl/fub/mc_xddr2_init_sequencer.sv:175-177`). Nothing checks
   this at elaboration. The consequence is that a build with `HAS_LPDDR2` 1
   and `ROW_WIDTH` 13 drops MA bit 5 and addresses MR0 and MR8 instead of
   MR32 and MR40, and MR31 instead of MR63, with no error. The pumice board
   top can make that build: `CHAR_LPDDR2` sets `HAS_LPDDR2` 1 with
   `ROW_WIDTH` still 13 (DT:37, DT:348-349).
3. The captured calibration word crosses from `dfi_clk` to `mc_clk` through
   a plain 3-flop synchronizer per bit (`u_data_sync`, TS:99-104). Its
   correctness rests on the aligner holding the word until the next arm
   (RA:223-242) and on the valid pulse arriving after the data has settled;
   nothing in the shell checks either. The consequence is that a change to
   the aligner's hold, or to either synchronizer's depth, can make the DQ
   calibration store a word that is part old and part new.
4. In granite `demand_i` is constant 0, because the per-bank FIFO store ties
   both schedulable vectors to 0 (GC:701, GC:708, GC:1041). The consequence
   is that on an LPDDR2 build of granite `CAL_CTRL.zq_defer_en` has no
   effect: the ZQ controller never enters `ZQ_DEFER` (ZQ:113), never asks
   for ZQCL, and `zq_overdue` never rises (ZQ:134-135). pumice drives the
   vectors from the record store and is not affected.
