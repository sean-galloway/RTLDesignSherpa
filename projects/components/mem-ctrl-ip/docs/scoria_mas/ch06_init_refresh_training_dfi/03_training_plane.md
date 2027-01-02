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


# The training plane, `mc_xddr3_training_plane`

scoria builds the DDR3 training plane `mc_xddr3_training_plane` as
`u_train_plane` in `scoria_core`
(`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:1404-1443`). The
plane holds the two DDR3 jobs that run after init: the periodic ZQ short
calibration (ZQCS) and the write-leveling interface. This chapter gives the
plane's block diagram, a section and a figure for each of its three children,
the values scoria passes, every port and where it comes from, and the CSR
fields.

Short path names used in this chapter (paths are relative to
`projects/components/mem-ctrl-ip/`):

- SC = `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv`
- ST = `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_top.sv`
- RDL = `research-ip/scoria-ddr3-lpddr3/rtl/macro/scoria_csr.rdl`
- TP = `common-ip/rtl/macro/mc_xddr3_training_plane.sv`
- ZQ = `common-ip/rtl/fub/mc_xddr3_zq_ctrl.sv`
- WL = `common-ip/rtl/fub/mc_xddr3_wrlvl_ifc.sv`
- TS = `common-ip/rtl/macro/mc_training_shell.sv`
- MR = `common-ip/rtl/fub/mc_xddr3_mode_register.sv`
- AB = `common-ip/rtl/fub/mc_cmd_arb_bank.sv`
- SP = `common-ip/rtl/macro/mc_scheduler_plane.sv`
- DP = `common-ip/rtl/macro/mc_dfi_3p1_plane.sv`
- CM = `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/rtl/scoria_char_macro.sv` (a repository-root path)

## Block diagram

### Figure 13.1: scoria training plane u_train_plane, all on aclk: ZQCS scheduling on the left, write leveling on the right

![scoria training plane u_train_plane, all on aclk: ZQCS scheduling on the left, write leveling on the right](../assets/graphviz/64_scoria_training_plane.png)

**Source:** [64_scoria_training_plane.dot](../assets/graphviz/64_scoria_training_plane.dot)

The plane holds two independent clients, drawn as two columns. The left
column is ZQCS: the run gate, the ZQCS controller `u_zq` and the grant decode
in `u_shell`. The request leaves from a flop of `u_zq` straight to the
scheduler plane's ZQ port (the heavy edge); the grant comes back
combinationally through `u_shell` (dashed). The right column is write
leveling: the window sequencer `u_wrlvl`, its pin flops and its result
capture. The answer from the DRAM climbs in green on the far right.

Everything in the plane is on the controller clock: `mc_clk` is `aclk` and
`mc_rst_n` is `aresetn` (SC:1408-1409). The plane has no parameter that
depends on `DFI_CDC_EN`, so every scoria build has the same plane. The
write-leveling pins cross to `dfi_clk` in the DFI plane (the DFI 3.1 plane
chapter, section "The write-leveling crossing").

## What the plane does in scoria

- **Periodic ZQCS.** A countdown asks the scheduler for one ZQ short
  calibration per interval and waits for the grant. The scheduler closes the
  open rows for it; a command in flight is never cut (ZQ:22, ZQ:165-179). The long calibration at power-up (ZQCL) is not here:
  the init sequencer issues it as an init command (SC:1024, and the init
  chapter).
- **Write leveling, the interface only.** The plane times the JESD79-3
  leveling windows, drives the DFI 3.1 per-chip-select leveling request,
  emits one DQS strobe per host pulse and samples the DRAM's answer on the
  prime DQ bit. The search over delay taps belongs to host software
  (WL:13-26).

Neither client drives the DRAM command bus. The scheduler issues the ZQCS on
the plane's request; write leveling uses the DFI training pins.

Both clients are DDR3 only. scoria's memory type is a runtime CSR
(`PHY_TIMING.memtype`, 0 = DDR3 and 1 = LPDDR3; RDL:303, ST:426). With
LPDDR3 selected the ZQ run gate is false (TP:98) and the mode-register
shadow holds `wrlvl_en` at 0 (MR:243), so the plane does nothing.

## Instance and parameters

| Parameter | Value in scoria | Source |
|---|---|---|
| `NUM_CS` | the core's `NUM_CS`, which defaults to `NUM_RANKS` = 1 | SC:1405, SC:113, SC:110 |
| `CSW` | `(NUM_CS > 1) ? $clog2(NUM_CS) : 1`; 1 at the default | SC:1406 |

: Table 13.1: Parameters of `u_train_plane`

The plane has no build option that removes a client: `u_zq`, `u_wrlvl` and
`u_shell` are always built (TP:100-189). The Genesys2 board point also has
one rank (`SCORIA_G2_NUM_RANKS` 1,
`research-ip/scoria-ddr3-lpddr3/rtl/includes/scoria_pkg.sv:40`).

| Instance path | Module | File | Built |
|---|---|---|---|
| `u_train_plane` | `mc_xddr3_training_plane` | TP | always (SC:1404) |
| `u_train_plane.u_zq` | `mc_xddr3_zq_ctrl` | ZQ | always (TP:100-115) |
| `u_train_plane.u_wrlvl` | `mc_xddr3_wrlvl_ifc` | WL | always (TP:117-143) |
| `u_train_plane.u_shell` | `mc_training_shell` | TS | always (TP:160-189); only its grant decode is used |
| `u_train_plane.u_shell.u_expect_sync`, `u_valid_sync` | `sync_pulse`, 3 stages | `rtl/cdc/sync_pulse.sv` | instantiated with a constant 0 input (TS:90-97, TS:106-113, TP:183, TP:186) |
| `u_train_plane.u_shell.u_data_sync` | `cdc_synchronizer`, 3 flops, 1 bit | `rtl/cdc/cdc_synchronizer.sv` | instantiated with a constant 0 input (TS:99-104, TP:185) |

: Table 13.2: Every instance in the training plane

The plane's own logic outside the children is one gate and the slot map: the
ZQ run enable (TP:97-98) and the assignment that puts ZQ on shell slot 0 and
ties slot 1 off (TP:148-155).

## `u_zq`, the ZQCS controller

### Figure 13.2: scoria ZQCS controller u_zq (mc_xddr3_zq_ctrl): the interval countdown, the request and the tZQCS hold

![scoria ZQCS controller u_zq (mc_xddr3_zq_ctrl): the interval countdown, the request and the tZQCS hold](../assets/graphviz/71_scoria_zq_ctrl.png)

**Source:** [71_scoria_zq_ctrl.dot](../assets/graphviz/71_scoria_zq_ctrl.dot)

The centre column is the request path: the plane's run gate, the run
condition (the gate and a non-zero interval), the sequencer, and the output
flops that turn "the state is REQ" into the ZQCS request one cycle later. The
interval counter on the left tells the sequencer when the interval has run
out and is reloaded when the hold ends. The hold counter is loaded with
`t_zqcs` on the grant. The dashed box is the deferral state: `r_defer_cnt`
and `r_overdue` are built, but both need the demand input, which the plane
ties to 0 (TP:106), so neither ever changes in scoria.

`mc_xddr3_zq_ctrl` is a four-state sequencer (ZQ:87-92).

| State | Value | Meaning | Leaves when |
|---|---|---|---|
| `ZQ_IDLE` | 0 | counting the interval down | the count reaches 0 (ZQ:149-163) |
| `ZQ_REQ` | 1 | request raised, waiting for the grant | `zq_grant_i` (ZQ:165-179) |
| `ZQ_HOLD` | 2 | granted; holding `t_zqcs` + 1 cycles before the reload | the hold count, loaded with `t_zqcs` on the grant (ZQ:174), reads 0 (ZQ:181-188) |
| `ZQ_DEFER` | 3 | interval expired with demand high; deferring | demand drops, the placement changes, or the deferral cap is reached (ZQ:190-205). Never entered in scoria |

: Table 13.3: States of `mc_xddr3_zq_ctrl`

The controller runs only while `enable_i` is high and the interval is not 0
(ZQ:104-108). `enable_i` is `zq_enable_i && init_done_i && (memtype_i ==
MEMTYPE_DDR3)` (TP:97-98), so the countdown starts at `init_done`. While it
is not running, and on the first cycle out of reset, the state is parked in
`ZQ_IDLE` and the interval register is reloaded from the CSR every cycle, so
enabling it never fires at once (ZQ:139-146). The interval register resets to
0 and is seeded on that first cycle, not in the reset branch (ZQ:129-134).

Every output is a flop (ZQ:215-229): `zq_req_o` is `r_state == ZQ_REQ` one
cycle later, `obs_busy_o` is `r_state == ZQ_HOLD` one cycle later, and the
count, interval and overdue outputs are their registers one cycle later.

## `u_wrlvl`, the write-leveling interface

### Figure 13.3: scoria write-leveling interface u_wrlvl (mc_xddr3_wrlvl_ifc): the windows, one DQS strobe per host pulse and the sampled answer

![scoria write-leveling interface u_wrlvl (mc_xddr3_wrlvl_ifc): the windows, one DQS strobe per host pulse and the sampled answer](../assets/graphviz/72_scoria_wrlvl_ifc.png)

**Source:** [72_scoria_wrlvl_ifc.dot](../assets/graphviz/72_scoria_wrlvl_ifc.dot)

The sequencer in the centre is driven by two inputs from the top: the
leveling-mode level from the mode-register shadow and the host's strobe
pulse. The counters on the left time each window and the host's inactivity.
The right column is the pin path: the chip-select one-hot decode and the pin
flops, which hold the request and mode levels and emit the one-cycle DQS
strobe (the heavy edge to the bar). The answer comes back up in green: the
prime DQ level, already synchronized in the DFI plane, is sampled into the
result register at the end of `t_wlo`. The per-chip-select acknowledge
arrives beside the prime DQ and is not read (WL:86 is its only appearance).

`mc_xddr3_wrlvl_ifc` is a six-state window sequencer (WL:106-113). It holds
no delay-tap search. The state value is what `WRLVL_STATUS1.wrlvl_state`
reads (WL:267, ST:325).

| State | Value | Meaning | Leaves when |
|---|---|---|---|
| `WL_OFF` | 0 | the DRAM is not in leveling mode (`wrlvl_en_i` 0) | `wrlvl_en_i` rises: to `WL_DQSEN`, loading `t_wldqsen` (WL:150-156) |
| `WL_DQSEN` | 1 | tWLDQSEN: before DQS may be driven | the count reaches 0: to `WL_MRD`, loading `t_wlmrd` (WL:158-161) |
| `WL_MRD` | 2 | tWLMRD: before the first DQS pulse | the count reaches 0 (WL:163-164) |
| `WL_READY` | 3 | armed, waiting for a host strobe | a strobe: to `WL_WAIT_WLO`, loading `t_wlo`; or the timeout: to `WL_TIMEOUT` (WL:166-195) |
| `WL_WAIT_WLO` | 4 | strobe sent, waiting tWLO for the answer | the count reaches 0: sample, back to `WL_READY` (WL:197-213) |
| `WL_TIMEOUT` | 5 | armed and not strobed for `t_wlmrd_max` | only when `wrlvl_en_i` falls (WL:215-218, WL:138-145) |

: Table 13.4: States of `mc_xddr3_wrlvl_ifc`, the encoding of `WRLVL_STATUS1.wrlvl_state`

Each window lasts its CSR value plus one cycle: the count is loaded with the
value and the state leaves on the cycle the count reads 0 (WL:158-164,
WL:198-212).

## `u_shell`, the training shell

### Figure 13.4: scoria training shell u_shell (mc_training_shell): two slots, of which only the slot 0 grant decode is used

![scoria training shell u_shell (mc_training_shell): two slots, of which only the slot 0 grant decode is used](../assets/graphviz/73_scoria_training_shell.png)

**Source:** [73_scoria_training_shell.dot](../assets/graphviz/73_scoria_training_shell.dot)

Read the centre column: slot 0 carries the ZQCS request from `u_zq`, the
fixed-priority select picks slot 0 (slot 1 is tied off, so the select is
always 0), and the grant decode ANDs the slot's request with the scheduler's
ZQ grant. That AND is the whole live function of the shell in scoria: the
scheduler's grant enters at the bar and leaves as the ZQ grant to `u_zq` in
the same cycle, with no flop. Everything dashed is built and carries nothing:
the maintenance command mux, whose outputs are open, and the three
calibration CDC cells on the left, whose inputs are constant 0 and whose two
clocks are both the controller clock.

`mc_training_shell` is the family's fixed-priority maintenance-slot shell.
The plane instantiates it with two slots and fixed widths (`BKW` 3,
`ROW_WIDTH` 14, `EXTRA_WIDTH` 1, `CAL_DATA_WIDTH` 1; TP:160-165). The widths
do not follow the core's `ROW_WIDTH` or `NUM_BANKS`. Nothing depends on
them: the slot bank, row and extra buses are all 0 (TP:150-152) and the
shell's command outputs are open (TP:175-180).

The scheduler's `zq_grant_o` enters as `trn_cmd_grant_i` (TP:176) and comes
back as `slot_grant_o[0]` = `slot_req_i[0] && trn_cmd_grant_i && (w_sel ==
0)` (TS:80-85), which is the ZQ controller's `zq_grant_i` (TP:154, TP:110).
With slot 1 tied to 0 (TP:148), `w_sel` is always 0 (TS:67-72).

The shell's calibration-data crossing is tied off: both clocks are `mc_clk`,
the inputs are constants and the outputs are open (TP:181-188).

## ZQCS: from the interval to the DFI command

1. `u_zq` counts `ZQ_INTERVAL.zq_interval` controller cycles in `ZQ_IDLE`
   (ZQ:160-162). At 0 it moves to `ZQ_REQ` (ZQ:156-159).
2. `zq_req_o` rises one cycle later (ZQ:223) and leaves the plane (TP:155)
   as `w_zq_req`, into the scheduler plane's `zq_req_i` (SC:1417, SC:1396).
   The scheduler plane is built with `HAS_ZQ` 1 (SC:1123) and passes the
   parameter and the port to the pick core (SP:1576, SP:1658-1659).
3. In the pick core's override chain the ZQ request sits below init and
   refresh and above the maintenance port (AB:1807-1809; scoria ties the
   maintenance port off, SC:1374-1382). The core issues `OP_ZQCS` when
   `w_maint_safe` holds: every bank closed and ready for an ACT, and neither
   the tRFC nor the tZQCS recovery running (AB:1748). `zq_grant_o` is the
   fire of that override (AB:2280). The pick core closes no bank for a ZQCS
   request; it waits for the banks to be closed (open question 6). A pending
   ZQ request ends a record lock (AB:2614-2615).
4. On the grant the pick core loads its tZQCS counter from `ZQ_CFG.t_zqcs`
   (SC:1398, AB:872-885) and blocks demand on every bank until it expires
   (AB:868-871). The ZQCS travels the normal command stream to the DFI
   plane, where the formatter drives CS low, RAS high, CAS high, WE low with
   A10 0 (the DFI 3.1 plane chapter, Table 14.5).
5. The grant returns through the shell to `u_zq` (SC:1397, SC:1418, TP:176,
   TP:154). `u_zq` counts the calibration (`r_total`), moves to `ZQ_HOLD`,
   holds `t_zqcs` + 1 cycles (ZQ:172-175, ZQ:181-188), reloads the interval
   and returns to `ZQ_IDLE`.

The hold is counted twice in parallel: in the pick core, where it blocks
commands, and in `u_zq`, where it delays the next countdown. Cycles the
scheduler loses to the ZQ block are counted in `STALL_ZQ` (SC:1214, ST:336).

| Output | Core port | CSR field | Meaning | Source |
|---|---|---|---|---|
| `zq_busy_o` | `zq_busy_o` | `ZQ_STATUS.zq_busy` | in `ZQ_HOLD` | ZQ:224, SC:1419, ST:315 |
| `zq_total_o` | `zq_total_o` | `ZQ_STATUS.zqcs_total` | grants since reset, 16 bits, wraps | ZQ:175, ZQ:225, SC:1420, ST:314 |
| `zq_interval_cnt_o` | `zq_interval_cnt_o` | `ZQ_OBS_INTERVAL.zq_interval_cnt` | the live countdown | ZQ:226, SC:1421, ST:317 |
| `zq_overdue_o` | `zq_overdue_o` | `ZQ_STATUS.zq_overdue` | constant 0 in scoria (open question 1) | ZQ:176-178, ZQ:227, SC:1422, ST:316 |

: Table 13.5: ZQ status outputs

`zq_overdue_o` also feeds the Ocelus plane's `ev_zq_overdue_i` (SC:1644).

## Write leveling: the sequence

### Entering and leaving leveling mode

The interface follows one signal, `wrlvl_en_i`: the mode-register shadow's
decode of MR1 bit 7, valid for DDR3 only (MR:243, registered at MR:272;
SC:1052, SC:659, SC:1423). The shadow is written only by the init
sequencer's MRS chain (SC:1036-1038); its software request port is tied off
(SC:1039-1044). So the DRAM enters leveling mode when an init sequence
writes an MR1 value with bit 7 set, and leaves it when a later init sequence
writes MR1 with bit 7 clear. For software:

1. Write `MR1.VAL` with bit 7 set and pulse `CTRL.init_force_restart`
   (ST:643, ST:646). The init sequence runs again and loads MR1.
2. Poll `WRLVL_STATUS1.wrlvl_en` (the shadow's bit, ST:327) and
   `WRLVL_STATUS1.wrlvl_state` until the state is `WL_READY` (3).
3. For each delay tap: set the PHY's tap (the PHY's own registers, outside
   scoria), write `WRLVL_CFG.wrlvl_strobe` 1, wait for the state to return
   to `WL_READY`, and read `WRLVL_STATUS1.wrlvl_result`.
4. Write `MR1.VAL` with bit 7 clear and pulse `CTRL.init_force_restart`
   again.

The RTL has no path that sets MR1 bit 7 without an init restart (open
question 3).

### Windows

While `wrlvl_en_i` is high the sequencer runs tWLDQSEN, then tWLMRD, then
waits in `WL_READY` (WL:150-164). In `WL_READY` a host strobe starts one
attempt: the attempt counter increments, the tWLO count is loaded and the
inactivity count restarts (WL:167-186). After tWLO the prime DQ bit is
sampled into `r_result`, `r_result_valid` and `r_ever_done` are set, and a
result that differs from the previous one increments the flip counter
(WL:198-209). tWLOE is not waited on: one bit is sampled (WL:199-201), and
`t_wloe_i` is not read (WL:82).

A strobe that arrives in any state but `WL_READY` is dropped, not deferred:
the DFI strobe output is `(r_state == WL_READY) && strobe_i`, registered
(WL:257-260). `WRLVL_CFG.wrlvl_strobe` is a single-pulse field, so its value
is the one-cycle pulse (RDL:568, ST:662-663).

The timeout is the controller's own bound (WL:37-42). In `WL_READY`, with
`t_wlmrd_max` not 0, an inactivity count at or above `t_wlmrd_max` moves the
state to `WL_TIMEOUT` and sets the sticky timeout flag (WL:187-194). The
count (`r_since_mrd`, 16 bits) increments every cycle in leveling mode
(WL:147) and is cleared on entry and on every accepted strobe (WL:154,
WL:186). The flag clears on the next entry to leveling mode (WL:155).

When `wrlvl_en_i` falls the state returns to `WL_OFF` and the result-valid
and previous-result flags clear; the attempt and flip counters and
`ever_done` are kept (WL:138-145) and clear only at reset (WL:127-137).

### The DFI 3.1 leveling pins

| Plane output | Value | Source |
|---|---|---|
| `dfi_phylvl_req_cs_n_o` | active low; the selected chip select's bit is 0 while `wrlvl_en_i` is high, all 1 otherwise | WL:255 |
| `dfi_phy_wrlvl_cs_n_o` | the same value: selects write leveling for that chip select | WL:256 |
| `dfi_wrlvl_strobe_o` | one cycle per accepted host strobe | WL:260 |

: Table 13.6: Leveling outputs of `u_wrlvl`

The chip select comes from `WRLVL_CFG.wrlvl_cs_sel` (4 bits), cast to `CSW`
bits (TP:125). The one-hot decode is guarded by `cs_sel_i < CSW'(NUM_CS)`
(WL:229-238). With `NUM_CS` 1 a select of 0 selects chip select 0 and a
select of 1 selects none.

All three outputs are flops on `aclk` (WL:240-269). They go to the DFI plane
as `w_wl_req_cs_n`, `w_wl_mode_cs_n` and `w_wl_strobe` (SC:1431-1434,
SC:1540-1542), which synchronizes the two levels and carries the strobe
through a pulse synchronizer to `dfi_clk`. The answer comes back the other
way: `dfi_prime_dq_i` and `dfi_phylvl_ack_cs_n_i` are synchronized to `aclk`
in the DFI plane and enter the training plane as `wrlvl_prime_dq_i` and
`dfi_phylvl_ack_cs_n_i` (SC:1432, SC:1435, SC:1543-1544).

### On the Genesys2 rig

The rig leaves the leveling pins unconnected: the two request outputs and
the strobe are open, the acknowledge is tied high (inactive) and the prime
DQ input is tied to 0 (CM:474-481). The rig's PHY is leveled from the host
through the PHY's own registers (CM:474-476). So `u_wrlvl` is built on the
board and has no effect there.

## Interfaces

| Group | Signals | Neighbour | Source |
|---|---|---|---|
| Clock, reset | `mc_clk` = `aclk`, `mc_rst_n` = `aresetn` | core | SC:1408-1409 |
| Run gates | `init_done_i`, `memtype_i` | init sequencer; `PHY_TIMING.memtype` | SC:1410-1411, ST:426 |
| ZQ configuration | `zq_enable_i`, `zq_interval_i` [31:0], `t_zqcs_i` [15:0], `zq_placement_i` [1:0], `zq_overdue_max_i` [12:0] | CSR block | SC:1412-1416, ST:653-657 |
| ZQ command channel | `zq_req_o`, `zq_grant_i` | scheduler plane ZQ port | SC:1417-1418, SC:1396-1397 |
| ZQ status | `zq_busy_o`, `zq_total_o` [15:0], `zq_interval_cnt_o` [31:0], `zq_overdue_o` | CSR block; Ocelus plane (`zq_overdue_o`) | SC:1419-1422, SC:1644 |
| Leveling mode | `wrlvl_en_i` | mode-register shadow, MR1[7] | SC:1423, SC:1052 |
| Leveling controls | `wrlvl_strobe_i`, `wrlvl_cs_sel_i` [3:0], `t_wldqsen_i`, `t_wlmrd_i`, `t_wlmrd_max_i`, `t_wlo_i`, `t_wloe_i` (16 bits each) | CSR block | SC:1424-1430, ST:663-669 |
| Leveling pins, `aclk` side | `dfi_phylvl_req_cs_n_o`, `dfi_phy_wrlvl_cs_n_o`, `dfi_wrlvl_strobe_o`, `dfi_phylvl_ack_cs_n_i`, `wrlvl_prime_dq_i` | DFI plane write-leveling crossing | SC:1431-1435 |
| Leveling status | `wrlvl_result_valid_o`, `wrlvl_result_o`, `wrlvl_attempts_o` [15:0], `wrlvl_flips_o` [15:0], `wrlvl_timeout_o`, `wrlvl_ever_done_o`, `wrlvl_state_o` [2:0] | CSR block | SC:1436-1442, ST:319-325 |

: Table 13.7: Interfaces of `u_train_plane`

The plane has no data-path interface and no interface to the store.

## CSR fields that drive the plane

| Register | Offset | Field | Bits | Reset | Drives or reads | Source |
|---|---|---|---|---|---|---|
| `ZQ_CFG` | 0x0C4 | `zq_enable` | 0 | 0 | `zq_enable_i`: periodic ZQCS on | RDL:540, ST:653 |
| `ZQ_CFG` | 0x0C4 | `placement` | 2:1 | 0 | `zq_placement_i`; 1 = defer under demand, inert in scoria | RDL:541, ST:656 |
| `ZQ_CFG` | 0x0C4 | `overdue_max` | 15:3 | 0 | `zq_overdue_max_i`: deferral cap, inert in scoria | RDL:542, ST:657 |
| `ZQ_CFG` | 0x0C4 | `t_zqcs` | 31:16 | 16 | `t_zqcs_i`: the hold in `u_zq` and the pick core's command block | RDL:543, ST:655, SC:1398, SC:1414 |
| `ZQ_INTERVAL` | 0x0C8 | `zq_interval` | 31:0 | 0 | `zq_interval_i`; 0 = disabled | RDL:549, ST:654 |
| `ZQ_STATUS` | 0x0CC | `zqcs_total` | 15:0 | read-only | `zq_total_o` | RDL:555, ST:314 |
| `ZQ_STATUS` | 0x0CC | `zq_busy` | 16 | read-only | `zq_busy_o` | RDL:556, ST:315 |
| `ZQ_STATUS` | 0x0CC | `zq_overdue` | 17 | read-only | `zq_overdue_o` | RDL:557, ST:316 |
| `ZQ_OBS_INTERVAL` | 0x0FC | `zq_interval_cnt` | 31:0 | read-only | `zq_interval_cnt_o` | RDL:621, ST:317 |
| `WRLVL_CFG` | 0x0D0 | `wrlvl_strobe` | 0 | 0, single pulse | `wrlvl_strobe_i` | RDL:568, ST:663 |
| `WRLVL_CFG` | 0x0D0 | `wrlvl_cs_sel` | 7:4 | 0 | `wrlvl_cs_sel_i` | RDL:569, ST:664 |
| `WRLVL_TIMING0` | 0x0D4 | `t_wldqsen` | 15:0 | 7 | `t_wldqsen_i` | RDL:575, ST:665 |
| `WRLVL_TIMING0` | 0x0D4 | `t_wlmrd` | 31:16 | 11 | `t_wlmrd_i` | RDL:576, ST:666 |
| `WRLVL_TIMING1` | 0x0D8 | `t_wlmrd_max` | 15:0 | 4096 | `t_wlmrd_max_i`; 0 = no timeout | RDL:582, ST:667 |
| `WRLVL_TIMING1` | 0x0D8 | `t_wlo` | 31:16 | 2 | `t_wlo_i` | RDL:583, ST:668 |
| `WRLVL_TIMING2` | 0x0DC | `t_wloe` | 15:0 | 1 | `t_wloe_i`; not read by the RTL | RDL:589, ST:669, WL:82 |
| `WRLVL_STATUS0` | 0x0F4 | `wrlvl_attempts` | 15:0 | read-only | `wrlvl_attempts_o` | RDL:595, ST:319 |
| `WRLVL_STATUS0` | 0x0F4 | `wrlvl_flips` | 31:16 | read-only | `wrlvl_flips_o` | RDL:596, ST:320 |
| `WRLVL_STATUS1` | 0x0F8 | `wrlvl_result` | 0 | read-only | `wrlvl_result_o` | RDL:602, ST:321 |
| `WRLVL_STATUS1` | 0x0F8 | `wrlvl_result_valid` | 1 | read-only | `wrlvl_result_valid_o` | RDL:603, ST:322 |
| `WRLVL_STATUS1` | 0x0F8 | `wrlvl_timeout` | 2 | read-only | `wrlvl_timeout_o` | RDL:604, ST:323 |
| `WRLVL_STATUS1` | 0x0F8 | `wrlvl_ever_done` | 3 | read-only | `wrlvl_ever_done_o` | RDL:605, ST:324 |
| `WRLVL_STATUS1` | 0x0F8 | `wrlvl_state` | 6:4 | read-only | `wrlvl_state_o` (Table 13.4) | RDL:606, ST:325 |
| `WRLVL_STATUS1` | 0x0F8 | `wrlvl_en` | 16 | read-only | the shadow's MR1[7] | RDL:608, ST:327 |
| `MR1` | 0x024 | `VAL` bit 7 | 7 | 0 (`VAL` resets to 0x0006) | enters leveling mode through the init MRS chain | RDL:338, MR:243 |

: Table 13.8: CSR fields of the training plane

`WRLVL_STATUS0`, `WRLVL_STATUS1` and `ZQ_OBS_INTERVAL` were at `0x0E0`,
`0x0E4` and `0x0E8` until memory-controllers MC-063; those offsets are now
holes in scoria's map (the registers chapter, Table 17.6).

`WRLVL_STATUS1` also carries `mr_wr`, the shadow's write-recovery decode
(ST:326); it is a mode-register field, described in the init chapter.

With the reset values the plane does nothing: `zq_enable` and `zq_interval`
are 0, and MR1 bit 7 is 0.

## Verification

The scoria core testbench holds `zq_enable_i`, `zq_interval_i` and
`wrlvl_strobe_i` at 0
(`research-ip/scoria-ddr3-lpddr3/dv/tbclasses/scoria_core_tb.py`, lines
335-338 of that file), and no test file under
`research-ip/scoria-ddr3-lpddr3/dv/tests/top/` names a ZQ or leveling
control. In scoria's own suites the plane is built and idle. The two
children have unit tests in the common-ip suite:
`common-ip/dv/tests/fub/test_mc_xddr3_zq_ctrl.py` and
`common-ip/dv/tests/fub/test_mc_xddr3_wrlvl_ifc.py`. On the Genesys2 rig the
leveling pins are unconnected (above).

## Open questions

Found by reading the RTL; none is confirmed by a simulation.

1. **ZQCS deferral and the overdue flag are inert.** The plane ties the ZQ
   controller's `demand_i` to 0 (TP:106). The controller enters `ZQ_DEFER`
   only on `placement_i == 1 && demand_i` (ZQ:152) and sets the overdue flag
   in `ZQ_REQ` only on `demand_i` (ZQ:176-178). So `ZQ_CFG.placement` and
   `ZQ_CFG.overdue_max` have no effect, `ZQ_STATUS.zq_overdue` always reads
   0 and the Ocelus event `ev_zq_overdue_i` (SC:1644) never fires. The core
   has a demand signal, `w_demand` (SC:1061), that it gives to the refresh
   controller only (SC:1082). The comment at TP:106, "mc_xddr3_zq_ctrl does
   not use demand", contradicts ZQ:152, ZQ:176 and ZQ:194.
2. **The leveling acknowledge is not read.** `dfi_phylvl_ack_cs_n_i` is
   synchronized in the DFI plane (DP:478-483, DP:490) and connected to
   `u_wrlvl` (TP:132), where no logic reads it (WL:86). The module header
   says it sequences "the DFI v3.1 per-CS leveling handshake" (WL:28). As
   built, the request is raised and the windows run on timers whether or not
   the PHY acknowledges.
3. **The way into leveling mode.** `wrlvl_en_i` follows MR1[7] of the
   shadow, which only the init MRS chain writes (SC:1036-1044). Entering and
   leaving leveling mode therefore takes two full init restarts. Is that the
   intended flow, or is a run-time MRS path missing?
4. **The chip-select guard fails for two or more chip selects.** The guard
   is `cs_sel_i < CSW'(NUM_CS)` (WL:235). With `NUM_CS` 2, `CSW` is 1 and
   `CSW'(2)` is 0; with `NUM_CS` 4, `CSW` is 2 and `CSW'(4)` is 0. The
   comparison is then never true and no chip select is ever requested.
   scoria's default `NUM_CS` 1 is not affected (`CSW'(1)` is 1).
5. **`t_zqcs` 0 and the registered request.** `zq_req_o` is registered
   (ZQ:223), so it is still high in the cycle after the grant. With `t_zqcs`
   above 0 the pick core's tZQCS block (AB:877-879, AB:1748) keeps that
   cycle from issuing a second ZQCS. With `ZQ_CFG.t_zqcs` 0 the block never
   loads (AB:879), and nothing in the files read for this chapter stops a
   second ZQCS in that cycle. The reset value 16 avoids it.
6. **ZQCS waits for the banks to close by themselves.** The pick core issues
   the ZQCS override only while `w_maint_safe` holds, which needs every bank
   closed (AB:1748, AB:1807-1809). For a refresh request the same chain
   issues a PRE to close the open banks (AB:1784-1806); the ZQ branch has no
   such PRE. Under traffic that keeps a bank open the request waits, with no
   bound in the RTL read here, and the flag that would report it is inert
   (question 1). The record store leaves rows open after a record drains
   (`scoria_core.sv:946-947`), which makes this more likely than on a store
   that closes on drain.
7. **The reset `t_wlo` is shorter than the leveling round trip.** After a
   strobe accepted in cycle N, `u_wrlvl` samples the prime DQ in cycle
   N + 1 + `t_wlo` (WL:167-169, WL:198-202), which is N + 3 at the reset
   value 2 (RDL:583). The strobe reaches the DFI pin no earlier than N + 5:
   one output flop in `u_wrlvl` (WL:260), then the pulse synchronizer's
   toggle flop and three synchronizer flops
   (`rtl/cdc/sync_pulse.sv:161-206`, a repository-root path). The answer
   then takes three more flops back (DP:484-489). `t_wlo` has to be
   programmed to cover the crossing; the comment at DP:493-497 says tWLO "is
   orders of magnitude longer than this crossing", which the reset value is
   not.
8. **Most of `u_shell` is unused.** The command mux outputs are open
   (TP:175-180), slot 1 is tied off (TP:148-149), and the three calibration
   synchronizers have constant inputs and open outputs (TP:181-188). The one
   live term is `slot_grant_o[0]` (TS:80-85). The plane could take the
   scheduler's grant directly.
9. **Stale header text.** ZQ:10-11 and WL:10-11 say the blocks are "NEW in
   scoria" and name `scoria_has` chapters; ZQ:17-20 describes a "source tag"
   on a shared request interface, and there is none: the scheduler has a
   dedicated ZQ port (SC:1396-1397). ZQ:29-32 says tZQCS is enforced "by
   holding off the NEXT interval, not by blocking traffic"; the pick core
   also blocks demand for tZQCS (AB:868-871). ZQ:119-120 says the scheduler
   gates `enable_i` on `init_done`; the gate is in the training plane
   (TP:98). TP:8 calls the wrapped module "the common mc_training_plane
   shell"; the module is `mc_training_shell` (TP:160). RDL:563 names
   `scoria_wrlvl_ifc`; the module is `mc_xddr3_wrlvl_ifc`.
