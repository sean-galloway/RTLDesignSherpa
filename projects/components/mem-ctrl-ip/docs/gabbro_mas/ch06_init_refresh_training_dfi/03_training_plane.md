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


# The Training Plane, `u_train_plane` (`mc_xddr3_training_plane`)

## Block diagram

### Figure 12.1: gabbro training plane u_train_plane on the Genesys2 board build: ZQCS scheduling on the left, write leveling on the right

![gabbro training plane u_train_plane on the Genesys2 board build: ZQCS scheduling on the left, write leveling on the right](../assets/graphviz/64_gabbro_training_plane.png)

**Source:** [64_gabbro_training_plane.dot](../assets/graphviz/64_gabbro_training_plane.dot)

The plane holds two independent clients, drawn as two columns. The left column is ZQCS: the run gate, the ZQCS controller `u_zq` and the grant decode in `u_shell`. The request leaves from a flop of `u_zq` straight to the scheduler plane's ZQ port (the heavy edge); the grant comes back combinationally through `u_shell` (dashed). The right column is write leveling: the window sequencer `u_wrlvl`, its pin flops, which drive the leveling request, the mode and the DQS strobe, and its result capture, which samples the prime DQ bit coming back (green).

Everything in the plane is on the controller clock. On the Genesys2 board build (`DFI_CDC_EN` 0) the DFI clock is the same clock; the write-leveling synchronizers in the DFI plane are built all the same (Chapter 13), and the rig leaves the PHY side of them unconnected (see "On the board"). In the `gabbro_core` default (`DFI_CDC_EN` 1) the plane is identical and only the far side of those synchronizers moves to `dfi_clk`. The dashed box on the left is the shell's calibration crossing, built and tied off.

The three sub-blocks have their own figures: `u_zq` in Figure 12.2, `u_wrlvl` in Figure 12.3 and `u_shell` in Figure 12.4.

This chapter covers `u_train_plane`, the one `mc_xddr3_training_plane` that
`gabbro_core` instantiates. It holds the two DDR3 training clients gabbro
builds: the periodic ZQ short calibration (ZQCS) and the write-leveling
interface. It lists what gabbro builds of the plane, every child, the
interfaces, the behaviour and the CSR fields. The shared training shell the
plane wraps is described in the common MAS
([common MAS, the training plane](../../shared_mas/ch_training_plane_shell/01_training_plane_shell.md)).

gabbro's training plane is not granite's. granite builds `mc_training_plane`
with two LPDDR2 clients (ZQ by mode-register write, DQ calibration) and sends
their commands through the scheduler's maintenance port. gabbro builds the
DDR3 wrapper: its ZQ client uses the scheduler's own ZQ port, write leveling
uses no command at all, and the scheduler's maintenance port is tied off
(GC:1212-1221). Nothing in this chapter is carried from the granite MAS.

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`, read at commit ae51a748f with the fixes of 2026-12-27 applied and the scheduler settings file and the scheduler convergence (memory-controllers MC-063) of 2026-12-28 added (the documented
tree, [Document information](../ch00_front_matter/00_document_info.md)). Paths
that start `rtl/` or `projects/` are repository-root paths.

Short path names used in this chapter:

- GC = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv`
- GT = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv`
- GP = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv`
- RDL = `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl`
- TP = `common-ip/rtl/macro/mc_xddr3_training_plane.sv`
- ZQ = `common-ip/rtl/fub/mc_xddr3_zq_ctrl.sv`
- WL = `common-ip/rtl/fub/mc_xddr3_wrlvl_ifc.sv`
- TS = `common-ip/rtl/macro/mc_training_shell.sv`
- MR = `common-ip/rtl/fub/mc_xddr3_mode_register.sv`
- AB = `common-ip/rtl/fub/mc_cmd_arb_bank.sv`
- DP = `common-ip/rtl/macro/mc_dfi_3p1_plane.sv`
- CM = `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv`

## Purpose in gabbro

The training plane does the DDR3 work that runs after init:

- **Periodic ZQCS.** A countdown asks the scheduler for one ZQ short
  calibration per interval and waits for the grant. It never preempts
  (ZQ:22, ZQ:165-179). The long calibration at power-up (ZQCL) is not here:
  the init sequencer issues it as an init command (GC:889, chapter 10).
- **Write leveling, the interface only.** The plane sequences the JESD79-3
  leveling windows, drives the DFI 3.1 per-chip-select leveling request, emits
  one DQS strobe per host pulse and samples the DRAM's answer on the prime DQ
  bit. The search over delay taps is host software's (WL:13-26).

Neither client drives the DRAM command bus. ZQCS is issued by the scheduler
on the plane's request; write leveling uses the DFI training pins, which
pass through the write-leveling synchronizers inside the DFI plane
(chapter 13). On the Genesys2 board build both sides of those synchronizers
are the one controller clock; with `DFI_CDC_EN` 1 the far side is `dfi_clk`.

## Instance and parameters

The instance is `gabbro_core.u_train_plane` (GC:1244-1283). The module file
is TP.

| Parameter | Value in gabbro | Source |
|---|---|---|
| `NUM_CS` | `NUM_CS` = `NUM_RANKS` = 1 | GC:1245, GC:66, GP:31 |
| `CSW` | `(NUM_CS > 1) ? $clog2(NUM_CS) : 1` = 1 | GC:1246 |

: Table 12.1: Parameters of `u_train_plane`

The plane has no build option that removes a client: both `u_zq` and
`u_wrlvl` are always built (TP:100-143). Its clock and reset are `aclk` and
`aresetn` (GC:1248-1249); the whole plane is in the controller clock domain.
`memtype_i` is the core's constant `MEMTYPE_DDR3` (GC:397, GC:1251).

The Genesys2 rig builds the plane at the same values (`NUM_RANKS` 1; CM:673).

## Hierarchy

| Instance path | Module | File | Built in gabbro |
|---|---|---|---|
| `u_train_plane` | `mc_xddr3_training_plane` | TP | Yes, always (GC:1244) |
| `u_train_plane.u_zq` | `mc_xddr3_zq_ctrl` | ZQ | Yes, always (TP:100-115) |
| `u_train_plane.u_wrlvl` | `mc_xddr3_wrlvl_ifc` | WL | Yes, always (TP:117-143) |
| `u_train_plane.u_shell` | `mc_training_shell` | TS | Yes, always (TP:160-189); only its grant decode is used |
| `u_train_plane.u_shell.u_expect_sync` | `sync_pulse` (3 stages) | `rtl/cdc/sync_pulse.sv` | Instantiated with a constant 0 input (TS:90-97, TP:183) |
| `u_train_plane.u_shell.u_data_sync` | `cdc_synchronizer` (3 flops, 1 bit) | `rtl/cdc/cdc_synchronizer.sv` | Instantiated with a constant 0 input (TS:99-104, TP:165, TP:185) |
| `u_train_plane.u_shell.u_valid_sync` | `sync_pulse` (3 stages) | `rtl/cdc/sync_pulse.sv` | Instantiated with a constant 0 input (TS:106-113, TP:186) |

: Table 12.2: Every instance in gabbro's training plane

The plane's own logic outside the children is one gate and the slot map: the
ZQ run enable (TP:97-98) and the slot assignment that puts ZQ on shell slot 0
and ties slot 1 off (TP:148-155).

### `u_zq`, the ZQCS controller

### Figure 12.2: gabbro ZQCS controller u_zq (mc_xddr3_zq_ctrl) on the Genesys2 board build: the interval countdown, the request and the tZQCS hold

![gabbro ZQCS controller u_zq (mc_xddr3_zq_ctrl) on the Genesys2 board build: the interval countdown, the request and the tZQCS hold](../assets/graphviz/71_gabbro_zq_ctrl.png)

**Source:** [71_gabbro_zq_ctrl.dot](../assets/graphviz/71_gabbro_zq_ctrl.dot)

The centre column is the request path: the plane's run gate, the run condition (the gate and a non-zero interval), the sequencer, and the output flops that turn "the state is REQ" into the ZQCS request one cycle later. The interval counter on the left tells the sequencer when the interval has run out and is reloaded when the hold ends; the hold counter on the right is loaded with `t_zqcs` on the grant and tells the sequencer when to go back to IDLE. The grant comes up dashed from the bar.

The dashed box is the deferral state. `r_defer_cnt` and `r_overdue` are built, but both need the demand input, which the plane ties to 0, so neither ever changes in gabbro (open question 1).

`mc_xddr3_zq_ctrl` is a four-state sequencer (ZQ:87-92).

| State | Value | Meaning | Leaves when |
|---|---|---|---|
| `ZQ_IDLE` | 0 | counting the interval down | the count reaches 0 (ZQ:149-163) |
| `ZQ_REQ` | 1 | request raised, waiting for the grant | `zq_grant_i` (ZQ:165-179) |
| `ZQ_HOLD` | 2 | granted; holding `t_zqcs` + 1 cycles before the reload | the hold count, loaded with `t_zqcs` on the grant (ZQ:174), reads 0 (ZQ:181-188) |
| `ZQ_DEFER` | 3 | interval expired with demand high; deferring | demand drops, the placement changes, or the deferral cap is reached (ZQ:190-205) |

: Table 12.3: States of `mc_xddr3_zq_ctrl`

It runs only while `enable_i` is high and the interval is not 0
(ZQ:104-108). In gabbro `enable_i` is `zq_enable_i && init_done_i &&
(memtype_i == MEMTYPE_DDR3)` (TP:97-98), so the countdown starts at
`init_done`. While it is not running, and on the first cycle out of reset,
the state is parked in `ZQ_IDLE` and the interval register is reloaded from
the CSR every cycle, so enabling it never fires at once (ZQ:139-146). The
interval register resets to 0 and is seeded on the first cycle, not in the
reset branch, so that it does not load a non-constant into an asynchronous
reset (ZQ:129-134).

Every output is a flop (ZQ:215-229): `zq_req_o` is `r_state == ZQ_REQ` one
cycle later, `obs_busy_o` is `r_state == ZQ_HOLD` one cycle later, and the
count, interval and overdue outputs are the registers one cycle later.

`demand_i` is tied to 0 where the plane instantiates the controller (TP:106).
The consequences are listed under "Open questions and stale comments".

### `u_wrlvl`, the write-leveling interface

### Figure 12.3: gabbro write-leveling interface u_wrlvl (mc_xddr3_wrlvl_ifc) on the Genesys2 board build: the windows, one DQS strobe per host pulse and the sampled answer

![gabbro write-leveling interface u_wrlvl (mc_xddr3_wrlvl_ifc) on the Genesys2 board build: the windows, one DQS strobe per host pulse and the sampled answer](../assets/graphviz/72_gabbro_wrlvl_ifc.png)

**Source:** [72_gabbro_wrlvl_ifc.dot](../assets/graphviz/72_gabbro_wrlvl_ifc.dot)

The sequencer in the centre is driven by two inputs from the top: the leveling-mode level from the mode-register shadow and the host's strobe pulse. The counters on the left time each window and the host's inactivity. The right column is the pin path: the chip-select one-hot decode and the pin flops, which hold the request and mode levels and emit the one-cycle DQS strobe (the heavy edge to the bar).

The answer comes back up green on the left: the prime DQ level, already synchronized in the DFI plane, is sampled into the result register at the end of `t_wlo`. The result, the counts and the flags leave through the status flops. The per-chip-select acknowledge arrives beside the prime DQ and is not read (open question 2). On the Genesys2 rig the PHY side of these pins is not connected, so the block runs on the board with no effect.

`mc_xddr3_wrlvl_ifc` is a six-state window sequencer (WL:106-113). It holds
no delay-tap search. The state value is what `WRLVL_STATUS1.wrlvl_state`
reads (WL:267, GT:530).

| State | Value | Meaning | Leaves when |
|---|---|---|---|
| `WL_OFF` | 0 | the DRAM is not in leveling mode (`wrlvl_en_i` 0) | `wrlvl_en_i` rises: to `WL_DQSEN`, loading `t_wldqsen` (WL:150-156) |
| `WL_DQSEN` | 1 | tWLDQSEN: before DQS may be driven | the count reaches 0: to `WL_MRD`, loading `t_wlmrd` (WL:158-161) |
| `WL_MRD` | 2 | tWLMRD: before the first DQS pulse | the count reaches 0 (WL:163-164) |
| `WL_READY` | 3 | armed, waiting for a host strobe | a strobe: to `WL_WAIT_WLO`, loading `t_wlo`; or the timeout: to `WL_TIMEOUT` (WL:166-195) |
| `WL_WAIT_WLO` | 4 | strobe sent, waiting tWLO for the answer | the count reaches 0: sample, back to `WL_READY` (WL:197-213) |
| `WL_TIMEOUT` | 5 | armed and not strobed for `t_wlmrd_max` | only when `wrlvl_en_i` falls (WL:215-218, WL:138-145) |

: Table 12.4: States of `mc_xddr3_wrlvl_ifc`, the encoding of `WRLVL_STATUS1.wrlvl_state`

Each window lasts its CSR value plus one cycle: the count is loaded with the
value and the state leaves on the cycle the count reads 0 (WL:158-164,
WL:198-212).

### `u_shell`, the training shell

### Figure 12.4: gabbro training shell u_shell (mc_training_shell) on the Genesys2 board build: two slots, of which only the slot 0 grant decode is used

![gabbro training shell u_shell (mc_training_shell) on the Genesys2 board build: two slots, of which only the slot 0 grant decode is used](../assets/graphviz/73_gabbro_training_shell.png)

**Source:** [73_gabbro_training_shell.dot](../assets/graphviz/73_gabbro_training_shell.dot)

Read the centre column: slot 0 carries the ZQCS request from `u_zq`, the fixed-priority select picks slot 0 (slot 1 is tied off, so the select is always 0), and the grant decode ANDs the slot's request with the scheduler's ZQ grant. That one AND is the whole live function of the shell in gabbro: the scheduler's grant enters at the bar and leaves as the ZQ grant to `u_zq` in the same cycle, with no flop.

Everything dashed is built and carries nothing: the maintenance command mux, whose outputs are left open because the ZQ request goes to the scheduler straight from `u_zq`, and the three calibration CDC cells on the left, whose inputs are constant 0 and whose two clocks are both the controller clock in every gabbro build.

`mc_training_shell` is the family's fixed-priority maintenance-slot shell.
gabbro's plane instantiates it with two slots and hard-coded widths (`BKW` 3,
`ROW_WIDTH` 14, `EXTRA_WIDTH` 1, `CAL_DATA_WIDTH` 1; TP:160-165). These
widths do not follow gabbro's `ROW_WIDTH` 15, which does not matter here:
the slot bank, row and extra buses are all 0 (TP:150-152) and the shell's
command outputs are left open (TP:175-180).

The one function of the shell that gabbro uses is the grant decode. The
scheduler's `zq_grant_o` enters as `trn_cmd_grant_i` (TP:176) and comes back
as `slot_grant_o[0]` = `slot_req_i[0] && trn_cmd_grant_i && (w_sel == 0)`
(TS:80-85), which is the ZQ controller's `zq_grant_i` (TP:154, TP:110). With
slot 1 tied to 0 (TP:148), `w_sel` is always 0 (TS:67-72), so the grant
reaches the controller whenever its request is up.

The shell's calibration-data crossing is tied off: both clocks are `mc_clk`,
the inputs are constants and the outputs are open (TP:181-188). The three
synchronizers are instantiated but carry nothing.

## ZQCS: from the interval to the wire

The sequence for one periodic calibration:

1. `u_zq` counts `ZQ_INTERVAL.zq_interval` controller cycles in `ZQ_IDLE`
   (ZQ:160-162). At 0 it moves to `ZQ_REQ` (ZQ:156-159; the deferral branch
   at ZQ:152-155 needs `demand_i`, which is 0).
2. `zq_req_o` rises one cycle later (ZQ:223) and leaves the plane on
   `zq_req_o` (TP:155), into the scheduler plane's `zq_req_i` (GC:1236). The
   scheduler plane is built with `HAS_ZQ` 1 (GC:987).
3. The pick core treats the request as an override below init and refresh
   and above the maintenance port (AB:1801-1803). It issues `OP_ZQCS` when
   `w_maint_safe` holds: every bank closed and ready for an ACT, and neither
   the tRFC nor the tZQCS recovery running (AB:1742). `zq_grant_o` is the
   fire of that override (AB:2274). The pick core closes no bank for a ZQCS
   request: it waits until the banks are closed (open question 9).
4. On the grant the pick core loads its tZQCS counter from `ZQ_CFG.t_zqcs`
   and blocks every command until it expires (AB:795-799, AB:862-864,
   AB:866-878, GC:1238). The ZQCS travels the normal command stream to the DFI plane,
   where the formatter drives CS low, RAS high, CAS high, WE low with A10 0
   (chapter 13).
5. The grant returns through the shell to `u_zq` (GC:1237, GC:1258,
   TP:176, TP:154). `u_zq` counts the calibration (`r_total`), moves to
   `ZQ_HOLD` and holds `t_zqcs` + 1 cycles (ZQ:172-175, ZQ:181-188), then
   reloads the interval and returns to `ZQ_IDLE`.

So one period is the interval, plus the wait for the grant, plus the hold;
the hold is counted twice in parallel, once in the pick core (where it blocks
commands) and once in `u_zq` (where it delays the next countdown).

The plane's status outputs, all registered (ZQ:215-229):

| Output | Core port | CSR field | Meaning | Source |
|---|---|---|---|---|
| `zq_busy_o` | `zq_busy_o` | `ZQ_STATUS.zq_busy` | in `ZQ_HOLD` | ZQ:224, GC:1259, GT:520 |
| `zq_total_o` | `zq_total_o` | `ZQ_STATUS.zqcs_total` | grants since reset, 16 bits, wraps | ZQ:175, ZQ:225, GC:1260, GT:519 |
| `zq_interval_cnt_o` | `zq_interval_cnt_o` | `ZQ_OBS_INTERVAL.zq_interval_cnt` | the live countdown | ZQ:226, GC:1261, GT:522 |
| `zq_overdue_o` | `zq_overdue_o` | `ZQ_STATUS.zq_overdue` | interval expired with no grant while demand is up; constant 0 in gabbro (see the open questions) | ZQ:176-178, ZQ:227, GC:1262, GT:521 |

: Table 12.5: ZQ status outputs

`zq_overdue_o` also feeds the Ocelus plane's `ev_zq_overdue_i` (GC:1570,
chapter 15).

The DV cell that covers the path is `zq` in
`perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tests/top/test_gabbro_core.py`
(lines 18-19 and 86 of that file: `zq_en` 1, interval 150). The path is
simulated only: no Genesys2 run turns periodic ZQCS on (see "Measured").

## Write leveling: the sequence

### Entering and leaving leveling mode

The interface follows one signal, `wrlvl_en_i`: the mode-register shadow's
decode of MR1 bit 7 (MR:243, registered at MR:272; GC:533-534, GC:917,
GC:1263). The shadow is written only by the init sequencer's MRS chain
(GC:901-903); its software request port is tied off (GC:905-909). So in
gabbro the DRAM enters leveling mode when an init sequence writes an MR1
value with bit 7 set, and leaves it when a later init sequence writes MR1
with bit 7 clear. The steps for software:

1. Write `MR1.VAL` with bit 7 set, and pulse `CTRL.init_force_restart`
   (RDL:91, GT:777). The init sequence runs again and loads MR1 (chapter 10).
2. Poll `WRLVL_STATUS1.wrlvl_en` (the shadow's bit, GT:532) and
   `WRLVL_STATUS1.wrlvl_state` until the state is `WL_READY` (3).
3. For each delay tap: set the PHY's tap (the PHY's own registers, outside
   gabbro), write `WRLVL_CFG.wrlvl_strobe` 1, wait for the state to return
   to `WL_READY`, and read `WRLVL_STATUS1.wrlvl_result`.
4. Write `MR1.VAL` with bit 7 clear and pulse `CTRL.init_force_restart`
   again.

The RTL has no path that sets MR1 bit 7 without an init restart; whether the
init sequence is the intended way into leveling mode is an open question
below. On the Genesys2 rig this interface is not used at all (see "On the
board").

### Windows

While `wrlvl_en_i` is high the sequencer runs tWLDQSEN, then tWLMRD, then
waits in `WL_READY` (WL:150-164). In `WL_READY` a host strobe starts one
attempt: the attempt counter increments, the tWLO count is loaded, and the
inactivity count restarts (WL:167-186). After tWLO the prime DQ bit is
sampled into `r_result`, `r_result_valid` and `r_ever_done` are set, and a
result that differs from the previous one increments the flip counter
(WL:198-209). tWLOE is not waited on: one bit is sampled (WL:199-201).

A strobe that arrives in any state but `WL_READY` is dropped, not deferred
(WL:257-260): the DFI strobe output is `(r_state == WL_READY) && strobe_i`,
registered.

The timeout is the controller's own bound, since JESD79-3 leaves the maximum
of tWLMRD to the controller (WL:37-42). In `WL_READY`, with
`t_wlmrd_max` not 0, an inactivity count at or above `t_wlmrd_max` moves the
state to `WL_TIMEOUT` and sets the sticky timeout flag (WL:187-194). The
count (`r_since_mrd`, 16 bits) increments on every cycle in leveling mode
(WL:147) and is cleared on entry to leveling mode and on every accepted
strobe (WL:154, WL:186), so it measures the time since entry or since the
host last strobed, whichever is later. The flag clears on the next entry to
leveling mode (WL:155).

When `wrlvl_en_i` falls the state returns to `WL_OFF` and the result-valid
and previous-result flags clear; the attempt and flip counters and
`ever_done` are kept, as the record of the pass (WL:138-145). They clear
only at reset (WL:127-137).

### The DFI 3.1 leveling pins

| Plane output | Value | Source |
|---|---|---|
| `dfi_phylvl_req_cs_n_o` | active low; the selected chip select's bit is 0 while `wrlvl_en_i` is high, all 1 otherwise | WL:255 |
| `dfi_phy_wrlvl_cs_n_o` | the same value: selects write leveling for that chip select | WL:256 |
| `dfi_wrlvl_strobe_o` | one cycle per accepted host strobe | WL:260 |

: Table 12.6: Leveling outputs of `u_wrlvl`

The chip select comes from `WRLVL_CFG.wrlvl_cs_sel` (4 bits), cast to `CSW`
bits (TP:125). With `NUM_CS` 1 the cast keeps bit 0; a value of 1 selects no
chip select, because the one-hot decode is guarded by
`cs_sel_i < NUM_CS` (WL:229-238).

All three outputs are flops in `aclk` (WL:240-269). They go to the DFI
plane, which synchronizes the two levels and carries the strobe through a
pulse synchronizer to `dfi_clk` (GC:1271-1274, GC:1377-1379; chapter 13).
These synchronizers are not conditional on `DFI_CDC_EN` (DP:441-505): the
board build, where `dfi_clk` is `aclk`, still has the three-flop levels and
the pulse synchronizer in the path.
The answer comes back the other way: `dfi_prime_dq_i` and
`dfi_phylvl_ack_cs_n_i` are synchronized to `aclk` in the DFI plane and
enter the training plane as `wrlvl_prime_dq_i` and `dfi_phylvl_ack_cs_n_i`
(GC:1272, GC:1275, GC:1380-1381).

The acknowledge is carried to `u_wrlvl` but not read there: the port
appears only in the module's port list (WL:86). The sequencer advances on
its timers alone.

### On the board

The Genesys2 rig leaves the leveling pins unconnected: the two request
outputs and the strobe are open, the acknowledge is tied high (inactive) and
the prime DQ input is tied to 0 (CM:788-792). The rig's PHY is leveled from
the host through the PHY's own calibration registers
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/host/gabbro_leveling.py`,
lines 3-11 of that file; the saved points are `k7_leveling.json` and, for
the 100 MHz build, `k7_leveling_100mhz.json`, both in
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/results/`).
So `u_wrlvl` is built on the board but has no effect there, and no board
result exercises it.

## Interfaces

| Group | Signals | Neighbour | Source |
|---|---|---|---|
| Clock, reset | `mc_clk` = `aclk`, `mc_rst_n` = `aresetn` | core | GC:1248-1249 |
| Run gates | `init_done_i`, `memtype_i` (constant DDR3) | init sequencer, core | GC:1250-1251 |
| ZQ configuration | `zq_enable_i`, `zq_interval_i` [31:0], `t_zqcs_i` [15:0], `zq_placement_i` [1:0], `zq_overdue_max_i` [12:0] | CSR block | GC:1252-1256 |
| ZQ command channel | `zq_req_o`, `zq_grant_i` | scheduler plane ZQ port | GC:1257-1258, GC:1236-1237 |
| ZQ status | `zq_busy_o`, `zq_total_o` [15:0], `zq_interval_cnt_o` [31:0], `zq_overdue_o` | CSR block; Ocelus plane (`zq_overdue_o`) | GC:1259-1262, GC:1570 |
| Leveling mode | `wrlvl_en_i` | mode-register shadow, MR1[7] | GC:1263, GC:917 |
| Leveling controls | `wrlvl_strobe_i`, `wrlvl_cs_sel_i` [3:0], `t_wldqsen_i`, `t_wlmrd_i`, `t_wlmrd_max_i`, `t_wlo_i`, `t_wloe_i` (16 bits each) | CSR block | GC:1264-1270 |
| Leveling pins, `aclk` side | `dfi_phylvl_req_cs_n_o`, `dfi_phy_wrlvl_cs_n_o`, `dfi_wrlvl_strobe_o`, `dfi_phylvl_ack_cs_n_i`, `wrlvl_prime_dq_i` | DFI plane write-leveling crossing | GC:1271-1275 |
| Leveling status | `wrlvl_result_valid_o`, `wrlvl_result_o`, `wrlvl_attempts_o` [15:0], `wrlvl_flips_o` [15:0], `wrlvl_timeout_o`, `wrlvl_ever_done_o`, `wrlvl_state_o` [2:0] | CSR block | GC:1276-1282 |

: Table 12.7: Interfaces of `u_train_plane`

The plane has no data-path interface and no interface to the store.

## CSR fields that drive the plane

All fields are in `gabbro_csr` (chapter 16). The timer resets are counts of
the 100 MHz controller clock (GP:52).

| Register | Offset | Field | Bits | Reset | Drives or reads | Source |
|---|---|---|---|---|---|---|
| `ZQ_CFG` | 0x0C4 | `zq_enable` | 0 | 0 | `zq_en_i`: periodic ZQCS on | RDL:404, GT:798 |
| `ZQ_CFG` | 0x0C4 | `placement` | 2:1 | 0 | `zq_placement_i`; 1 = defer under demand, inert in gabbro | RDL:405, GT:801 |
| `ZQ_CFG` | 0x0C4 | `overdue_max` | 15:3 | 0 | `zq_overdue_max_i`: deferral cap, inert in gabbro | RDL:406, GT:802 |
| `ZQ_CFG` | 0x0C4 | `t_zqcs` | 31:16 | 16 | `t_zqcs_i`: the hold in `u_zq` and the pick core's command block | RDL:407, GT:800, GC:1238, GC:1254 |
| `ZQ_INTERVAL` | 0x0C8 | `zq_interval` | 31:0 | 0 | `zq_interval_i`; 0 = disabled | RDL:413, GT:799 |
| `ZQ_STATUS` | 0x0CC | `zqcs_total` | 15:0 | read-only | `zq_total_o` | RDL:419, GT:519 |
| `ZQ_STATUS` | 0x0CC | `zq_busy` | 16 | read-only | `zq_busy_o` | RDL:420, GT:520 |
| `ZQ_STATUS` | 0x0CC | `zq_overdue` | 17 | read-only | `zq_overdue_o` | RDL:421, GT:521 |
| `ZQ_OBS_INTERVAL` | 0x0FC | `zq_interval_cnt` | 31:0 | read-only | `zq_interval_cnt_o` | RDL:429, GT:522 |
| `WRLVL_CFG` | 0x0D0 | `wrlvl_strobe` | 0 | 0, single pulse | `wrlvl_strobe_i` | RDL:443, GT:808 |
| `WRLVL_CFG` | 0x0D0 | `wrlvl_cs_sel` | 7:4 | 0 | `wrlvl_cs_sel_i` | RDL:445, GT:809 |
| `WRLVL_TIMING0` | 0x0D4 | `t_wldqsen` | 15:0 | 7 | `t_wldqsen_i` | RDL:452, GT:810 |
| `WRLVL_TIMING0` | 0x0D4 | `t_wlmrd` | 31:16 | 11 | `t_wlmrd_i` | RDL:453, GT:811 |
| `WRLVL_TIMING1` | 0x0D8 | `t_wlmrd_max` | 15:0 | 4096 | `t_wlmrd_max_i`; 0 = no timeout | RDL:461, GT:812 |
| `WRLVL_TIMING1` | 0x0D8 | `t_wlo` | 31:16 | 2 | `t_wlo_i` | RDL:462, GT:813 |
| `WRLVL_TIMING2` | 0x0DC | `t_wloe` | 15:0 | 1 | `t_wloe_i`; not read by the RTL | RDL:469, GT:814, WL:82 |
| `WRLVL_STATUS0` | 0x0F4 | `wrlvl_attempts` | 15:0 | read-only | `wrlvl_attempts_o` | RDL:477, GT:524 |
| `WRLVL_STATUS0` | 0x0F4 | `wrlvl_flips` | 31:16 | read-only | `wrlvl_flips_o` | RDL:478, GT:525 |
| `WRLVL_STATUS1` | 0x0F8 | `wrlvl_result` | 0 | read-only | `wrlvl_result_o` | RDL:485, GT:526 |
| `WRLVL_STATUS1` | 0x0F8 | `wrlvl_result_valid` | 1 | read-only | `wrlvl_result_valid_o` | RDL:486, GT:527 |
| `WRLVL_STATUS1` | 0x0F8 | `wrlvl_timeout` | 2 | read-only | `wrlvl_timeout_o` | RDL:487, GT:528 |
| `WRLVL_STATUS1` | 0x0F8 | `wrlvl_ever_done` | 3 | read-only | `wrlvl_ever_done_o` | RDL:488, GT:529 |
| `WRLVL_STATUS1` | 0x0F8 | `wrlvl_state` | 6:4 | read-only | `wrlvl_state_o` (Table 12.4) | RDL:489, GT:530 |
| `WRLVL_STATUS1` | 0x0F8 | `wrlvl_en` | 16 | read-only | the shadow's MR1[7] | RDL:493, GT:532 |
| `MR1` | 0x024 | `VAL` bit 7 | 7 | 0 (`VAL` resets to 0x0006) | enters leveling mode through the init MRS chain | RDL:296, MR:243 |

: Table 12.8: CSR fields of the training plane

The three status registers moved with memory-controllers MC-063:
`WRLVL_STATUS0`, `WRLVL_STATUS1` and `ZQ_OBS_INTERVAL` were at 0x0E0, 0x0E4
and 0x0E8, offsets the DDR2 maps use for other registers, and are now at
0x0F4, 0x0F8 and 0x0FC (Chapter 16, Table 16.36). A host that reads through
the generated register map needs no change.

With the reset values the plane does nothing: `zq_enable` and `zq_interval`
are 0, and MR1 bit 7 is 0.

## Measured

Nothing is measured: no function of this plane has run on a board. What is
board-proven and what is simulated only:

- **Write leveling through `u_wrlvl`: simulated only.** The Genesys2 rig
  does not connect the leveling pins (CM:788-792); the PHY is leveled by the
  host through the PHY's own registers (see "On the board"). The simulation
  is the unit test `common-ip/dv/tests/fub/test_mc_xddr3_wrlvl_ifc.py`; the
  gabbro top-level test reads `WRLVL_STATUS1.wrlvl_en` only
  (`perf-efficient-ip/gabbro-ddr3-lpddr3/dv/tests/top/test_gabbro_top_geared.py`,
  line 211 of that file).
- **Periodic ZQCS: simulated only.** `ZQ_CFG.zq_enable` and `ZQ_INTERVAL`
  reset to 0, and no host program under
  `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/host/` writes either;
  the host programs `ZQ_CFG.t_zqcs` only (`gabbro_device.py`, line 295 of
  that file). The simulations are the `zq` cell of `test_gabbro_core.py`
  (above), the unit test `common-ip/dv/tests/fub/test_mc_xddr3_zq_ctrl.py`
  and `test_gabbro_top_geared.py` (lines 98-99 of that file).
- **Board-proven next to this plane, not in it:** the long calibration
  (ZQCL) the init sequencer issues at power-up runs in every Genesys2 pass
  (chapter 10).

The plane's area in the 2026-12-04 Genesys2 build is in chapter 18: 195 LUT
and 229 flops, of which `u_zq` is 106 LUT and 119 flops and `u_wrlvl` is 89
LUT and 110 flops
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/fpga/reports/utilization_hier.txt:112-114`).

## Open questions and stale comments

Open questions and suspected defects:

1. **ZQCS deferral and the overdue flag are inert.** The plane ties the ZQ
   controller's `demand_i` to 0 (TP:106). The controller enters `ZQ_DEFER`
   only on `placement_i == 1 && demand_i` (ZQ:152), and sets the overdue flag
   in `ZQ_REQ` only on `demand_i` (ZQ:176-178). So in gabbro
   `ZQ_CFG.placement` and `ZQ_CFG.overdue_max` have no effect,
   `ZQ_STATUS.zq_overdue` always reads 0, and the Ocelus event
   `ev_zq_overdue_i` (GC:1570) never fires. The core has a demand signal,
   `w_demand` (GC:929-934), that it gives to the refresh controller only.
   Suspected defect: this is the tie-off already recorded as
   memory-controllers BUG-008 (open,
   `vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/bug/open/BUG-008.md`).
2. **The leveling acknowledge is not read.** `dfi_phylvl_ack_cs_n_i` is
   synchronized in the DFI plane (DP:478-483, DP:490) and connected to
   `u_wrlvl` (TP:132), where no logic reads it (WL:86 is its only
   appearance). The module header says it sequences "the DFI v3.1 per-CS
   leveling handshake" (WL:28). As built the request is raised and the
   windows run on timers whether or not the PHY acknowledges. Suspected
   defect, or a header that claims more than the module does.
3. **The way into leveling mode.** `wrlvl_en_i` follows MR1[7] of the
   shadow, which only the init MRS chain writes (GC:901-909). The RTL
   offers no single MRS outside init. Entering and leaving leveling mode
   therefore takes two full init restarts, each with RESET# driven low
   (RDL:76-89). Is that the intended flow, or is a run-time MRS path
   missing?
4. **`t_zqcs` 0 and the registered request.** `zq_req_o` is registered
   (ZQ:223), so it is still high in the cycle after the grant. With
   `t_zqcs` above 0 the pick core's tZQCS block (AB:871-873, AB:1742) keeps
   that cycle from issuing a second ZQCS. With `ZQ_CFG.t_zqcs` 0 the block
   never loads (AB:873), and nothing in the files read for this chapter
   stops a second ZQCS in that cycle; `u_zq` would be in `ZQ_HOLD` and would
   not count it. Not confirmed by simulation. The reset value 16 avoids it.
5. **`wrlvl_cs_sel` is 4 bits for a 1-bit select.** The cast at TP:125 keeps
   bit 0 at `NUM_CS` 1, so values 2, 4, 6 and so on select chip select 0 and
   odd values select none (WL:235-237). Harmless on a one-rank build.
6. **The shell's hard-coded widths.** `u_shell` is built with `ROW_WIDTH` 14
   and `BKW` 3 (TP:162-163), not the core's 15 and `$clog2(NUM_BANKS)`.
   Nothing reads the affected outputs today (TP:175-180).
7. **Most of `u_shell` is dead logic in gabbro.** The command mux outputs
   are open (TP:175-180, TS:74-78), slot 1 is tied off (TP:148-149), and the
   three calibration synchronizers are built with constant-0 inputs, both
   clocks on `mc_clk` and open outputs (TP:181-188, TS:90-113). The one live
   term is `slot_grant_o[0]` (TS:80-85), which with `w_sel` always 0 reduces
   to `zq_req AND zq_grant`. Synthesis removes it: the hierarchy report of
   the 2026-12-04 Genesys2 build lists `u_zq` and `u_wrlvl` under
   `u_train_plane` and has no `u_shell` row
   (`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/fpga/reports/utilization_hier.txt:112-114`).
   The plane could take the scheduler's grant directly.
8. **The leveling synchronizers are built on the one-clock board build.**
   `mc_dfi_3p1_plane` instantiates the write-leveling synchronizers outside
   any `DFI_CDC_EN` generate (DP:441-505), so the Genesys2 build carries four
   3-flop synchronizers and a pulse synchronizer between two points on the
   same clock, feeding pins the rig leaves unconnected (CM:788-792). Harmless;
   area only.
9. **ZQCS waits for the banks to close by themselves.** The pick core issues
   the ZQCS override only while `w_maint_safe` holds, which needs every bank
   closed (AB:1742, AB:1801-1803). For a refresh request the same override
   chain issues a PRE to close the open banks (AB:1778-1796); the ZQ branch
   has no such PRE, and a pending `zq_req_i` does no more to the demand side
   than end a record lock (AB:2608-2609). So under traffic that keeps a bank open
   the request waits, with no bound in the RTL, and the flag that would
   report it is inert (question 1). Suspected defect; not confirmed by
   simulation, and no board run turns periodic ZQCS on.
10. **The reset `t_wlo` is shorter than the leveling round trip.** After a
    strobe accepted in cycle N, `u_wrlvl` samples the prime DQ in cycle
    N + 1 + `t_wlo` (WL:167-169, WL:198-202), which is N + 3 at the reset
    value 2 (RDL:462). The strobe reaches the DFI pin no earlier than N + 5:
    one output flop in `u_wrlvl` (WL:260), then the pulse synchronizer's
    toggle flop and three synchronizer flops
    (`rtl/cdc/sync_pulse.sv:177-206`). The answer then takes three more
    flops back (DP:484-489). So the earliest sample that can hold the answer
    to that strobe is about N + 8, plus the PHY and DRAM time; at the reset
    value the result read is the level from before the strobe. `t_wlo` has
    to be programmed to cover the crossing. Suspected defect in the reset
    value; found by reading, not simulated, and no board exercises it.

Stale or contradicting comments (the RTL wins):

- TP:106 says "mc_xddr3_zq_ctrl does not use demand". The controller reads
  `demand_i` at ZQ:152, ZQ:176 and ZQ:194.
- ZQ:29-32 says tZQCS is enforced "by holding off the NEXT interval, not by
  blocking traffic". In gabbro the pick core also blocks every command for
  tZQCS after the grant (AB:795-799).
- ZQ:119-120 says "the scheduler additionally gates enable_i on init_done".
  The gate is in the training plane (TP:98).
- ZQ:17-20 says the module presents the same request / grant interface as the
  refresh controller "with a source tag". There is no tag: the scheduler has
  a dedicated ZQ port (GC:1236-1237).
- TP:8 calls the wrapped module "the common mc_training_plane shell". The
  module instantiated is `mc_training_shell` (TP:160).
- ZQ:10-11 and WL:10-11 describe the modules by the controller they were
  first written for; the modules are common-ip blocks that gabbro builds.
- DP:493-497 says tWLO "is orders of magnitude longer than this crossing".
  The reset value of `WRLVL_TIMING1.t_wlo` is 2 cycles (RDL:462), shorter
  than the crossing (open question 10).
- RDL:401-403 describes the ZQ registers as carried from another controller;
  the reset values are what matter here and are in Table 12.8.
