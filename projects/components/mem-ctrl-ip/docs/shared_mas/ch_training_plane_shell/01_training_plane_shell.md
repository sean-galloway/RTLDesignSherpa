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

# The training shell `mc_training_shell` and the DDR3 training plane `mc_xddr3_training_plane`

Every controller's training plane is built on one generic block,
`mc_training_shell`: a fixed-priority select that merges several
maintenance-command sources into one command channel, plus three
synchronizers that carry a calibration capture between `mc_clk` and
`dfi_clk`. Three planes wrap it:

- `mc_training_plane` (DDR2 / LPDDR2: granite and pumice), documented in
  [the DDR2 / LPDDR2 training plane chapter](../ch_training_plane_ddr2/01_training_plane.md)
  and not repeated here;
- `mc_xddr3_training_plane` (DDR3: gabbro and scoria), documented here;
- `mc_xddr4_training_plane` (DDR4 / LPDDR4: andesite and diorite), which moved
  from andesite into common-ip on 2026-12-29 (it was `andesite_training_plane`);
  this chapter records only how it uses the shell. Its own chapter is
  [the DDR4 training plane chapter](../ch_xddr4_training_plane/01_xddr4_training_plane.md).

The architecture context is in the family HAS
([family HAS](../../family_has/family_has_index.md)).

## Block diagram

### Figure TG.1: `mc_training_shell`: the slot select and the calibration synchronizers

![mc_training_shell: the slot select and the calibration synchronizers](../assets/graphviz/trnshell_shell.png)

**Source:** [trnshell_shell.dot](../assets/graphviz/trnshell_shell.dot)

Read it top to bottom. The left column is the command path, all on `mc_clk`
and all combinational: the wrapping plane presents `NUM_SLOTS` slots, the
select takes the lowest-numbered slot that is requesting, and that slot's
command goes out on `trn_cmd_*`; the grant comes back to that slot alone. The
centre and right columns are the calibration sideband: an arm pulse goes from
`mc_clk` to `dfi_clk`, and a captured word with its valid pulse comes back.
The shell has no state of its own apart from the synchronizer flops.

## About this chapter

Every statement is read from the RTL at commit e55f22837. Citations are
`file:line`, with paths relative to `projects/components/mem-ctrl-ip/`.
Short path names used in this chapter:

- SH = `common-ip/rtl/macro/mc_training_shell.sv`
- TP = `common-ip/rtl/macro/mc_training_plane.sv`
- T3 = `common-ip/rtl/macro/mc_xddr3_training_plane.sv`
- ZQ = `common-ip/rtl/fub/mc_xddr3_zq_ctrl.sv`
- WL = `common-ip/rtl/fub/mc_xddr3_wrlvl_ifc.sv`
- AB = `common-ip/rtl/fub/mc_cmd_arb_bank.sv`
- D3 = `common-ip/rtl/macro/mc_dfi_3p1_plane.sv`
- GC = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv`
- PC = `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv`
- BC = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv`
- SC = `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv`
- T4 = `common-ip/rtl/macro/mc_xddr4_training_plane.sv`
- AC = `research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv`
- DC = `perf-efficient-ip/diorite-ddr4-lpddr4/rtl/top/diorite_core.sv`

The chapter has a different chapter number in each book, so its figures and
tables are numbered `TG.n` in this source; each book's build replaces `TG.`
with that book's chapter number.

## Which controller builds what

| Controller | Training plane | Shell instance | Slot 0 | Slot 1 | Command channel | Calibration synchronizers |
|---|---|---|---|---|---|---|
| granite | `mc_training_plane`, GC:1028-1072 | TP:290-319 | LPDDR2 ZQ calibration | LPDDR2 DQ calibration | to the scheduler plane's maintenance port | used, `dfi_clk` is the DFI clock |
| pumice | `mc_training_plane`, PC:1360-1404 | TP:290-319 | as granite | as granite | as granite | as granite |
| gabbro | `mc_xddr3_training_plane`, BC:1244-1283 | T3:160-189 | periodic ZQCS | tied off | `trn_cmd_*` left open; the ZQ request goes on the scheduler's ZQ port | inputs tied 0, `dfi_clk` is `mc_clk` |
| scoria | `mc_xddr3_training_plane`, SC:1404-1443 | T3:160-189 | as gabbro | as gabbro | as gabbro | as gabbro |
| diorite | `mc_xddr4_training_plane`, DC:1255-1327 | T4:331-337 | read leveling (an MRS command); its enable is tied 0 in the core, so the slot never requests (DC:1268) | CA and write-DQ training (`OP_MPC`); enables tied 0 (DC:1277-1278) | to the core's own maintenance channel `w_trn_cmd_*` (DC:1300-1305) | inputs tied 0 |
| andesite | `mc_xddr4_training_plane`, AC:1047-1119 | T4:331-337 | read leveling (an MRS command) | CA and write-DQ training (`OP_MPC`) | to the core's own maintenance channel `w_trn_cmd_*` (AC:1092-1097) | inputs tied 0 |

: Table TG.1: Training plane and shell use per controller

| Shell parameter | granite, pumice (TP:290-296; GC:1028-1036, PC:1360-1368) | gabbro, scoria (T3:160-166) | andesite, diorite (T4:331-337) |
|---|---|---|---|
| `NUM_SLOTS` | 2 | 2 | 2 |
| `BKW` | `$clog2(NUM_BANKS)`: 3 at 8 banks | 3 | 3 |
| `ROW_WIDTH` | the core's `ROW_WIDTH`: 14 | 14 | 18 |
| `EXTRA_WIDTH` | 1 | 1 | 6 |
| `CAL_DATA_WIDTH` | the core's `DFI_DATA_WIDTH` | 1 | 1 |

: Table TG.2: `mc_training_shell` parameter values per controller

The DDR3 plane fixes the shell's widths as constants; it does not follow the
core's bank count or row width (T3:87-92, 160-166). Nothing depends on them
there, because the shell's command outputs are left open.

## The shell: `mc_training_shell`

| Parameter | Default | Meaning |
|---|---|---|
| `NUM_SLOTS` | 2 | Number of maintenance-command sources |
| `BKW` | 3 | Width of the bank field |
| `ROW_WIDTH` | 14 | Width of the row field |
| `EXTRA_WIDTH` | 1 | Width of a per-slot field the shell carries without reading it |
| `CAL_DATA_WIDTH` | 1 | Width of the captured calibration word |

: Table TG.3: `mc_training_shell` parameters (SH:27-33)

| Port | Dir | Width | Meaning |
|---|---|---|---|
| `mc_clk`, `mc_rst_n` | in | 1 | Controller clock and active-low reset |
| `slot_req_i` | in | `NUM_SLOTS` | A slot has a command |
| `slot_grant_o` | out | `NUM_SLOTS` | The scheduler issued that slot's command this cycle |
| `slot_op_i` | in | `NUM_SLOTS` x `dram_op_e` | Per-slot command |
| `slot_bank_i`, `slot_row_i`, `slot_extra_i` | in | `NUM_SLOTS` x `BKW`, `ROW_WIDTH`, `EXTRA_WIDTH` | Per-slot payload |
| `trn_cmd_req_o` | out | 1 | Some slot is requesting |
| `trn_cmd_grant_i` | in | 1 | The scheduler's grant |
| `trn_cmd_op_o`, `trn_cmd_bank_o`, `trn_cmd_row_o`, `trn_cmd_extra_o` | out | as the slot fields | The selected slot's command |
| `dfi_clk`, `dfi_rstn` | in | 1 | DFI clock and its reset |
| `cal_expect_i` | in | 1 | Arm pulse, `mc_clk` |
| `cal_expect_o` | out | 1 | Arm pulse, `dfi_clk` |
| `cal_data_i`, `cal_valid_i` | in | `CAL_DATA_WIDTH`, 1 | Captured word and its one-cycle valid, `dfi_clk` |
| `cal_data_o`, `cal_valid_o` | out | `CAL_DATA_WIDTH`, 1 | The same, `mc_clk` |

: Table TG.4: `mc_training_shell` ports (SH:34-62)

**Slot select.** `w_sel` is the lowest index with `slot_req_i` set, found by
a descending loop so the last assignment is the lowest index (SH:65-72). With
no request `w_sel` is 0, so the command outputs carry slot 0's fields while
`trn_cmd_req_o` is low.

**Command and grant.** `trn_cmd_req_o` is the OR of the requests; the op,
bank, row and extra outputs are the selected slot's (SH:74-78).
`slot_grant_o[i]` is `trn_cmd_grant_i` when `i` equals `w_sel` and slot `i`
is requesting (SH:80-85). The whole path is combinational: a slot's request
reaches `trn_cmd_req_o` in the same cycle and the grant returns in the same
cycle. A higher-priority slot that raises its request takes the channel on
that cycle; the shell does not hold a selection until its grant. A client
that needs a command not to be displaced must be slot 0, or its plane must
keep the other slot quiet.

**Calibration sideband.** `u_expect_sync` is a 3-stage `sync_pulse` from
`mc_clk` to `dfi_clk` (SH:90-97). `u_data_sync` is a `cdc_synchronizer`,
`CAL_DATA_WIDTH` bits and 3 flops per bit, from `dfi_clk` to `mc_clk`
(SH:99-104). `u_valid_sync` is a 3-stage `sync_pulse` back to `mc_clk`
(SH:106-113). The word is synchronized bit by bit with no handshake, so the
source must hold `cal_data_i` stable from the valid pulse until
`cal_valid_o` has been seen; a multi-bit word that changes during the
crossing can be sampled inconsistently. The DDR2 / LPDDR2 plane is the only
user of this path.

## The DDR3 training plane: `mc_xddr3_training_plane`

### Figure TG.2: `mc_xddr3_training_plane`: the ZQCS client, the write-leveling interface and the shell

![mc_xddr3_training_plane: the ZQCS client, the write-leveling interface and the shell](../assets/graphviz/trnshell_xddr3_plane.png)

**Source:** [trnshell_xddr3_plane.dot](../assets/graphviz/trnshell_xddr3_plane.dot)

The plane holds two independent clients on `mc_clk`.

- **Periodic ZQCS** (`u_zq`, T3:100-115). It runs when `zq_enable_i` is high,
  `init_done_i` is high and `memtype_i` is `MEMTYPE_DDR3` (T3:97-98). Its
  request is the plane's `zq_req_o` directly (T3:155) and goes to the
  scheduler plane's ZQ port, not through the shell's command channel. The
  shell is used only to return the grant: the request is also slot 0's
  request, `zq_grant_i` is the shell's `trn_cmd_grant_i`, and slot 0's grant
  is the client's grant (T3:148-154, 176).
- **Write leveling** (`u_wrlvl`, T3:117-143). It issues no DRAM command. It
  drives the DFI leveling pins and samples the prime DQ; the commands that
  put the DRAM into and out of leveling mode are mode-register writes by the
  init sequencer.

Slot 1 is tied off (`OP_NOP`, request 0; T3:148-152). The shell's `trn_cmd_*`
outputs are left open, its `dfi_clk` and `dfi_rstn` are `mc_clk` and
`mc_rst_n`, and its three calibration inputs are tied 0 (T3:170-188).

| Parameter | Default | Meaning | gabbro | scoria |
|---|---|---|---|---|
| `NUM_CS` | 1 | Chip selects on the leveling pins | `NUM_CS` = `NUM_RANKS` = 1 (BC:66, 1245) | `NUM_CS` = 1 (SC:113, 1405) |
| `CSW` | `(NUM_CS > 1) ? $clog2(NUM_CS) : 1` | Width of the chip-select index | 1 | 1 |

: Table TG.5: `mc_xddr3_training_plane` parameters (T3:28-31)

| Port group | Ports | Meaning |
|---|---|---|
| Clock, reset | `mc_clk`, `mc_rst_n` | Controller clock and active-low reset |
| Run gate | `init_done_i`, `memtype_i` | ZQCS runs after init, on DDR3 only |
| ZQ controls | `zq_enable_i`, `zq_interval_i[31:0]`, `t_zqcs_i[15:0]`, `zq_placement_i[1:0]`, `zq_overdue_max_i[12:0]` | Enable, interval, hold after a grant, placement policy, deferral cap |
| ZQ channel | `zq_req_o`, `zq_grant_i` | To and from the scheduler plane's ZQ port |
| ZQ telemetry | `zq_busy_o`, `zq_total_o[15:0]`, `zq_interval_cnt_o[31:0]`, `zq_overdue_o` | Hold window, count issued, live countdown, overdue flag |
| Leveling controls | `wrlvl_en_i`, `wrlvl_strobe_i`, `wrlvl_cs_sel_i[3:0]`, `t_wldqsen_i`, `t_wlmrd_i`, `t_wlmrd_max_i`, `t_wlo_i`, `t_wloe_i` (16 bits each) | Leveling mode, host strobe pulse, chip select, the four windows and the timeout |
| DFI leveling pins | `dfi_phylvl_req_cs_n_o[NUM_CS]`, `dfi_phylvl_ack_cs_n_i[NUM_CS]`, `dfi_phy_wrlvl_cs_n_o[NUM_CS]`, `dfi_wrlvl_strobe_o`, `wrlvl_prime_dq_i` | Request, acknowledge, write-leveling select, one-cycle DQS strobe, the DRAM's answer |
| Leveling telemetry | `wrlvl_result_valid_o`, `wrlvl_result_o`, `wrlvl_attempts_o[15:0]`, `wrlvl_flips_o[15:0]`, `wrlvl_timeout_o`, `wrlvl_ever_done_o`, `wrlvl_state_o[2:0]` | Result, counters, sticky flags, state |

: Table TG.6: `mc_xddr3_training_plane` ports (T3:32-80)

Only the low `CSW` bits of `wrlvl_cs_sel_i` are used (T3:124).

Both cores connect the plane the same way, except that gabbro passes the
constant `MEMTYPE_DDR3` and scoria its `memtype_i` port (BC:1251, SC:1411).
`wrlvl_en_i` is the mode-register shadow's `wrlvl_en_o`. The leveling pins go
to the DFI 3.1 plane's leveling crossing (`wl_req_cs_n_i`, `wl_strobe_i`,
`wl_ack_cs_n_o`, `wl_prime_dq_o`; BC:1377-1381, SC:1540-1544), which is
described in [the DFI 3.1 plane chapter](../ch_dfi_3p1_plane/01_dfi_3p1_plane.md).
Both cores tie the scheduler plane's generic maintenance port to 0 and build
it with `HAS_ZQ = 1` (BC:987, 1213-1221, 1236-1238; SC:1123, 1374-1382,
1365-1367).

In the pick core a ZQ request is taken as an override when `HAS_ZQ` is set
and the maintenance-safe condition holds; the command is `OP_ZQCS`, and
`zq_grant_o` pulses in the cycle it fires (AB:1807-1809, 2280). The pick core
then runs its own tZQCS counter, loaded from `t_zqcs_i` on the grant
(AB:872-884), independently of the client's hold counter.

The CSR fields reset with ZQCS off: `zq_enable` resets to 0 and the interval
to 0 in both DDR3 register maps
(`perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl:404-413`,
`research-ip/scoria-ddr3-lpddr3/regs/scoria_csr.rdl:540`). The per-controller
chapters are
[gabbro: training plane](../../gabbro_mas/ch06_init_refresh_training_dfi/03_training_plane.md)
and
[scoria: training plane](../../scoria_mas/ch06_init_refresh_training_dfi/03_training_plane.md).

## The periodic ZQCS client: `mc_xddr3_zq_ctrl`

### Figure TG.3: `mc_xddr3_zq_ctrl`: the state machine and the output flops

![mc_xddr3_zq_ctrl: the state machine and the output flops](../assets/graphviz/trnshell_xddr3_zq_ctrl.png)

**Source:** [trnshell_xddr3_zq_ctrl.dot](../assets/graphviz/trnshell_xddr3_zq_ctrl.dot)

The client is a four-state machine with three counters (ZQ:87-212) and five
output flops (ZQ:215-229). It never issues a command itself: it raises
`zq_req_o` and waits for `zq_grant_i`.

| State | What it does | Leaves when |
|---|---|---|
| `ZQ_IDLE` | counts `r_interval` down | `r_interval` is 0: to `ZQ_DEFER` if `placement_i` is 1 and `demand_i` is high, otherwise to `ZQ_REQ` |
| `ZQ_REQ` | `zq_req_o` high (one cycle late); sets `r_overdue` in any cycle with `demand_i` high and no grant | `zq_grant_i`: loads `r_hold` with `t_zqcs_i`, increments `r_total`, to `ZQ_HOLD` |
| `ZQ_HOLD` | counts `r_hold` down | `r_hold` is 0: reloads `r_interval`, to `ZQ_IDLE` |
| `ZQ_DEFER` | holds the request back, counts `r_defer_cnt`, sets `r_overdue` | `placement_i` is not 1, or `demand_i` falls, or `overdue_max_i` is non-zero and `r_defer_cnt` has reached it: to `ZQ_REQ` |

: Table TG.7: `mc_xddr3_zq_ctrl` states (ZQ:149-209)

The client is parked in `ZQ_IDLE` with `r_interval` reloaded and `r_overdue`
cleared whenever `enable_i` is low or `t_zqcs_interval_i` is 0, and on the
first cycle out of reset (ZQ:105-108, 139-146). An interval of 0 therefore
means "off", not "every cycle". The counter is seeded on the first cycle
rather than in the reset branch so that no async-reset flop loads a
non-constant value (ZQ:126-129).

An interval of N gives N + 1 cycles in `ZQ_IDLE`, then the request, the wait
for the grant, and `t_zqcs_i` + 1 cycles in `ZQ_HOLD` before the countdown
restarts: the hold postpones the next interval and does not block traffic.
`r_overdue` is cleared only when the interval next expires or the client is
parked, so `obs_overdue_o` stays set through the hold and the following
countdown. `r_total` wraps at 16 bits.

Every output is a flop: `zq_req_o` is "state is `ZQ_REQ`" and `obs_busy_o` is
"state is `ZQ_HOLD`", both one cycle late (ZQ:222-227). Because of that
cycle, `zq_req_o` is still high in the cycle after the grant; the pick core
must not grant a second ZQCS on it. Not checked in this chapter whether the
pick core's tZQCS counter covers that cycle for `t_zqcs_i` = 0.

**As built in the DDR3 plane, `demand_i` is tied 0** (T3:106). With no
demand, `ZQ_DEFER` is never entered and `r_overdue` is never set, so in
gabbro and scoria `zq_placement_i` and `zq_overdue_max_i` have no effect and
`zq_overdue_o` reads 0. See Stale comments and open questions.

## The write-leveling interface: `mc_xddr3_wrlvl_ifc`

### Figure TG.4: `mc_xddr3_wrlvl_ifc`: the window sequencer, the chip-select decode and the output flops

![mc_xddr3_wrlvl_ifc: the window sequencer, the chip-select decode and the output flops](../assets/graphviz/trnshell_xddr3_wrlvl_ifc.png)

**Source:** [trnshell_xddr3_wrlvl_ifc.dot](../assets/graphviz/trnshell_xddr3_wrlvl_ifc.dot)

The block is the interface for a firmware-driven write-leveling search. It
contains no delay-line walk: the host sets a PHY delay, pulses the strobe,
reads the result, and repeats. The block enforces the entry windows, emits
one DQS strobe per host pulse, samples the prime DQ after tWLO, and keeps
counters.

| State | Code | What it does | Leaves when |
|---|---|---|---|
| `WL_OFF` | 0 | not in leveling mode | `wrlvl_en_i` high: loads `t_wldqsen_i`, clears the timeout flag and the inactivity count, to `WL_DQSEN` |
| `WL_DQSEN` | 1 | counts tWLDQSEN | count 0: loads `t_wlmrd_i`, to `WL_MRD` |
| `WL_MRD` | 2 | counts tWLMRD | count 0: to `WL_READY` |
| `WL_READY` | 3 | armed | `strobe_i`: loads `t_wlo_i`, increments attempts, clears the inactivity count, to `WL_WAIT_WLO`. Otherwise, with `t_wlmrd_max_i` non-zero and the inactivity count at or above it: sets the timeout flag, to `WL_TIMEOUT` |
| `WL_WAIT_WLO` | 4 | counts tWLO | count 0: samples `prime_dq_i` into the result, sets result-valid and ever-done, counts a flip if it differs from the previous sample, to `WL_READY` |
| `WL_TIMEOUT` | 5 | sticky | only by `wrlvl_en_i` falling |

: Table TG.8: `mc_xddr3_wrlvl_ifc` states (WL:106-222)

When `wrlvl_en_i` is low the state is `WL_OFF` and result-valid and the
previous-sample flag are cleared; the attempt and flip counters, the result,
the timeout flag and ever-done keep their values, and nothing but reset
clears the two counters and ever-done (WL:137-145).

The inactivity count `r_since_mrd` runs in every state while `wrlvl_en_i` is
high, is cleared on entry and on each accepted strobe, and is compared only
in `WL_READY` (WL:146-193). It is 16 bits and wraps; with `t_wlmrd_max_i`
non-zero the timeout fires before a wrap can matter, because the count only
advances past the limit outside `WL_READY` during a tWLO wait.

A strobe that arrives outside `WL_READY` is dropped: it produces no DQS
strobe and no attempt (WL:257-260).

**Outputs** are all flops (WL:240-269). While `wrlvl_en_i` is high, both
`dfi_phylvl_req_cs_n_o` and `dfi_phy_wrlvl_cs_n_o` are the inverted one-hot
of the selected chip select, from the first cycle of leveling mode, before
the entry windows have run; otherwise they are all 1. `dfi_wrlvl_strobe_o` is
`strobe_i` qualified by `WL_READY`, one cycle late. `obs_state_o` is the
state, one cycle late.

The chip-select decode sets bit `cs_sel_i` of the one-hot only when
`cs_sel_i < CSW'(NUM_CS)` (WL:228-238). At `NUM_CS` = 1, the only value any
core builds, `cs_sel_i` = 0 selects chip select 0 and `cs_sel_i` = 1 selects
none.

`dfi_phylvl_ack_cs_n_i` and `t_wloe_i` are ports the block does not read. The
header says tWLOE is inert by design, because only the prime DQ bit is
sampled (WL:43-46).

## Registered and combinational outputs

| Output | Class | Source |
|---|---|---|
| Shell `trn_cmd_*`, `slot_grant_o` | combinational from the slot inputs and the grant | SH:65-85 |
| Shell `cal_expect_o` | flop on `dfi_clk` | SH:90-97 |
| Shell `cal_data_o`, `cal_valid_o` | flops on `mc_clk` | SH:99-113 |
| DDR3 plane `zq_req_o` and ZQ telemetry | flops in `mc_xddr3_zq_ctrl` | ZQ:215-229 |
| DDR3 plane leveling pins and telemetry | flops in `mc_xddr3_wrlvl_ifc` | WL:240-269 |

: Table TG.9: Registered and combinational outputs

## Verification

Unit tests under `common-ip/dv/tests/`: `fub/test_mc_xddr3_zq_ctrl.py`,
`fub/test_mc_xddr3_wrlvl_ifc.py`, and `macro/test_mc_training_plane.py` for
the DDR2 / LPDDR2 plane. No test file names `mc_training_shell` or
`mc_xddr3_training_plane` as its top; both are exercised only through the
planes and cores that contain them. This chapter did not run the tests.

## Stale comments and open questions

Comments that no longer match the RTL (none changes behaviour):

- T3:8 calls the plane a wrapper "around the common mc_training_plane
  shell"; it wraps `mc_training_shell`.
- T3:106 says the client "does not use demand". The client reads `demand_i`
  in three places (ZQ:152, 176, 194).
- ZQ:10-11 and WL:10-11 say the block is "NEW in scoria"; both are common-ip
  blocks built by gabbro and scoria.
- WL:29 says the block sequences "the DFI v3.1 per-CS leveling handshake";
  it drives the request and never reads the acknowledge.

Open questions for the Micro Architect:

- **ZQCS placement in the DDR3 cores.** With `demand_i` tied 0 (T3:106) the
  placement policy, the deferral cap and the overdue flag are dead in gabbro
  and scoria, while their CSR fields exist. The plane has no demand input to
  connect. This is the same shape as pumice ISSUE-021 (closed) on the LPDDR2
  ZQ client. Is the deferral policy wanted on DDR3?
- **The leveling acknowledge.** `dfi_phylvl_ack_cs_n_i` is wired from the DFI
  plane into the block and ignored. Should the block wait for the PHY's
  acknowledge before it counts the entry windows, or should the port go?
- **The chip-select guard above one chip select.** `CSW'(NUM_CS)` truncates
  `NUM_CS` to `CSW` bits. At `NUM_CS` = 2, `CSW` is 1 and the cast gives 0,
  so the comparison is never true and no chip select can be selected; the
  same holds at 4. Only `NUM_CS` = 1 is built today.
- **The shell in the DDR3 plane.** It is instantiated for one grant wire:
  three synchronizers with constant inputs and a second slot that is tied
  off are built with it. Is the shell kept there for uniformity, or should
  the plane connect the grant directly?
- **The selection is not held.** A higher-priority slot can displace a
  requesting lower slot before its grant (SH:65-85). The planes in the tree
  avoid it by construction; the shell does not enforce it.
