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

# The DDR4 training plane: `mc_xddr4_training_plane` and its interfaces

**Blocks:** `mc_xddr4_training_plane`, `mc_xddr4_wrlvl_ifc`, `mc_xddr4_rdlvl_ifc`, `mc_xddr4_ca_train_ifc` · **Files:** `common-ip/rtl/macro/mc_xddr4_training_plane.sv`, `common-ip/rtl/fub/mc_xddr4_{wrlvl,rdlvl,ca_train}_ifc.sv` · **Built by:** andesite, diorite

## Overview

The training plane is the DDR4 / LPDDR4 wrapper around the common `mc_training_shell`. It owns three training interfaces, one per kind of training, and a small plane state machine that lets exactly one of them be active at a time: write leveling (a mode that drives the DFI training pins and sends no DRAM command), read leveling (a read-pattern sweep that sends two MRS commands to MR3 and answers the PHY's request) and CA / write-DQ training (two MPC commands around a sample window; an LPDDR4 flow). The two interfaces that send commands share one command channel through the shell's two slots, and the plane's pin mux and its synchronizers carry the training pins between `mc_clk` and `dfi_clk`. Until 2026-12-29 these were andesite's own files (`andesite_training_plane`, `andesite_wrlvl_ifc`, `andesite_rdlvl_ifc`, `andesite_ca_train_ifc`); MC-066 step 1 moved them into `common-ip` with the behaviour unchanged (file headers, lines 8-10).

The shell itself, with the DDR2 and DDR3 planes that wrap it, is in [the training shell chapter](../ch_training_plane_shell/01_training_plane_shell.md); it is not repeated here. The DDR4 init, mode-register, refresh and ZQ blocks that this plane works beside are in [their own chapter](../ch_xddr4_init_refresh/01_xddr4_init_mode.md).

Citations are `file:line` in the working tree of 2026-12-29, relative to `projects/components/mem-ctrl-ip/`. Short forms: `tp` = `common-ip/rtl/macro/mc_xddr4_training_plane.sv`, `wl` = `common-ip/rtl/fub/mc_xddr4_wrlvl_ifc.sv`, `rl` = `common-ip/rtl/fub/mc_xddr4_rdlvl_ifc.sv`, `ca` = `common-ip/rtl/fub/mc_xddr4_ca_train_ifc.sv`, `sh` = `common-ip/rtl/macro/mc_training_shell.sv`, `diorite_core` = `perf-efficient-ip/diorite-ddr4-lpddr4/rtl/top/diorite_core.sv`, `andesite_core` = `research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv`, `andesite_top` = `research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_top.sv`, `andesite_rdl` = `research-ip/andesite-ddr4-lpddr4/regs/andesite_csr.rdl`, `diorite_rdl` = `perf-efficient-ip/diorite-ddr4-lpddr4/regs/diorite_csr.rdl`. Tracker items are under `vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/`.

## Block diagram

### Figure XT.1: `mc_xddr4_training_plane`

![mc_xddr4_training_plane: one plane state machine starts one of three training interfaces](../assets/graphviz/xddr4trn_plane.png)

**Source:** [xddr4trn_plane.dot](../assets/graphviz/xddr4trn_plane.dot)

Read it top to bottom. The control ports (the leveling enables, the strobe, the waits) feed the plane state machine in the top right. The state machine starts one of the three interfaces in the middle row. On the left, write leveling drives the DFI pins through the pin synchronizers and sends no command. On the right, read leveling (MRS) and CA / write-DQ training (MPC) send a request into the two slots of the common training shell, which merges them into one command on the scheduler's maintenance port (bottom right). Read leveling also drives pins, which the dashed line to the synchronizers shows.

| Controller | Plane instance | Write leveling | Read leveling and CA / WDQ training |
|---|---|---|---|
| diorite | `u_train_plane`, `diorite_core:1255-1327` | live: the `WRLVL_*` registers (`diorite_rdl:442-491`) | built and held off: enables tied 0, the PHY read-leveling request tied inactive, the pattern and sample inputs tied 0, results open (`diorite_core:1248-1254`, `:1255-1327`). The registers at 0x260-0x298 do not exist in its map (`diorite_rdl:917-918`) |
| andesite | `u_train_plane`, `andesite_core:1047-1119` | live: the `WRLVL_*` registers (`andesite_rdl:380-415`) | live: the enables come from `RDLVL_CFG` @0x260 and `CATRN_CFG` @0x280, the sample and request pins from the top's ports, results to `RDLVL_STATUS*` and `CATRN_STATUS*` (`andesite_top:563-593`, `andesite_rdl:723-811`) |

: Table XT.1: What each controller does with the training plane

**Who ties off what.** diorite ties read leveling and CA training off and says so in its core (`diorite_core:1248-1254`): there is no register for them, the PHY's read-leveling request is not a core pin (`dfi_phylvl_req_cs_n_i` is tied `{NUM_CS{1'b1}}`, inactive high, `diorite_core:1294`) and the pattern and sample inputs are unsynchronized inside the plane, so they are tied 0. **Read leveling and CA training are held off on diorite**; with the enables at 0 the plane state machine never leaves `ST_IDLE` except for write leveling. andesite connects all three. Neither controller has been run against a PHY: there is no DDR4 board target, so even write leveling has been exercised only against the DFI slave model.

## The plane: `mc_xddr4_training_plane`

### The plane state machine

`r_state` has four states (`tp:127-132`): `ST_IDLE`, `ST_WRLVL`, `ST_RDLVL`, `ST_CA`. The plane lets one flow own the DFI training pins and the command channel at a time, with priority write leveling, then read leveling, then CA / write-DQ (`tp:121-125`, `:157-178`).

| State | Entered from `ST_IDLE` when | Left when |
|---|---|---|
| `ST_WRLVL` | `wrlvl_en_i` (MR1 bit 7 of the image the init sequencer sent) | `wrlvl_en_i` falls (`tp:173`) |
| `ST_RDLVL` | `r_rdlvl_pending` (and `wrlvl_en_i` low); `w_rdlvl_start` pulses on that edge | the interface's `result_valid_o` (`tp:174`) |
| `ST_CA` | `r_ca_pending` or `r_wdq_pending` (and neither above); `w_ca_start` pulses | the interface's `result_valid_o` (`tp:175`) |

: Table XT.2: The plane state machine (`tp:157-178`)

The one-shot flows are queued: `rdlvl_en_i`, `ca_train_en_i` and `wdq_cal_en_i` set pending flops that stay set until the flow starts, so firmware need not wait for the current mode to finish before asserting the next enable (`tp:138-155`). The enable is level-sensitive: a pending flop is set in every cycle the enable is high, so an enable held high re-arms one more run each time one completes. Write leveling takes the priority only when the plane is idle; an interface that is already running is not interrupted.

Two things in this code are worth a reader's attention and are recorded here as observed, not as filed defects:

- **A queued write-DQ calibration is dropped when a CA training starts first.** `w_ca_start` clears both `r_ca_pending` and `r_wdq_pending` (`tp:150-153`), while the interface is started with write-DQ only when `r_ca_pending` is clear (`tp:267-268`). If both were pending, the CA run starts and the write-DQ request vanishes. CA and write-DQ training are not exercised in either controller today.
- **Read leveling has no timeout on its two command handshakes.** The only bound in `mc_xddr4_rdlvl_ifc` is on the PHY handshake state; the MPR-entry and MPR-exit states wait for `cmd_ack_i` with no bound, and the plane waits in `ST_RDLVL` for `result_valid_o` (`rl:145-175`, `:177-196`). A command port that never grants would hold the plane there. The CA interface does bound its enter handshake (below).

### The command channel and the shell

`mc_training_shell` (`u_shell`, `tp:331-360`) is built with `NUM_SLOTS` 2, `BKW` 3, `ROW_WIDTH` 18, `EXTRA_WIDTH` 6 and `CAL_DATA_WIDTH` 1. Slot 0 is read leveling and slot 1 is CA / write-DQ training; the lowest requesting slot wins (`sh:64-85`), and the state machine already allows one flow at a time, so the shell sees at most one request. The slots are filled by `r_state` (`tp:297-326`): in `ST_RDLVL` slot 0 carries `OP_MRS`, the MR number 3 and the MR3 image on the row field; in `ST_CA` slot 1 carries `OP_MPC` with bank 0 and the 6-bit opcode both on the row field and in the extra field. The slot's grant is the shell's grant to that slot alone (`sh:81-84`).

The shell's calibration-capture crossing (`u_expect_sync`, `u_data_sync`, `u_valid_sync`) is tied off by this plane: `cal_expect_i`, `cal_data_i` and `cal_valid_i` are 0 and the outputs are open (`tp:354-359`, "cal-data CDC unused in andesite"). Whether the DDR4 read path ever needs a capture is not decided here.

The plane's command port `trn_cmd_*` is the scheduler plane's maintenance port in both controllers: `maint_req_i`, `maint_grant_o`, `maint_op_i`, `maint_bank_i` (the MR number placed on the flat bank, as init does), `maint_row_i`, `maint_col_i` and `maint_extra_i` (the MPC opcode) (`diorite_core:1220-1226`). The scheduler plane closes the banks first, issues the command and grants. The MPC opcode has no slot in the DFI 4.0 command word, so an MPC command cannot be placed on the wire by this plane today (`diorite_core:1211-1212`, MC-066).

### Figure XT.2: the shell, the pin mux and the pin synchronizers

![mc_xddr4_training_plane: the shell, the pin mux and the training pin synchronizers](../assets/graphviz/xddr4trn_shell_cdc.png)

**Source:** [xddr4trn_shell_cdc.dot](../assets/graphviz/xddr4trn_shell_cdc.dot)

Read it top to bottom. The two slots and the pin mux are across the top. The slots go down into the shell's slot select and out as one training command on the left. The pin mux goes into the controller-to-DFI synchronizers on the right; the DFI-to-controller synchronizers feed the interfaces' inputs. The dashed box is the shell's calibration capture crossing, which this plane ties off.

### Pin mux and synchronizers

**Pin mux** (`tp:365-387`). A combinational `unique case (r_state)` chooses which interface's pins reach the crossings: in `ST_WRLVL` the write-leveling request, mode select and strobe; in `ST_RDLVL` the read-leveling acknowledge and mode select; in every other state the idle levels (requests and selects high, strobe low).

**Crossings** (`tp:395-475`). All active-low pins are inverted to active-high before the synchronizers, because a synchronizer settles to zero out of reset and an active-low feed would read asserted for the first destination cycles (`tp:391-394`).

| Instance | Direction | Signal | Kind |
|---|---|---|---|
| `u_wl_req_sync` | `mc_clk` to `dfi_clk` | write-leveling request, per CS | `cdc_synchronizer`, 3 flops |
| `u_wl_mode_sync` | `mc_clk` to `dfi_clk` | write-leveling mode select, per CS | `cdc_synchronizer`, 3 flops |
| `u_rl_ack_sync` | `mc_clk` to `dfi_clk` | read-leveling acknowledge, per CS | `cdc_synchronizer`, 3 flops |
| `u_rl_cs_sync` | `mc_clk` to `dfi_clk` | read-leveling mode select, per CS | `cdc_synchronizer`, 3 flops |
| `u_wl_strobe_sync` | `mc_clk` to `dfi_clk` | write-leveling DQS strobe | `sync_pulse`, 3 stages |
| `u_wl_ack_sync` | `dfi_clk` to `mc_clk` | PHY write-leveling acknowledge, per CS | `cdc_synchronizer`, 3 flops |
| `u_rl_req_sync` | `dfi_clk` to `mc_clk` | PHY read-leveling request, per CS | `cdc_synchronizer`, 3 flops |
| `u_wl_dq_sync` | `dfi_clk` to `mc_clk` | prime DQ bit | `cdc_synchronizer`, 3 flops |

: Table XT.3: The plane's own crossings (`tp:405-475`): seven `cdc_synchronizer` and one `sync_pulse`

**ISSUE-036 (open): the mux feeds the synchronizers combinationally.** The inputs of `u_wl_req_sync`, `u_wl_mode_sync`, `u_rl_ack_sync`, `u_rl_cs_sync` and (through `w_dfi_strobe`) the strobe pulse synchronizer come out of the `always_comb` case at `tp:369-387`, not from flops. The source of a synchronizer must be a flop: a mux output can glitch as `r_state` and the per-interface request change together, and the destination clock can sample the glitch as a pulse that was never sent. The write-leveling interface's own outputs are flops (`wl:206-235`), and the read-leveling ones are combinational decodes of its state (`rl:233-238`), so the glitch exposure sits in the mux and, for read leveling, before it. Whether a one-cycle false value matters, or every consumer is level-qualified, is an open question; the safe form is to register the mux outputs in `mc_clk` before the synchronizers, at the price of one cycle of latency on the training request. No change is made, nothing in an RTL simulation can show the glitch and no CDC tool has been run.

## The write-leveling interface: `mc_xddr4_wrlvl_ifc`

### Figure XT.3: `mc_xddr4_wrlvl_ifc`

![mc_xddr4_wrlvl_ifc: the write-leveling handshake state machine, its window counters and the DFI pins it drives](../assets/graphviz/xddr4trn_wrlvl_ifc.png)

**Source:** [xddr4trn_wrlvl_ifc.dot](../assets/graphviz/xddr4trn_wrlvl_ifc.dot)

Read it top to bottom. The inputs (the mode enable, the host strobe, the waits and the synchronized prime DQ) go into the leveling state machine, which owns a set of counters and the result on its right. The output flops carry the request, the mode select, the strobe, the result and the counters to the plane. The block sends no DRAM command.

Write leveling is a mode, not a command flow: the DRAM is in leveling mode exactly while MR1 bit 7 is set (`wrlvl_en_i`, the mode register's `wrlvl_en_o`, `wl:35-39`), and the block runs a window sequencer while the mode is on and the host steps a delay by pulsing `strobe_i`.

| State | Meaning | Leaves when |
|---|---|---|
| `WL_OFF` | not in leveling mode | the first cycle with `wrlvl_en_i`: load `t_wldqsen_i`, clear the timeout |
| `WL_DQSEN` | tWLDQSEN, before DQS may be driven | `r_cnt` = 0: load `t_wlmrd_i` |
| `WL_MRD` | tWLMRD, before the first DQS pulse | `r_cnt` = 0 |
| `WL_READY` | armed, waiting for a host strobe | `strobe_i`: count an attempt, load `t_wlo_i`, restart the inactivity window; or the inactivity window `r_since_mrd` reaches `t_wlmrd_max_i` (when non-zero): `WL_TIMEOUT` |
| `WL_WAIT_WLO` | strobe sent; waiting tWLO | `r_cnt` = 0: sample `prime_dq_i`, set `result_valid`, `ever_done`, count a flip if the result changed; back to `WL_READY` |
| `WL_TIMEOUT` | the inactivity bound expired; sticky | `wrlvl_en_i` falls |

: Table XT.4: The write-leveling state machine (`wl:72-189`)

The state names, waits and the "tWLMRD_max is ours" bound are in `wl:115-186`. The inactivity window restarts on every accepted strobe, so a sweep that costs tWLO plus a host round trip per tap does not spuriously time out (`wl:137-152`). While `wrlvl_en_i` is low the state machine returns to `WL_OFF`, the valid flag and the previous-result flag clear, and the counters and the `ever_done` flag are kept so the host can read the finished pass (`wl:104-112`).

**Outputs** (`wl:206-235`, all flops). While `wrlvl_en_i` is high, `dfi_phylvl_req_cs_n_o` and `dfi_phy_wrlvl_cs_n_o` are low for the selected chip select (one-hot from `cs_sel_i`, guarded against a select above `NUM_CS - 1`, `wl:194-204`) and high otherwise, so the request is raised as soon as the mode is on, not when `WL_READY` is reached. The strobe is one cycle, only in `WL_READY` with `strobe_i`; a strobe that arrives earlier is dropped, not deferred, because deferring it would count an attempt the DRAM never saw (`wl:223-226`).

**Two inputs the block does not use.** `dfi_phylvl_ack_cs_n_i` is a port that no logic reads: the PHY's acknowledge is synchronized by the plane and handed in, and the block ignores it. `t_wloe_i` is unused by design (the block samples one DQ bit, HAS Q3, `wl:48`, `:166-167`).

**Registers** (`diorite_rdl:442-491`, `andesite_rdl:380-415`; identical offsets): `WRLVL_CFG` @0x0D0 (`wrlvl_strobe` [0] singlepulse, `wrlvl_cs_sel` [7:4]); `WRLVL_TIMING0` @0x0D4 (`t_wldqsen` [15:0] reset 7, `t_wlmrd` [31:16] reset 11); `WRLVL_TIMING1` @0x0D8 (`t_wlmrd_max` [15:0] reset 4096, `t_wlo` [31:16] reset 2); `WRLVL_TIMING2` @0x0DC (`t_wloe` [15:0]); `WRLVL_STATUS0` @0x0F4 (`wrlvl_attempts` [15:0], `wrlvl_flips` [31:16]); `WRLVL_STATUS1` @0x0F8 (`wrlvl_result` [0], `wrlvl_result_valid` [1], `wrlvl_timeout` [2], `wrlvl_ever_done` [3], `wrlvl_state` [6:4], `wrlvl_en` [16]). The status counters saturate at no value: attempts and flips are 16-bit and wrap.

| Port group | Ports | Width | Meaning |
|---|---|---|---|
| clock, reset, parameters | `mc_clk`, `mc_rst_n`; `NUM_CS` 1, `CSW` | 1 | `aclk`; chip-select count, select width |
| mode and host | `wrlvl_en_i`, `strobe_i`, `cs_sel_i` | 1, 1, `CSW` | MR1[7]; one DQS pulse request; chip select under leveling |
| waits | `t_wldqsen_i`, `t_wlmrd_i`, `t_wlmrd_max_i`, `t_wlo_i`, `t_wloe_i` | 16 each | Window lengths; `t_wlmrd_max_i` 0 = no timeout; `t_wloe_i` unused |
| DFI handshake | `dfi_phylvl_req_cs_n_o`, `dfi_phylvl_ack_cs_n_i`, `dfi_phy_wrlvl_cs_n_o`, `dfi_wrlvl_strobe_o` | `NUM_CS`, `NUM_CS`, `NUM_CS`, 1 | Request, acknowledge (unused), mode select, strobe |
| answer | `prime_dq_i` | 1 | The DRAM's answer on the prime DQ bit |
| telemetry | `result_valid_o`, `result_o`, `obs_attempts_o`, `obs_flips_o`, `obs_timeout_o`, `obs_ever_done_o`, `obs_state_o` | 1, 1, 16, 16, 1, 1, 3 | Result and counters |

: Table XT.5: `mc_xddr4_wrlvl_ifc` parameters and ports (`wl:26-67`)

## The read-leveling interface: `mc_xddr4_rdlvl_ifc`

### Figure XT.4: `mc_xddr4_rdlvl_ifc`

![mc_xddr4_rdlvl_ifc: MPR entry by MRS, the DFI read-leveling handshake, pattern capture, MPR exit and the report](../assets/graphviz/xddr4trn_rdlvl_ifc.png)

**Source:** [xddr4trn_rdlvl_ifc.dot](../assets/graphviz/xddr4trn_rdlvl_ifc.dot)

Read it top to bottom. The control inputs and the unsynchronized pattern input come in across the top; the state machine and the capture-and-status registers sit side by side. The command and pin decode is combinational from the state, and goes down to the shell's slot 0 and the pin synchronizers.

One sweep is one assertion of `rdlvl_en_i` (a pulse from the plane's `w_rdlvl_start`): enter the multi-purpose register by an MRS to MR3, answer the PHY's read-leveling request while sampling the pattern, leave the MPR by a second MRS to MR3, and report.

| State | Meaning | Leaves when |
|---|---|---|
| `ST_IDLE` | | `rdlvl_en_i`: count an attempt, request the entry image |
| `ST_MPR_ENTRY` | raises `cmd_req_o` (MRS, bank 3, the enter image), waits for the ack, then tMOD | tMOD done: load `t_mpr_enter_i`, to `ST_HANDSHAKE` (`rl:145-159`) |
| `ST_HANDSHAKE` | the acknowledge and the mode select are driven low for the selected CS while this state holds | the PHY's active-low request for the selected CS: load `t_mpr_readout_i`, to `ST_CAPTURE`; or the bound `t_rdlvl_timeout_i` (when non-zero): timed out, to `ST_REPORT` (`rl:177-196`) |
| `ST_CAPTURE` | counts `t_mpr_readout_i` | 0: sample `mpr_pattern_i` into the result bit of the selected CS, request the exit image, to `ST_MPR_EXIT` |
| `ST_MPR_EXIT` | raises `cmd_req_o` (MRS, bank 3, the exit image), waits for the ack, then tMOD | tMOD done: load `t_mpr_exit_i`, to `ST_REPORT` (`rl:161-175`) |
| `ST_REPORT` | one cycle: converged unless already timed out; `result_valid_o` | to `ST_IDLE` (`rl:209-220`) |

: Table XT.6: The read-leveling state machine (`rl:81-225`)

The command is `OP_MRS` on bank 3 with the MR3 image of the register `RDLVL_MR3` (`mr3_mpr_enter` reset 0x0004, `mr3_mpr_exit` reset 0): the interface decodes no MPR bit position and makes no claim about it (`rl:227-231`). The status is a 2-bit value: 00 never, 01 converged, 10 timed out, 11 reserved (`rl:90-96`). **The timed-out status is sticky**: `ST_REPORT` sets it to converged only when it is not already timed out, and nothing clears it but reset, so after one timeout every later sweep reports timed out and `obs_results_o` stops counting, although the sweep completes (`rl:209-220`). The same is true of CA training (below, BUG-033).

**Registers** (`andesite_rdl:723-763`; absent from diorite's map): `RDLVL_CFG` @0x260 (`rdlvl_en` [0], `rdlvl_cs_sel` [7:4]); `RDLVL_MR3` @0x264; `RDLVL_TIMING0` @0x268 (`t_mpr_enter` reset 24, `t_mpr_exit` reset 24); `RDLVL_TIMING1` @0x26C (`t_mpr_readout` reset 16, `tmod` reset 6); `RDLVL_TIMING2` @0x270 (`t_rdlvl_timeout` reset 4096); `RDLVL_STATUS0` @0x274 (attempts, results); `RDLVL_STATUS1` @0x278 (valid, result, status, state, timeouts).

| Port group | Ports | Width | Meaning |
|---|---|---|---|
| clock, reset, parameters | `mc_clk`, `mc_rst_n`; `NUM_CS`, `CSW` | 1 | as above |
| control | `rdlvl_en_i`, `cs_sel_i` | 1, `CSW` | Start; chip select |
| MR3 images and waits | `csr_mr3_mpr_enter_i`, `csr_mr3_mpr_exit_i`, `t_mpr_enter_i`, `t_mpr_exit_i`, `t_mpr_readout_i`, `tmod_i`, `t_rdlvl_timeout_i` | 16 each | `t_rdlvl_timeout_i` 0 = no bound |
| pattern | `mpr_pattern_i` | 1 | Observed pattern (not synchronized) |
| command | `cmd_req_o`, `cmd_ack_i`, `cmd_op_o`, `cmd_bank_o`, `cmd_addr_o` | 1, 1, op, 3, 16 | Request/ack, OP_MRS, bank 3, the image |
| DFI | `dfi_phylvl_req_cs_n_i`, `dfi_phylvl_ack_cs_n_o`, `dfi_phy_rdlvl_cs_n_o` | `NUM_CS` | PHY request in, acknowledge and mode select out |
| telemetry | `result_valid_o`, `result_o`, `status_o`, `obs_attempts_o`, `obs_results_o`, `obs_timeouts_o`, `obs_state_o` | 1, `NUM_CS`, 2, 16, 16, 16, 3 | Result and counters |

: Table XT.7: `mc_xddr4_rdlvl_ifc` parameters and ports (`rl:30-77`)

## The CA and write-DQ training interface: `mc_xddr4_ca_train_ifc`

### Figure XT.5: `mc_xddr4_ca_train_ifc`

![mc_xddr4_ca_train_ifc: MPC entry, sampling, MPC exit and the report](../assets/graphviz/xddr4trn_ca_train_ifc.png)

**Source:** [xddr4trn_ca_train_ifc.dot](../assets/graphviz/xddr4trn_ca_train_ifc.dot)

Read it top to bottom. The control inputs (the two start strobes, the channel, the four opcode images, the waits) and the unsynchronized sample inputs come in across the top. The state machine and the sample-and-status registers sit side by side; the state machine drives the combinational opcode select, which goes down to the shell's slot 1 with the grant coming back.

CA training and write-DQ training are one flow with two opcode sets: `ca_train_en_i` selects the CA images and `wdq_cal_en_i` the write-DQ ones (`ca:131-134`, `:215-219`). The commands are LPDDR4 MPC commands (`cmd_op_o` is `OP_MPC`); the opcode encodings are CSR images the block never decodes. The state machine (`ca:76-82`, `:113-213`) is `ST_IDLE` (start: choose the flow, clear the status to never-attempted, count an attempt), `ST_MPC_ENTER` (raise `cmd_req_o`, wait for the ack, load the flow's sample time, count it down), `ST_SAMPLE` (copy the sample input into the result bit of `chan_sel_i`, then run the same state again with `r_exit` set) and `ST_REPORT` (converged unless this sweep timed out; `result_valid_o`). `ST_MPC_ENTER` serves both the enter and the exit command, `r_exit` selecting the image; **`ST_MPC_EXIT` is declared in the enum and never entered**.

**BUG-033 (closed 2026-12-29): `cmd_req_o` on timeout.** The enter handshake is bounded by `t_ca_timeout_i` (0 = no bound). The timeout arm used to move to `ST_REPORT` and set the status without clearing `cmd_req_o`, so the request stayed high through `ST_REPORT` and `ST_IDLE` and the arbiter could acknowledge it later and issue an MPC, with the enter image, that no sweep was waiting for (measured: high on 20 of 20 idle cycles). The timeout arm now clears it (`ca:169-181`, the comment at `:174-177`); test `timeout_drops_the_command_request` in `common-ip/dv/tests/fub/test_mc_xddr4_ca_train_ifc.py` was red before the fix and green after. The arm is reached in the exit pass as well as the enter pass, and then no further exit command is sent: the device stays in the training mode the enter command set. That consequence is read from the code and is not tested.

**The status is the last result (ruled 2026-12-30; BUG-033 "Left", resolved).** `status_o` was sticky: `ST_REPORT` set converged only when the status was not already timed out and nothing but reset cleared it, so after one timeout every later sweep reported timed out and `obs_results_o` stopped counting although the sweep completed. On the ruling of the Micro Architect it is now the result of the last sweep: it is cleared to never-attempted (`2'b00`) when a new sweep starts, on leaving `ST_IDLE` (`ca:139-143`), and set at `ST_REPORT` to converged or, if the sweep timed out, timed out (`ca:169-181`, `:201-210`). While a sweep is in flight `status_o` therefore reads `2'b00`; after a timeout a following clean sweep reports converged and counts in `obs_results_o`, and `obs_timeouts_o` keeps the history. The test is the extended cell `timeout_drops_the_command_request` in `common-ip/dv/tests/fub/test_mc_xddr4_ca_train_ifc.py`: before the change it failed with `status 2 != converged(1)`, after it passes. The read-leveling interface still has the sticky form (`mc_xddr4_rdlvl_ifc.sv` was not changed); that is the remaining open question.

**Registers** (`andesite_rdl:772-811`; absent from diorite's map): `CATRN_CFG` @0x280 (`ca_train_en` [0], `wdq_cal_en` [1], `chan_sel` [2]); `CATRN_MPC_CA` @0x284 and `CATRN_MPC_WDQ` @0x288 (the four opcode images, resets 0); `CATRN_TIMING0` @0x28C (`t_ca_train` reset 16, `t_wdq_cal` reset 16); `CATRN_TIMING1` @0x290 (`t_ca_timeout` reset 4096); `CATRN_STATUS0` @0x294; `CATRN_STATUS1` @0x298.

| Port group | Ports | Width | Meaning |
|---|---|---|---|
| clock, reset | `mc_clk`, `mc_rst_n` | 1 | |
| start | `ca_train_en_i`, `wdq_cal_en_i`, `chan_sel_i` | 1 | One assertion = one adjustment round per flow; channel |
| opcode images | `csr_mpc_ca_enter_i`, `csr_mpc_ca_exit_i`, `csr_mpc_wdq_enter_i`, `csr_mpc_wdq_exit_i` | 6 each | MPC opcode images |
| waits | `t_ca_train_i`, `t_wdq_cal_i`, `t_ca_timeout_i` | 16 each | Sample windows and the handshake bound |
| observation | `ca_sample_i`, `wdq_sample_i` | 1 | Samples from the datapath (not synchronized) |
| command | `cmd_req_o`, `cmd_ack_i`, `cmd_op_o`, `mpc_op_o` | 1, 1, op, 6 | Request/ack, OP_MPC, the opcode |
| telemetry | `result_valid_o`, `result_o`, `status_o`, `obs_attempts_o`, `obs_results_o`, `obs_timeouts_o`, `obs_state_o` | 1, 2, 2, 16, 16, 16, 3 | Result per channel and counters |

: Table XT.8: `mc_xddr4_ca_train_ifc` ports (`ca:33-71`)

## The plane's parameters and ports

`mc_xddr4_training_plane` has one parameter, `NUM_CS` (default 1), and `CSW` derived from it (`tp:30-31`). Both controllers pass `NUM_CS` of the core.

| Port group | Ports | Meaning |
|---|---|---|
| clocks | `mc_clk`, `mc_rst_n`, `dfi_clk`, `dfi_rstn` | Controller and PHY domains |
| write leveling | `wrlvl_en_i`, `wrlvl_strobe_i`, `wrlvl_cs_sel_i`, `t_wldqsen_i`, `t_wlmrd_i`, `t_wlmrd_max_i`, `t_wlo_i`, `t_wloe_i` | Policy and CSR controls |
| read leveling | `rdlvl_en_i`, `rdlvl_cs_sel_i`, `csr_mr3_mpr_enter_i`, `csr_mr3_mpr_exit_i`, `t_mpr_enter_i`, `t_mpr_exit_i`, `t_mpr_readout_i`, `tmod_i`, `t_rdlvl_timeout_i` | CSR controls |
| CA / WDQ | `ca_train_en_i`, `wdq_cal_en_i`, `chan_sel_i`, the four `csr_mpc_*_i`, `t_ca_train_i`, `t_wdq_cal_i`, `t_ca_timeout_i` | CSR controls |
| DFI pins | `dfi_phylvl_req_cs_n_o`, `dfi_phylvl_ack_cs_n_i`, `dfi_phy_wrlvl_cs_n_o`, `dfi_wrlvl_strobe_o`, `dfi_phylvl_ack_cs_n_o`, `dfi_phylvl_req_cs_n_i`, `dfi_phy_rdlvl_cs_n_o`, `wrlvl_prime_dq_i`, `mpr_pattern_i`, `ca_sample_i`, `wdq_sample_i` | Training pins and the unsynchronized sample inputs |
| command | `trn_cmd_req_o`, `trn_cmd_ack_i`, `trn_cmd_op_o`, `trn_cmd_bank_o`, `trn_cmd_addr_o`, `trn_cmd_mpc_o` | The merged maintenance command (3-bit bank, 18-bit address, 6-bit MPC opcode) |
| telemetry | the `wrlvl_*`, `rdlvl_*` and `ca_train_*` outputs of the three interfaces | 7 + 7 + 7 outputs |

: Table XT.9: `mc_xddr4_training_plane` ports (`tp:33-118`)

## Verification and what is not verified

Simulation, func level, from a clean build, 2026-12-30: the common-ip fub suite 350 passed, including `test_mc_xddr4_wrlvl_ifc.py`, `test_mc_xddr4_rdlvl_ifc.py` and `test_mc_xddr4_ca_train_ifc.py` (seven cells in the last, one of them the BUG-033 cell, extended on 2026-12-30 to check the last-result status of a second sweep); the common-ip macro suite 344 passed, 1 skipped, 6 expected failures; the andesite macro suite 8 passed and top suite 16 passed; the diorite macro suite 5 passed and top suite 11 passed. The plane has a common macro test, `common-ip/dv/tests/macro/test_mc_xddr4_training_plane.py`, with six cells: `wrlvl_path_still_works`, `rdlvl_issues_mrs_pair`, `ca_train_uses_mpc_opcodes`, `one_active_lockout`, `timeout_paths_report` and `random_soak`.

Not run: the FULL level, formal, synthesis, timing, any CDC tool and any board. There is no DDR4 board target.

## Open questions and doubts

- **ISSUE-036 (open):** a combinational case-mux feeds the `cdc_synchronizer` and `sync_pulse` instances of the training pins (`tp:369-387`).
- **Read leveling and CA training are held off on diorite** and have no registers there; on andesite they are built but have not been run against a PHY.
- **The sticky timed-out status of the read-leveling interface.** The CA interface became last-result on 2026-12-30 (BUG-033 "Left", resolved); `mc_xddr4_rdlvl_ifc` was not changed and keeps the sticky form. Whether it should follow is not ruled.
- **A queued write-DQ calibration is dropped when a CA training starts first** (`tp:150-153`, `:267-268`), and **read leveling's two command handshakes have no timeout** (`rl:145-175`). Both are read from the code and neither is filed.
- **The MPC opcode has no slot in the DFI 4.0 command word**, and the formatter has no LPDDR4 path, so a CA / write-DQ training command cannot reach a device today (MC-066).
- **The calibration capture crossing is tied off**; whether DDR4 read leveling needs it is not decided.
- **No DDR4 board target** exists, so write leveling has run only against the DFI slave model.
- **Stale file headers.** The plane's header and the interfaces' headers point at andesite's in-tree MAS and still say "andesite" in comments (`tp:21`, `:329`); the documentation of these blocks is this chapter.
