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


# The Training Plane, `andesite_training_plane`

`andesite_training_plane`
(`research-ip/andesite-ddr4-lpddr4/rtl/macro/andesite_training_plane.sv`)
holds the three training interfaces of andesite and the logic that lets one
run at a time. `andesite_core` builds it as `u_train_plane`
(`andesite_core.sv:907-979`). The plane does not move any delay itself: it
runs the DFI leveling handshakes and the DRAM commands that put the device
into and out of a training mode. The delay search belongs to the PHY and to
whatever drives the plane's start inputs.

### Figure 10.1: andesite_training_plane: one plane state machine, three training interfaces, the common shell and the pin synchronizers

![andesite_training_plane: one plane state machine, three training interfaces, the common shell and the pin synchronizers](../assets/graphviz/70_andesite_training_plane.png)

**Source:** [70_andesite_training_plane.dot](../assets/graphviz/70_andesite_training_plane.dot)

## The plane state machine

| State | Entered when | Leaves when |
|---|---|---|
| `ST_IDLE` | reset | see the next three rows, in this priority |
| `ST_WRLVL` | `wrlvl_en_i` is 1 | `wrlvl_en_i` is 0 |
| `ST_RDLVL` | a read-leveling request is pending | `rdlvl_result_valid_o` |
| `ST_CA` | a CA or a write-DQ request is pending | `ca_train_result_valid_o` |

: Table 10.1: The plane state machine (`andesite_training_plane.sv:125-176`)

`rdlvl_en_i`, `ca_train_en_i` and `wdq_cal_en_i` each set a pending flop;
the flop clears when its interface is started (`:136-153`). When both a CA
and a write-DQ request are pending, the CA flow runs and both flops clear
(`:147-150`, `:265-266`).

`wrlvl_en_i` is not a pulse. It is bit 7 of the MR1 image held by the mode
register (`andesite_core.sv:786`, `:912`). The plane stays in `ST_WRLVL`
for as long as that image bit is 1, and the image changes only when the
init sequencer writes MR1.

## Write leveling, `andesite_wrlvl_ifc`

Instance `u_wrlvl` (`andesite_training_plane.sv:201-227`). It issues no
DRAM command.

### Figure 10.2: andesite_wrlvl_ifc: the write-leveling state machine, its window counters and the DFI pins it drives

![andesite_wrlvl_ifc: the write-leveling state machine, its window counters and the DFI pins it drives](../assets/graphviz/71_andesite_wrlvl_ifc.png)

**Source:** [71_andesite_wrlvl_ifc.dot](../assets/graphviz/71_andesite_wrlvl_ifc.dot)

| State | What happens |
|---|---|
| `WL_OFF` | Leveling not enabled. On enable: load tWLDQSEN |
| `WL_DQSEN` | Waits `t_wldqsen_i`, then loads tWLMRD |
| `WL_MRD` | Waits `t_wlmrd_i` |
| `WL_READY` | Waits for `strobe_i`, one pulse from the host per DQS edge wanted. Goes to `WL_TIMEOUT` when `t_wlmrd_max_i` is nonzero and that long has passed with no strobe |
| `WL_WAIT_WLO` | Waits `t_wlo_i`, then samples the prime DQ bit as the result, counts a flip if it differs from the previous result, and returns to `WL_READY` |
| `WL_TIMEOUT` | Stays until the enable drops |

: Table 10.2: States of write leveling (`andesite_wrlvl_ifc.sv:69-186`)

The outputs are flops (`:203-232`): the leveling request and the
write-leveling mode select are low for the selected chip select while the
enable is high; the strobe is high for one cycle when `strobe_i` arrives
in `WL_READY`. The PHY's acknowledge input `dfi_phylvl_ack_cs_n_i` is a
port of the module and no logic reads it; `t_wloe_i` is marked unused in
the port list (`:45`).

## Read leveling, `andesite_rdlvl_ifc`

Instance `u_rdlvl` (`andesite_training_plane.sv:229-260`).

### Figure 10.3: andesite_rdlvl_ifc: MPR entry by MRS, the DFI read-leveling handshake, pattern capture, MPR exit and the report

![andesite_rdlvl_ifc: MPR entry by MRS, the DFI read-leveling handshake, pattern capture, MPR exit and the report](../assets/graphviz/72_andesite_rdlvl_ifc.png)

**Source:** [72_andesite_rdlvl_ifc.dot](../assets/graphviz/72_andesite_rdlvl_ifc.dot)

| State | What happens |
|---|---|
| `ST_IDLE` | Waits for the start from the plane |
| `ST_MPR_ENTRY` | Requests one MRS to MR3 with the image `csr_mr3_mpr_enter_i`; after the grant waits `tmod_i`, then loads `t_mpr_enter_i` |
| `ST_HANDSHAKE` | Drives the acknowledge and the read-leveling mode select low for the selected chip select; waits for the PHY's request. If `t_rdlvl_timeout_i` is nonzero and expires: status timeout, straight to `ST_REPORT` |
| `ST_CAPTURE` | Waits `t_mpr_readout_i`, then stores `mpr_pattern_i` as the result of the chip select |
| `ST_MPR_EXIT` | Requests one MRS to MR3 with `csr_mr3_mpr_exit_i`; after the grant waits `tmod_i` |
| `ST_REPORT` | Pulses `result_valid_o`; sets the status to converged unless it is timeout |

: Table 10.3: States of read leveling (`andesite_rdlvl_ifc.sv:79-223`)

The MRS request is `OP_MRS`, bank 3 (the MR number), address the selected
image (`:226-229`).

## CA and write-DQ training, `andesite_ca_train_ifc`

Instance `u_ca_train` (`andesite_training_plane.sv:262-288`). One machine
serves both flows; the flow is latched at the start.

### Figure 10.4: andesite_ca_train_ifc: MPC entry, sampling, MPC exit and the report

![andesite_ca_train_ifc: MPC entry, sampling, MPC exit and the report](../assets/graphviz/73_andesite_ca_train_ifc.png)

**Source:** [73_andesite_ca_train_ifc.dot](../assets/graphviz/73_andesite_ca_train_ifc.dot)

| State | What happens |
|---|---|
| `ST_IDLE` | Waits for a CA or a write-DQ start |
| `ST_MPC_ENTER` | Requests one MPC; after the grant waits `t_ca_train_i` or `t_wdq_cal_i`. First pass: go to `ST_SAMPLE`. Second pass (`r_exit` = 1): go to `ST_REPORT`. While the request waits for its grant, `t_ca_timeout_i` (if nonzero) can end the flow with status timeout |
| `ST_SAMPLE` | Stores `ca_sample_i` or `wdq_sample_i` for the selected channel, sets `r_exit`, returns to `ST_MPC_ENTER` |
| `ST_REPORT` | Pulses `result_valid_o`; sets the status to converged unless it is timeout |

: Table 10.4: States of CA and write-DQ training (`andesite_ca_train_ifc.sv:74-201`)

The MPC opcode is one of four 6-bit images: enter or exit, CA or write-DQ
(`:204-207`). The state `ST_MPC_EXIT` is declared and never entered: the
exit command reuses `ST_MPC_ENTER`.

## The training shell and the pin synchronizers

### Figure 10.5: mc_training_shell (2 slots) and the training pin synchronizers

![mc_training_shell (2 slots) and the training pin synchronizers](../assets/graphviz/74_andesite_training_shell_cdc.png)

**Source:** [74_andesite_training_shell_cdc.dot](../assets/graphviz/74_andesite_training_shell_cdc.dot)

**The shell.** `mc_training_shell` `u_shell`
(`andesite_training_plane.sv:329-358`; module
`common-ip/rtl/macro/mc_training_shell.sv`) merges the command requests of
the interfaces into one training command for the scheduler plane. andesite
builds it with 2 slots: slot 0 is read leveling, slot 1 is CA and write-DQ
training with `OP_MPC` and the opcode in the 6-bit extra field
(`:302-324`). The lowest slot wins (`mc_training_shell.sv:67-82`). The
shell's calibration-capture synchronizers (`:90-106`) have their inputs
tied off.

**The synchronizers.** The DFI leveling pins are on `dfi_clk`; the
interfaces run on `aclk`.

| Direction | Instances | Signals |
|---|---|---|
| `aclk` to `dfi_clk` | `u_wl_req_sync`, `u_wl_mode_sync`, `u_rl_ack_sync`, `u_rl_cs_sync`: `cdc_synchronizer`, 3 flops (`:403-426`) | write-leveling request and mode select; read-leveling acknowledge and mode select |
| `aclk` to `dfi_clk` | `u_wl_strobe_sync`: `sync_pulse` (`:433-440`) | the write-leveling strobe |
| `dfi_clk` to `aclk` | `u_wl_ack_sync`, `u_rl_req_sync`, `u_wl_dq_sync`: `cdc_synchronizer`, 3 flops (`:452-469`) | the PHY's write-leveling acknowledge, its read-leveling request, the prime DQ bit |

: Table 10.5: Synchronizers of the training plane

The active-low pins are inverted before each synchronizer and again after
it, so that the synchronizer's reset value, 0, reads as not asserted
(`:396-401`). A pin mux in front of the synchronizers drives the pins from
the interface the plane state selects, and holds them not asserted
otherwise (`:367-385`).

Three inputs are **not** synchronized: `mpr_pattern_i`, `ca_sample_i` and
`wdq_sample_i` go straight to their interfaces (`:244`, `:275-276`).

## What the core connects

`andesite_core` wires every control and wait input of the plane to a port
of its own and leaves every result and counter output of the plane open
(`andesite_core.sv:958-978`): the write-leveling result, attempts, flips,
timeout and state; the read-leveling result, status and counts; the CA
result, status and counts. Nothing outside the plane can read whether a
training pass finished.

## Open questions

The open items of this chapter are collected in the last chapter.
