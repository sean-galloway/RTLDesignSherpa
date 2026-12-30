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

# Training: `mc_xddr4_training_plane` as diorite wires it

## Purpose

The training plane runs the PHY-assisted leveling and calibration sequences:
write leveling, read leveling (MPR) and CA / WDQ training. Each engine is a
common-ip block (`mc_xddr4_wrlvl_ifc`, `mc_xddr4_rdlvl_ifc`,
`mc_xddr4_ca_train_ifc`) under the macro `mc_xddr4_training_plane`, shared with
andesite; the plane's states, engines, pin mux and crossing are in the shared
chapter
[the DDR4 training plane](../../shared_mas/ch_xddr4_training_plane/01_xddr4_training_plane.md).
This chapter shows what diorite connects.

**What is live.** Write leveling is live. Read leveling and CA / WDQ training
are built inside the plane and held off: `diorite_core` ties their enables and
timings to 0 and the PHY's read-leveling request is not a core pin
(`diorite_core.sv:1250-1330`, memory-controllers MC-066: no CSR yet). The
plane's output of read-leveling, CA-training and WDQ results is left open.

## The training plane in diorite

### Figure 12.1: mc_xddr4_training_plane as diorite wires it: write leveling live, read leveling and CA training built and held off

![mc_xddr4_training_plane as diorite wires it](../assets/graphviz/65_diorite_training_plane.png)

**Source:** [65_diorite_training_plane.dot](../assets/graphviz/65_diorite_training_plane.dot)

Read it top to bottom. Three groups come in across the top: the write-leveling
registers, the mode-register decode of MR1 bit 7 and the held-off inputs. A
one-active arbiter (idle, write leveling, read leveling, CA; priority in that
order) gives the pins to one engine. The write-leveling interface runs the
handshake; the read-leveling and CA engines are dashed because they never
start. The engines' requests cross from `aclk` to `dfi_clk` through three-flop
synchronizers (a `sync_pulse` for the strobe) and drive the DFI leveling pins;
the engines' MRS requests go through the maintenance command shell
(`mc_training_shell`, two slots, idle on diorite) to the scheduler's
maintenance port.

`u_train_plane` is at `diorite_core.sv:1255-1330`:

| Port group | Connection in diorite |
|---|---|
| `mc_clk`, `mc_rst_n` | `aclk`, `aresetn`; `dfi_clk`, `dfi_rstn` for the pin side |
| `wrlvl_en_i` | `w_wrlvl_en`: MR1 bit 7 from `u_mode_reg` |
| `wrlvl_strobe_i`, `wrlvl_cs_sel_i` | `WRLVL_CFG.wrlvl_strobe`, `wrlvl_cs_sel` |
| `t_wldqsen_i`, `t_wlmrd_i`, `t_wlmrd_max_i`, `t_wlo_i`, `t_wloe_i` | `WRLVL_TIMING0..2` |
| `tmod_i` | `INIT_TIMING3.t_mod_wait` |
| `rdlvl_en_i`, `rdlvl_cs_sel_i`, `csr_mr3_mpr_*`, `t_mpr_*`, `t_rdlvl_timeout_i` | 0 |
| `ca_train_en_i`, `wdq_cal_en_i`, `chan_sel_i`, `csr_mpc_*`, `t_ca_train_i`, `t_wdq_cal_i`, `t_ca_timeout_i` | 0 |
| `mpr_pattern_i`, `ca_sample_i`, `wdq_sample_i` | 1'b0: unsynchronized inside the plane, so tied |
| `dfi_phylvl_req_cs_n_o`, `dfi_phylvl_ack_cs_n_i`, `dfi_phy_wrlvl_cs_n_o`, `dfi_wrlvl_strobe_o` | the DFI leveling pins of the core |
| `dfi_phylvl_req_cs_n_i` | all ones (no read-leveling request from the PHY, inactive high); `dfi_phylvl_ack_cs_n_o`, `dfi_phy_rdlvl_cs_n_o` open |
| `wrlvl_prime_dq_i` | `dfi_prime_dq_i` (a `dfi_clk` signal) |
| `trn_cmd_req_o`, `trn_cmd_ack_i`, `trn_cmd_op_o`, `trn_cmd_bank_o`, `trn_cmd_addr_o`, `trn_cmd_mpc_o` | the scheduler plane's maintenance port; the MPC opcode has no slot in the DFI 4.0 command word and is dropped |
| `wrlvl_result_valid_o` ... `wrlvl_state_o` | `WRLVL_STATUS0`, `WRLVL_STATUS1` |
| every `rdlvl_*_o`, `ca_train_*_o` result | open |

: Table 12.1: `u_train_plane` connections

## The write-leveling interface in diorite

### Figure 12.2: mc_xddr4_wrlvl_ifc as diorite wires it: the write-leveling handshake state machine

![mc_xddr4_wrlvl_ifc as diorite wires it](../assets/graphviz/66_diorite_wrlvl_ifc.png)

**Source:** [66_diorite_wrlvl_ifc.dot](../assets/graphviz/66_diorite_wrlvl_ifc.dot)

While `wrlvl_en_i` (MR1 bit 7) is low the interface sits in `WL_OFF`. When it
goes high the interface walks `WL_DQSEN` (wait `t_wldqsen`), `WL_MRD` (wait
`t_wlmrd`) and reaches `WL_READY`; each strobe (`WRLVL_CFG.wrlvl_strobe`) then
takes it to `WL_WAIT_WLO` for `t_wlo` and back, counting attempts and result
flips. If `t_wlmrd_max` is non-zero and no strobe arrives for that long in
`WL_READY`, it goes to `WL_TIMEOUT` and sets the timeout flag. The status is
`WRLVL_STATUS0` and `WRLVL_STATUS1`. It needs a PHY that answers the leveling
handshake; diorite's tree has no PHY, and the testbench answers the pins
(`mc_xddr4_wrlvl_ifc.sv:70-142`).

## How write leveling is entered

Write leveling is live only if MR1 bit 7 is set in the image the init sequencer
sent, because `wrlvl_en_i` comes from the mode-register shadow and the shadow is
written only by init (Chapter 10). The MR1 register resets to 0x0001 (bit 7
clear), so a default build leaves write leveling disabled. A run-time entry
needs: write `MR1` with bit 7 set, restart init with `CTRL.init_force_restart`,
wait for `STATUS.init_done` and the two waits, then write
`WRLVL_CFG.wrlvl_strobe` once per attempt. There is no
CSR that enables write leveling directly.

## Open questions and stale comments

- ISSUE-036: the plane's DFI pin mux is a combinational case on the engine
  state, and its outputs go into `cdc_synchronizer` instances. A synchronizer's
  source must be a flop; the mux output can glitch as the state and the
  per-engine requests change. Whether a one-cycle false training request or
  strobe can reach the PHY, or every consumer is level-qualified, is not
  decided. Registering the mux outputs in the controller clock first (one cycle
  of latency) is the safe form. No CDC tool was run, and a simulation cannot
  show the glitch.
- Read leveling and CA / WDQ training have no CSR and no DFI request pin on
  diorite (MC-066).
- The write-leveling interface has run only against the testbench's pin model;
  no PHY exists.
