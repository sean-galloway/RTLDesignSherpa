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

# The Training Plane

andesite builds the common-ip DDR4 training plane, `mc_xddr4_training_plane`
(`common-ip/rtl/macro/mc_xddr4_training_plane.sv`), as `u_train_plane`
(`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:1047-1119`). The
plane holds the write-leveling, read-leveling and CA / write-DQ training
interfaces, the plane state machine that lets one run at a time, the common
training shell and the pin synchronizers between `aclk` and `dfi_clk`. It
moved out of andesite's tree on 2026-12-29 (it was `andesite_training_plane`,
with `andesite_wrlvl_ifc`, `andesite_rdlvl_ifc`, `andesite_ca_train_ifc`).
Its state machines, timing rules and figures are in the shared chapter
[The DDR4 training plane](../../shared_mas/ch_xddr4_training_plane/01_xddr4_training_plane.md).
This chapter says only how andesite connects it.

### Figure 10.1: mc_xddr4_training_plane in andesite: register fields in, status out, MRS and MPC requests to the scheduler plane, leveling pins to the PHY

![mc_xddr4_training_plane in andesite: register fields in, status out, MRS and MPC requests to the scheduler plane, leveling pins to the PHY](../assets/graphviz/70_andesite_training_plane.png)

**Source:** [70_andesite_training_plane.dot](../assets/graphviz/70_andesite_training_plane.dot)

## How andesite wires the plane

| Connection | Wiring | Lines (`andesite_core.sv`) |
|---|---|---|
| Parameter | `NUM_CS` = the core's `NUM_CS` (1 by default); the plane has no other parameter | `:1047-1048` |
| Clock and reset | `mc_clk` is `aclk`, `mc_rst_n` is `w_aresetn` | `:1050-1051` |
| Write-leveling enable | `wrlvl_en_i` is `w_wrlvl_en`, bit 7 of the MR1 image held by the mode register (not a register of its own); the plane stays in write leveling while that bit is 1, and the image changes only when the init sequencer writes MR1 | `:1052`, `:926` |
| Control and waits | every start, chip-select, image and wait input is a port of the core, driven by the `WRLVL_*`, `RDLVL_*` and `CATRN_*` registers in `andesite_top` | `:1053-1078` |
| Samples | `mpr_pattern_i`, `ca_sample_i`, `wdq_sample_i` are ports of the core and go straight to the interfaces, not synchronized | core ports `:301`, `:324-325`; connected `:1089-1091` |
| Maintenance commands | `trn_cmd_*` go to the scheduler plane's training port; the grant comes back as `trn_cmd_ack` | `:823-827`, `:1035-1040`, `:1092-1097` |
| DFI leveling pins | `dfi_phylvl_*`, `dfi_phy_wrlvl_cs_n_o`, `dfi_wrlvl_strobe_o`, `dfi_prime_dq_i`, `dfi_phy_rdlvl_cs_n_o` are core ports, through the plane's 3-flop synchronizers | `:1079-1088` |
| Status | the 22 status outputs (`wrlvl_*` 7, `rdlvl_*` 7, `ca_train_*` 7, plus `wrlvl_en_o` taken from the mode register) are core outputs, read back through `WRLVL_STATUS0/1`, `RDLVL_STATUS0/1`, `CATRN_STATUS0/1`; before 2026-12-29 the core left them open | `:1098-1118`, `:1122` |

: Table 10.1: How `andesite_core` connects `mc_xddr4_training_plane`

The registers and their reset values are in the CSR map chapter. Nothing in
this book claims a training pass has run on a device: the top suite starts no
training flow in the integrated core, and the training plane's own tests are in
the common-ip suite (configuration chapter).

## What is andesite-specific and open

- The sample inputs are not synchronized (the plane takes them on `aclk`).
- The plane's pin synchronizers take a combinational case-mux
  (ISSUE-036, open).
- `mc_xddr4_ca_train_ifc` drops `cmd_req_o` on a timeout (BUG-033, closed);
  its status is the last result, cleared when a new sweep starts (ruled
  2026-12-30, BUG-033 "Left"); `mc_xddr4_rdlvl_ifc` keeps a sticky timed-out
  status.
- Write leveling is entered by MR1 bit 7 of the image the init sequencer
  writes, and by nothing else, so the plane cannot leave it without a
  re-run of init with the bit clear.
- Read leveling and CA training are present as blocks and the host must
  start them through the registers; LPDDR4 CA / write-DQ training cannot run
  because LPDDR4 does not initialise.

The open items are collected in the last chapter.
