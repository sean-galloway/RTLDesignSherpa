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

# Init and Mode Registers: `mc_xddr4_init_sequencer` and `mc_xddr4_mode_register` as diorite wires them

## Purpose

The init sequencer brings the DRAM up (RESET_n, CKE, the seven mode-register
MRS commands, ZQCL, the DLL and ZQ waits) and owns RESET_n and CKE. The
mode-register store keeps the images the sequencer sent and decodes the policy
bits other blocks need. The two blocks are common-ip RTL shared with andesite
(`common-ip/rtl/fub/mc_xddr4_init_sequencer.sv`,
`mc_xddr4_mode_register.sv`); their states, tables, ports and parameters are in
the shared chapter
[the DDR4 init, mode-register, refresh and ZQ blocks](../../shared_mas/ch_xddr4_init_refresh/01_xddr4_init_mode.md).
This chapter shows how `diorite_core` instantiates them.

## The init sequencer in diorite

### Figure 10.1: mc_xddr4_init_sequencer as diorite wires it (aclk): the waits, the mode-register images, the power-up state machine and its outputs

![mc_xddr4_init_sequencer as diorite wires it](../assets/graphviz/61_diorite_init_sequencer.png)

**Source:** [61_diorite_init_sequencer.dot](../assets/graphviz/61_diorite_init_sequencer.dot)

Read it top to bottom. The control inputs, the wait values and the mode-register
images come in across the top. A wait counter, loaded on every state entry,
runs beside a combinational MR select that walks the fixed order MR3, MR6, MR5,
MR4, MR2, MR1, MR0. The power-up state machine takes the counter's zero, the
acknowledge and the MR image and drives RESET_n, CKE, the MRS and ZQCL command
requests, the MR load strobe and the init status.

`u_init` is at `diorite_core.sv:804-858`:

| Port group | Connection in diorite |
|---|---|
| `clk`, `reset_n` | `aclk`, `aresetn` (the sequencer is an aclk block) |
| `csr_memtype` | `memtype_i` (from `PHY_TIMING.memtype`): 0 DDR4; any other value ends in `ST_ERROR` and raises `init_err_o` |
| `csr_init_trigger` | `init_restart_i` (`CTRL.init_force_restart`, a one-cycle pulse) |
| `csr_geardown_en`, `csr_parity_en` | 1'b0, 1'b0: gear-down and CA parity are not on this SKU (`:813-814`) |
| `tinit1_csr` | `INIT_TIMING0.t_init_wait` (0xC350 = 50,000) |
| `tinit3_csr` | `{t_init_wait_i, 1'b0}`, twice the register: 100,000 cycles (`:503`; a 17-bit counter, `TINIT_W` 17) |
| `tinit4_csr` | `INIT_TIMING3.t_cke_wait` (0x0036 = 54) |
| `tdllk_csr` | `INIT_TIMING0.t_dll_wait` (0x0096 = 150) |
| `tzqinit_csr` | `INIT_TIMING2.t_zqinit_wait` (0x0100 = 256) |
| `tmrd_csr`, `tmod_csr` | `INIT_TIMING1.t_mrd_wait` (2), `INIT_TIMING3.t_mod_wait` (6) |
| `csr_mr0_image` | `mr0_i | 0x0100` (A8 DLL reset ORed in): 0x0210 goes out as 0x0310 (`:801`) |
| `csr_mr5_image` | `mr5_i & ~0x1800` (the DBI bits forced to 0) (`:802`) |
| `csr_mr1_image`, `mr2`, `mr3`, `mr4`, `mr6` | the registers as written |
| `cmd_ack` | the scheduler's accept of an `OP_MRS` or `OP_ZQCL` (`:860`) |
| `parity_alert_i`, `recovery_interval_i`, `csr_telem_clear_i`, `retract_ack_i` | 0: the recovery sub-FSM is not entered, its observation outputs are open |
| outputs `reset_n_out` | directly `dfi_reset_n_o` |
| outputs `cke_out` | `w_cke`, to the DFI plane's `cke_i`, registered onto `dfi_clk` there |
| outputs `cmd_req`, `cmd_op`, `cmd_bank`, `cmd_addr` | the scheduler's external-init port (`init_cmd_valid_i` and so on); the MR number rides the flat bank as {1'b0, idx} (`:863`) |
| outputs `mr_load`, `mr_image_out` | the mode-register write port, `wr_addr = {3'b000, idx}` (`:865`) |
| outputs `init_done`, `init_err` | `init_done_o`, `init_err_o`; `STATUS.init_done`, `STATUS.init_error` |
| outputs `zq_cal_start`, `gear_down_entry`, `ca_train_start` | open |
| `parity_enable_out` | `w_parity_en`, to the DFI plane's `parity_en_i` and `MR_DECODE.parity_enable` |

: Table 10.1: `u_init` connections (`diorite_core.sv:804-864`)

The reset values quoted above are the register resets of `diorite_csr.rdl` and
are a simulation design point at 200 MHz and DDR4-1600; they are not measured
on a PHY and not board-validated (the 5 ns column of Table XI.4 in the shared
chapter has the nanosecond values). The sequencer starts out of reset
(`ST_POR` to `ST_RESET_ASSERT`) without waiting for the PHY's init-complete and
has no restart quiesce (MC-066).

## The mode-register store in diorite

### Figure 10.2: mc_xddr4_mode_register as diorite wires it (aclk): the MR0 to MR6 shadow and the policy decode

![mc_xddr4_mode_register as diorite wires it](../assets/graphviz/62_diorite_mode_register.png)

**Source:** [62_diorite_mode_register.dot](../assets/graphviz/62_diorite_mode_register.dot)

The store is written only by the init sequencer, at `wr_addr = {3'b000, MR
index}` with the image after the DBI mask, and read by the decode (`u_mode_reg`,
`diorite_core.sv:867-893`). Its read port is unused (`rd_en_i` 0) and
`rank_i` is tied 0.

| Output | Use in diorite |
|---|---|
| `rtt_nom_o`, `rtt_wr_o`, `rtt_park_o` | `MR_DECODE.rtt_nom`, `rtt_wr`, `rtt_park` (read-only status) |
| `rd_dbi_en_o`, `wr_dbi_en_o` | `MR_DECODE.rd_dbi_en`, `wr_dbi_en`: 0, because the stored MR5 has the DBI bits cleared (BUG-028) |
| `wrlvl_en_o` | `u_train_plane.wrlvl_en_i` (MR1 bit 7) |
| `fgr_factor_o`, `mpr_page_o`, `ca_parity_lat_o`, `lpddr4_odt_o`, `mr_sel_o`, `mr_data_o`, `rd_data_o` | open: the refresh FGR mode is the register `REF_FGR_CFG`, not MR3 |

: Table 10.2: Outputs of `u_mode_reg`

Because the store is written only by init, a later register write to `MR1`
does not change `wrlvl_en_o`: write leveling needs `MR1.VAL` bit 7 set before an
init restart (`CTRL.init_force_restart`), after which the sequencer sends the
new MR1 and the shadow follows. The test suite checks the readback of
`MR_DECODE` against the stored images
(`dv/tests/top/test_diorite_top_geared.py`).

## The mode-register reset set

Both DDR4 controllers carry one reset set, valid for DDR4-1600 with CK 1.25 ns,
CL 11 and CWL 9 (BUG-027, BUG-029): MR0 0x0210, MR1 0x0001, MR2 0x0000, MR3
0x0000, MR4 0x0000, MR5 0x0400 (data mask on), MR6 0x0400 (tCCD_L 5). The bit
derivation is Table XI.2 of the shared chapter. The test
`test_diorite_mr_resets_are_a_valid_ddr4_1600_set`
(`dv/tests/macro/test_diorite_csr_map.py`) holds the set.

## Open questions and stale comments

- The restart drops RESET_n with no quiesce; banks may be open and reads in
  flight (MC-066).
- The init chain does not wait for `dfi_init_complete` (MC-066).
- Write leveling is entered only by setting MR1 bit 7 and restarting init; no
  CSR sets it at run time.
