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
# Init Sequencer and Mode Register, `u_init` and `u_mode_reg`

scoria runs the DDR3 power-up sequence in two common blocks that sit in
`scoria_core`, outside the scheduler plane:

- `u_init`, a `mc_xddr3_init_sequencer`
  (`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:991-1028`). It owns
  the RESET# and CKE pins, times the JEDEC waits and issues the mode-register
  sets and the ZQCL.
- `u_mode_reg`, a `mc_xddr3_mode_register` (`scoria_core.sv:1030-1053`). It
  keeps a copy (a shadow) of each mode register the sequencer writes and
  decodes CL, CWL, BL, write recovery and the write-leveling enable from it.

The scheduler plane is built without its own init blocks
(`HAS_INIT_SEQUENCER` 0, `HAS_MODE_REGISTER` 0, `scoria_core.sv:1125-1126`).

## Block diagram

### Figure 11.1: scoria DDR3 init on aclk: the sequencer u_init, the mode-register shadow u_mode_reg and the restart quiesce condition of scoria_core

![scoria DDR3 init on aclk: the sequencer u_init, the mode-register shadow u_mode_reg and the restart quiesce condition of scoria_core](../assets/graphviz/61_scoria_init_mode_reg.png)

**Source:** [61_scoria_init_mode_reg.dot](../assets/graphviz/61_scoria_init_mode_reg.dot)

Figure 11.1 reads top to bottom in three columns. The centre column is the
sequencer: the restart edge detect, the state machine, and the flops that
drive RESET#, CKE, `dfi_init_start` and `init_done`. The right column is the
command path: the decode of the state into one init command, the write of
the same value into the shadow, the field decode and its output flops. The
left column is the quiesce condition that `scoria_core` computes for a
runtime restart. Everything is on `aclk`; neither block has a clock
crossing.

## How to read the citations in this chapter

| Tag | File (relative to `projects/components/mem-ctrl-ip/`) |
|---|---|
| SC | `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv` |
| ST | `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_top.sv` |
| RDL | `research-ip/scoria-ddr3-lpddr3/rtl/macro/scoria_csr.rdl` |
| IS | `common-ip/rtl/fub/mc_xddr3_init_sequencer.sv` |
| MR | `common-ip/rtl/fub/mc_xddr3_mode_register.sv` |
| SP | `common-ip/rtl/macro/mc_scheduler_plane.sv` |
| AB | `common-ip/rtl/fub/mc_cmd_arb_bank.sv` |
| CDC | `common-ip/rtl/fub/mc_dfi_cdc.sv` |

: Table 11.1: Citation tags used in this chapter

`IS:285-389` means lines 285 to 389 of the init sequencer, in the working
tree of 2026-12-27.

## Instances and parameters

| Instance | Module | Parameter | Value in scoria | Source |
|---|---|---|---|---|
| `u_init` | `mc_xddr3_init_sequencer` | `NUM_BANKS` | the core's `NUM_BANKS`, default 8 | SC:992 |
| | | `ROW_WIDTH` | the core's `ROW_WIDTH`, default 14 | SC:993 |
| | | `RESTART_QUIESCE` | the core's `RESTART_QUIESCE`, default 1 | SC:156, SC:994 |
| | | `BKW` | derived, `$clog2(NUM_BANKS)` | IS:105 |
| `u_mode_reg` | `mc_xddr3_mode_register` | `NUM_RANKS` | the core's `NUM_RANKS`, default 1 | SC:1031 |
| | | `MAX_MR_IDX` | 17, the module default | MR:38 |

: Table 11.2: Instances and parameters of the init blocks

`RESTART_QUIESCE` 1 builds the quiescing restart path into the sequencer.
Whether a restart uses it is a runtime choice, `CTRL.restart_quiesce_en`,
which resets to 0 (RDL:80-91). See "Runtime restart" below.

## Ports as scoria connects them

### `u_init`

| Port | Connection | Source |
|---|---|---|
| `mc_clk`, `mc_rst_n` | `aclk`, `aresetn` | SC:996-997 |
| `memtype_i` | the core's `memtype_i`; from `PHY_TIMING.memtype`, 0 = DDR3, 1 = LPDDR3 | SC:998; ST:426; RDL:303 |
| `dram_reset_n_o` | the core output `dfi_reset_n_o` | SC:999 |
| `cke_o` | `w_cke`, replicated onto every rank and phase of `dfi_cke_o` | SC:1000, SC:660 |
| `t_init_wait_i`, `t_dll_wait_i` | `INIT_TIMING0` | SC:1001-1002; ST:635-636 |
| `t_xpr_wait_i`, `t_zqinit_wait_i` | `INIT_TIMING2` | SC:1003-1004; ST:640-641 |
| `t_mrd_wait_i`, `t_rp_wait_i`, `t_rfc_wait_i` | `INIT_TIMING1` | SC:1005-1007; ST:637-639 |
| `mr0_i` .. `mr3_i` | `MR0.VAL` .. `MR3.VAL` | SC:1008-1011; ST:642-645 |
| `init_restart_i` | `CTRL.init_force_restart` | SC:1012; ST:646 |
| `quiesce_done_i` | `w_quiesce_done`, computed in the core | SC:1013, SC:978-979 |
| `restart_quiesce_en_i` | `CTRL.restart_quiesce_en` | SC:1014; ST:577 |
| `dfi_init_start_o` | `w_init_start`, to the DFI plane's `init_start_i` | SC:1015, SC:1509 |
| `dfi_init_complete_i` | `w_init_complete`, from the DFI plane's `init_complete_o` | SC:1016, SC:1510 |
| `mr_seq_we_o`, `mr_seq_index_o`, `mr_seq_data_o` | the write port of `u_mode_reg` | SC:1017-1019, SC:1036-1038 |
| `init_cmd_valid_o`, `_op_o`, `_bank_o`, `_row_o` | the scheduler plane's external-init port | SC:1020-1023, SC:1269-1272 |
| `zqcl_req_o` | open | SC:1024 |
| `zqcl_grant_i` | 0 | SC:1025 |
| `init_busy_o` | open | SC:1026 |
| `init_done_o` | the core output `init_done_o` | SC:1027 |

: Table 11.3: Ports of `u_init`

`init_done_o` is used in six places: it enables `u_refresh` (SC:1079), it
is the scheduler plane's `init_done_i` (SC:1268), it enables the training
plane (SC:1410), it gates the static ODT (SC:1561), it is an Ocelus event
(SC:1649), and `scoria_top` copies it to `STATUS.init_done` and to its own
port (ST:306, ST:652).

### `u_mode_reg`

| Port | Connection | Source |
|---|---|---|
| `mc_clk`, `mc_rst_n` | `aclk`, `aresetn` | SC:1033-1034 |
| `memtype_i` | the core's `memtype_i` | SC:1035 |
| `mr_we_i`, `mr_index_i`, `mr_data_i` | `u_init`'s `mr_seq_*` | SC:1036-1038 |
| `mr_rank_i` | 0 | SC:1039 |
| `mr_req_o`, `mr_req_index_o`, `mr_req_data_o`, `mr_req_rank_o` | open | SC:1040, SC:1042-1044 |
| `mr_grant_i` | 0 | SC:1041 |
| `cl_o`, `cwl_o`, `bl_o` | core outputs; `scoria_top` copies them to `TIMINGS_CL_CWL_WR.CL`, `.CWL`, `.bl_dec` | SC:1045-1047; ST:310-312 |
| `wr_o` | core output `mr_wr_o`; to `WRLVL_STATUS1.mr_wr` | SC:1051; ST:326 |
| `wrlvl_en_o` | `w_wrlvl_en`: to the training plane and, as `wrlvl_en_o`, to `WRLVL_STATUS1.wrlvl_en` | SC:1052, SC:659, SC:1423; ST:327 |
| `al_o`, `drv_strength_o`, `odt_o` | open | SC:1048-1050 |

: Table 11.4: Ports of `u_mode_reg`

## The init sequencer, `u_init`

### Figure 11.2: scoria DDR3 power-up sequence (top) and quiescing runtime restart (bottom) of u_init, one column per sequencer state, not to scale

![scoria DDR3 power-up sequence (top) and quiescing runtime restart (bottom) of u_init, one column per sequencer state, not to scale](../assets/graphviz/62_scoria_init_sequence.png)

**Source:** [62_scoria_init_sequence.dot](../assets/graphviz/62_scoria_init_sequence.dot)

Figure 11.2 has one column per state. The top grid is the power-up
sequence; the bottom grid is a runtime restart with the quiesce enabled.

### How the state machine steps

The sequencer is a state register `r_state`, a resume register `r_next` and
a 16-bit countdown `r_wait` (IS:258-262). A state that issues a command or
moves a pin is occupied for exactly one cycle. It loads `r_wait` with the
wait that follows it, loads `r_next` with the next state, and goes to
`S_WAIT`. `S_WAIT` counts `r_wait` down to 0 and then resumes at `r_next`
(IS:383-384). A wait of N therefore takes N + 1 cycles in `S_WAIT`.

| State | What it does | Wait loaded | Next | Source |
|---|---|---|---|---|
| `S_RESET` | nothing; one cycle | none | `S_DFI_INIT` | IS:308 |
| `S_DFI_INIT` | waits for `dfi_init_complete_i` | `t_init_wait` | `S_D3_RSTN` (DDR3) or `S_L_RESET` (LPDDR3) | IS:309-313 |
| `S_D3_RSTN` | clears the RESET# and CKE latches (both pins low) | `t_init_wait` | `S_D3_CKE` | IS:324-328 |
| `S_D3_CKE` | sets the RESET# latch (RESET# high, CKE still low) | `t_init_wait` | `S_D3_XPR` | IS:329-344 |
| `S_D3_XPR` | sets the CKE latch (CKE high) | `t_xpr_wait` | `S_D3_MR2` | IS:345-350 |
| `S_D3_MR2` | MRS to MR2 with `mr2_i`; writes shadow MR2 | `t_mrd_wait` | `S_D3_MR3` | IS:355, IS:433-441 |
| `S_D3_MR3` | MRS to MR3 with `mr3_i`; writes shadow MR3 | `t_mrd_wait` | `S_D3_MR1` | IS:356, IS:442-450 |
| `S_D3_MR1` | MRS to MR1 with `mr1_i`; writes shadow MR1 | `t_mrd_wait` | `S_D3_MR0` | IS:357, IS:451-459 |
| `S_D3_MR0` | MRS to MR0 with `mr0_i` OR `0x0100` (DLL reset); writes shadow MR0 with `mr0_i` unchanged | `t_mrd_wait` | `S_D3_ZQCL` | IS:358, IS:460-474, IS:196 |
| `S_D3_ZQCL` | ZQCL | the larger of `t_dll_wait` and `t_zqinit_wait` | `S_D3_LOCK` | IS:359-365, IS:475-480 |
| `S_D3_LOCK` | nothing; one cycle | none | `S_DONE` | IS:366 |
| `S_DONE` | stays | none | `S_DONE` | IS:385 |

: Table 11.5: The DDR3 power-up sequence, state by state

The mode-register order MR2, MR3, MR1, MR0 is fixed in the state machine
(IS:351-358). An MRS carries the mode-register index on the bank field and
the value on the row field (IS:428-432): `init_cmd_bank_o` is the index and
`init_cmd_row_o` is the 16-bit CSR value cut to `ROW_WIDTH` bits.

The DDR3 sequence sends no precharge-all and no init refresh. The two CSR
waits `t_rp_wait` and `t_rfc_wait` reach the sequencer (SC:1006-1007) and are
assigned to `W_RP` and `W_RFC` (IS:224, IS:227), but no state loads either
one.

### RESET# and CKE

Both pins are driven from latches, not decoded from the state
(IS:422, IS:426):

- `dram_reset_n_o` is `r_rstn_released` when the memory type is DDR3.
  The latch is cleared by reset and in `S_D3_RSTN`, and set in `S_D3_CKE`.
- `cke_o` is `r_cke_on` when the memory type is DDR3. The latch is cleared
  by reset and in `S_D3_RSTN`, and set in `S_D3_XPR`.

So at power-up RESET# is low from reset until the cycle after `S_D3_CKE`,
and CKE is low until the cycle after `S_D3_XPR`. One CSR, `t_init_wait`,
sets three windows: the wait after the PHY reports ready, the RESET#-low
window, and the CKE-low window after RESET# rises (IS:310, IS:327, IS:343).

When the memory type is LPDDR3 both outputs read 1 at all times
(IS:422, IS:426).

`scoria_core` puts RESET# on the DFI command interface as `dfi_reset_n_o`
and CKE on `dfi_cke_o`. Both are `aclk` levels and are not retimed onto
`dfi_clk` (SC:81-83, SC:660, SC:999).

### The DFI init handshake

`dfi_init_start_o` is a flop that is 1 whenever the state is not `S_RESET`
(IS:529). It goes to the DFI plane (SC:1509), which returns
`init_complete_o` (SC:1510). Inside the DFI plane, `mc_dfi_cdc` holds each
direction in a set-only flop: with `DFI_CDC_EN` 0 the flops are at
CDC:397-405; with `DFI_CDC_EN` 1 each level crosses as an edge token into
the same kind of set-only flop (CDC:250-279, CDC:281-310). Once
`init_complete` has been seen it stays 1 until reset.

### How the commands reach the DRAM

The sequencer has no grant input. Its command is a combinational decode of
the state (IS:395-517), valid for the one cycle of the command state. In
`scoria_core` the four command signals go to the scheduler plane's
external-init port (SC:1269-1272). With `HAS_INIT_SEQUENCER` 0 the plane
passes them straight to the pick core (SP:776-782).

scoria builds the BANK_PICK pick core, `mc_cmd_arb_bank`. While
`init_done_i` is low an init command is the pick core's override, taken
combinationally (AB:1770-1775, AB:1861, AB:1911-1915). It is always
treated as safe unless it is a PRE (AB:2055), and it fires when the pick
core's command output is ready (AB:2082). Demand commands cannot fire while
`init_done_i` is low (AB:1982). From there the command takes the same path
as any other: the scheduler plane's command stream to `u_dfi_plane`
(SC:1360-1367, SC:1500-1502).

### The LPDDR3 sequence

`PHY_TIMING.memtype` 1 selects LPDDR3 (ST:426). The sequencer then takes
a different chain after `S_DFI_INIT` (IS:311, IS:377-381):

| State | Command | Wait loaded | Shadow write | Source |
|---|---|---|---|---|
| `S_L_RESET` | MRW to MR63, value `0x00` | `t_init_wait` | none | IS:377, IS:481-485 |
| `S_L_ZQ` | MRW to MR10, value `0xFF` | `t_dll_wait` | none | IS:378, IS:486-490 |
| `S_L_MR1` | MRW to MR1, value `0x23` | `t_mrd_wait` | MR1 | IS:379, IS:491-498 |
| `S_L_MR2` | MRW to MR2, value `0x01` | `t_mrd_wait` | MR2 | IS:380, IS:499-506 |
| `S_L_MR3` | MRW to MR3, value `0x02` | `t_mrd_wait` | MR3 | IS:381, IS:507-514 |

: Table 11.6: The LPDDR3 chain of `u_init`

The five values are constants in the module (IS:200-204); the `MR0`..`MR3`
CSRs are not used on this chain. The index and value are packed into the
row field as `{index[5:0], value[7:0]}` (IS:211-213). No scoria test in
this book's suite list is cited here as running this chain in the
integrated core; see "Open questions".

### Init wait fields and their reset values

| Field | Reset | Used for | Source |
|---|---|---|---|
| `INIT_TIMING0.t_init_wait` | 50000 | after PHY ready; RESET# low; CKE low after RESET# | RDL:501; IS:310, IS:327, IS:343 |
| `INIT_TIMING0.t_dll_wait` | 128 | after ZQCL, with `t_zqinit_wait` (the larger is used); after MRW MR10 on LPDDR3 | RDL:502; IS:362, IS:378 |
| `INIT_TIMING1.t_mrd_wait` | 4 | after each MRS | RDL:511; IS:355-358 |
| `INIT_TIMING1.t_rp_wait` | 8 | nothing | RDL:512; IS:224 |
| `INIT_TIMING1.t_rfc_wait` | 16 | nothing | RDL:513; IS:227 |
| `INIT_TIMING2.t_xpr_wait` | 28 | after CKE high, before the first MRS | RDL:533; IS:349 |
| `INIT_TIMING2.t_zqinit_wait` | 128 | after ZQCL, with `t_dll_wait` | RDL:534; IS:362 |

: Table 11.7: Init wait fields and their reset values

All waits are counted in `aclk` cycles. The RTL does not check any of them
against a JEDEC minimum; the host program is responsible for the values.

## Mode-register reset values

The four `MRn.VAL` fields are what the DDR3 chain writes. The decode below
uses the field map of the shadow module (MR:114-124).

| Register | Reset | Field | Bits | Decoded | Source |
|---|---|---|---|---|---|
| `MR0` | `0x0420` | burst length | `[1:0]` = 00 | BL8 | RDL:329; MR:140-141 |
| | | CAS latency | `[6:4]` = 010, `[2]` = 0 | CL 6 | MR:191 |
| | | write recovery | `[11:9]` = 010 | 6 | MR:225-228 |
| | | DLL reset | `[8]` = 0 in the CSR | sent as 1: the wire value is `0x0520` | IS:196, IS:470 |
| `MR1` | `0x0006` | write-leveling enable | `[7]` = 0 | off | RDL:338; MR:243 |
| | | additive latency | `[4:3]` = 00 | 0 | MR:211-215 |
| | | drive bits `{[5],[1]}` | 01 | not decoded by the RTL | MR:248 |
| | | Rtt_nom bits `{[6],[2]}` | 01 | not decoded by the RTL | MR:249 |
| `MR2` | `0x0200` | CWL | `[5:3]` = 000 | CWL 5 | RDL:347; MR:202 |
| `MR3` | `0x0000` | - | - | - | RDL:356 |

: Table 11.8: Mode-register reset values, decoded with the shadow's field map

The mode registers are runtime CSRs. A new value reaches the DRAM only
when the sequence runs again, which is what `CTRL.init_force_restart` is
for (IS:145-149).

## The mode-register shadow, `u_mode_reg`

### Figure 11.3: scoria mode-register shadow u_mode_reg on aclk: one writer, the field decode at memtype DDR3, registered fields

![scoria mode-register shadow u_mode_reg on aclk: one writer, the field decode at memtype DDR3, registered fields](../assets/graphviz/76_scoria_mode_register.png)

**Source:** [76_scoria_mode_register.dot](../assets/graphviz/76_scoria_mode_register.dot)

Figure 11.3 reads top to bottom: the one write port, the register file,
the field decode, the output flops.

### What it stores

`r_mr_shadow` is `NUM_RANKS` x 17 registers of 16 bits, reset to 0
(MR:74-82). A write lands when `mr_we_i` is high and the index is below 17
(MR:84-86). In scoria the only writer is `u_init`, the rank is tied to 0
(SC:1039), and there is no CSR write path into the shadow. The shadow
therefore holds what the last init sequence wrote, not what the `MRn` CSRs
hold now. MR0 is stored without the DLL-reset bit (IS:473).

### What it decodes

The decode reads rank 0's MR0, MR1 and MR2 (MR:97-99). Each output is a
flop one cycle behind the shadow (MR:254-274).

| Output | DDR3 decode | LPDDR3 decode | Reset | Used by | Source |
|---|---|---|---|---|---|
| `cl_o` | `MR0[6:4]` + 4, + 8 when `MR0[2]` | read latency from the `MR2[3:0]` table | 0 | `TIMINGS_CL_CWL_WR.CL` | MR:161-195; ST:310 |
| `cwl_o` | `MR2[5:3]` + 5 | write latency from the same table | 0 | `TIMINGS_CL_CWL_WR.CWL` | MR:200-206; ST:311 |
| `bl_o` | 4 when `MR0[1:0]` = 10, else 8 | 4 when `MR1[2:0]` = 010, else 8 | 4 | `TIMINGS_CL_CWL_WR.bl_dec` | MR:137-154; ST:312 |
| `wr_o` | table on `MR0[11:9]`: 16, 5, 6, 7, 8, 10, 12, 14 | 0 | 0 | `WRLVL_STATUS1.mr_wr` | MR:223-238; ST:326 |
| `wrlvl_en_o` | `MR1[7]` | 0 | 0 | the training plane; `WRLVL_STATUS1.wrlvl_en` | MR:243; SC:1423; ST:327 |
| `al_o`, `drv_strength_o`, `odt_o` | from `MR1` | 0 | 0 | open | MR:209-219, MR:248-249; SC:1048-1050 |

: Table 11.9: Decoded outputs of `u_mode_reg`

Only `wrlvl_en_o` drives logic. The other decoded fields are read-only
status: in scoria the burst framing comes from `DFI_PHASE.bl` and the
build's gear, which `DFI_PHASE.gear_ratio` reports read-only
(SC:400-403, SC:555-564; ST:684-685), and the
latencies come from `PHY_TIMING` (ST:680-681), not from the decoded mode
registers. Software must keep the two in step.

### The hot-update channel

The module has a request channel for a mode-register write during traffic
(`mr_req_*`). Its flops only ever load 0 (MR:279-291), scoria leaves the
outputs open and ties the grant to 0 (SC:1040-1044).

## Runtime restart

A rising edge on `CTRL.init_force_restart` restarts the sequence
(IS:272-278). The field is a level; software writes 1 and must write 0
before the next restart. What the restart does depends on
`CTRL.restart_quiesce_en`, which the sequencer reads in the cycle of the
edge (IS:292).

### `restart_quiesce_en` = 0 (the reset value)

The state goes to `S_RESET` and both pin latches clear in the cycle after
the edge (IS:297-305). RESET# and CKE fall at once; whatever the
controller has in flight is cut off. `init_done_o` falls when the state
has left `S_DONE` (IS:535). The scheduler plane's bank image is not
cleared by this path. Use it only when the controller is idle with every
bank closed (SC:86-91; RDL:88-89).

### `restart_quiesce_en` = 1

1. In the cycle after the edge `init_done_o` falls (IS:535-536) and the
   state goes to `S_WAIT` with a count of 8 (`QSETTLE`), then to
   `S_QUIESCE` (IS:292-296, IS:268). RESET# and CKE stay high.
2. With `init_done` low the pick core fires no demand command (AB:1982).
   When the sequencer has no command of its own, the pick core's override
   closes every open bank with a PRE, one at a time, at its normal timing
   (AB:608, AB:1776-1783).
3. `S_QUIESCE` waits for `quiesce_done_i` (IS:367).
4. The sequence then runs from `S_RESET`. `S_DFI_INIT` passes at once
   because `init_complete` is held (see "The DFI init handshake"), and its
   `t_init_wait` runs with RESET# still high. RESET# and CKE fall in
   `S_D3_RSTN` (IS:318-328). The rest is the power-up sequence.

The scheduler plane receives the enable as `r_rq_en`, which `scoria_core`
samples on the same restart edge (SC:974-975, SC:1198), so a CSR write
during a restart cannot make the sequencer and the pick core disagree.

### The quiesce condition in `scoria_core`

`w_quiesce_done` is built in the core's `g_rq` block (SC:956-979). The
core chapter describes the block; the terms are:

| Term | Meaning | Source |
|---|---|---|
| `!(|w_bank_row_active[0])` | no bank of rank 0 is open in the scheduler plane's image | SC:978 |
| `r_rd_infl == 0` | every read the pick issued has returned its last word to the axi4-plane | SC:968-969 |
| `r_wr_infl == 0` | every write the pick committed has handed its last data word to the DFI plane | SC:970-971 |
| `r_cmd_infl == 0` | every command the pick accepted has been handed to the DFI plane | SC:972-973 |

: Table 11.10: Terms of the quiesce condition

The fourth term covers the scheduler plane's command release line: a
quiesce PRE clears the bank image when it is picked but reaches the DFI
plane `CMD_DELAY` cycles later (SC:941-948). The condition ends at the
input of the DFI plane. The time a command takes from there to the pins is
covered only by the `t_init_wait` that `S_DFI_INIT` runs before RESET#
falls (SC:947-948).

With `RESTART_QUIESCE` 0 the block is not built and `w_quiesce_done` is
tied to 1 (SC:980-984).

## CSR fields that reach these blocks

| Register.field | Reset | Reaches | Source |
|---|---|---|---|
| `CTRL.init_force_restart` | 0 | `u_init.init_restart_i`; the core's restart edge detect | RDL:50-53; ST:646; SC:974-975, SC:1012 |
| `CTRL.restart_quiesce_en` | 0 | `u_init.restart_quiesce_en_i`; sampled into `r_rq_en` for the scheduler plane | RDL:80-91; ST:577; SC:975, SC:1014 |
| `INIT_TIMING0`, `INIT_TIMING1`, `INIT_TIMING2` | Table 11.7 | `u_init` waits | ST:635-641 |
| `MR0.VAL` .. `MR3.VAL` | Table 11.8 | `u_init` MRS values | ST:642-645 |
| `PHY_TIMING.memtype` | 0 (DDR3) | `memtype_i` of both blocks | RDL:303; ST:426 |
| `STATUS.init_done` (read-only) | - | from `init_done_o` | RDL:109-112; ST:306 |
| `TIMINGS_CL_CWL_WR.CL`, `.CWL`, `.bl_dec` (read-only) | - | from `u_mode_reg` | ST:310-312 |
| `WRLVL_STATUS1.mr_wr`, `.wrlvl_en` (read-only) | - | from `u_mode_reg` | ST:326-327 |

: Table 11.11: CSR fields of the init blocks

The scheduler plane also receives the init waits, the four mode-register
values and `init_restart_i` on its own ports (SC:1251-1261). Its
`g_no_init` branch takes only the pass-through port (SP:776-785); the core
comment calls those inputs unused in external-init mode (SC:1251).

## Open questions

1. **`MR0` text and reset value disagree.** The register and field
   descriptions say the reset `0x0420` is "BL8, CL 6, WR 5"
   (RDL:323, RDL:329). The shadow decodes `[11:9]` = 010 as write recovery
   6 (MR:228); 5 would be `0x0220`.
2. **`MR1` text could not be confirmed.** The description says `0x0006` is
   "RZQ/6 drive, RTT_nom RZQ/4" (RDL:338). The RTL exposes the raw bits
   only (MR:248-249) and scoria leaves them open, so the RTL neither
   confirms nor contradicts the text. The drive bits `{A5, A1}` are 01.
3. **A runtime restart does not reach the PHY.** `dfi_init_start_o` drops
   for one cycle on a restart (IS:529), but `mc_dfi_cdc` holds both
   handshake signals in set-only flops (CDC:397-405, CDC:277-278,
   CDC:308-309). The PHY sees no new init request and `S_DFI_INIT` passes
   at once. Whether a restart is meant to re-initialize the PHY is not
   stated in the RTL.
4. **An init command has no handshake.** The command is valid for one
   cycle and fires only if the pick core's output is ready in that cycle
   (AB:2082). Nothing holds or repeats it. That the output is always ready
   during init has not been shown in this chapter.
5. **Wait counts are measured at the sequencer, not at the pins.** The
   spacing at the DFI pins equals the programmed wait only if every init
   command takes the same delay through the scheduler plane and the DFI
   plane.
6. **One CSR sets three windows.** `t_init_wait` cannot set the PHY-ready
   wait, the RESET#-low window and the CKE-low window apart, and on a
   quiescing restart it is also the only cover for the DFI plane's command
   latency (SC:947-948). No RTL check enforces a floor.
7. **LPDDR3 in the integrated core is not confirmed.** The LPDDR3 chain
   exists (Table 11.6) and `PHY_TIMING.memtype` selects it. Its ZQ wait is
   `t_dll_wait`, not `t_zqinit_wait` (IS:378). The module comment says the
   LPDDR3 CKE power-up rule is not modelled (IS:118-119). Whether any
   scoria test runs the core at `memtype` 1 was not checked for this
   chapter.
8. **`memtype` is read combinationally.** The pin outputs and the branch
   at `S_DFI_INIT` use the live CSR value (IS:270, IS:311, IS:422, IS:426).
   A write to `PHY_TIMING.memtype` while the DRAM is running changes
   RESET# and CKE in that cycle.
9. **Dead CSR fields.** `INIT_TIMING1.t_rp_wait` and `.t_rfc_wait` are
   wired but never loaded (IS:224, IS:227). `CTRL.init_start`,
   `STATUS.init_error`, `STATUS.init_step_dbg` and `INIT_TUNING` are in the
   map (RDL:45-48, RDL:114-117, RDL:139-142, RDL:486-494) and `scoria_top`
   connects none of them; `init_busy_o` is open and the Ocelus init-state
   input is tied to 0 (SC:1026, SC:1650). Software cannot see which init
   step is running.
10. **The decoded mode-register fields do not drive the datapath.** A
    mismatch between `MR0`/`MR2` and `DFI_PHASE.bl` / `PHY_TIMING` is not
    detected by the RTL.
11. **Stale comments in the common modules.** The sequencer header says
    scoria builds `RESTART_QUIESCE` 0 and leaves `cke_o` open
    (IS:8, IS:11); scoria now passes 1 and connects it (SC:994, SC:1000).
    The header's quiesce description names only the bank and read terms
    (IS:23-24). Other comments still describe DDR2 values (IS:132-143,
    IS:183-195, IS:216-221, IS:530). The mode-register header names the
    module `mode_register` and lists DDR2 fields (MR:4, MR:12-28), and its
    `unused_v1` wire lists `w_mr0[15:7]` and `w_mr1[15:7]` although
    `MR0[11:9]` and `MR1[7]` are decoded (MR:293). None changes behaviour.
