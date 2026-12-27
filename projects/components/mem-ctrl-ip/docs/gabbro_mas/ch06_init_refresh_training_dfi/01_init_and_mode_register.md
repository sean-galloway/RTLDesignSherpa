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

# Init Sequencer and Mode Register, `u_init` and `u_mode_reg`

This chapter covers the two blocks that bring the DDR3 device up:
`u_init` (`mc_xddr3_init_sequencer`), which owns RESET#, CKE and the
power-up command sequence, and `u_mode_reg` (`mc_xddr3_mode_register`), the
shadow of what the sequence wrote. It also covers the quiesce logic in
`gabbro_core` that makes a runtime restart safe. granite reaches the
equivalent function through `mc_init_plane` and its DDR2 sequencer; gabbro
instantiates the two DDR3 blocks directly in the core, so this chapter is
written from the DDR3 RTL and has no granite text behind it.

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`. Every file is read in the documented
tree: commit 2d1b29b3e plus the uncommitted working-tree changes
([Document information](../ch00_front_matter/00_document_info.md)). Paths
that start `projects/` or `vault/` are repository-root paths.

Short path names used in this chapter:

- GC = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv`
- GT = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv`
- RDL = `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl`
- IS = `common-ip/rtl/fub/mc_xddr3_init_sequencer.sv`
- MR = `common-ip/rtl/fub/mc_xddr3_mode_register.sv`
- SP = `common-ip/rtl/macro/mc_scheduler_plane.sv`
- AB = `common-ip/rtl/fub/mc_cmd_arb_bank.sv`
- CF = `common-ip/rtl/fub/mc_xddr3_dfi_cmd_formatter.sv`

## Purpose in gabbro

`u_init` runs the JESD79-3 power-up sequence once after reset and again
whenever software writes 1 to `CTRL.init_force_restart`. It drives two
device pins, RESET# and CKE, and issues real commands to the DRAM: four
mode-register sets and one ZQCL (IS:5-6, IS:33-51, IS:62-69).

gabbro builds the scheduler plane in external-init mode
(`HAS_INIT_SEQUENCER` 0, `HAS_MODE_REGISTER` 0, GC:1167-1168), so `u_init`
is the only source of init commands and of `init_done`. The sequencer's
`init_done_o` is the core's `init_done_o` (GC:1059). The scheduler plane
(GC:1250), the refresh control's enable (GC:1113), the training plane
(GC:1367), the static-ODT gate (GC:1517) and the Ocelus plane (GC:1692) all
read it from there, and the top copies it to `STATUS.init_done` (GT:511).

`u_mode_reg` records each mode-register value as the sequencer issues it
and decodes CL, CWL, BL, the write recovery and the write-leveling enable
from the record. In gabbro the decode is used in two places only: the
write-leveling enable gates the training plane (GC:1380), and the rest is
read back by software as a cross-check of `MR0..MR3` (GT:513-515,
GT:529-530). No datapath timing is taken from it.

Both blocks run in the controller clock: `mc_clk` is the core's `aclk` and
`mc_rst_n` is `aresetn` (GC:1029-1030, GC:1065-1066). The memory type both
see is the constant `MEMTYPE_DDR3` (GC:389, GC:1031, GC:1067); gabbro has no
memory-type port, so the LPDDR3 states and decodes described in IS and MR
are never entered.

## Instances and parameters

| Instance | Module | Parameter | Value in gabbro | Source |
|---|---|---|---|---|
| `gabbro_core.u_init` | `mc_xddr3_init_sequencer` | `NUM_BANKS` | `NUM_BANKS` (8) | GC:1025, GC:63 |
| | | `ROW_WIDTH` | `ROW_WIDTH` (15) | GC:1026, GC:64 |
| | | `RESTART_QUIESCE` | 1 | GC:1027 |
| | | `BKW` | derived, `$clog2(NUM_BANKS)` = 3 | IS:105 |
| `gabbro_core.u_mode_reg` | `mc_xddr3_mode_register` | `NUM_RANKS` | `NUM_RANKS` (1) | GC:1063, GC:59 |
| | | `MAX_MR_IDX` | not passed, default 17 | MR:38 |
| | | `RKW` | derived, 1 | MR:39 |

: Table 9.1: Instances and parameters of the init blocks

Neither module has a sub-instance. Both are leaf modules.

`RESTART_QUIESCE` 1 selects the quiescing restart described below. The
sequencer also has a runtime enable for it, `restart_quiesce_en_i`, which
gabbro leaves unconnected; its port default is 1 (IS:156; GC:1028-1060), so
the quiescing restart is always the one taken.

## Ports as gabbro connects them

### `u_init`

| Port | Direction | Connected to | Source |
|---|---|---|---|
| `mc_clk`, `mc_rst_n` | in | `aclk`, `aresetn` | GC:1029-1030 |
| `memtype_i` | in | constant `MEMTYPE_DDR3` | GC:1031, GC:389 |
| `dram_reset_n_o` | out | core port `dfi_reset_n_o` (DDR3 RESET#) | GC:1032 |
| `cke_o` | out | `w_cke`, replicated onto every rank and phase of `dfi_cke_o` | GC:1033, GC:527 |
| `t_init_wait_i` | in | `INIT_TIMING0.t_init_wait` | GC:1034; GT:765 |
| `t_dll_wait_i` | in | `INIT_TIMING0.t_dll_wait` | GC:1035; GT:766 |
| `t_xpr_wait_i` | in | `INIT_TIMING2.t_xpr_wait` | GC:1036; GT:768 |
| `t_zqinit_wait_i` | in | `INIT_TIMING2.t_zqinit_wait` | GC:1037; GT:769 |
| `t_mrd_wait_i` | in | `INIT_TIMING1.t_mrd_wait` | GC:1038; GT:767 |
| `t_rp_wait_i`, `t_rfc_wait_i` | in | tied 0 (DDR2 init waits, unused on DDR3) | GC:1039-1040 |
| `mr0_i` .. `mr3_i` | in | `MR0.VAL` .. `MR3.VAL` | GC:1041-1044; GT:770-773 |
| `init_restart_i` | in | `CTRL.init_force_restart` | GC:1045; GT:774 |
| `quiesce_done_i` | in | `w_quiesce_done` (the core's quiesce condition) | GC:1046 |
| `restart_quiesce_en_i` | in | not connected, default 1 | IS:156 |
| `dfi_init_start_o` | out | `w_init_start`, to the DFI plane's `init_start_i` | GC:1047, GC:1463 |
| `dfi_init_complete_i` | in | `w_init_complete`, from the DFI plane's `init_complete_o` | GC:1048, GC:1464 |
| `mr_seq_we_o`, `mr_seq_index_o`, `mr_seq_data_o` | out | `u_mode_reg` write port | GC:1049-1051, GC:1068-1070 |
| `init_cmd_valid_o`, `init_cmd_op_o`, `init_cmd_bank_o`, `init_cmd_row_o` | out | scheduler plane external-init port | GC:1052-1055, GC:1251-1254 |
| `zqcl_req_o` | out | open | GC:1056 |
| `zqcl_grant_i` | in | tied 0 | GC:1057 |
| `init_busy_o` | out | open | GC:1058 |
| `init_done_o` | out | core port `init_done_o` | GC:1059 |

: Table 9.2: Ports of `u_init`

### `u_mode_reg`

| Port | Direction | Connected to | Source |
|---|---|---|---|
| `mc_clk`, `mc_rst_n` | in | `aclk`, `aresetn` | GC:1065-1066 |
| `memtype_i` | in | constant `MEMTYPE_DDR3` | GC:1067 |
| `mr_we_i`, `mr_index_i`, `mr_data_i` | in | the sequencer's shadow write | GC:1068-1070 |
| `mr_rank_i` | in | tied 0 | GC:1071 |
| `mr_req_o`, `mr_req_index_o`, `mr_req_data_o`, `mr_req_rank_o` | out | open | GC:1072, GC:1074-1076 |
| `mr_grant_i` | in | tied 0 | GC:1073 |
| `cl_o`, `cwl_o`, `bl_o` | out | core ports, then `TIMINGS_CL_CWL_WR.CL` / `.CWL` / `.bl_dec` | GC:1077-1079; GT:775-777, GT:513-515 |
| `wr_o` | out | core port `mr_wr_o`, then `WRLVL_STATUS1.mr_wr` | GC:1083; GT:778, GT:529 |
| `wrlvl_en_o` | out | `w_wrlvl_en`: the training plane's `wrlvl_en_i`, core port `wrlvl_en_o`, then `WRLVL_STATUS1.wrlvl_en` | GC:1084, GC:526, GC:1380; GT:779, GT:530 |
| `al_o`, `drv_strength_o`, `odt_o` | out | open | GC:1080-1082 |

: Table 9.3: Ports of `u_mode_reg`

## The power-up sequence as gabbro runs it

### How the state machine steps

The sequencer is a state machine with one shared wait state. Every command
or pin state is occupied for exactly one clock and then moves to `S_WAIT`
with a count in `r_wait` and a resume state in `r_next` (IS:281-284,
IS:324-365). `S_WAIT` counts `r_wait` down to 0 and then goes to `r_next`
(IS:383-384), so a wait loaded with N holds the machine in `S_WAIT` for
N + 1 clocks. Because a command state lasts one clock, `init_cmd_valid_o`,
which is decoded from the state, is a one-clock pulse per command
(IS:395-400, IS:428-480).

All waits are counts of controller-clock cycles taken from the CSRs
(IS:222-229).

### State by state

| Step | State | What happens in the state | Wait loaded on leaving | Next | Source |
|---|---|---|---|---|---|
| 1 | `S_RESET` | Nothing; entry point after reset and after a quiesce | none | `S_DFI_INIT` | IS:308 |
| 2 | `S_DFI_INIT` | Holds until `dfi_init_complete_i` is high | `t_init_wait` | `S_D3_RSTN` | IS:309-313 |
| 3 | `S_D3_RSTN` | Clears the RESET# and CKE latches: both pins low | `t_init_wait` | `S_D3_CKE` | IS:324-328 |
| 4 | `S_D3_CKE` | Sets the RESET# latch: RESET# high, CKE still low | `t_init_wait` | `S_D3_XPR` | IS:329-344 |
| 5 | `S_D3_XPR` | Sets the CKE latch: CKE high | `t_xpr_wait` | `S_D3_MR2` | IS:345-350 |
| 6 | `S_D3_MR2` | MRS, bank 2, row = `MR2.VAL`; shadow MR2 | `t_mrd_wait` | `S_D3_MR3` | IS:355, IS:433-441 |
| 7 | `S_D3_MR3` | MRS, bank 3, row = `MR3.VAL`; shadow MR3 | `t_mrd_wait` | `S_D3_MR1` | IS:356, IS:442-450 |
| 8 | `S_D3_MR1` | MRS, bank 1, row = `MR1.VAL`; shadow MR1 | `t_mrd_wait` | `S_D3_MR0` | IS:357, IS:451-459 |
| 9 | `S_D3_MR0` | MRS, bank 0, row = `MR0.VAL` OR `0x100` (DLL reset); shadow MR0 with `MR0.VAL` unmodified | `t_mrd_wait` | `S_D3_ZQCL` | IS:358, IS:460-474, IS:196 |
| 10 | `S_D3_ZQCL` | ZQCL (bank and row 0 from the sequencer) | the larger of `t_dll_wait` and `t_zqinit_wait` | `S_D3_LOCK` | IS:359-365, IS:475-480 |
| 11 | `S_D3_LOCK` | Nothing; one clock | none | `S_DONE` | IS:366 |
| 12 | `S_DONE` | Stays here; `init_done_o` high | - | `S_DONE` | IS:385, IS:535 |

: Table 9.4: The DDR3 power-up sequence, state by state

Notes on the table:

- **The mode-register order is MR2, MR3, MR1, MR0**, the JESD79-3 order.
  MR1 carries the DLL enable and MR0 the DLL reset, so the order is a
  dependency, not a preference (IS:351-354).
- **The DLL reset is applied on the wire only.** The MRS to MR0 carries
  `MR0.VAL` with bit 8 forced to 1, and the shadow is written with
  `MR0.VAL` as programmed, so the decode shows the steady-state value. DDR3
  clears the DLL-reset bit by itself, so there is no second MR0 write
  (IS:460-473).
- **There is no precharge-all, no init refresh and no OCD step.** DDR3 does
  not need them (IS:53-56). This is why `t_rp_wait_i` and `t_rfc_wait_i`
  are tied 0 (GC:1039-1040): the sequencer assigns them to `W_RP` and
  `W_RFC` (IS:224, IS:227) and no state loads either.
- **The ZQCL is an init command, not a handshake.** The sequencer issues
  `OP_ZQCL` on the same command port as the MRS commands (IS:475-480). The
  separate `zqcl_req_o` / `zqcl_grant_i` pair is a legacy port: the output
  is held 0 (IS:525, IS:530) and gabbro leaves it open and ties the grant 0
  (GC:1056-1057). The DDR3 command formatter sets A10 for the long
  calibration (CF:233-239).
- **`t_init_wait` is used three times**: after the PHY reports init
  complete, for the RESET#-low window, and for the CKE-low window after
  RESET# rises (IS:310, IS:327, IS:343; RDL:356-364). One CSR field sets all
  three.
- **tDLLK and tZQinit are waited as one window** of the larger value
  (IS:360-362).

### RESET# and CKE

Both pins are driven from latches, not decoded from the state, so each
changes once and cannot glitch across the two `S_WAIT` visits on the way
(IS:403-426):

- `dram_reset_n_o` is `r_rstn_released` on DDR3 (IS:422). The latch is 0
  from reset (IS:289), is cleared again in `S_D3_RSTN` (IS:325) and set in
  `S_D3_CKE` (IS:342).
- `cke_o` is `r_cke_on` on DDR3 (IS:426). It is 0 from reset (IS:290),
  cleared in `S_D3_RSTN` (IS:326) and set in `S_D3_XPR` (IS:348).

At power-up both latches are already 0, so `S_D3_RSTN` changes nothing and
RESET# has in fact been low since the controller's own reset: the
`S_DFI_INIT` wait adds to the RESET#-low time (IS:318-323; RDL:358-360).

Both are levels in the `aclk` domain. `gabbro_core` puts them straight on
the DFI command interface: `dfi_reset_n_o` is the sequencer output
(GC:1032) and `dfi_cke_o` is `w_cke` copied to every rank and phase
(GC:527). They do not pass through the DFI plane or its clock crossing. On
the board `aclk` and `dfi_clk` are one net; a split-clock integration has
to treat both as quasi-static levels that move only during init
(GC:40-44; GT:201-202).

### The DFI init handshake

`dfi_init_start_o` is a registered copy of "the state is not `S_RESET`"
(IS:524, IS:529). It rises one clock after reset, stays high through the
whole sequence and after it, and drops for one clock each time the machine
passes through `S_RESET` again on a restart. The core sends it to the DFI
plane, which drives the PHY's `dfi_init_start` and returns the PHY's
`dfi_init_complete` (GC:1047-1048, GC:1463-1464, GC:1491-1492; Chapter 12).
The sequencer waits for the complete in `S_DFI_INIT` and looks at it nowhere
else (IS:309).

### How the commands reach the DRAM

The sequencer has no grant on its command port. It presents
`{valid, op, bank, row}` for one clock (IS:167-171) and relies on the
scheduler to take it. In gabbro the scheduler plane passes the port through
unchanged in external-init mode (SP:761-767) to the BANK_PICK core. There,
while `init_done_i` is low, a valid init command becomes the override
command for that cycle (AB:1770-1775), and no demand command (ACT, column
or demand PRE) is allowed to fire while `init_done_i` is low (AB:1981-1982).
The command then takes the scheduler's normal path to the DFI 3.1 plane,
where the DDR3 formatter encodes it: for an MRS the bank field selects the
mode register and the row field carries the value (CF:213-225). The row
field is used because it is wide enough: with `ROW_WIDTH` 15 the sequencer
passes MR bits 14:0 (IS:437, IS:446, IS:455, IS:470).

The init waits are counted at the sequencer. Chapter 8 describes the delay
between the pick and the DFI pins.

### Reset values and the time they give

| Field | Reset | Meaning at 100 MHz (4 CK per cycle) | Source |
|---|---|---|---|
| `INIT_TIMING0.t_init_wait` | 50000 | 500 us, used three times | RDL:366 |
| `INIT_TIMING0.t_dll_wait` | 128 | tDLLK, 512 nCK | RDL:367 |
| `INIT_TIMING1.t_mrd_wait` | 4 | max(tMRD, tMOD): 12 nCK is 3 cycles, plus margin | RDL:373-379 |
| `INIT_TIMING2.t_xpr_wait` | 28 | tXPR, 270 ns | RDL:387 |
| `INIT_TIMING2.t_zqinit_wait` | 128 | tZQinit, 512 nCK | RDL:388 |

: Table 9.5: Init wait fields and their reset values

`t_mrd_wait` has to cover tMOD as well as tMRD, because the sequencer uses
the one value after every MRS, including the gap from MR0 to the ZQCL
(IS:355-358; RDL:373-377). With these resets power-up spends about 1.5 ms
in the three `t_init_wait` windows (RDL:362-363). The same values run on
the 80 MHz build, where each count is longer in time (RDL:362;
`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:49-50`).

## Mode-register reset values, decoded

The four `MRn.VAL` fields are the values the sequence writes. The decode
below follows the field map the shadow uses (MR:114-124), which is the
JESD79-3 figure map.

### MR0, reset `0x0420`

| Bits | Field | Value | Meaning | Source |
|---|---|---|---|---|
| A1:A0 | Burst length | 00 | BL8, fixed | RDL:275, RDL:281; MR:140-141 |
| A2 | CL extension | 0 | CL = A6:A4 + 4 | MR:191 |
| A3 | Read burst type | 0 | sequential | MR:118 |
| A6:A4 | CAS latency | 010 | CL 6 | RDL:275-276; MR:191 |
| A7 | Test mode | 0 | normal | MR:120 |
| A8 | DLL reset | 0 in the CSR; forced to 1 on the wire | reset at init | IS:196, IS:470; RDL:274-275 |
| A11:A9 | Write recovery | 010 | WR 6 | RDL:276; MR:225-228 |
| A12 | Precharge power-down | 0 | - | MR:123 |

: Table 9.6: `MR0` reset value `0x0420`

`0x0420` is bit 10 and bit 5. The wire value at init is `0x0520`.

### MR1, reset `0x0006`

| Bits | Field | Value | Meaning | Source |
|---|---|---|---|---|
| A0 | DLL enable | 0 | DLL enabled | RDL:289; MR:116 |
| A5, A1 | Output drive | 01 | RZQ/7 | RDL:289; MR:120 |
| A9, A6, A2 | RTT_nom | 001 | RZQ/4 | RDL:289-290; MR:119 |
| A4:A3 | Additive latency | 00 | AL 0 | RDL:290; MR:211-215 |
| A7 | Write-leveling enable | 0 | off | RDL:290; MR:243 |

: Table 9.7: `MR1` reset value `0x0006`

### MR2 and MR3

| Register | Reset | Bits | Field | Value | Meaning | Source |
|---|---|---|---|---|---|---|
| MR2 | `0x0200` | A5:A3 | CWL | 000 | CWL 5 | RDL:300; MR:202 |
| | | A10:A9 | RTT_WR | 01 | RZQ/4 | RDL:300 |
| | | A6, A7 | ASR, SRT | 0, 0 | off | RDL:300; MR:123-124 |
| MR3 | `0x0000` | all | MPR | 0 | off | RDL:309-311 |

: Table 9.8: `MR2` and `MR3` reset values

The RDL states that MR1, MR2 and MR3 are the values LiteDRAM's Genesys2
DDR3 init writes, and that MR0 keeps LiteDRAM's CL 6 and BL8 with the write
recovery re-derived from tWR for the gabbro clock (RDL:37-39, RDL:273-279).
RTT_nom and RTT_WR only act when the PHY-side ODT is driven; in gabbro that
is `PHY_TIMING.odt_static` (GC:271-274; Chapter 12).

The mode registers are runtime CSRs. A new value takes effect only when the
sequence runs again, which is what `CTRL.init_force_restart` is for
(IS:145-149; RDL:57-59).

## The mode-register shadow, `u_mode_reg`

### What it stores

The shadow is an array of 17 16-bit registers per rank, reset to 0
(MR:74-82). A write stores `mr_data_i` at `mr_index_i` for `mr_rank_i`
(MR:84-86). In gabbro the only writer is the sequencer, the rank is tied
0, and the indices written are 2, 3, 1 and 0 in that order (GC:1068-1071;
Table 9.4). There is no CSR write path to the shadow.

### What it decodes

All decodes read rank 0 (MR:94-99) and every output is registered
(MR:254-274), so a decode changes two clocks after the MRS state: one for
the shadow, one for the output register.

| Output | Decode on DDR3 | Value after gabbro's reset init | Used in gabbro | Source |
|---|---|---|---|---|
| `cl_o` | MR0[6:4] + 4, plus 8 if MR0[2] | 6 | `TIMINGS_CL_CWL_WR.CL` (read-only) | MR:191; GT:513 |
| `cwl_o` | MR2[5:3] + 5 | 5 | `TIMINGS_CL_CWL_WR.CWL` (read-only) | MR:202; GT:514 |
| `bl_o` | MR0[1:0]: 00 and 01 give 8, 10 gives 4 | 8 | `TIMINGS_CL_CWL_WR.bl_dec` (read-only) | MR:139-145; GT:515 |
| `wr_o` | MR0[11:9] through a table (000 is 16) | 6 | `WRLVL_STATUS1.mr_wr` (read-only) | MR:223-234; GT:529 |
| `wrlvl_en_o` | MR1[7] | 0 | training plane gate; `WRLVL_STATUS1.wrlvl_en` | MR:243; GC:1380; GT:530 |
| `al_o` | MR1[4:3]: 01 is CL-1, 10 is CL-2 | 0 | open | MR:209-215; GC:1080 |
| `drv_strength_o` | {MR1[5], MR1[1]} | 01 | open | MR:248; GC:1081 |
| `odt_o` | {MR1[6], MR1[2]} | 01 | open | MR:249; GC:1082 |

: Table 9.9: Decoded outputs of `u_mode_reg`

Before the first init has written the shadow, the registers hold 0 and the
decode of 0 is what software reads: CL 4 (not a legal DDR3 latency;
MR:187-191), CWL 5, BL 8 after the first clock (the output register itself
resets to 4, MR:258), and write recovery 16 (MR:226). These are not errors;
they mean "init has not written the mode registers yet".

The burst length the datapath uses is not this decode. The DFI plane and
the core's sub-command arithmetic take `bl_i` from the CSR `DFI_PHASE.bl`
(GT:791; GC:434-441). `TIMINGS_CL_CWL_WR.bl_dec` is there so software can
compare the two.

### The hot-update channel

`mr_req_o` and its index, data and rank outputs are registers that are
always loaded with 0 (MR:279-291). gabbro leaves them open and ties
`mr_grant_i` 0 (GC:1072-1076). A mode register cannot be changed while
traffic runs; the only path is a restart of init.

## Runtime restart and the quiesce condition

### What a restart does in gabbro

`CTRL.init_force_restart` is a single-pulse field (RDL:84-85). The
sequencer detects its rising edge (IS:272-278). With `RESTART_QUIESCE` 1
and the runtime enable at its default, the restart is the quiescing one
(IS:292-296):

1. On the edge the machine goes to `S_WAIT` with `r_next` = `S_QUIESCE`
   and a count of `QSETTLE` = 8 (IS:268, IS:294-296). RESET# and CKE are not
   touched: the latches keep their value.
2. `init_done_o` drops on the next clock (IS:532-536). From then on the
   scheduler fires no demand command (AB:1981-1982), and when the sequencer
   has no command of its own it closes every open bank with a PRE through
   the normal precharge path, one bank at a time and at that bank's own
   timings (AB:117-127, AB:1776-1782). gabbro builds the scheduler plane
   with `RESTART_QUIESCE` 1 for this (GC:1165). The static ODT also drops
   with `init_done` (GC:1517).
3. After the settle count the machine waits in `S_QUIESCE` until
   `quiesce_done_i` is high (IS:367).
4. It then goes to `S_RESET` and `S_DFI_INIT` as at power-up. The PHY's
   init-complete is already high, so the first `t_init_wait` starts at
   once, and it runs with RESET# still high: whatever is left in the
   command and write-data path drains to the pins in it (IS:26-29,
   IS:318-323). The RDL requires `t_init_wait` to be at least 64 cycles for
   that drain (RDL:73-76).
5. `S_D3_RSTN` then drops RESET# and CKE together, and the sequence
   continues exactly as in Table 9.4 (IS:324-328).

Host requests are still accepted during the restart and wait in the store's
queues; they are served after `init_done` returns (RDL:67-68, RDL:80).
The device's contents are not guaranteed across RESET# (RDL:82-83).

The settle count exists because a demand command can still fire in the
cycle of the edge, when `init_done_o` is still 1, and the bank image takes
it one clock later. The value 8 is margin; the RTL comment says 1 would do
(IS:263-268).

A non-quiescing restart also exists in the sequencer, where RESET# and CKE
drop on the edge (IS:297-305). It is reachable only with `RESTART_QUIESCE`
0 or the runtime enable low, so not in gabbro.

### The quiesce condition in `gabbro_core`

`quiesce_done_i` is the core's `w_quiesce_done` (GC:1046). It is true when
three things hold together (GC:1016-1017):

| Term | Meaning | Source |
|---|---|---|
| `!(\|w_bank_row_active[0])` | No bank is open in the scheduler's bank image. A bank closed by auto precharge counts as open until its self-close. | GC:1016, GC:987-988 |
| `r_rd_infl == 0` | Every read issued has returned its last DFI word to the AXI plane. | GC:1007-1008, GC:1016 |
| `r_wr_infl == 0` | Every write committed has handed its last data word to the DFI plane. | GC:1009-1010, GC:1017 |

: Table 9.10: Terms of the quiesce condition

The two in-flight counters are up/down counters in `aclk`. `r_rd_infl`
counts up on `w_rd_issue_v` and down on the last accepted beat of the DFI
read return; `r_wr_infl` counts up on an accepted write commit and down on
the last accepted beat of the commit data (GC:1002-1012). Their width,
`INFLW`, is one bit more than is needed to count every read ticket
(`RD_RET_DEPTH` 32) or every store entry (`NUM_ENTRIES` 16), so a full
count cannot wrap to 0 (GC:997-999).

The read count runs to the return of the data, not to the issue of the
command, because a read still on the wire when RESET# falls never returns
and the DFI read aligner would wait for it for ever (GC:992-994). The DFI
plane's own busy flag is not used: it is a `dfi_clk` count and is not
synchronised here, and the read counter already covers it (GC:1013-1015).

## CSR fields that reach these blocks

| Register.field | Address | Reaches | Source |
|---|---|---|---|
| `CTRL.init_force_restart` | `0x000` [1] | `u_init.init_restart_i` | RDL:63-85, RDL:89; GT:774 |
| `STATUS.init_done` | `0x004` [0] | read of `init_done_o` | RDL:95-98; GT:511 |
| `MR0.VAL` .. `MR3.VAL` | `0x020` .. `0x02C` [15:0] | `u_init.mr0_i` .. `mr3_i` | RDL:281-314; GT:770-773 |
| `INIT_TIMING0.t_init_wait`, `.t_dll_wait` | `0x058` [15:0], [31:16] | `u_init` waits | RDL:366-369; GT:765-766 |
| `INIT_TIMING1.t_mrd_wait` | `0x05C` [7:0] | `u_init` wait | RDL:379-382; GT:767 |
| `INIT_TIMING2.t_xpr_wait`, `.t_zqinit_wait` | `0x0C0` [15:0], [31:16] | `u_init` waits | RDL:387-389; GT:768-769 |
| `TIMINGS_CL_CWL_WR.CL`, `.CWL`, `.bl_dec` | `0x01C` [7:0], [15:8], [27:24] | read of the shadow decode | RDL:161-167; GT:513-515 |
| `WRLVL_STATUS1.mr_wr`, `.wrlvl_en` | `0x0E4` [12:8], [16] | read of the shadow decode | RDL:487-491; GT:529-530 |

: Table 9.11: CSR fields of the init blocks

Init starts by itself when the PHY raises `dfi_init_complete`; there is no
start bit (RDL:57-61; GT:35-36). Software that wants different init values
either writes them before the PHY is ready or writes them and then pulses
`CTRL.init_force_restart`.

The scheduler plane also receives the init waits and the MR values on its
own ports (GC:1234-1243). They are unused there in external-init mode
(GC:1233; SP:761-770).

## Not measured

No init or restart timing figure in this chapter is a measurement. The
counts are the CSR reset values and the cycle arithmetic of the state
machine. The board evidence that init completes on the Genesys2 is in the
results folder,
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/results/`; Chapter 17
lists it.

## Open questions and stale comments

1. **`MR0` description disagrees with its reset value.** The register
   description says "Reset 0x0220" (RDL:275); the field resets to
   `16'h0420` (RDL:281). `0x0420` is the value that matches the
   description's own decode (CL 6, WR 6, BL8); `0x0220` would decode as
   write recovery 5. The description text is wrong, the reset is right.
2. **`CTRL.init_force_restart` description quotes the wrong
   `t_init_wait` reset.** It says "the 40000 reset value" (RDL:76); the
   field resets to 50000 (RDL:366).
3. **One CSR sets three different JEDEC windows.** `t_init_wait` is the
   post-PHY-ready wait, the RESET#-low window and the CKE-low window
   (IS:310, IS:327, IS:343). They cannot be set apart, and on a restart the
   first one is also the drain time of the command path, with a floor of 64
   cycles that only the RDL text states (RDL:73-76); nothing in the RTL
   enforces it.
4. **`W_RP` and `W_RFC` are assigned and never read** (IS:224, IS:227), and
   the two ports behind them are tied 0 by gabbro (GC:1039-1040). The
   ports are dead on DDR3.
5. **The sequencer's header and comments still describe DDR2.** The MR
   comment block gives DDR2 values ("0x433", "OCD default", IS:132-143,
   IS:183-195); the wait comment quotes "512/256/8/8/16" defaults and a
   37.5 MHz clock (IS:216-221); the status block says "DDR2 has no ZQCL"
   (IS:530); the reset comment says "200 us" where the CSR carries 500 us
   (IS:407-408). The `t_zqinit_wait_i` port line carries a second, stray
   comment, "DLL lock (tDLLK)" (IS:127). None changes behaviour.
6. **The mode-register module's header is the DDR2 / LPDDR2 text.** It
   names the module `mode_register` and lists DDR2 field positions (MR:4,
   MR:12-28), while the body decodes the DDR3 map (MR:114-124). The
   `unused_v1` wire lists `w_mr0[15:7]` as unused although bits 11:9 are
   decoded (MR:293, MR:225).
7. **`MAX_MR_IDX` 17 builds 17 shadow registers; DDR3 writes four and
   decodes three** (MR:38, MR:74, MR:97-99). MR3 is stored and never read.
   Whether synthesis removes the unread ones has not been checked for
   gabbro.
8. **`dfi_init_start_o` drops for one clock on every restart** (IS:529,
   with the machine passing through `S_RESET`, IS:367, IS:308). Whether the
   PHY and the DFI plane are indifferent to that one-clock low while
   `dfi_init_complete` stays high has not been verified here; Chapter 12
   covers the plane side.
9. **Init command spacing at the pins is assumed, not shown here.** The
   sequencer counts its waits at its own output and has no grant
   (IS:62-69). The spacing at the DFI pins equals the programmed wait only
   if every init command takes the same delay through the scheduler and the
   DFI plane. This chapter did not verify that; it is a property of the
   scheduler plane (Chapter 8).
10. **`init_busy_o` is left open** (GC:1058) and the DDR3 sequencer exports
    no state, so the Ocelus plane's init-state input is tied 0 (GC:1693).
    There is no way to observe which init step the sequencer is in, from
    software or from the trace.
11. **The core header comment for the DDR3 blocks describes the wiring by
    reference to another controller's core** (GC:10-11, GC:1020-1022)
    rather than stating it. The wiring itself is as described above.
