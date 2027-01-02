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

## Block diagram

### Figure 10.1: gabbro DDR3 init on the Genesys2 board build: the power-up sequencer u_init, the mode-register shadow u_mode_reg and the restart quiesce condition, all on the one controller clock

![gabbro DDR3 init on the Genesys2 board build: the power-up sequencer u_init, the mode-register shadow u_mode_reg and the restart quiesce condition](../assets/graphviz/61_gabbro_init_mode_reg.png)

**Source:** [61_gabbro_init_mode_reg.dot](../assets/graphviz/61_gabbro_init_mode_reg.dot)

The figure reads in three columns. The centre column is the sequencer: the restart edge detect, the state machine with its resume state and its 16-bit wait count, and the flops that hold RESET#, CKE, `dfi_init_start` and `init_done`. The right column is what the sequencer writes: the command decode, which has no flop and drives the four MRS and the ZQCL straight from the state into the scheduler plane's external-init port (the heavy edge), then the 17 x 16-bit shadow, its field decode and the registered fields. The left column is the quiesce condition in `gabbro_core`: two 7-bit in-flight counters and the bank-open image, combined into `quiesce_done`.

Everything leaves through the bar at the bottom: the two pins go to the PHY from flops, the init commands leave combinationally, the decoded fields leave from flops, and `dfi_init_complete` comes back up dashed from the DFI plane.

The figure draws the Genesys2 board build (`DFI_CDC_EN` 0, one clock). The init blocks themselves are the same in the `gabbro_core` default (`DFI_CDC_EN` 1); the only difference is on the far side of the init handshake and is stated in the note inside the figure and under "The DFI init handshake" below.

## Scope and citations

This chapter covers the two blocks that bring the DDR3 device up:
`u_init` (`mc_xddr3_init_sequencer`), which owns RESET#, CKE and the
power-up command sequence, and `u_mode_reg` (`mc_xddr3_mode_register`), the
shadow of what the sequence wrote. It also covers the quiesce logic in
`gabbro_core` that makes a runtime restart safe. granite reaches the
equivalent function through `mc_init_plane` and its DDR2 sequencer; gabbro
instantiates the two DDR3 blocks directly in the core.

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`. Every line number is a line of the
documented tree, commit ae51a748f with the fixes of 2026-12-27 applied and the scheduler settings file and the scheduler convergence (memory-controllers MC-063) of 2026-12-28 added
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
(`HAS_INIT_SEQUENCER` 0, `HAS_MODE_REGISTER` 0, GC:988-989), so `u_init`
is the only source of init commands and of `init_done`. The sequencer's
`init_done_o` is the core's `init_done_o` (GC:892). The scheduler plane
(GC:1133), the refresh control's enable (GC:946), the training plane
(GC:1250), the static-ODT gate (GC:1400) and the Ocelus plane (GC:1575) all
read it from there, and the top copies it to `STATUS.init_done` (GT:513).

`u_mode_reg` records each mode-register value as the sequencer issues it
and decodes CL, CWL, BL, the write recovery and the write-leveling enable
from the record. In gabbro the decode is used in two places only: the
write-leveling enable gates the training plane (GC:1263), and the rest is
read back by software as a cross-check of `MR0..MR3` (GT:515-517,
GT:531-532). No datapath timing is taken from it.

Both blocks run in the controller clock: `mc_clk` is the core's `aclk` and
`mc_rst_n` is `aresetn` (GC:862-863, GC:898-899). The memory type both
see is the constant `MEMTYPE_DDR3` (GC:397, GC:864, GC:900); gabbro has no
memory-type port, so the LPDDR3 states and decodes described in IS and MR
are never entered.

## Instances and parameters

| Instance | Module | Parameter | Value in gabbro | Source |
|---|---|---|---|---|
| `gabbro_core.u_init` | `mc_xddr3_init_sequencer` | `NUM_BANKS` | `NUM_BANKS` (8) | GC:858, GC:67 |
| | | `ROW_WIDTH` | `ROW_WIDTH` (15) | GC:859, GC:68 |
| | | `RESTART_QUIESCE` | `CFG_RESTART_QUIESCE` (1) | GC:860 |
| | | `BKW` | derived, `$clog2(NUM_BANKS)` = 3 | IS:105 |
| `gabbro_core.u_mode_reg` | `mc_xddr3_mode_register` | `NUM_RANKS` | `NUM_RANKS` (1) | GC:896, GC:63 |
| | | `MAX_MR_IDX` | not passed, default 17 | MR:38 |
| | | `RKW` | derived, 1 | MR:39 |

: Table 10.1: Instances and parameters of the init blocks

Neither module has a sub-instance. Both are leaf modules.

`RESTART_QUIESCE` 1 selects the quiescing restart described below. The
sequencer also has a runtime enable for it, `restart_quiesce_en_i`, which
gabbro leaves unconnected; its port default is 1 (IS:156; GC:861-893), so
the quiescing restart is always the one taken.

## Ports as gabbro connects them

### `u_init`

| Port | Direction | Connected to | Source |
|---|---|---|---|
| `mc_clk`, `mc_rst_n` | in | `aclk`, `aresetn` | GC:862-863 |
| `memtype_i` | in | constant `MEMTYPE_DDR3` | GC:864, GC:397 |
| `dram_reset_n_o` | out | core port `dfi_reset_n_o` (DDR3 RESET#) | GC:865 |
| `cke_o` | out | `w_cke`, replicated onto every rank and phase of `dfi_cke_o` | GC:866, GC:535 |
| `t_init_wait_i` | in | `INIT_TIMING0.t_init_wait` | GC:867; GT:768 |
| `t_dll_wait_i` | in | `INIT_TIMING0.t_dll_wait` | GC:868; GT:769 |
| `t_xpr_wait_i` | in | `INIT_TIMING2.t_xpr_wait` | GC:869; GT:771 |
| `t_zqinit_wait_i` | in | `INIT_TIMING2.t_zqinit_wait` | GC:870; GT:772 |
| `t_mrd_wait_i` | in | `INIT_TIMING1.t_mrd_wait` | GC:871; GT:770 |
| `t_rp_wait_i`, `t_rfc_wait_i` | in | tied 0 (DDR2 init waits, unused on DDR3) | GC:872-873 |
| `mr0_i` .. `mr3_i` | in | `MR0.VAL` .. `MR3.VAL` | GC:874-877; GT:773-776 |
| `init_restart_i` | in | `CTRL.init_force_restart` | GC:878; GT:777 |
| `quiesce_done_i` | in | `w_quiesce_done` (the core's quiesce condition) | GC:879 |
| `restart_quiesce_en_i` | in | not connected, default 1 | IS:156 |
| `dfi_init_start_o` | out | `w_init_start`, to the DFI plane's `init_start_i` | GC:880, GC:1346 |
| `dfi_init_complete_i` | in | `w_init_complete`, from the DFI plane's `init_complete_o` | GC:881, GC:1347 |
| `mr_seq_we_o`, `mr_seq_index_o`, `mr_seq_data_o` | out | `u_mode_reg` write port | GC:882-884, GC:901-903 |
| `init_cmd_valid_o`, `init_cmd_op_o`, `init_cmd_bank_o`, `init_cmd_row_o` | out | scheduler plane external-init port | GC:885-888, GC:1134-1137 |
| `zqcl_req_o` | out | open | GC:889 |
| `zqcl_grant_i` | in | tied 0 | GC:890 |
| `init_busy_o` | out | open | GC:891 |
| `init_done_o` | out | core port `init_done_o` | GC:892 |

: Table 10.2: Ports of `u_init`

### `u_mode_reg`

| Port | Direction | Connected to | Source |
|---|---|---|---|
| `mc_clk`, `mc_rst_n` | in | `aclk`, `aresetn` | GC:898-899 |
| `memtype_i` | in | constant `MEMTYPE_DDR3` | GC:900 |
| `mr_we_i`, `mr_index_i`, `mr_data_i` | in | the sequencer's shadow write | GC:901-903 |
| `mr_rank_i` | in | tied 0 | GC:904 |
| `mr_req_o`, `mr_req_index_o`, `mr_req_data_o`, `mr_req_rank_o` | out | open | GC:905, GC:907-909 |
| `mr_grant_i` | in | tied 0 | GC:906 |
| `cl_o`, `cwl_o`, `bl_o` | out | core ports, then `TIMINGS_CL_CWL_WR.CL` / `.CWL` / `.bl_dec` | GC:910-912; GT:778-780, GT:515-517 |
| `wr_o` | out | core port `mr_wr_o`, then `WRLVL_STATUS1.mr_wr` | GC:916; GT:781, GT:531 |
| `wrlvl_en_o` | out | `w_wrlvl_en`: the training plane's `wrlvl_en_i`, core port `wrlvl_en_o`, then `WRLVL_STATUS1.wrlvl_en` | GC:917, GC:534, GC:1263; GT:782, GT:532 |
| `al_o`, `drv_strength_o`, `odt_o` | out | open | GC:913-915 |

: Table 10.3: Ports of `u_mode_reg`

## The power-up sequence as gabbro runs it

### Figure 10.2: gabbro DDR3 power-up sequence (top) and runtime restart (bottom) on the Genesys2 board build, one column per sequencer state, not to scale

![gabbro DDR3 power-up sequence (top) and runtime restart (bottom) on the Genesys2 board build, one column per sequencer state, not to scale](../assets/graphviz/62_gabbro_init_sequence.png)

**Source:** [62_gabbro_init_sequence.dot](../assets/graphviz/62_gabbro_init_sequence.dot)

The figure is an event grid, not a block diagram: one row per signal, one column per sequencer state together with the wait that follows it. A shaded cell is 1 and a white cell is 0. The upper grid is the power-up sequence from `S_RESET` to `S_DONE`; read along the "command" row for the four MRS and the ZQCL and along the "then parks in WAIT for" row for the CSR that sets each wait. The lower grid is a runtime restart with `RESTART_QUIESCE` 1; it shows that `init_done` drops at once while RESET# and CKE stay high until the quiesce condition holds and the first `t_init` wait has run. The columns are not to scale.

### How the state machine steps

### Figure 10.3: State chart of u_init, part 1: reset, the PHY handshake, RESET# and CKE, and the runtime restart

The chart is read from the state case of `mc_xddr3_init_sequencer` (IS:307-387). Each arrow labelled "WAIT" passes through the shared state `S_WAIT` for the named count.

```mermaid
stateDiagram-v2
    direction TB
    [*] --> S_RESET : aresetn
    S_RESET --> S_DFI_INIT : next cycle
    S_DFI_INIT --> S_D3_RSTN : dfi_init_complete, then WAIT t_init
    S_D3_RSTN --> S_D3_CKE : RESET and CKE pins low, WAIT t_init
    S_D3_CKE --> S_D3_XPR : RESET pin released, WAIT t_init
    S_D3_XPR --> S_D3_MR2 : CKE raised, WAIT t_xpr
    S_D3_MR2 --> S_DONE : through the MRS chain (part 2)
    S_DONE --> S_QUIESCE : restart pulse (from any state), WAIT 8
    S_QUIESCE --> S_RESET : quiesce_done
```

### Figure 10.4: State chart of u_init, part 2: the four mode-register sets, ZQCL and the lock wait

Each of these states lasts one clock and drives its command for that clock; the wait that follows is spent in `S_WAIT`.

```mermaid
stateDiagram-v2
    direction TB
    S_D3_XPR --> S_D3_MR2 : WAIT t_xpr
    S_D3_MR2 --> S_D3_MR3 : MRS MR2, WAIT t_mrd
    S_D3_MR3 --> S_D3_MR1 : MRS MR3, WAIT t_mrd
    S_D3_MR1 --> S_D3_MR0 : MRS MR1, WAIT t_mrd
    S_D3_MR0 --> S_D3_ZQCL : MRS MR0 with DLL reset, WAIT t_mrd
    S_D3_ZQCL --> S_D3_LOCK : ZQCL, WAIT max(t_dll, t_zqinit)
    S_D3_LOCK --> S_DONE : next cycle
    S_DONE --> S_DONE : init_done high
```

The two charts are one machine, split at `S_D3_MR2` so that each fits a page. `S_WAIT` is not drawn as a state: it is entered after every state except `S_RESET`, `S_D3_LOCK`, `S_QUIESCE` and `S_DONE`, and it leaves to the state held in `r_next`. A restart pulse is taken in any state, not only in `S_DONE`; with the quiesce on (the only case gabbro builds) it loads `S_WAIT` with a count of 8 and `r_next` = `S_QUIESCE`. The LPDDR3 states (`S_L_RESET` to `S_L_MR3`) exist in the module and are not reachable at `MEMTYPE_DDR3`, so they are not drawn.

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
| 3 | `S_D3_RSTN` | Clears the RESET# and CKE flops: both pins low | `t_init_wait` | `S_D3_CKE` | IS:324-328 |
| 4 | `S_D3_CKE` | Sets the RESET# flop: RESET# high, CKE still low | `t_init_wait` | `S_D3_XPR` | IS:329-344 |
| 5 | `S_D3_XPR` | Sets the CKE flop: CKE high | `t_xpr_wait` | `S_D3_MR2` | IS:345-350 |
| 6 | `S_D3_MR2` | MRS, bank 2, row = `MR2.VAL`; shadow MR2 | `t_mrd_wait` | `S_D3_MR3` | IS:355, IS:433-441 |
| 7 | `S_D3_MR3` | MRS, bank 3, row = `MR3.VAL`; shadow MR3 | `t_mrd_wait` | `S_D3_MR1` | IS:356, IS:442-450 |
| 8 | `S_D3_MR1` | MRS, bank 1, row = `MR1.VAL`; shadow MR1 | `t_mrd_wait` | `S_D3_MR0` | IS:357, IS:451-459 |
| 9 | `S_D3_MR0` | MRS, bank 0, row = `MR0.VAL` OR `0x100` (DLL reset); shadow MR0 with `MR0.VAL` unmodified | `t_mrd_wait` | `S_D3_ZQCL` | IS:358, IS:460-474, IS:196 |
| 10 | `S_D3_ZQCL` | ZQCL (bank and row 0 from the sequencer) | the larger of `t_dll_wait` and `t_zqinit_wait` | `S_D3_LOCK` | IS:359-365, IS:475-480 |
| 11 | `S_D3_LOCK` | Nothing; one clock | none | `S_DONE` | IS:366 |
| 12 | `S_DONE` | Stays here; `init_done_o` high | - | `S_DONE` | IS:385, IS:535 |

: Table 10.4: The DDR3 power-up sequence, state by state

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
  are tied 0 (GC:872-873): the sequencer assigns them to `W_RP` and
  `W_RFC` (IS:224, IS:227) and no state loads either.
- **The ZQCL is an init command, not a handshake.** The sequencer issues
  `OP_ZQCL` on the same command port as the MRS commands (IS:475-480). The
  separate `zqcl_req_o` / `zqcl_grant_i` pair is a legacy port: the output
  is held 0 (IS:525, IS:530) and gabbro leaves it open and ties the grant 0
  (GC:889-890). The DDR3 command formatter sets A10 for the long
  calibration (CF:233-239).
- **`t_init_wait` is used three times**: after the PHY reports init
  complete, for the RESET#-low window, and for the CKE-low window after
  RESET# rises (IS:310, IS:327, IS:343; RDL:360-368). One CSR field sets all
  three.
- **tDLLK and tZQinit are waited as one window** of the larger value, plus
  `CMD_LATENCY` cycles. The ZQCL spends the release delay (`CMD_DELAY`, 7)
  in the scheduler before it reaches the wire and the first ACT does not, so
  without the extra cycles the DRAM saw 126 of the 128 (memory-controllers
  BUG-039, closed 2027-01-02).

### RESET# and CKE

Both pins are driven from set-and-hold flops, not decoded from the state,
so each changes once and cannot glitch across the two `S_WAIT` visits on
the way (IS:403-426). The RTL comments call these flops latches; they are
clocked registers (IS:260-261, IS:289-290):

- `dram_reset_n_o` is `r_rstn_released` on DDR3 (IS:422). The flop is 0
  from reset (IS:289), is cleared again in `S_D3_RSTN` (IS:325) and set in
  `S_D3_CKE` (IS:342).
- `cke_o` is `r_cke_on` on DDR3 (IS:426). It is 0 from reset (IS:290),
  cleared in `S_D3_RSTN` (IS:326) and set in `S_D3_XPR` (IS:348).

At power-up both flops are already 0, so `S_D3_RSTN` changes nothing and
RESET# has in fact been low since the controller's own reset: the
`S_DFI_INIT` wait adds to the RESET#-low time (IS:318-323; RDL:362-364).

Both are levels in the `aclk` domain. `gabbro_core` puts them straight on
the DFI command interface: `dfi_reset_n_o` is the sequencer output
(GC:865) and `dfi_cke_o` is `w_cke` copied to every rank and phase
(GC:535). They do not pass through the DFI plane or its clock crossing. On
the board `aclk` and `dfi_clk` are one net; a split-clock integration has
to treat both as quasi-static levels that move only during init
(GC:42-46; GT:203-204).

### The DFI init handshake

`dfi_init_start_o` is a registered copy of "the state is not `S_RESET`"
(IS:524, IS:529). It rises on the second clock after reset is released
(the machine leaves `S_RESET` on the first), stays high through the
whole sequence and after it, and drops for one clock each time the machine
passes through `S_RESET` again on a restart. The core sends it to the DFI
plane, which drives the PHY's `dfi_init_start` and returns the PHY's
`dfi_init_complete` (GC:880-881, GC:1346-1347, GC:1374-1375; Chapter 13).
The sequencer waits for the complete in `S_DFI_INIT` and looks at it nowhere
else (IS:309).

Neither level reaches the far side as a level. Inside the DFI plane,
`mc_dfi_cdc` turns each into a sticky flop that sets once and is cleared
only by reset. On the Genesys2 board build (`DFI_CDC_EN` 0) that is one flop
each way: `pinit_start_o` sets when `init_start_i` is first high and
`init_complete_o` sets when the PHY's complete is first high
(`common-ip/rtl/fub/mc_dfi_cdc.sv:397-405`). In the `gabbro_core` default
(`DFI_CDC_EN` 1) the rising edge of each level is pushed as a token through
a 4-entry asynchronous FIFO and the token sets the same kind of sticky flop
(`mc_dfi_cdc.sv:250-310`). Two consequences follow in both builds. The
one-clock low of `dfi_init_start_o` on a restart is not seen by the PHY: its
`dfi_init_start` stays high. And the sequencer's `dfi_init_complete_i` stays
high after the first power-up, so on a restart `S_DFI_INIT` does not wait
for the PHY at all. A runtime restart therefore re-runs the DRAM sequence
(RESET#, CKE, MRS, ZQCL) and does not re-run the PHY's DFI initialization.

### How the commands reach the DRAM

The sequencer has no grant on its command port. It presents
`{valid, op, bank, row}` for one clock (IS:167-171) and relies on the
scheduler to take it. In gabbro the scheduler plane passes the port through
unchanged in external-init mode (SP:776-782) to the BANK_PICK core. There,
while `init_done_i` is low, a valid init command becomes the override
command for that cycle (AB:1764-1769), and no demand command (ACT, column
or demand PRE) is allowed to fire while `init_done_i` is low (AB:1976,
AB:2008).
The command then takes the scheduler's normal path to the DFI 3.1 plane,
where the DDR3 formatter encodes it: for an MRS the bank field selects the
mode register and the row field carries the value (CF:213-225). The row
field is used because it is wide enough: with `ROW_WIDTH` 15 the sequencer
passes MR bits 14:0 (IS:437, IS:446, IS:455, IS:470).

The init waits are counted at the sequencer. Chapter 9 describes the delay
between the pick and the DFI pins.

### Reset values and the time they give

| Field | Reset | Meaning at 100 MHz (4 CK per cycle) | Source |
|---|---|---|---|
| `INIT_TIMING0.t_init_wait` | 50000 | 500 us, used three times | RDL:370 |
| `INIT_TIMING0.t_dll_wait` | 128 | tDLLK, 512 nCK | RDL:371 |
| `INIT_TIMING1.t_mrd_wait` | 4 | max(tMRD, tMOD): 12 nCK is 3 cycles, plus margin | RDL:377-383 |
| `INIT_TIMING2.t_xpr_wait` | 28 | tXPR, 270 ns | RDL:391 |
| `INIT_TIMING2.t_zqinit_wait` | 128 | tZQinit, 512 nCK | RDL:392 |

: Table 10.5: Init wait fields and their reset values

`t_mrd_wait` has to cover tMOD as well as tMRD, because the sequencer uses
the one value after every MRS, including the gap from MR0 to the ZQCL
(IS:355-358; RDL:377-381). With these resets power-up spends about 1.5 ms
in the three `t_init_wait` windows (RDL:366-367). The same values run on
the 80 MHz build, where each count is longer in time (RDL:366;
`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:49-50`).

## Mode-register reset values, decoded

The four `MRn.VAL` fields are the values the sequence writes. The decode
below follows the field map the shadow uses (MR:114-124), which is the
JESD79-3 figure map.

### MR0, reset `0x0420`

| Bits | Field | Value | Meaning | Source |
|---|---|---|---|---|
| A1:A0 | Burst length | 00 | BL8, fixed | RDL:279, RDL:285; MR:140-141 |
| A2 | CL extension | 0 | CL = A6:A4 + 4 | MR:191 |
| A3 | Read burst type | 0 | sequential | MR:118 |
| A6:A4 | CAS latency | 010 | CL 6 | RDL:279-280; MR:191 |
| A7 | Test mode | 0 | normal | MR:120 |
| A8 | DLL reset | 0 in the CSR; forced to 1 on the wire | reset at init | IS:196, IS:470; RDL:278-279 |
| A11:A9 | Write recovery | 010 | WR 6 | RDL:280; MR:225-228 |
| A12 | Precharge power-down | 0 | - | MR:123 |

: Table 10.6: `MR0` reset value `0x0420`

`0x0420` is bit 10 and bit 5. The wire value at init is `0x0520`.

### MR1, reset `0x0006`

| Bits | Field | Value | Meaning | Source |
|---|---|---|---|---|
| A0 | DLL enable | 0 | DLL enabled | RDL:293; MR:116 |
| A5, A1 | Output drive | 01 | RZQ/7 | RDL:293; MR:120 |
| A9, A6, A2 | RTT_nom | 001 | RZQ/4 | RDL:293-294; MR:119 |
| A4:A3 | Additive latency | 00 | AL 0 | RDL:294; MR:211-215 |
| A7 | Write-leveling enable | 0 | off | RDL:294; MR:243 |

: Table 10.7: `MR1` reset value `0x0006`

### MR2 and MR3

| Register | Reset | Bits | Field | Value | Meaning | Source |
|---|---|---|---|---|---|---|
| MR2 | `0x0200` | A5:A3 | CWL | 000 | CWL 5 | RDL:304; MR:202 |
| | | A10:A9 | RTT_WR | 01 | RZQ/4 | RDL:304 |
| | | A6, A7 | ASR, SRT | 0, 0 | off | RDL:304; MR:123-124 |
| MR3 | `0x0000` | all | MPR | 0 | off | RDL:313-315 |

: Table 10.8: `MR2` and `MR3` reset values

The RDL states that MR1, MR2 and MR3 are the values LiteDRAM's Genesys2
DDR3 init writes, and that MR0 keeps LiteDRAM's CL 6 and BL8 with the write
recovery re-derived from tWR for the gabbro clock (RDL:41-43, RDL:277-283).
RTT_nom and RTT_WR only act when the PHY-side ODT is driven; in gabbro that
is `PHY_TIMING.odt_static` (GC:279-282; Chapter 13).

The mode registers are runtime CSRs. A new value takes effect only when the
sequence runs again, which is what `CTRL.init_force_restart` is for
(IS:145-149; RDL:63-65).

## The mode-register shadow, `u_mode_reg`

### Figure 10.5: gabbro mode-register shadow u_mode_reg on the Genesys2 board build: one writer, the DDR3 field decode and the registered fields

![gabbro mode-register shadow u_mode_reg on the Genesys2 board build: one writer, the DDR3 field decode and the registered fields](../assets/graphviz/76_gabbro_mode_register.png)

**Source:** [76_gabbro_mode_register.dot](../assets/graphviz/76_gabbro_mode_register.dot)

The figure is one column. The sequencer's MR write enters at the top, with no flop between the sequencer's state and the write. The shadow is a register file of 17 words of 16 bits. The decode below it is combinational and reads MR0, MR1 and MR2 only; the registered fields leave one cycle after the shadow changes.

The dashed boxes on the right are built and unused in gabbro: the hot-update channel, whose flops only ever load 0 (MR:279-291) and whose outputs are open (GC:905, GC:907-909), and the decode of additive latency, drive strength and Rtt_nom, whose outputs are open (GC:913-915). The block is the same in the board build and in the `gabbro_core` default.

### What it stores

The shadow is an array of 17 16-bit registers per rank, reset to 0
(MR:74-82). A write stores `mr_data_i` at `mr_index_i` for `mr_rank_i`
(MR:84-86). In gabbro the only writer is the sequencer, the rank is tied
0, and the indices written are 2, 3, 1 and 0 in that order (GC:901-904;
Table 10.4). There is no CSR write path to the shadow.

### What it decodes

All decodes read rank 0 (MR:94-99) and every output is registered
(MR:254-274), so a decode changes two clocks after the MRS state: one for
the shadow, one for the output register.

| Output | Decode on DDR3 | Value after gabbro's reset init | Used in gabbro | Source |
|---|---|---|---|---|
| `cl_o` | MR0[6:4] + 4, plus 8 if MR0[2] | 6 | `TIMINGS_CL_CWL_WR.CL` (read-only) | MR:191; GT:515 |
| `cwl_o` | MR2[5:3] + 5 | 5 | `TIMINGS_CL_CWL_WR.CWL` (read-only) | MR:202; GT:516 |
| `bl_o` | MR0[1:0]: 00 and 01 give 8, 10 gives 4 | 8 | `TIMINGS_CL_CWL_WR.bl_dec` (read-only) | MR:139-145; GT:517 |
| `wr_o` | MR0[11:9] through a table (000 is 16) | 6 | `WRLVL_STATUS1.mr_wr` (read-only) | MR:223-234; GT:531 |
| `wrlvl_en_o` | MR1[7] | 0 | training plane gate; `WRLVL_STATUS1.wrlvl_en` | MR:243; GC:1263; GT:532 |
| `al_o` | MR1[4:3]: 01 is CL-1, 10 is CL-2 | 0 | open | MR:209-215; GC:913 |
| `drv_strength_o` | {MR1[5], MR1[1]} | 01 | open | MR:248; GC:914 |
| `odt_o` | {MR1[6], MR1[2]} | 01 | open | MR:249; GC:915 |

: Table 10.9: Decoded outputs of `u_mode_reg`

Before the first init has written the shadow, the shadow holds 0. While
reset is asserted the output registers hold their own reset values: CL 0,
CWL 0, BL 4 and write recovery 0 (MR:256-262). From the first clock after
reset they hold the decode of 0, which is what software reads: CL 4 (not a
legal DDR3 latency; MR:187-191), CWL 5 (MR:202), BL 8 (MR:141) and write
recovery 16 (MR:226). These are not errors; they mean "init has not written
the mode registers yet".

The burst length the datapath uses is not this decode. The DFI plane and
the core's sub-command arithmetic take `bl_i` from the CSR `DFI_PHASE.bl`
(GT:796; GC:442-449). `TIMINGS_CL_CWL_WR.bl_dec` is there so software can
compare the two.

### The hot-update channel

`mr_req_o` and its index, data and rank outputs are registers that are
always loaded with 0 (MR:279-291). gabbro leaves them open and ties
`mr_grant_i` 0 (GC:905-909). A mode register cannot be changed while
traffic runs; the only path is a restart of init.

## Runtime restart and the quiesce condition

The restart is drawn in the lower grid of Figure 10.2 and in the restart arrows of Figure 10.3; the quiesce condition is the left column of Figure 10.1. The quiesce logic is three counters and one AND in `gabbro_core`, so it has no figure of its own here; the core chapter's glue figure (Figure 5.2) draws it again in its context.

### What a restart does in gabbro

`CTRL.init_force_restart` is a single-pulse field (RDL:90-91). The
sequencer detects its rising edge (IS:272-278). With `RESTART_QUIESCE` 1
and the runtime enable at its default, the restart is the quiescing one
(IS:292-296):

1. On the edge the machine goes to `S_WAIT` with `r_next` = `S_QUIESCE`
   and a count of `QSETTLE` = 8 (IS:268, IS:294-296). RESET# and CKE are not
   touched: the two pin flops keep their value.
2. `init_done_o` drops on the next clock (IS:532-536). From then on the
   scheduler fires no demand command (AB:1976, AB:2008), and in every cycle
   where the sequencer presents no command the scheduler closes an open
   bank with a PRE through the normal precharge path, one bank at a time
   and at that bank's own timings (AB:117-127, AB:1770-1777). gabbro builds the scheduler plane
   with `RESTART_QUIESCE` 1 for this (`CFG_RESTART_QUIESCE`, GC:1014). The static ODT also drops
   with `init_done` (GC:1400).
3. After the settle count the machine waits in `S_QUIESCE` until
   `quiesce_done_i` is high (IS:367).
4. It then goes to `S_RESET` and `S_DFI_INIT` as at power-up. The PHY's
   init-complete is already high, so the first `t_init_wait` starts at
   once, and it runs with RESET# still high: whatever is left in the
   command and write-data path drains to the pins in it (IS:26-29,
   IS:318-323). The RDL requires `t_init_wait` to be at least 64 cycles for
   that drain (RDL:79-82).
5. `S_D3_RSTN` then drops RESET# and CKE together, and the sequence
   continues exactly as in Table 10.4 (IS:324-328).

Host requests are still accepted during the restart and wait in the store's
queues; they are served after `init_done` returns (RDL:73-74, RDL:86).
The device's contents are not guaranteed across RESET# (RDL:88-89).

The settle count exists because a demand command can still fire in the
cycle of the edge, when `init_done_o` is still 1, and the bank image takes
it one clock later. The value 8 is margin; the RTL comment says 1 would do
(IS:263-268).

A non-quiescing restart also exists in the sequencer, where RESET# and CKE
drop on the edge (IS:297-305). It is reachable only with `RESTART_QUIESCE`
0 or the runtime enable low, so not in gabbro.

### The quiesce condition in `gabbro_core`

`quiesce_done_i` is the core's `w_quiesce_done` (GC:879). It is true when
four things hold together:

| Term | Meaning | Source |
|---|---|---|
| `!(\|w_bank_row_active[0])` | No bank is open in the scheduler's bank image. A bank closed by auto precharge counts as open until its self-close. | GC:849, GC:820-821 |
| `r_rd_infl == 0` | Every read issued has returned its last DFI word to the axi4-plane. | GC:840-841, GC:849 |
| `r_wr_infl == 0` | Every write committed has handed its last data word to the DFI plane. | GC:842-843, GC:850 |
| `r_cmd_infl == 0` | Every command the pick core accepted has been handed to the DFI plane. | `gabbro_core.sv`, `r_cmd_infl` |

: Table 10.10: Terms of the quiesce condition

The two in-flight counters are up/down counters in `aclk`. `r_rd_infl`
counts up on `w_rd_issue_v` and down on the last accepted beat of the DFI
read return; `r_wr_infl` counts up on an accepted write commit and down on
the last accepted beat of the commit data (GC:835-845). Their width,
`INFLW`, is one bit more than is needed to count every read ticket
(`RD_RET_DEPTH` 32) or every store entry (`NUM_ENTRIES` 16), so a full
count cannot wrap to 0 (GC:830-832).

The read count runs to the return of the data, not to the issue of the
command, because a read still on the wire when RESET# falls never returns
and the DFI read aligner would wait for it for ever (GC:825-827). The DFI
plane's own busy flag is not used: it is a `dfi_clk` count and is not
synchronised here, and the read counter already covers it (GC:846-848).
On the Genesys2 board build `dfi_clk` is `aclk`, so the flag would be
synchronous there; the core still does not use it, in either build.

## CSR fields that reach these blocks

| Register.field | Address | Reaches | Source |
|---|---|---|---|
| `CTRL.init_force_restart` | `0x000` [1] | `u_init.init_restart_i` | RDL:69-91, RDL:95; GT:777 |
| `STATUS.init_done` | `0x004` [0] | read of `init_done_o` | RDL:101-104; GT:513 |
| `MR0.VAL` .. `MR3.VAL` | `0x020` .. `0x02C` [15:0] | `u_init.mr0_i` .. `mr3_i` | RDL:285-318; GT:773-776 |
| `INIT_TIMING0.t_init_wait`, `.t_dll_wait` | `0x058` [15:0], [31:16] | `u_init` waits | RDL:370-373; GT:768-769 |
| `INIT_TIMING1.t_mrd_wait` | `0x05C` [7:0] | `u_init` wait | RDL:383-386; GT:770 |
| `INIT_TIMING2.t_xpr_wait`, `.t_zqinit_wait` | `0x0C0` [15:0], [31:16] | `u_init` waits | RDL:391-393; GT:771-772 |
| `TIMINGS_CL_CWL_WR.CL`, `.CWL`, `.bl_dec` | `0x01C` [7:0], [15:8], [27:24] | read of the shadow decode | RDL:167-173; GT:515-517 |
| `WRLVL_STATUS1.mr_wr`, `.wrlvl_en` | `0x0F8` [12:8], [16] (`0x0E4` until MC-063) | read of the shadow decode | RDL:491-495; GT:531-532 |

: Table 10.11: CSR fields of the init blocks

Init starts by itself when the PHY raises `dfi_init_complete`; there is no
start bit (RDL:63-67; GT:35-36). Software that wants different init values
either writes them before the PHY is ready or writes them and then pulses
`CTRL.init_force_restart`.

The scheduler plane also receives the init waits and the MR values on its
own ports (GC:1117-1126). They are unused there in external-init mode
(GC:1116; SP:776-785).

## Not measured

No init or restart timing figure in this chapter is a measurement. The
counts are the CSR reset values and the cycle arithmetic of the state
machine. The board evidence that init completes on the Genesys2 is in the
results folder,
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/results/`; Chapter 18
lists it.

## Open questions and stale comments

1. **`MR0` description disagrees with its reset value.** The register
   description says "Reset 0x0220" (RDL:279); the field resets to
   `16'h0420` (RDL:285). `0x0420` is the value that matches the
   description's own decode (CL 6, WR 6, BL8); `0x0220` would decode as
   write recovery 5. The description text is wrong, the reset is right.
2. **`CTRL.init_force_restart` description quotes the wrong
   `t_init_wait` reset.** It says "the 40000 reset value" (RDL:82); the
   field resets to 50000 (RDL:370).
3. **One CSR sets three different JEDEC windows.** `t_init_wait` is the
   post-PHY-ready wait, the RESET#-low window and the CKE-low window
   (IS:310, IS:327, IS:343). They cannot be set apart, and on a restart the
   first one is also the drain time of the command path, with a floor of 64
   cycles that only the RDL text states (RDL:79-82); nothing in the RTL
   enforces it.
4. **`W_RP` and `W_RFC` are assigned and never read** (IS:224, IS:227), and
   the two ports behind them are tied 0 by gabbro (GC:872-873). The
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
   `unused_v1` wire lists `w_mr0[15:7]` and `w_mr1[15:7]` as unused although
   MR0 bits 11:9 and MR1 bit 7 are decoded (MR:293, MR:225, MR:243).
7. **`MAX_MR_IDX` 17 builds 17 shadow registers; DDR3 writes four and
   decodes three** (MR:38, MR:74, MR:97-99). MR3 is stored and never read.
   Whether synthesis removes the unread ones has not been checked for
   gabbro.
8. **A runtime restart never reaches the PHY.** `dfi_init_start_o` drops
   for one clock on every restart (IS:529, with the machine passing through
   `S_RESET`, IS:367, IS:308), but `mc_dfi_cdc` holds the PHY-side
   `dfi_init_start` in a set-only flop and returns `dfi_init_complete`
   through another (`common-ip/rtl/fub/mc_dfi_cdc.sv:397-405` on the board
   build, `:276-279` and `:307-310` with the crossing). So the PHY sees no
   new init request, and `S_DFI_INIT` passes at once (IS:309). If a restart
   is meant to re-initialize the PHY as well as the DRAM, the handshake is
   wrong in both builds; if it is meant to re-initialize the DRAM only, the
   one-clock low and the `S_DFI_INIT` state are dead on a restart. Which is
   intended is not stated in the RTL. Suspected defect.
9. **Init command spacing at the pins is assumed, not shown here.** The
   sequencer counts its waits at its own output and has no grant
   (IS:62-69). The spacing at the DFI pins equals the programmed wait only
   if every init command takes the same delay through the scheduler and the
   DFI plane. That equality is a property of the scheduler plane
   (Chapter 9) and is not shown in this chapter.
10. **`init_busy_o` is left open** (GC:891) and the DDR3 sequencer exports
    no state, so the Ocelus plane's init-state input is tied 0 (GC:1576).
    There is no way to observe which init step the sequencer is in, from
    software or from the trace.
11. **The core header comment for the DDR3 blocks describes the wiring by
    reference to another controller's core** (GC:10-11, GC:853-855)
    rather than stating it. The wiring itself is as described above.
