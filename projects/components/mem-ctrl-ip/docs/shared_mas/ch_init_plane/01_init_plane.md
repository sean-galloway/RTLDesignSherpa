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

# The init plane: `mc_init_plane`, and the DDR3 init, mode-register and refresh FUBs

This chapter covers the part of common-ip that brings the DRAM up after reset
and re-runs the bring-up on request. There are two forms of it:

- **DDR2 / LPDDR2:** the plane `mc_init_plane`, which holds the JEDEC init
  sequencer `mc_xddr2_init_sequencer` and the mode-register shadow
  `mc_xddr2_mode_register`. `granite_core` and `pumice_core` build it.
- **DDR3:** no plane. `gabbro_core` and `scoria_core` instantiate three common
  FUBs directly: `mc_xddr3_init_sequencer`, `mc_xddr3_mode_register` and
  `mc_xddr3_refresh_ctrl`.
- **DDR4 / LPDDR4:** no plane either. `diorite_core` instantiates four common
  FUBs directly: `mc_xddr4_init_sequencer`, `mc_xddr4_mode_register`,
  `mc_xddr4_refresh_ctrl` and `mc_xddr4_zq_ctrl`; `andesite` instantiates the
  same four inside its wrapper `andesite_scheduler_plane`. The four blocks
  are documented in [the DDR4 init and refresh chapter](../ch_xddr4_init_refresh/01_xddr4_init_mode.md);
  this chapter only places them.

All forms hand their commands to the scheduler plane through the same
external-init port, so the scheduler plane is described once
([the scheduler plane chapter](../ch_scheduler_plane/01_scheduler_plane.md)).
The architecture context, where init sits in the plane stack, is in the
family HAS ([family HAS](../../family_has/family_has_index.md)).

## Block diagram

### Figure IN.1: `mc_init_plane`: the JEDEC init sequencer and the mode-register shadow

![mc_init_plane: the JEDEC init sequencer and the mode-register shadow](../assets/graphviz/init_plane.png)

**Source:** [init_plane.dot](../assets/graphviz/init_plane.dot)

Read it top to bottom. The CSR values, the restart controls and the PHY init
handshake are across the top. The sequencer (the state machine in the centre)
issues one init command at a time down the heavy edge to the scheduler
plane's external-init port, and writes each mode-register value it issues
into the shadow on the left. The shadow decodes CL, CWL and BL for the rest
of the controller.

The plane itself contains no logic: it is the two instances and the three
nets between them (IP:94-158). The only registered boundaries are inside the
two FUBs: the sequencer's state and status flops, and the shadow with its
output flops. `init_cmd_*` is decoded combinationally from the sequencer's
state flops.

## About this chapter

Every statement is read from the RTL at commit e55f22837. Citations are
`file:line`, with paths relative to `projects/components/mem-ctrl-ip/`.
Short path names used in this chapter:

- IP = `common-ip/rtl/macro/mc_init_plane.sv`
- IS = `common-ip/rtl/fub/mc_xddr2_init_sequencer.sv`
- MR = `common-ip/rtl/fub/mc_xddr2_mode_register.sv`
- I3 = `common-ip/rtl/fub/mc_xddr3_init_sequencer.sv`
- M3 = `common-ip/rtl/fub/mc_xddr3_mode_register.sv`
- R3 = `common-ip/rtl/fub/mc_xddr3_refresh_ctrl.sv`
- SP = `common-ip/rtl/macro/mc_scheduler_plane.sv`
- AB = `common-ip/rtl/fub/mc_cmd_arb_bank.sv`
- GC = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv`
- PC = `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv`
- BC = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv`
- SC = `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv`
- AS = `research-ip/andesite-ddr4-lpddr4/rtl/macro/andesite_scheduler_plane.sv`
- DC = `perf-efficient-ip/diorite-ddr4-lpddr4/rtl/top/diorite_core.sv`

The chapter has a different chapter number in each book, so its figures and
tables are numbered `IN.n` in this source; each book's build replaces `IN.`
with that book's chapter number.

## Which controller builds what

| Controller | Init sequencer | Mode-register shadow | Refresh controller | Where |
|---|---|---|---|---|
| granite | `mc_xddr2_init_sequencer` inside `mc_init_plane` | `mc_xddr2_mode_register` inside `mc_init_plane` | `mc_xddr2_refresh_ctrl` inside the scheduler plane | `u_init_plane`, GC:724-757 |
| pumice | as granite | as granite | as granite | `u_init_plane`, PC:1006-1042 |
| gabbro | `mc_xddr3_init_sequencer` in the core | `mc_xddr3_mode_register` in the core | `mc_xddr3_refresh_ctrl` in the core | `u_init`, `u_mode_reg`, `u_refresh`, BC:857-973 |
| scoria | as gabbro | as gabbro | as gabbro | SC:991-1102 |
| diorite | `mc_xddr4_init_sequencer` in the core | `mc_xddr4_mode_register` in the core | `mc_xddr4_refresh_ctrl` in the core, with `mc_xddr4_zq_ctrl` beside it | `u_init`, `u_mode_reg`, `u_refresh`, `u_zq`, DC:804, 867, 906, 952 |
| andesite | `mc_xddr4_init_sequencer` | `mc_xddr4_mode_register` | `mc_xddr4_refresh_ctrl`, with `mc_xddr4_zq_ctrl` beside it | inside `andesite_scheduler_plane`, AS:397, 451, 479, 519 |

: Table IN.1: Init, mode-register and refresh blocks per controller

Until 2026-12-29 these three DDR4 blocks were andesite-local RTL
(`andesite_init_sequencer`, `andesite_mode_register`, `andesite_refresh_ctrl`);
they now live in common-ip under the `mc_xddr4_*` names, and diorite builds
the same ones. Both DDR4 controllers reset the mode registers to one set:
MR0 0x0210 (the DLL reset A8 is ORed on the wire by the controller, so
0x0310 on the pins), MR1 0x0001, MR2 0, MR3 0, MR4 0, MR5 0x0400, MR6 0x0400.
It is a simulation design point at 200 MHz and DDR4-1600, not a tuned set (`regs/generated/docs/diorite_csr.md`, `MR0` to `MR6`; the same words on andesite).
The DDR4 init sequencer starts out of reset without waiting for
`dfi_init_complete` and has no restart quiesce (MC-066; `diorite_core.sv:66-69`).
The LPDDR4 branch does not initialise.

All six controllers build `mc_scheduler_plane` with `HAS_INIT_SEQUENCER = 0`
and `HAS_MODE_REGISTER = 0` (GC:774-775, PC:1088-1089, BC:988-989,
SC:1125-1126, AS:603-604, DC:989-990), so the copy of `mc_xddr2_init_sequencer` and
`mc_xddr2_mode_register` that the scheduler plane can build for itself
(SP:735-823) is built by no controller. Gabbro, scoria, andesite and diorite also set
`HAS_REFRESH_CTRL = 0` (BC:990, SC:1127, AS:605, DC:991); granite and pumice leave it
at its default of 1 (SP:128) and keep the scheduler plane's internal
`mc_xddr2_refresh_ctrl`, which is described in the scheduler plane chapter.

| Parameter of `mc_init_plane` | granite | pumice |
|---|---|---|
| `NUM_RANKS` | 1 (GC:35, 725) | 1 (PC:50, 1028) |
| `NUM_BANKS` | 8 (GC:36, 726) | 8 (PC:51, 1029) |
| `ROW_WIDTH` | 14 (GC:37, 727) | 14 (PC:52, 1030) |
| `RESTART_QUIESCE` | not set: 0 | the core parameter `RESTART_QUIESCE`, default 0 (PC:209, 1031) |

: Table IN.2: `mc_init_plane` parameters at each core's defaults

| Setting on the DDR3 FUBs | gabbro | scoria |
|---|---|---|
| Geometry at the core defaults | 1 rank, 8 banks, `ROW_WIDTH` 15 (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:31-33`, BC:63-68) | 1 rank, 8 banks, `ROW_WIDTH` 14 (SC:110-115) |
| `memtype_i` | the constant `MEMTYPE_DDR3` (BC:397, 864, 900) | the core port `memtype_i` (SC:998, 1035) |
| Sequencer `RESTART_QUIESCE` | 1 (BC:860) | the core parameter, default 1 (SC:156, 994) |
| `restart_quiesce_en_i` | not connected: reads its default 1 (I3:156, BC:861-893) | the core port, from `CTRL.restart_quiesce_en` (SC:1014) |
| Sequencer `t_rp_wait_i`, `t_rfc_wait_i` | tied 0 (BC:872-873) | CSR ports (SC:1006-1007); the sequencer does not read them on any path |
| Refresh `refpb_mode_i`, `trefi_pb_i`, `grant_was_pb_i` | tied 0: all-bank refresh only (BC:942-961) | driven: REFpb for LPDDR3 (SC:1067, 1075-1090) |
| Refresh `demand_i` | any valid head record or store entry (BC:929-934) | any live record in either CAM (SC:1061) |

: Table IN.3: The DDR3 init-side FUBs at each core's defaults

## `mc_init_plane`: parameters and ports

| Parameter | Default | Meaning |
|---|---|---|
| `NUM_RANKS` | 1 | Ranks of the mode-register shadow |
| `NUM_BANKS` | 8 | Bank count; sets the width of the bank field of the init command |
| `ROW_WIDTH` | 14 | Width of the row field of the init command (the mode-register data) |
| `RESTART_QUIESCE` | 0 | Passed to the sequencer: 1 builds the quiescing restart |
| `BKW` | `$clog2(NUM_BANKS)` | Width of `init_cmd_bank_o` |

: Table IN.4: `mc_init_plane` parameters (IP:35-43)

| Port | Dir | Width | Meaning |
|---|---|---|---|
| `mc_clk`, `mc_rst_n` | in | 1 | Controller clock and active-low reset |
| `memtype_i` | in | `memtype_e` | DDR2 or LPDDR2: selects the chain and the mode-register field map |
| `t_init_wait_i`, `t_dll_wait_i` | in | 16 | Wait after the PHY is ready (and after the LPDDR2 reset MRW); wait after the DLL-reset MRS (and after the LPDDR2 ZQ-init MRW), in `mc_clk` cycles |
| `t_mrd_wait_i`, `t_rp_wait_i`, `t_rfc_wait_i` | in | 8 | Wait after a mode-register command, a precharge-all and a refresh |
| `mr0_i` to `mr3_i` | in | 16 | DDR2 mode-register base values |
| `lp_mr1_op_i`, `lp_mr2_op_i`, `lp_mr3_op_i` | in | 8 | LPDDR2 MR1, MR2, MR3 OP data |
| `init_restart_i` | in | 1 | A rising edge re-runs the chain with the present input values |
| `quiesce_done_i` | in | 1 | `RESTART_QUIESCE` builds: the core has stopped. Default 1 |
| `restart_quiesce_en_i` | in | 1 | `RESTART_QUIESCE` builds: enable of the quiescing restart, sampled on the restart edge. Default 1 |
| `dfi_init_start_o` | out | 1 | PHY init request (flopped) |
| `dfi_init_complete_i` | in | 1 | PHY init complete |
| `init_cmd_valid_o`, `init_cmd_op_o`, `init_cmd_bank_o`, `init_cmd_row_o` | out | 1, `dram_op_e`, `BKW`, `ROW_WIDTH` | The init command, one cycle per command (combinational from the sequencer state) |
| `init_busy_o`, `init_done_o` | out | 1 | Sequencer status (flopped) |
| `init_state_o` | out | 5 | The sequencer state, one cycle late (flopped) |
| `cl_o`, `cwl_o`, `bl_o` | out | 4 | Read latency, write latency and burst length decoded from the shadow (flopped) |

: Table IN.5: `mc_init_plane` ports (IP:44-92)

Inside the plane the sequencer's `zqcl_req_o` is left open and `zqcl_grant_i`
is tied 0 (IP:130-131). On the shadow, `mr_rank_i` is tied 0, the `mr_req_*`
channel is left open with `mr_grant_i` tied 0, and `al_o`, `drv_strength_o`
and `odt_o` are left open (IP:146-157). With `mr_rank_i` at 0 only the rank 0
registers are ever written, whatever `NUM_RANKS` is.

Both DDR2 cores leave `init_busy_o` open and send `init_state_o` to the
ocelus plane's `ev_init_state_i` (GC:751-753, 1304; PC:1036-1038, 1624).

## The DDR2 / LPDDR2 init sequencer: `mc_xddr2_init_sequencer`

### Figure IN.2: `mc_xddr2_init_sequencer`: the state machine, the command decode and the status flops

![mc_xddr2_init_sequencer: the state machine, the command decode and the status flops](../assets/graphviz/init_xddr2_sequencer.png)

**Source:** [init_xddr2_sequencer.dot](../assets/graphviz/init_xddr2_sequencer.dot)

The sequencer is one state machine (IS:196-302). A command state lasts one
cycle and always moves to `S_WAIT` with a wait length and a resume state;
`S_WAIT` counts `r_wait` down and moves to the resume state when it reads 0,
so a wait of N holds `S_WAIT` for N + 1 cycles (IS:295-296). The command and
the shadow write are decoded from the state in the same cycle (IS:308-426),
so each command is a one-cycle pulse on `init_cmd_valid_o`. There is no
handshake on the command: the scheduler plane must take it in that cycle
(see [How the commands reach the DRAM](#how-the-commands-reach-the-dram)).

Out of reset the machine goes `S_RESET`, then `S_DFI_INIT`, where it waits
for `dfi_init_complete_i` with `dfi_init_start_o` high; it then waits
`t_init_wait_i` and takes the DDR2 chain when `memtype_i` is `MEMTYPE_DDR2`
and the LPDDR2 chain otherwise (IS:266-271).

| Step | State | Command | Row field | Shadow write | Wait after |
|---|---|---|---|---|---|
| 1 | `S_PREA1` | `OP_PREA` | 0 | none | `t_rp_wait_i` |
| 2 | `S_EMR2` | `OP_MRS`, bank 2 | `mr2_i` | MR2 | `t_mrd_wait_i` |
| 3 | `S_EMR3` | `OP_MRS`, bank 3 | `mr3_i` | MR3 | `t_mrd_wait_i` |
| 4 | `S_EMR1` | `OP_MRS`, bank 1 | `mr1_i` | MR1 | `t_mrd_wait_i` |
| 5 | `S_MR0_DLL` | `OP_MRS`, bank 0 | `mr0_i` with bit 8 set | MR0, with bit 8 set | `t_dll_wait_i` |
| 6 | `S_PREA2` | `OP_PREA` | 0 | none | `t_rp_wait_i` |
| 7 | `S_REF1` | `OP_REF` | 0 | none | `t_rfc_wait_i` |
| 8 | `S_REF2` | `OP_REF` | 0 | none | `t_rfc_wait_i` |
| 9 | `S_MR0` | `OP_MRS`, bank 0 | `mr0_i` | MR0 | `t_mrd_wait_i` |
| 10 | `S_OCD_DEF` | `OP_MRS`, bank 1 | `mr1_i` with bits 9:7 set | none | `t_mrd_wait_i` |
| 11 | `S_OCD_EXIT` | `OP_MRS`, bank 1 | `mr1_i` | MR1 | `t_mrd_wait_i`, then `S_DONE` |

: Table IN.6: The DDR2 chain (IS:274-286, 318-423)

| Step | State | Command | Row field `{MA[5:0], OP[7:0]}` | Shadow write | Wait after |
|---|---|---|---|---|---|
| 1 | `S_L_RESET` | `OP_MRS`, bank 0 | MA 63, OP 0x00 | none | `t_init_wait_i` |
| 2 | `S_L_ZQ` | `OP_MRS`, bank 0 | MA 10, OP 0xFF | none | `t_dll_wait_i` |
| 3 | `S_L_MR1` | `OP_MRS`, bank 0 | MA 1, `lp_mr1_op_i` | MR1 = `{8'd0, OP}` | `t_mrd_wait_i` |
| 4 | `S_L_MR2` | `OP_MRS`, bank 0 | MA 2, `lp_mr2_op_i` | MR2 = `{8'd0, OP}` | `t_mrd_wait_i` |
| 5 | `S_L_MR3` | `OP_MRS`, bank 0 | MA 3, `lp_mr3_op_i` | MR3 = `{8'd0, OP}` | `t_mrd_wait_i`, then `S_DONE` |

: Table IN.7: The LPDDR2 chain (IS:290-294, 364-397)

On LPDDR2 the mode-register index does not fit the bank field, so index and
data are packed into the row field by `mrw_row` (IS:175-177); the DFI command
formatter unpacks it. `ROW_WIDTH` must therefore be at least 14 for the
LPDDR2 chain; a narrower row truncates the index.

The state encoding that `init_state_o` reports is `S_RESET` 0, `S_DFI_INIT`
1, `S_PREA1` 2, `S_EMR3` 3, `S_EMR2` 4, `S_EMR1` 5, `S_MR0_DLL` 6, `S_PREA2`
7, `S_REF1` 8, `S_REF2` 9, `S_MR0` 10, `S_OCD_DEF` 11, `S_OCD_EXIT` 12,
`S_WAIT` 13, `S_DONE` 14, `S_L_RESET` 15, `S_L_ZQ` 16, `S_L_MR1` 17,
`S_L_MR2` 18, `S_L_MR3` 19, `S_QUIESCE` 20 (IS:196-219). It is the raw state
and is not a stable interface.

The status outputs are flops (IS:431-446): `dfi_init_start_o` is high
whenever the state is not `S_RESET`, `init_busy_o` is high whenever it is not
`S_DONE` (and is 1 in reset), `init_done_o` follows `S_DONE` one cycle late.
`zqcl_req_o` is held at 0.

### Runtime restart

A rising edge on `init_restart_i` is detected inside the sequencer
(IS:234-239) and has priority over the state machine (IS:251-263).

- **Immediate restart** (`RESTART_QUIESCE = 0`, or `restart_quiesce_en_i`
  low on the edge): the state goes to `S_RESET` on the edge and the whole
  chain re-runs with the present CSR values. `dfi_init_start_o` drops for
  one cycle. Nothing is closed first: the chain's own precharge-all closes
  the DRAM's rows, but the scheduler's bank image is not told. The pick core
  fires no demand command while `init_done_i` is low on any build (AB:1975-1982),
  a fix recorded in the RTL against memory-controllers BUG-016; what is
  left at risk is whatever was open or in flight at the edge.
- **Quiescing restart** (`RESTART_QUIESCE = 1` and `restart_quiesce_en_i`
  high on the edge): `init_done_o` falls in the cycle after the edge
  (IS:443). The machine waits `QSETTLE` = 8 cycles in `S_WAIT`, then sits in
  `S_QUIESCE` until `quiesce_done_i` is high, then goes to `S_RESET` and
  re-runs the chain (IS:229-231, 251-256, 298). While `init_done_i` is low a
  pick core built with its own `RESTART_QUIESCE` closes every open bank with
  a precharge through its normal path, whenever the sequencer has no command
  that cycle (AB:1770-1784).

Power-up is the same in both forms.

Pumice builds the quiesce condition only when its `RESTART_QUIESCE` is 1: two
up/down counters of reads issued but not yet returned and writes committed
but not yet handed to the DFI plane, and the bank image; `quiesce_done` is
"no bank open and both counters 0" (PC:978-1004). Granite does not set the
parameter and leaves both quiesce ports unconnected, so granite's restart is
the immediate form (GC:724-757).

## The DDR2 / LPDDR2 mode-register shadow: `mc_xddr2_mode_register`

### Figure IN.3: `mc_xddr2_mode_register`: the register file, the decode and the output flops

![mc_xddr2_mode_register: the register file, the decode and the output flops](../assets/graphviz/init_xddr2_mode_register.png)

**Source:** [init_xddr2_mode_register.dot](../assets/graphviz/init_xddr2_mode_register.dot)

The shadow is `NUM_RANKS` x `MAX_MR_IDX` (17) registers of 16 bits, reset to
0, written when `mr_we_i` is high and the index is below 17 (MR:71-85). The
decode reads rank 0 only (MR:91-96) and every output is a flop (MR:166-182),
so a decoded value changes two cycles after the sequencer's command state:
one for the shadow, one for the output flop.

| Output | DDR2 | LPDDR2 | RTL |
|---|---|---|---|
| `bl_o` | MR0[2:0]: 010 is 4, 011 is 8, anything else 4 | MR1[2:0]: 010 is 4, 011 is 8, 100 (BL16) reads 8, anything else 4 | MR:107-124 |
| `cl_o` | MR0[6:4] | RL from MR2[3:0]: 1 to 6 give RL 3, 4, 5, 6, 7, 8; anything else 3 | MR:130-145 |
| `cwl_o` | `cl_o` - 1 (0 stays 0) | WL from MR2[3:0]: 1 to 6 give WL 1, 2, 2, 3, 4, 4; anything else 1 | MR:130-154 |
| `al_o` | MR1[5:3] | 0 | MR:157 |
| `drv_strength_o` | `{0, MR1[1]}` | 0 | MR:160 |
| `odt_o` | `{MR1[6], MR1[2]}` | 0 | MR:161 |

: Table IN.8: `mc_xddr2_mode_register` decode

Out of reset `bl_o` is 4 and the other outputs are 0 (MR:167-173); one cycle
later they follow the decode of an all-zero shadow, which gives `bl_o` 4,
`cl_o` 0 on DDR2 and `cl_o` 3, `cwl_o` 1 on LPDDR2.

The `mr_req_*` channel is four flops held at 0 (MR:187-199): there is no path
that issues a mode-register update to the DRAM after init. The only writer of
the shadow is the init sequencer.

| Parameter | Default | Meaning |
|---|---|---|
| `NUM_RANKS` | 1 | Ranks of the shadow |
| `MAX_MR_IDX` | 17 | Registers per rank (indices 0 to 16) |
| `RKW` | `(NUM_RANKS > 1) ? $clog2(NUM_RANKS) : 1` | Width of `mr_rank_i` |

: Table IN.9: `mc_xddr2_mode_register` parameters (MR:36-40)

## How the commands reach the DRAM

The init command leaves on `init_cmd_*` and enters the scheduler plane's
external-init port (`init_cmd_valid_i`, `init_cmd_op_i`, `init_cmd_bank_i`,
`init_cmd_row_i`, with `init_done_i`; SP:345-350, 778-782). Inside the pick
core `mc_cmd_arb_bank`, while `init_done_i` is low the override is the init
command whenever `init_cmd_valid_i` is high (AB:1770-1775), and demand is
disabled (AB:1982). The init command stays combinational through the pick
core even on a build that registers its other overrides (AB:1839-1841,
1861). The DDR2 cores connect the port at GC:921-924 and PC:1227-1230, the
DDR3 cores at BC:1134-1137 and SC:1269-1272.

The PHY handshake does not pass through the scheduler plane: `dfi_init_start_o`
goes to the DFI plane's `init_start_i` and `init_complete_o` comes back
(GC:745-746, 1144-1145; PC:1030-1031, 1474-1475).

## The DDR3 init side

### Figure IN.4: The DDR3 init side as gabbro and scoria build it: sequencer, mode-register shadow and refresh controller in the core

![The DDR3 init side as gabbro and scoria build it: sequencer, mode-register shadow and refresh controller in the core](../assets/graphviz/init_ddr3_side.png)

**Source:** [init_ddr3_side.dot](../assets/graphviz/init_ddr3_side.dot)

The DDR3 cores have no init plane. The three FUBs sit in the core beside the scheduler plane, and the core supplies the quiesce
condition. The sequencer drives the RESET# and CKE levels as well as the
commands: `dram_reset_n_o` is the core's `dfi_reset_n_o`, and `cke_o` is
replicated onto every bit of `dfi_cke_o` (BC:535, 865-866; SC:660, 999-1000).
`init_done_o` enables the refresh controller (BC:946, SC:1079).

What each core sets is in Table IN.3. The per-controller chapters are
[gabbro: init and mode register](../../gabbro_mas/ch06_init_refresh_training_dfi/01_init_and_mode_register.md),
[gabbro: refresh](../../gabbro_mas/ch06_init_refresh_training_dfi/02_refresh_ctrl.md),
[scoria: init and mode register](../../scoria_mas/ch06_init_refresh_training_dfi/01_init_and_mode_register.md)
and [scoria: refresh](../../scoria_mas/ch06_init_refresh_training_dfi/02_refresh_ctrl.md).

### The quiesce condition in the DDR3 cores

Both cores count reads issued but not yet returned (`r_rd_infl`) and writes
committed but not yet handed to the DFI plane (`r_wr_infl`), and require no
bank open in the bank image (BC:832-850; SC:951-984). Scoria adds a third
count, commands accepted by the pick core but not yet taken by the DFI plane
(`r_cmd_infl`, SC:954, 972-979), and builds the whole condition only when its
`RESTART_QUIESCE` is 1; gabbro builds it always.

## The DDR3 init sequencer: `mc_xddr3_init_sequencer`

### Figure IN.5: `mc_xddr3_init_sequencer`: the state machine, the RESET# and CKE latches, the command decode and the status flops

![mc_xddr3_init_sequencer: the state machine, the RESET# and CKE latches, the command decode and the status flops](../assets/graphviz/init_xddr3_sequencer.png)

**Source:** [init_xddr3_sequencer.dot](../assets/graphviz/init_xddr3_sequencer.dot)

The structure is the DDR2 sequencer's: one state per command, one cycle each,
then `S_WAIT` (I3:285-389), with the command and the shadow write decoded
from the state (I3:395-517). Two things are added. RESET# and CKE are pins
the sequencer owns, held by two latches (`r_rstn_released`, `r_cke_on`,
I3:260-261) and driven as `dram_reset_n_o = !ddr3 || r_rstn_released` and
`cke_o = !ddr3 || r_cke_on` (I3:422-426). And the last command is `OP_ZQCL`.

| Step | State | Action | Wait after |
|---|---|---|---|
| 0 | `S_DFI_INIT` | wait for `dfi_init_complete_i` | `t_init_wait_i` |
| 1 | `S_D3_RSTN` | clear both latches: RESET# low, CKE low | `t_init_wait_i` |
| 2 | `S_D3_CKE` | set `r_rstn_released`: RESET# high, CKE still low | `t_init_wait_i` |
| 3 | `S_D3_XPR` | set `r_cke_on`: CKE high | `t_xpr_wait_i` |
| 4 | `S_D3_MR2` | `OP_MRS`, bank 2, row `mr2_i`; shadow MR2 | `t_mrd_wait_i` |
| 5 | `S_D3_MR3` | `OP_MRS`, bank 3, row `mr3_i`; shadow MR3 | `t_mrd_wait_i` |
| 6 | `S_D3_MR1` | `OP_MRS`, bank 1, row `mr1_i`; shadow MR1 | `t_mrd_wait_i` |
| 7 | `S_D3_MR0` | `OP_MRS`, bank 0, row `mr0_i` with bit 8 set; shadow MR0 = `mr0_i` unmodified | `t_mrd_wait_i` |
| 8 | `S_D3_ZQCL` | `OP_ZQCL` | the larger of `t_dll_wait_i` and `t_zqinit_wait_i` |
| 9 | `S_D3_LOCK` | one cycle, then `S_DONE` | none |

: Table IN.10: The DDR3 chain (I3:309-366, 433-480)

`t_init_wait_i` is therefore waited three times at power-up; RESET# is low
from reset until step 2, which spans the first two of them.

When `memtype_i` is not `MEMTYPE_DDR3` the sequencer takes an LPDDR3 chain
with the LPDDR2 chain's five states and waits (I3:311, 377-381, 481-514).
Unlike the DDR2 sequencer its MR1, MR2 and MR3 OP data are constants (0x23,
0x01, 0x02; I3:200-204), not ports, and both pins read high throughout
(I3:422-426). Gabbro ties `memtype_i` to DDR3, so only scoria can reach this
chain.

The state encoding is `S_RESET` 0, `S_DFI_INIT` 1, `S_D3_RSTN` 2, `S_D3_CKE`
3, `S_D3_XPR` 4, `S_D3_MR2` 5, `S_D3_MR3` 6, `S_D3_MR1` 7, `S_D3_MR0` 8,
`S_D3_ZQCL` 9, `S_D3_LOCK` 10, `S_QUIESCE` 11, `S_WAIT` 13, `S_DONE` 14 and
the LPDDR3 states 15 to 19 (I3:234-256). The module has no `init_state_o`
port; both DDR3 cores tie the ocelus plane's `ev_init_state_i` to 0 (BC:1576,
SC:1650).

The restart is as on DDR2, with the pins added. On an immediate restart both
latches are cleared on the edge, so RESET# and CKE fall at once (I3:297-305).
On a quiescing restart they stay high through `QSETTLE` (8 cycles),
`S_QUIESCE`, `S_RESET`, `S_DFI_INIT` and the `t_init_wait_i` after it, and
fall at `S_D3_RSTN` (I3:292-296, 324-328, 367); the command and write-data
path has that wait to drain to the wire.

| Parameter | Default | Meaning |
|---|---|---|
| `ROW_WIDTH` | 14 | Width of `init_cmd_row_o` |
| `NUM_BANKS` | 8 | Sets `BKW` |
| `RESTART_QUIESCE` | 0 | 1 builds the quiescing restart |
| `BKW` | `$clog2(NUM_BANKS)` | Width of `init_cmd_bank_o` |

: Table IN.11: `mc_xddr3_init_sequencer` parameters (I3:99-106)

Its ports are the DDR2 sequencer's without the three LPDDR2 OP inputs and
`init_state_o`, plus `dram_reset_n_o`, `cke_o`, `t_xpr_wait_i` and
`t_zqinit_wait_i` (I3:107-180). `quiesce_done_i` has no default here;
`restart_quiesce_en_i` defaults to 1.

## The DDR3 mode-register shadow: `mc_xddr3_mode_register`

### Figure IN.6: `mc_xddr3_mode_register`: the register file, the DDR3 decode and the output flops

![mc_xddr3_mode_register: the register file, the DDR3 decode and the output flops](../assets/graphviz/init_xddr3_mode_register.png)

**Source:** [init_xddr3_mode_register.dot](../assets/graphviz/init_xddr3_mode_register.dot)

The register file, the write guard, the rank 0 decode, the output flops and
the idle `mr_req_*` channel are as in `mc_xddr2_mode_register` (M3:74-99,
254-291). The decode is DDR3's, and there are two more outputs.

| Output | DDR3 | LPDDR3 | RTL |
|---|---|---|---|
| `bl_o` | MR0[1:0]: 00 and 01 give 8, 10 gives 4 | MR1[2:0]: 010 is 4, 011 and 100 are 8, anything else 8 | M3:137-154 |
| `cl_o` | MR0[6:4] + 4, plus 8 when MR0[2] is set | RL from MR2[3:0], as LPDDR2 | M3:159-195 |
| `cwl_o` | MR2[5:3] + 5 | WL from MR2[3:0], as LPDDR2 | M3:200-206 |
| `al_o` | MR1[4:3]: 01 is CL - 1, 10 is CL - 2, otherwise 0 | 0 | M3:209-219 |
| `wr_o` (5 bits) | MR0[11:9]: 0 to 7 give 16, 5, 6, 7, 8, 10, 12, 14 | 0 | M3:223-238 |
| `wrlvl_en_o` | MR1[7] | 0 | M3:243 |
| `drv_strength_o` | `{MR1[5], MR1[1]}` | 0 | M3:248 |
| `odt_o` | `{MR1[6], MR1[2]}` | 0 | M3:249 |

: Table IN.12: `mc_xddr3_mode_register` decode

The module follows Figure 9 of JESD79-3F for MR0 (CL in bits 6:4, write
recovery in bits 11:9) where the prose of the standard's section 3.4.2.2
says otherwise; the reasoning is recorded in the RTL (M3:126-133). A reserved
CL code is not replaced by a legal value: MR0[6:4] = 000 with MR0[2] = 0
decodes to 4 (M3:174-191).

Both DDR3 cores connect `cl_o`, `cwl_o`, `bl_o` and `wr_o` to core outputs and
`wrlvl_en_o` to the training plane's `wrlvl_en_i`, and leave `al_o`,
`drv_strength_o` and `odt_o` open (BC:910-917, 1263; SC:1045-1052, 1423).
Its parameters are those of Table IN.9 (M3:36-40).

## The DDR3 refresh controller: `mc_xddr3_refresh_ctrl`

### Figure IN.7: `mc_xddr3_refresh_ctrl`: the tREFI countdown, the backlog and credit, the request rule and the drain quota

![mc_xddr3_refresh_ctrl: the tREFI countdown, the backlog and credit, the request rule and the drain quota](../assets/graphviz/init_xddr3_refresh_ctrl.png)

**Source:** [init_xddr3_refresh_ctrl.dot](../assets/graphviz/init_xddr3_refresh_ctrl.dot)

The refresh controller is a request source for the scheduler plane's
refresh port: it raises `refresh_req_o` and the scheduler pulses
`refresh_grant_i` when it has issued the refresh. Every output is a flop
(R3:378-406).

- **Interval.** `r_refi_cnt` reloads with the effective interval minus 1 and
  expires at 0, so a CSR value of N gives one tick every N cycles (R3:159-164).
  The effective interval is `t_refi_i`; in REFpb mode it is `trefi_pb_i`, or
  `t_refi_i` divided by 8 when that is 0 (R3:144-147). With `tcr_en_i` high it
  is shifted right by `trefi_derate_i` (0, 1 or 2 places; 3 is taken as 2),
  applied at the reload only (R3:152-157). While `enable_i` is low, or on a
  `refi_reload_i` pulse, the counter is held at the reload value
  (R3:238-244).
- **Backlog and credit.** Each tick uses one pull-in credit if `r_pullin` is
  above 0, otherwise adds one to `r_pending`, which saturates at 8; a tick
  that arrives at 8 is dropped. Each grant retires one pending refresh, or,
  with none pending, banks one credit up to 8 (R3:258-276).
- **Idle and demand.** `demand_i` clears the idle counter; the controller is
  idle once `demand_i` has been low for 16 cycles, or for
  `pullin_idle_streak_i` cycles with `elastic_en_i` high (R3:214-226). The
  demand streak counts consecutive cycles of `demand_i` and saturates at 127
  (R3:246-252).
- **Request rule.** When idle: request while anything is pending, or while
  the credit is below the pull-in limit (at most 8). Under demand: request
  only when the backlog exceeds the postpone limit, which is clamped to 6;
  with `elastic_en_i` high and a demand streak shorter than
  `postpone_demand_streak_i`, request on any backlog (R3:192-196, 370-375).
- **Drain quota.** When the quota is 0 and something is pending it loads the
  smaller of `refresh_burst_i` and the backlog (at least 1); each grant
  against the backlog decrements it. `refresh_drain_active_o` is high while
  the quota and the backlog are both above 0 and the request is up
  (R3:306-332).
- **REFpb rotor.** `r_bank_rotor` advances, modulo `NUM_BANKS`, on each grant
  for which `grant_was_pb_i` is high, and holds otherwise; `refresh_kind_o`
  is `refpb_mode_i` one cycle late (R3:338-361, 396-397).

| Parameter | Default | Meaning |
|---|---|---|
| `NUM_BANKS` | 8 | Range of the REFpb rotor |
| `BA_W` | `$clog2(NUM_BANKS)` | Width of `refresh_bank_o` |

: Table IN.13: `mc_xddr3_refresh_ctrl` parameters (R3:63-66)

| Port group | Ports | Meaning |
|---|---|---|
| Interval | `t_refi_i[15:0]`, `trefi_pb_i[15:0]`, `refpb_mode_i`, `tcr_en_i`, `trefi_derate_i[1:0]`, `refi_reload_i` | Interval, REFpb interval, mode, derate, immediate reload |
| Run and demand | `enable_i`, `demand_i` | Init done; the scheduler has read or write work |
| Credits | `postpone_limit_i[3:0]`, `pullin_limit_i[3:0]`, `elastic_en_i`, `pullin_idle_streak_i[7:0]`, `postpone_demand_streak_i[6:0]` | Postpone and pull-in limits; the elastic mode and its streak lengths |
| Drain | `refresh_burst_i[3:0]` | Refreshes per drain |
| Scheduler | `refresh_req_o`, `refresh_grant_i`, `grant_was_pb_i`, `refresh_drain_active_o`, `refresh_kind_o`, `refresh_bank_o[BA_W-1:0]`, `pending_refreshes_o[3:0]` | Request and grant; drain window; REFab or REFpb and its bank; backlog |
| Observability | `obs_refi_cnt_o[15:0]`, `obs_drain_remaining_o[3:0]`, `obs_bank_rotor_o`, `obs_grants_total_o[15:0]`, `obs_pullin_credit_o[3:0]`, `obs_postpone_events_o[15:0]`, `obs_pullin_events_o[15:0]` | Counter values for the CSRs; the two event counters saturate at 0xFFFF |

: Table IN.14: `mc_xddr3_refresh_ctrl` ports (R3:67-123)

## Registered and combinational outputs

| Output | Class | Source |
|---|---|---|
| `init_cmd_valid_o`, `init_cmd_op_o`, `init_cmd_bank_o`, `init_cmd_row_o` | combinational from the state flops and the MR inputs | IS:308-426, I3:395-517 |
| sequencer `mr_seq_*` (the shadow write) | combinational, as the command | the same |
| `dram_reset_n_o`, `cke_o` (DDR3) | combinational from the two latches and `memtype_i` | I3:422-426 |
| `dfi_init_start_o`, `init_busy_o`, `init_done_o`, `init_state_o` | flops | IS:431-446, I3:522-538 |
| `cl_o`, `cwl_o`, `bl_o`, `al_o`, `wr_o`, `wrlvl_en_o`, `drv_strength_o`, `odt_o` | flops | MR:166-182, M3:254-274 |
| every `mc_xddr3_refresh_ctrl` output | flops | R3:378-406 |

: Table IN.15: Registered and combinational outputs of the init-side blocks

## Verification

The unit tests under `common-ip/dv/tests/` are
`fub/test_mc_xddr2_init_sequencer.py`, `fub/test_mc_xddr3_init_sequencer.py`,
`fub/test_mc_xddr3_mode_register.py`, `fub/test_mc_xddr3_refresh_ctrl.py` and
`macro/test_mc_init_plane.py`. There is no unit test file named for
`mc_xddr2_mode_register`; it is exercised through the plane test. This
chapter did not run them.

## Stale comments and open questions

Comments in the RTL that no longer match the RTL (none changes behaviour):

- IS:23-30 and I3:62-69 say the scheduler "stays in S_IDLE" and that
  `dfi_cmd_formatter` is always ready. The pick core has no such state; the
  init command is its override while `init_done_i` is low (AB:1770-1775).
- IS:125 and I3:162 call the shadow write port "mux'd with CSR by
  command_scheduler_macro". No such module exists; the sequencer is the only
  writer.
- IS:398 says LPDDR2 "jumps to DONE after S_MR0_DLL". LPDDR2 never enters
  `S_MR0_DLL`; it leaves from `S_L_MR3` (IS:294).
- MR:13-14 gives the LPDDR2 write latency as MR2[7:4]; the decode uses the
  MR2[3:0] code for both latencies (MR:130-140).
- M3:4-23 is the DDR2 module's header, including the module name
  `mode_register` and the DDR2 field positions.
- I3:8 says scoria leaves `cke_o` open and I3:11 calls `RESTART_QUIESCE = 0`
  scoria's setting. Scoria connects `cke_o` (SC:1000) and defaults the
  parameter to 1 (SC:156).
- I3:87-91 (the "History" paragraph) and I3:183-195, 216-221 are the DDR2
  sequencer's comments, describing DDR2 values.
- R3:31-34 says the postpone limit is clamped to 7; the code clamps it to 6
  (`MAX_PENDING - 2`, R3:192) and explains why at R3:166-191.

Open questions for the Micro Architect:

- **LPDDR3 in `mc_xddr3_init_sequencer`.** The chain uses fixed OP data and
  drives no CKE sequence (I3:118-119, 200-204). Is LPDDR3 bring-up a supported
  path on scoria, or a placeholder?
- **`t_rp_wait_i` and `t_rfc_wait_i` on the DDR3 sequencer.** They are
  assigned to `W_RP` and `W_RFC` (I3:224, 227) and never read. Should the
  ports be removed?
- **Gabbro's read in-flight count.** `r_rd_infl` increments on
  `w_rd_issue_v` alone (BC:840) where scoria and pumice increment on valid
  and ready (SC:968, PC:990). If `w_rd_issue_rdy` can be low while valid is
  high on gabbro the count would overrun and `quiesce_done` would never rise.
  Not checked whether that can happen.
- **No command handshake.** A one-cycle `init_cmd_valid_o` is lost if the
  scheduler plane cannot take it in that cycle. Nothing in the sequencers
  checks that it was taken.
- **`dfi_init_start_o` on a restart.** It drops for one cycle on an immediate
  restart and for the `S_RESET` cycle of a quiescing one. Not checked what
  the DFI planes do with a one-cycle low on `init_start_i` after PHY init.
