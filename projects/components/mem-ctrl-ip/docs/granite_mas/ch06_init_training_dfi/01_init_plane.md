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

# The Init Plane, `u_init_plane` (`mc_init_plane`)

This chapter covers `u_init_plane`, the one `mc_init_plane` that
`granite_core` instantiates. It brings the DRAM up after reset and on a
software restart. It lists what granite gives the plane, every child the
plane builds, the init sequences as granite runs them, and the CSR fields
that drive it. How the shared plane works inside is in the common MAS
([common MAS chapter 10, the init plane](../../../common-ip/docs/common_mas/ch10_init_plane/01_mc_init_plane.md)).

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`. Every file is read at commit acdf31cdd with the memory-controllers MC-058 change set applied (the documented tree, [Document information](../ch00_front_matter/00_document_info.md)).
For `granite_core.sv`, `granite_top_geared.sv` and `mc_cmd_arb_bank.sv`, which
carry uncommitted edits in the working tree, the line numbers are those of the
committed file. Paths that start `projects/` are repository-root paths.

Short path names used in this chapter:

- GC = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv`
- GT = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv`
- RDL = `perf-efficient-ip/granite-ddr2-lpddr2/regs/granite_csr.rdl`
- IP = `common-ip/rtl/macro/mc_init_plane.sv`
- IS = `common-ip/rtl/fub/mc_xddr2_init_sequencer.sv`
- MR = `common-ip/rtl/fub/mc_xddr2_mode_register.sv`
- SP = `common-ip/rtl/macro/mc_scheduler_plane.sv`
- AB = `common-ip/rtl/fub/mc_cmd_arb_bank.sv`
- DC = `common-ip/rtl/fub/mc_dfi_cdc.sv`

## Purpose in granite

The init plane runs the JEDEC power-up sequence for DDR2, or the MRW chain
for LPDDR2, once after reset and again whenever software raises
`CTRL.init_force_restart`. It issues real commands to the DRAM (precharge-all,
mode-register sets, refreshes), not just shadow writes (IS:22-29).

granite builds the scheduler plane in external-init mode: the scheduler's own
init sequencer and mode register are not built (`HAS_INIT_SEQUENCER` 0 and
`HAS_MODE_REGISTER` 0, GC:1075-1076). The init plane is therefore the only
source of init commands and of `init_done`. `init_done_o` from the plane is
the core's `init_done_o` (GC:1042), and the scheduler, the training plane and the
Ocelus plane all take it from there (GC:1160, GC:1279, GC:1539).

The plane runs entirely in the controller clock: `mc_clk` is the core's `aclk`
(GC:1019-1020).

## Instance and parameters

The instance is `granite_core.u_init_plane` (GC:1014-1047). The module file is
IP.

| Parameter | Value in granite | Source |
|---|---|---|
| `NUM_RANKS` | `NUM_RANKS` (1 by default) | GC:1015, GC:31 |
| `NUM_BANKS` | `NUM_BANKS` (8) | GC:1016, GC:32 |
| `ROW_WIDTH` | `ROW_WIDTH` (14 core default; 13 on the Nexys A7 board) | GC:1017, GC:33; `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv:29` |
| `RESTART_QUIESCE` | not passed, default 0 | IP:41 |
| `BKW` | derived, `$clog2(NUM_BANKS)` = 3 | IP:42 |

: Table 9.1: Parameters of `u_init_plane`

`RESTART_QUIESCE` 0 means a restart goes straight back to the start of the
sequence; it does not first wait for the banks to close (IS:63-72, IS:257-262).
The two quiesce ports, `quiesce_done_i` and `restart_quiesce_en_i`, are not
connected by granite and take their default of 1 (IP:72-73; GC:1018-1047).

## Hierarchy

| Instance path | Module | File | Built in granite |
|---|---|---|---|
| `u_init_plane` | `mc_init_plane` | IP | Yes, always (GC:1014) |
| `u_init_plane.u_init` | `mc_xddr2_init_sequencer` | IS | Yes, always (IP:98-135) |
| `u_init_plane.u_mode_reg` | `mc_xddr2_mode_register` | MR | Yes, but its outputs are unconnected at the top, so synthesis prunes it (IP:137-158; GT:618-620) |

: Table 9.2: Every instance in granite's init plane

Neither child has sub-instances. Both are leaf modules.

### `u_init_plane.u_init`, the init sequencer

This is the FSM that walks the DDR2 or LPDDR2 sequence. Each command state
lasts one cycle and drives a one-cycle `init_cmd_valid_o` pulse. The FSM then
waits in `S_WAIT` for the CSR-programmed delay (IS:242-296). The memory type is
read live from `memtype_i`, so one build carries both chains; granite's top
decodes it from `PHY_TIMING.memtype` (GT:476-477). The sequencer gets
`ROW_WIDTH`, `NUM_BANKS` and `RESTART_QUIESCE` from the plane (IP:98-102).
Its ZQCL request port is tied off: the ZQCL request output is open and the
grant is tied 0 (IP:130-131).

### `u_init_plane.u_mode_reg`, the mode-register shadow

This block keeps a shadow of each mode register, written by the sequencer as
it issues each MRS or MRW (`mr_seq_we`, IP:144-146). From the shadow it decodes
CL, CWL, BL, AL, drive strength and ODT (MR:106-161). The decode is
registered, and `bl_o` resets to 4 (MR:166-182). Its hot-update request
channel `mr_req_o` is tied to 0 inside the module (MR:187-199) and left open
by the plane (IP:147-151). `mr_rank_i` is tied to 0 (IP:146).

In granite the `cl_o`, `cwl_o` and `bl_o` outputs leave the core (GC:1044-1046)
and are left unconnected by `granite_top_geared` (GT:618-620). Nothing in
granite reads the decode. The burst length the DFI plane uses comes from the
CSR `DFI_PHASE.bl` (GT:617) instead.

## The DDR2 sequence as granite runs it

After reset the FSM moves from `S_RESET` to `S_DFI_INIT`. It holds
`dfi_init_start_o` high in every state except `S_RESET` (IS:431-446) and waits
for `dfi_init_complete_i` (IS:266-271). It then waits `t_init_wait` cycles and
branches on the memory type: DDR2 goes to `S_PREA1`, LPDDR2 to `S_L_RESET`
(IS:269).

| Step | State | Command issued | Bank / row (address) | Shadowed | Wait after | Source |
|---|---|---|---|---|---|---|
| 1 | `S_PREA1` | PREA | - | No | `t_rp_wait` | IS:274, IS:318-320 |
| 2 | `S_EMR2` | MRS | bank 2, `MR2.VAL` | MR2 | `t_mrd_wait` | IS:275, IS:336-344 |
| 3 | `S_EMR3` | MRS | bank 3, `MR3.VAL` | MR3 | `t_mrd_wait` | IS:276, IS:327-335 |
| 4 | `S_EMR1` | MRS | bank 1, `MR1.VAL` | MR1 | `t_mrd_wait` | IS:277, IS:345-353 |
| 5 | `S_MR0_DLL` | MRS | bank 0, `MR0.VAL` OR `0x100` (DLL reset) | MR0 | `t_dll_wait` | IS:278-280, IS:354-362, IS:160 |
| 6 | `S_PREA2` | PREA | - | No | `t_rp_wait` | IS:281, IS:318-320 |
| 7 | `S_REF1` | REF | - | No | `t_rfc_wait` | IS:282, IS:322-324 |
| 8 | `S_REF2` | REF | - | No | `t_rfc_wait` | IS:283, IS:322-324 |
| 9 | `S_MR0` | MRS | bank 0, `MR0.VAL` (DLL reset clear) | MR0 | `t_mrd_wait` | IS:284, IS:398-406 |
| 10 | `S_OCD_DEF` | MRS | bank 1, `MR1.VAL` OR `0x380` (OCD default) | No | `t_mrd_wait` | IS:285, IS:407-413, IS:161 |
| 11 | `S_OCD_EXIT` | MRS | bank 1, `MR1.VAL` | MR1 | `t_mrd_wait` | IS:286, IS:415-421 |
| 12 | `S_DONE` | none; `init_done_o` = 1 | - | - | - | IS:286, IS:431-446 |

: Table 9.3: The DDR2 init sequence

The mode-register values are the CSR values, truncated to `ROW_WIDTH` when
they go on the row field (IS:332, IS:341). With the RDL reset values the
sequence loads `MR0` = `0x0433` (BL8, CL3, tWR3; the DLL-reset load is
`0x0533`) and `MR1`, `MR2` and `MR3` = 0 (RDL:359, RDL:368, RDL:377, RDL:386).

A wait of N in `S_WAIT` holds the FSM for N+1 cycles: it counts down to 0 and
leaves on the cycle after (IS:295-296). The waits come from `INIT_TIMING0`
and `INIT_TIMING1`, zero-extended to 16 bits (IS:186-191).

## The LPDDR2 sequence as granite runs it

The LPDDR2 chain runs when `PHY_TIMING.memtype` is 1. It is a chain of MRW
commands. The scheduler carries the MR address and data in the row field
packed as `{MA[5:0], OP[7:0]}` (IS:175-177), and the DDR2/LPDDR2 formatter
unpacks it from row bits 13:8 and 7:0 into the CA word
(`common-ip/rtl/fub/mc_xddr2_cmd_formatter.sv:264`, `:317-322`).

| Step | State | Command issued | MA / OP | Shadowed | Wait after | Source |
|---|---|---|---|---|---|---|
| 1 | `S_L_RESET` | MRW | MR63, OP `0x00` (reset) | No | `t_init_wait` | IS:290, IS:364-368, IS:167 |
| 2 | `S_L_ZQ` | MRW | MR10, OP `0xFF` (ZQ init calibration) | No | `t_dll_wait` | IS:291, IS:369-373, IS:168 |
| 3 | `S_L_MR1` | MRW | MR1, `LP_MR1_OP.VAL` | MR1 | `t_mrd_wait` | IS:292, IS:374-381 |
| 4 | `S_L_MR2` | MRW | MR2, `LP_MR2_OP.VAL` | MR2 | `t_mrd_wait` | IS:293, IS:382-389 |
| 5 | `S_L_MR3` | MRW | MR3, `LP_MR3_OP.VAL` | MR3 | `t_mrd_wait` | IS:294, IS:390-397 |
| 6 | `S_DONE` | none; `init_done_o` = 1 | - | - | - | IS:294 |

: Table 9.4: The LPDDR2 init sequence

The LPDDR2 chain reuses the DDR2 wait CSRs: `t_init_wait` stands for tINIT4,
`t_dll_wait` for tZQINIT and `t_mrd_wait` for tMRW (IS:287-289). The OP
resets are `0x23` (BL8, nWR3), `0x01` (RL3, WL1) and `0x02` (40 ohm drive)
(RDL:897, RDL:905, RDL:913).

The MA field needs row bit 13. On a `ROW_WIDTH` 13 build, such as the Nexys A7
rig (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv:29`),
`ROW_WIDTH'(...)` drops MA bit 5 (IS:176), so MRW(MR63) would reach the DRAM as
MRW(MR31). The rig fits DDR2 and builds with `HAS_LPDDR2` 0
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv:536`),
so the LPDDR2 chain is not exercised there. An LPDDR2 build needs
`ROW_WIDTH` of 14 or more.

## The mode-register shadow

The sequencer writes the shadow at the same cycle it issues each shadowed
command: `mr_seq_we_o` with index and data (IS:333-335 for MR3, and likewise
for each row of Tables 9.3 and 6.4). MR63 and MR10 are issued but not
shadowed, because the shadow index is 5 bits (IS:169). The OCD-default
MRS is not shadowed, so the shadow ends at the final `MR1.VAL` written by
`S_OCD_EXIT` (IS:413-421).

The decode follows JEDEC: DDR2 BL from MR0[2:0] (`010` = 4, `011` = 8), CL from
MR0[6:4], CWL = CL - 1, AL from MR1[5:3]; LPDDR2 BL from MR1[2:0] with BL16
clipped to 8, RL/WL from the MR2[3:0] enum (MR:106-157). In granite the
decoded outputs go nowhere (Section 9.3.2).

## The DFI init handshake

`dfi_init_start_o` of the sequencer (IP:120) leaves the plane as
`w_init_start` (GC:1035) and enters the DFI plane as `init_start_i`
(GC:1383). The DFI plane's CDC turns it into `dfi_init_start_o` on the PHY
side, and returns `dfi_init_complete_i` as `init_complete_o` to the init
plane (GC:1384, GC:1036).

Both directions are sticky in granite's CDC. In the same-clock form
(`DFI_CDC_EN` 0) the start and complete levels are set once and never cleared
(DC:396-405). In the crossing form a rising edge pushes a token and the far
side sets a sticky latch (DC:20-22, DC:250-310). So once the PHY has reported
init complete, every later pass through `S_DFI_INIT` sees it already high and
moves on at once (IS:258-260, IS:266-271).

## `init_restart`: re-running the sequence

`CTRL.init_force_restart` drives the core's `init_restart_i` directly
(GT:609). The sequencer reacts to a rising edge only (IS:233-239), and the RDL
field is a read-write level that holds whatever was written (RDL:69). Software
must therefore write 1 and then 0 for each restart; a second write of 1 with
no 0 in between does nothing. The shared host does this pair
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/host/pumice_device.py:455-456`).

On the edge, with `RESTART_QUIESCE` 0, the FSM returns to `S_RESET`
(IS:257-262) and replays the whole chain with the current CSR values. This is
the only way to apply a new `MRx.VAL`: a write to `MR0` to `MR3` or
`LP_MR*_OP` has no effect until a restart (IS:110-114).

`init_done_o` is registered and falls one cycle after the FSM leaves `S_DONE` (IS:431-446). Because
`RESTART_QUIESCE` is 0, the scheduler does not close open banks first. It
does stop issuing demand commands: demand may fire only while `init_done_i`
is high (AB:1969-1976). A command already in the scheduler's release FIFO or
the DFI command FIFO when the restart lands still goes out.

## `init_done` and the command-bus hand-off

granite's scheduler plane is built with `HAS_INIT_SEQUENCER` 0 and
`HAS_MODE_REGISTER` 0 (GC:1075-1076). In that mode the scheduler plane's own
`dfi_init_start_o` is 0 (SP:761-774), granite leaves it open, ties its
`dfi_init_complete_i` to 0 and leaves its `init_done_o` open (GC:1153-1155).
The init plane's commands enter through the scheduler's external port
`init_cmd_valid_i`, `init_cmd_op_i`, `init_cmd_bank_i`, `init_cmd_row_i`
(GC:1161-1164), and its `init_done` enters as `init_done_i` (GC:1160).

Inside the pick core the init command is an override. While `init_done_i` is
low, an `init_cmd_valid_i` pulse becomes the override command (AB:1764-1769),
and the fire stage sends an override when `cmd_ready_i` is high and the
override passes its safety check (AB:2076). Demand is enabled only by
`init_done_i` (AB:1976). When the sequencer reaches `S_DONE`, `init_done`
rises and demand, refresh and maintenance arbitration take over the command
bus with no further handshake.

The init command has no grant. The pulse is one cycle long (IS:242-245), so
it is issued only if the fire stage takes it that cycle. See open question 1.

## Interfaces

| Group | Signals | Neighbour | Source |
|---|---|---|---|
| Clock, reset | `mc_clk` = `aclk`, `mc_rst_n` = `aresetn` | core | GC:1019-1020 |
| Memory type | `memtype_i` | top, from `PHY_TIMING.memtype` | GC:1021, GT:476-477 |
| Waits | `t_init_wait_i`, `t_dll_wait_i`, `t_mrd_wait_i`, `t_rp_wait_i`, `t_rfc_wait_i` | top CSRs | GC:1022-1026, GT:597-601 |
| MR values | `mr0_i` to `mr3_i`, `lp_mr1_op_i` to `lp_mr3_op_i` | top CSRs | GC:1027-1033, GT:602-608 |
| Restart | `init_restart_i` | top, `CTRL.init_force_restart` | GC:1034, GT:609 |
| PHY init | `dfi_init_start_o` -> `w_init_start`; `dfi_init_complete_i` <- `w_init_complete` | DFI plane | GC:1035-1036, GC:1383-1384 |
| Init commands | `init_cmd_valid_o`, `_op_o`, `_bank_o`, `_row_o` | scheduler plane external init port | GC:1037-1040, GC:1161-1164 |
| Status | `init_busy_o` (open), `init_done_o`, `init_state_o` -> `w_ev_init_state` | core output; Ocelus plane | GC:1041-1043, GC:1540 |
| MR decode | `cl_o`, `cwl_o`, `bl_o` | core outputs, open at the top | GC:1044-1046, GT:618-620 |

: Table 9.5: Init plane interfaces

`init_state_o` is the raw FSM enum (IS:196-219). It reaches the Ocelus plane
as the `INIT_STATE` and `INIT_DONE` debug events when `HAS_MON` is 1
(GC:1539-1540; chapters 12 and 13). It reaches no CSR: `STATUS.init_step_dbg` is not
driven (Section 9.11).

## CSR fields that drive the plane

| Register | Offset | Field | Bits | Reset | Drives | Source |
|---|---|---|---|---|---|---|
| `CTRL` | 0x000 | `init_force_restart` | 1 | 0 | `init_restart_i` (edge) | RDL:69, GT:609 |
| `STATUS` | 0x004 | `init_done` | 0 | hw | from `init_done_o` | RDL:157, GT:401 |
| `MR0` | 0x020 | `VAL` | 15:0 | `0x0433` | `mr0_i` | RDL:359, GT:602 |
| `MR1` | 0x024 | `VAL` | 15:0 | 0 | `mr1_i` | RDL:368, GT:603 |
| `MR2` | 0x028 | `VAL` | 15:0 | 0 | `mr2_i` | RDL:377, GT:604 |
| `MR3` | 0x02C | `VAL` | 15:0 | 0 | `mr3_i` | RDL:386, GT:605 |
| `INIT_TIMING0` | 0x058 | `t_init_wait` | 15:0 | 512 | `t_init_wait_i` | RDL:487, GT:597 |
| `INIT_TIMING0` | 0x058 | `t_dll_wait` | 31:16 | 256 | `t_dll_wait_i` | RDL:487, GT:598 |
| `INIT_TIMING1` | 0x05C | `t_mrd_wait` | 7:0 | 8 | `t_mrd_wait_i` | RDL:499, GT:599 |
| `INIT_TIMING1` | 0x05C | `t_rp_wait` | 15:8 | 8 | `t_rp_wait_i` | RDL:499, GT:600 |
| `INIT_TIMING1` | 0x05C | `t_rfc_wait` | 23:16 | 16 | `t_rfc_wait_i` | RDL:499, GT:601 |
| `PHY_TIMING` | 0x064 | `memtype` | 16 | 0 (DDR2) | `memtype_i` | RDL:334, GT:476-477 |
| `LP_MR1_OP` | 0x180 | `VAL` | 7:0 | `0x23` | `lp_mr1_op_i` | RDL:897, GT:606 |
| `LP_MR2_OP` | 0x184 | `VAL` | 7:0 | `0x01` | `lp_mr2_op_i` | RDL:905, GT:607 |
| `LP_MR3_OP` | 0x188 | `VAL` | 7:0 | `0x02` | `lp_mr3_op_i` | RDL:913, GT:608 |

: Table 9.6: CSR fields of the init plane

Four init-related RDL fields are not wired in `granite_top_geared`:
`CTRL.init_start` (RDL:64), `CTRL.soft_reset` (RDL:104), `STATUS.init_error`
(RDL:120) and `STATUS.init_step_dbg` (RDL:145). The top assigns `hwif_in` to
all zeros and sets only `STATUS.init_done` of the `STATUS` fields (GT:400-401),
so `init_error` and `init_step_dbg` read 0. A write to `init_start` or
`soft_reset` does nothing. Init always starts at reset.

## Stale comments and open questions

Stale or contradicting comments (the RTL wins):

- IS:23-30 says the scheduler "stays in S_IDLE" during init and that the
  formatter "is always cmd_ready", so no grant is needed. In granite the init
  command is an override in `mc_cmd_arb_bank` that fires only when
  `cmd_ready_i` is high and the override is safe (AB:1764-1769, AB:2076).
- IS:398 says "LPDDR2 jumps to DONE after S_MR0_DLL". LPDDR2 never enters
  `S_MR0_DLL`; it runs the `S_L_*` chain (IS:290-294).
- IS:125 says the MR-shadow port is "mux'd with CSR by
  command_scheduler_macro". It goes only to `mc_xddr2_mode_register`
  (IP:144-146).
- IS:12 lists step 3 as "EMR2=0, EMR3=0, EMR/MR1=0". The values are the
  CSR values `MR2.VAL`, `MR3.VAL`, `MR1.VAL`; 0 is only their reset value
  (IS:332-350).
- MR:15 says `bl_o` can be 16 for LPDDR2. The decode clips BL16 to 8
  (MR:116-120), as MR:22-23 itself says.

Open questions:

1. The init command has no handshake. If `cmd_ready_i` is low or the
   override fails its safety check in the one cycle `init_cmd_valid_o` is
   high, the command is not issued and the sequencer still moves on
   (IS:242-245, AB:2076). During power-up nothing else competes, so this
   should not happen. On a restart, a full release FIFO could make
   `cmd_ready_i` low. Is a lost MRS on restart possible?
2. `CTRL.init_start`, `CTRL.soft_reset`, `STATUS.init_error` and
   `STATUS.init_step_dbg` exist in the RDL but do nothing in granite. Should
   they be wired, or removed from the RDL?
