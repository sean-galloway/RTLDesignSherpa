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
([common MAS, the init plane](../../shared_mas/ch_init_plane/01_init_plane.md)).

## Block diagram

### Figure 10.1: The granite init plane: the DDR2 / LPDDR2 init sequencer and the mode-register shadow, with the edge it presents to the DFI plane, the scheduler and the core status

![The granite init plane: the DDR2 / LPDDR2 init sequencer and the mode-register shadow, with the edge it presents to the DFI plane, the scheduler and the core status](../assets/graphviz/61_granite_init_plane.png)

**Source:** [61_granite_init_plane.dot](../assets/graphviz/61_granite_init_plane.dot)

The plane is the same in the board SKU (Nexys A7, `granite_char_top`) and at
the core defaults; only `ROW_WIDTH` differs (13 on the board, 14 by default).
Inputs are at the top: the restart request and the static CSR values (the
five waits, the mode-register values and the memory type). The init sequencer
`u_init` sits in the centre and is the only block with state that matters. It
has three exits to the plane edge at the bottom. On the left, the PHY init
handshake to and from the DFI plane. In the centre, heavy, the init command
(PREA, MRS or MRW, REF) to the scheduler plane's external init port. On the
right, the status (`init_done`, `init_state`) to the core and the Ocelus
plane.

The init command is a combinational decode of the sequencer state, one cycle
per command, with no ready back from the scheduler (open item 1). The
status and `dfi_init_start` are registered. The mode-register shadow
`u_mode_reg` is dashed: it is built, but nothing in granite reads its decode,
so synthesis removes it.

## About the citations

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`. Every file is read at commit ae51a748f
with the fixes of 2026-12-27, the scheduler settings file of 2026-12-28 and
the scheduler convergence of 2026-12-28 (memory-controllers MC-063) applied, and every line number is a line of that
tree. Paths that start `projects/`
are repository-root paths.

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
mode-register sets, refreshes), not just shadow writes (IS:23-30).

granite builds the scheduler plane in external-init mode: the scheduler's own
init sequencer and mode register are not built (`HAS_INIT_SEQUENCER` 0 and
`HAS_MODE_REGISTER` 0, GC:774-775). The init plane is therefore the only
source of init commands and of `init_done`. `init_done_o` from the plane is
the core's `init_done_o` (GC:752), and the scheduler, the training plane and the
Ocelus plane all take it from there (GC:920, GC:1039, GC:1303).

The plane runs entirely in the controller clock: `mc_clk` is the core's `aclk`
(GC:729-730).

## Instance and parameters

The instance is `granite_core.u_init_plane` (GC:724-757). The module file is
IP.

| Parameter | Value in granite | Source |
|---|---|---|
| `NUM_RANKS` | `NUM_RANKS` (1 by default) | GC:725, GC:35 |
| `NUM_BANKS` | `NUM_BANKS` (8) | GC:726, GC:36 |
| `ROW_WIDTH` | `ROW_WIDTH` (14 core default; 13 on the Nexys A7 board) | GC:727, GC:37; `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv:29` |
| `RESTART_QUIESCE` | not passed, default 0 | IP:41 |
| `BKW` | derived, `$clog2(NUM_BANKS)` = 3 | IP:42 |

: Table 10.1: Parameters of `u_init_plane`

`RESTART_QUIESCE` 0 means a restart goes straight back to the start of the
sequence; it does not first wait for the banks to close (IS:63-72, IS:257-263).
The two quiesce ports, `quiesce_done_i` and `restart_quiesce_en_i`, are not
connected by granite and take their default of 1 (IP:72-73; GC:728-757).

## Hierarchy

| Instance path | Module | File | Built in granite |
|---|---|---|---|
| `u_init_plane` | `mc_init_plane` | IP | Yes, always (GC:724) |
| `u_init_plane.u_init` | `mc_xddr2_init_sequencer` | IS | Yes, always (IP:98-135) |
| `u_init_plane.u_mode_reg` | `mc_xddr2_mode_register` | MR | Yes, but its outputs are unconnected at the top, so synthesis prunes it (IP:137-158; GT:637-639) |

: Table 10.2: Every instance in granite's init plane

Neither child has sub-instances. Both are leaf modules.

### `u_init_plane.u_init`, the init sequencer

#### Figure 10.2: Inside the init sequencer (mc_xddr2_init_sequencer): one state register, one wait counter, and a per-state decode that produces the init commands and the shadow writes

![Inside the init sequencer (mc_xddr2_init_sequencer): one state register, one wait counter, and a per-state decode that produces the init commands and the shadow writes](../assets/graphviz/62_granite_init_sequencer.png)

**Source:** [62_granite_init_sequencer.dot](../assets/graphviz/62_granite_init_sequencer.dot)

Inputs are across the top. The restart level goes through an edge detector
(`r_restart_d`, IS:234-239) and its pulse sends the state register back to
`S_RESET`. The wait CSRs load the 16-bit wait counter `r_wait`; each command
state loads it and names the state to resume in `r_next`, and `S_WAIT` counts
it to 0 (IS:274-296). The state register `r_state` is in the centre.

Below the state register the outputs split by timing class, and the plane
edge at the bottom says which is which. On the left, the status registers:
`dfi_init_start`, `init_done`, `init_busy` and `init_state` are flops
(IS:431-446). On the right, the command and shadow decode: `init_cmd_valid`,
op, bank and row, and the shadow write `mr_seq_we`, index and data, are an
`always_comb` on `r_state` (IS:308-426), so they are valid in the command
state's own cycle and are not registered in this module.

#### Figure 10.3: State chart of the init sequencer, DDR2 chain and LPDDR2 chain

The chart is drawn from the next-state case of `mc_xddr2_init_sequencer` (IS:196-219, IS:246-302); every arrow that names a wait passes through `S_WAIT`.

```mermaid
stateDiagram-v2
    direction TB
    [*] --> S_RESET : reset
    S_RESET --> S_DFI_INIT
    S_DFI_INIT --> S_PREA1 : PHY complete, wait t_init, DDR2
    S_DFI_INIT --> S_L_RESET : PHY complete, wait t_init, LPDDR2
    state "DDR2 chain" as DDR2 {
        S_PREA1 --> S_EMR2 : PREA, wait t_rp
        S_EMR2 --> S_EMR3 : MRS MR2, wait t_mrd
        S_EMR3 --> S_EMR1 : MRS MR3, wait t_mrd
        S_EMR1 --> S_MR0_DLL : MRS MR1, wait t_mrd
        S_MR0_DLL --> S_PREA2 : MRS MR0 + DLL reset, wait t_dll
        S_PREA2 --> S_REF1 : PREA, wait t_rp
        S_REF1 --> S_REF2 : REF, wait t_rfc
        S_REF2 --> S_MR0 : REF, wait t_rfc
        S_MR0 --> S_OCD_DEF : MRS MR0, wait t_mrd
        S_OCD_DEF --> S_OCD_EXIT : MRS MR1 + OCD default, wait t_mrd
    }
    state "LPDDR2 chain" as LP {
        S_L_RESET --> S_L_ZQ : MRW MR63, wait t_init
        S_L_ZQ --> S_L_MR1 : MRW MR10, wait t_dll
        S_L_MR1 --> S_L_MR2 : MRW MR1, wait t_mrd
        S_L_MR2 --> S_L_MR3 : MRW MR2, wait t_mrd
    }
    S_OCD_EXIT --> S_DONE : MRS MR1, wait t_mrd
    S_L_MR3 --> S_DONE : MRW MR3, wait t_mrd
    S_DONE --> S_RESET : restart edge (from any state)
    S_QUIESCE --> S_RESET : quiesce done
    note right of S_QUIESCE
        Not reachable in granite:
        RESTART_QUIESCE is 0
    end note
    note right of S_DFI_INIT
        Every "wait" on an arrow is a pass
        through S_WAIT: r_wait loaded with the
        named CSR, r_next with the target
    end note
```

The enum has 21 states (IS:196-219). The chart shows 20 of them as boxes; the
21st, `S_WAIT`, is the "wait" on each arrow: a command state always moves to
`S_WAIT` with `r_wait` loaded from the named CSR and `r_next` set to the
arrow's target, and `S_WAIT` moves to `r_next` when the count reaches 0
(IS:274-296). The label on an arrow is the command issued in the state the
arrow leaves, then the wait. The restart edge is drawn from `S_DONE` only; it
acts from every state (IS:257-263). `S_QUIESCE` is entered only when
`RESTART_QUIESCE` is 1 (IS:251-256), which granite does not set, so it has
no entry arrow here.

This is the FSM that walks the DDR2 or LPDDR2 sequence. Each command state
lasts one cycle and drives a one-cycle `init_cmd_valid_o` pulse. The FSM then
waits in `S_WAIT` for the CSR-programmed delay (IS:242-245, IS:274-296). The memory type is
read live from `memtype_i`, so one build carries both chains; granite's top
decodes it from `PHY_TIMING.memtype` (GT:484-485). The sequencer gets
`ROW_WIDTH`, `NUM_BANKS` and `RESTART_QUIESCE` from the plane (IP:98-102).
Its ZQCL request port is tied off: the ZQCL request output is open and the
grant is tied 0 (IP:130-131).

### `u_init_plane.u_mode_reg`, the mode-register shadow

#### Figure 10.4: The mode-register shadow (mc_xddr2_mode_register): a 17 x 16-bit shadow array, a JEDEC decode and output registers, none of which granite reads

![The mode-register shadow (mc_xddr2_mode_register): a 17 x 16-bit shadow array, a JEDEC decode and output registers, none of which granite reads](../assets/graphviz/63_granite_mode_register.png)

**Source:** [63_granite_mode_register.dot](../assets/graphviz/63_granite_mode_register.dot)

The shadow write from the sequencer enters at the top left, combinational
from the sequencer state, and lands in the shadow array `r_mr_shadow`. The
JEDEC decode below it reads MR0, MR1 and MR2 of rank 0 and uses `memtype_i`
(top right) to pick the DDR2 or the LPDDR2 field layout. The decoded values
are registered once and leave at the bottom. The plane edge names where each
output ends: `cl_o`, `cwl_o` and `bl_o` are open at `granite_top_geared`, and
the rest are open inside `mc_init_plane`.

This block keeps a shadow of each mode register, written by the sequencer as
it issues each MRS or MRW (`mr_seq_we`, IP:143-145). From the shadow it decodes
CL, CWL, BL, AL, drive strength and ODT (MR:106-161). The decode is
registered, and `bl_o` resets to 4 (MR:166-182). Its hot-update request
channel `mr_req_o` is tied to 0 inside the module (MR:187-199) and left open
by the plane (IP:147-151). `mr_rank_i` is tied to 0 (IP:146).

In granite the `cl_o`, `cwl_o` and `bl_o` outputs leave the core (GC:754-756)
and are left unconnected by `granite_top_geared` (GT:637-639). Nothing in
granite reads the decode. The burst length the DFI plane uses comes from the
CSR `DFI_PHASE.bl` (GT:636) instead.

## The DDR2 sequence as granite runs it

After reset the FSM moves from `S_RESET` to `S_DFI_INIT`. It holds
`dfi_init_start_o` high in every state except `S_RESET` (IS:431-446) and waits
for `dfi_init_complete_i` (IS:266-271). It then waits out `t_init_wait` and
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
| 12 | `S_DONE` | none; `init_done_o` = 1 | - | - | - | IS:286, IS:297, IS:443 |

: Table 10.3: The DDR2 init sequence

The mode-register values are the CSR values, truncated to `ROW_WIDTH` when
they go on the row field (IS:331, IS:340). With the RDL reset values the
sequence loads `MR0` = `0x0433` (BL8, CL3, tWR3; the DLL-reset load is
`0x0533`) and `MR1`, `MR2` and `MR3` = 0 (RDL:337, RDL:346, RDL:355, RDL:364).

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
| 6 | `S_DONE` | none; `init_done_o` = 1 | - | - | - | IS:294, IS:297, IS:443 |

: Table 10.4: The LPDDR2 init sequence

The LPDDR2 chain reuses the DDR2 wait CSRs: `t_init_wait` stands for tINIT4,
`t_dll_wait` for tZQINIT and `t_mrd_wait` for tMRW (IS:287-289). The OP
resets are `0x23` (BL8, nWR3), `0x01` (RL3, WL1) and `0x02` (40 ohm drive)
(RDL:738, RDL:746, RDL:754).

The MA field needs row bit 13. On a `ROW_WIDTH` 13 build, such as the Nexys A7
rig (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv:29`),
`ROW_WIDTH'(...)` drops MA bit 5 (IS:176), so MRW(MR63) would reach the DRAM as
MRW(MR31). The rig fits DDR2 and builds with `HAS_LPDDR2` 0
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv:536`),
so the LPDDR2 chain is not run there. An LPDDR2 build needs `ROW_WIDTH` of 14
or more.

The LPDDR2 chain is simulated only. Board work on it waits for an LPDDR2
board.

## The mode-register shadow

The sequencer writes the shadow at the same cycle it issues each shadowed
command: `mr_seq_we_o` with index and data (IS:332-334 for MR3, and likewise
for each row of Tables 10.3 and 10.4). MR63 and MR10 are issued but not
shadowed: their two states do not raise `mr_seq_we_o` (IS:364-373). The
OCD-default MRS is not shadowed either, so the shadow ends at the final
`MR1.VAL` written by `S_OCD_EXIT` (IS:407-423).

The decode follows JEDEC: DDR2 BL from MR0[2:0] (`010` = 4, `011` = 8), CL from
MR0[6:4], CWL = CL - 1, AL from MR1[5:3]; LPDDR2 BL from MR1[2:0] with BL16
clipped to 8, RL/WL from the MR2[3:0] enum (MR:106-157). In granite the
decoded outputs go nowhere (Section 10.5.2).

## The DFI init handshake

`dfi_init_start_o` of the sequencer (IP:121) leaves the plane as
`w_init_start` (GC:745) and enters the DFI plane as `init_start_i`
(GC:1144). The DFI plane's CDC turns it into `dfi_init_start_o` on the PHY
side, and returns `dfi_init_complete_i` as `init_complete_o` to the init
plane (GC:1145, GC:746).

Both directions are sticky in granite's CDC. In the same-clock form
(`DFI_CDC_EN` 0) the start and complete levels are set once and never cleared
(DC:396-405). In the crossing form a rising edge pushes a token and the far
side sets a sticky latch (DC:20-22, DC:250-310). So once the PHY has reported
init complete, every later pass through `S_DFI_INIT` sees it already high and
starts the `t_init_wait` count at once (IS:258-260, IS:266-271).

## `init_restart`: re-running the sequence

`CTRL.init_force_restart` drives the core's `init_restart_i` directly
(GT:626). The sequencer reacts to a rising edge only (IS:233-239), and the RDL
field is a read-write level that holds whatever was written (RDL:68-71). Software
must therefore write 1 and then 0 for each restart; a second write of 1 with
no 0 in between does nothing. The shared host does this pair
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/host/pumice_device.py:455-456`).

On the edge, with `RESTART_QUIESCE` 0, the FSM returns to `S_RESET`
(IS:257-263) and replays the whole chain with the current CSR values. This is
the only way to apply a new `MRx.VAL`: a write to `MR0` to `MR3` or
`LP_MR*_OP` has no effect until a restart (IS:110-114).

`init_done_o` is registered and falls one cycle after the FSM leaves `S_DONE`
(IS:443). Because `RESTART_QUIESCE` is 0, the scheduler does not close open
banks first. It
does stop issuing demand commands: demand may fire only while `init_done_i`
is high (AB:1969-1976). A command already in the scheduler's release FIFO or
the DFI command FIFO when the restart lands still goes out.

## `init_done` and the command-bus hand-off

granite's scheduler plane is built with `HAS_INIT_SEQUENCER` 0 and
`HAS_MODE_REGISTER` 0 (GC:774-775). In that mode the scheduler plane's own
`dfi_init_start_o` is 0 (SP:776-777), granite leaves it open, ties its
`dfi_init_complete_i` to 0 and leaves its `init_done_o` open (GC:913-915).
The init plane's commands enter through the scheduler's external port
`init_cmd_valid_i`, `init_cmd_op_i`, `init_cmd_bank_i`, `init_cmd_row_i`
(GC:921-924), and its `init_done` enters as `init_done_i` (GC:920).

Inside the pick core the init command is an override. While `init_done_i` is
low, an `init_cmd_valid_i` pulse becomes the override command (AB:1764-1769),
and the fire stage sends an override when `cmd_ready_i` is high and the
override passes its safety check (AB:2076). For an init command the safety
check is always true: it gates only a single-bank precharge, which the
sequencer never sends (AB:2048-2049). Demand is enabled only by `init_done_i`
(AB:1976). When the sequencer reaches `S_DONE`, `init_done`
rises and demand, refresh and maintenance arbitration take over the command
bus with no further handshake.

The init command has no grant. The pulse is one cycle long (IS:242-245), so
it is issued only if `cmd_ready_i` is high in that cycle. See open item 1.

## Interfaces

| Group | Signals | Neighbour | Source |
|---|---|---|---|
| Clock, reset | `mc_clk` = `aclk`, `mc_rst_n` = `aresetn` | core | GC:729-730 |
| Memory type | `memtype_i` | top, from `PHY_TIMING.memtype` | GC:731, GT:484-485 |
| Waits | `t_init_wait_i`, `t_dll_wait_i`, `t_mrd_wait_i`, `t_rp_wait_i`, `t_rfc_wait_i` | top CSRs | GC:732-736, GT:614-618 |
| MR values | `mr0_i` to `mr3_i`, `lp_mr1_op_i` to `lp_mr3_op_i` | top CSRs | GC:737-743, GT:619-625 |
| Restart | `init_restart_i` | top, `CTRL.init_force_restart` | GC:744, GT:626 |
| PHY init | `dfi_init_start_o` -> `w_init_start`; `dfi_init_complete_i` <- `w_init_complete` | DFI plane | GC:745-746, GC:1144-1145 |
| Init commands | `init_cmd_valid_o`, `_op_o`, `_bank_o`, `_row_o` | scheduler plane external init port | GC:747-750, GC:921-924 |
| Status | `init_busy_o` (open), `init_done_o`, `init_state_o` -> `w_ev_init_state` | core output; Ocelus plane | GC:751-753, GC:1304 |
| MR decode | `cl_o`, `cwl_o`, `bl_o` | core outputs, open at the top | GC:754-756, GT:637-639 |

: Table 10.5: Init plane interfaces

`init_state_o` is the raw FSM enum (IS:196-219). It reaches the Ocelus plane
as the `INIT_STATE` and `INIT_DONE` debug events when `HAS_MON` is 1
(GC:1303-1304; chapter 14). It reaches no CSR: `STATUS.init_step_dbg` is not
driven (Section 10.13).

## CSR fields that drive the plane

| Register | Offset | Field | Bits | Reset | Drives | Source |
|---|---|---|---|---|---|---|
| `CTRL` | 0x000 | `init_force_restart` | 1 | 0 | `init_restart_i` (edge) | RDL:68-71, GT:626 |
| `STATUS` | 0x004 | `init_done` | 0 | hw | from `init_done_o` | RDL:114-117, GT:404 |
| `MR0` | 0x020 | `VAL` | 15:0 | `0x0433` | `mr0_i` | RDL:337, GT:619 |
| `MR1` | 0x024 | `VAL` | 15:0 | 0 | `mr1_i` | RDL:346, GT:620 |
| `MR2` | 0x028 | `VAL` | 15:0 | 0 | `mr2_i` | RDL:355, GT:621 |
| `MR3` | 0x02C | `VAL` | 15:0 | 0 | `mr3_i` | RDL:364, GT:622 |
| `INIT_TIMING0` | 0x058 | `t_init_wait` | 15:0 | 512 | `t_init_wait_i` | RDL:465, GT:614 |
| `INIT_TIMING0` | 0x058 | `t_dll_wait` | 31:16 | 256 | `t_dll_wait_i` | RDL:466, GT:615 |
| `INIT_TIMING1` | 0x05C | `t_mrd_wait` | 7:0 | 8 | `t_mrd_wait_i` | RDL:475, GT:616 |
| `INIT_TIMING1` | 0x05C | `t_rp_wait` | 15:8 | 8 | `t_rp_wait_i` | RDL:476, GT:617 |
| `INIT_TIMING1` | 0x05C | `t_rfc_wait` | 23:16 | 16 | `t_rfc_wait_i` | RDL:477, GT:618 |
| `PHY_TIMING` | 0x064 | `memtype` | 16 | 0 (DDR2) | `memtype_i` | RDL:315, GT:484-485 |
| `LP_MR1_OP` | 0x180 | `VAL` | 7:0 | `0x23` | `lp_mr1_op_i` | RDL:738, GT:623 |
| `LP_MR2_OP` | 0x184 | `VAL` | 7:0 | `0x01` | `lp_mr2_op_i` | RDL:746, GT:624 |
| `LP_MR3_OP` | 0x188 | `VAL` | 7:0 | `0x02` | `lp_mr3_op_i` | RDL:754, GT:625 |

: Table 10.6: CSR fields of the init plane

Four init-related RDL fields are not wired in `granite_top_geared`:
`CTRL.init_start` (RDL:66), `CTRL.soft_reset` (RDL:106), `STATUS.init_error`
(RDL:122) and `STATUS.init_step_dbg` (RDL:147). The top assigns `hwif_in` to
all zeros and sets only `STATUS.init_done` of the `STATUS` fields (GT:402-404),
so `init_error` and `init_step_dbg` read 0. A write to `init_start` or
`soft_reset` does nothing. Init always starts at reset.

## Open questions and stale comments

Stale or contradicting comments (the RTL wins):

- IS:23-30 says the scheduler "stays in S_IDLE" during init and that the
  formatter "is always cmd_ready", so no grant is needed. In granite the init
  command is an override in `mc_cmd_arb_bank` that fires only when
  `cmd_ready_i` is high and the override is safe (AB:1764-1769, AB:2076).
- IS:398 says "LPDDR2 jumps to DONE after S_MR0_DLL". LPDDR2 never enters
  `S_MR0_DLL`; it runs the `S_L_*` chain (IS:290-294).
- IS:305-306 says of the init command pulse that "the scheduler registers
  it". Nothing registers it: the pulse is combinational from `r_state`
  (IS:308-426), lasts one cycle, and `mc_cmd_arb_bank` either issues it in
  that cycle or does not (AB:2076). See open item 1.
- IS:125 says the MR-shadow port is "mux'd with CSR by
  command_scheduler_macro". It goes only to `mc_xddr2_mode_register`
  (IP:143-145).
- IS:169 says MR10 and MR63 "exceed the 5-bit shadow index". MR63 does; MR10
  fits the index and the 17-entry shadow. Neither is shadowed because its
  state does not raise `mr_seq_we_o` (IS:364-373).
- IS:12 lists step 3 as "EMR2=0, EMR3=0, EMR/MR1=0". The values are the
  CSR values `MR2.VAL`, `MR3.VAL`, `MR1.VAL`; 0 is only their reset value
  (IS:331, IS:340, IS:349).
- MR:15 says `bl_o` can be 16 for LPDDR2. The decode clips BL16 to 8
  (MR:116-120), as MR:22-23 itself says.

Open items:

1. The init command has no handshake. If `cmd_ready_i` is low in the one
   cycle `init_cmd_valid_o` is high, the command is not issued and the
   sequencer still moves on (IS:242-245, AB:2076). At power-up nothing else
   uses the command path. On a restart the first init command comes only
   after the `t_init_wait` count (512 cycles at the CSR reset value,
   IS:266-271), and demand has stopped by then (AB:1976). Consequence if
   `cmd_ready_i` were ever low in a command cycle: that PREA, MRS or REF is
   dropped silently and the DRAM is left with a partial init.
2. `CTRL.init_start`, `CTRL.soft_reset`, `STATUS.init_error` and
   `STATUS.init_step_dbg` exist in the RDL (RDL:66, RDL:106, RDL:122,
   RDL:147) and are not wired in `granite_top_geared` (GT:402-404).
   Consequence: software that writes `init_start` or `soft_reset`, or polls
   `init_error` or `init_step_dbg`, gets no effect and a constant 0.
3. Nothing reads the mode-register shadow. `u_mode_reg` is built
   (IP:137-158), its `cl_o`, `cwl_o` and `bl_o` leave the core (GC:754-756)
   and are open at the top (GT:637-639), and its other outputs are open
   inside the plane. Consequence: none in the netlist, since synthesis
   removes it; the three core ports carry no information.
4. The LPDDR2 MRW row is `(MA << 8) | OP`, 14 bits, truncated to
   `ROW_WIDTH` (IS:175-177). With `ROW_WIDTH` 13, the board value
   (`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv:29`),
   bit 5 of MA is lost, so MR63 (reset) would be sent as MR31. Nothing checks
   `ROW_WIDTH >= 14` at elaboration for an LPDDR2 build. Consequence: an
   LPDDR2 build at `ROW_WIDTH` 13 would skip the device reset without any
   error. The board is DDR2 and never runs the `S_L_*` chain, and the core
   default is 14.
