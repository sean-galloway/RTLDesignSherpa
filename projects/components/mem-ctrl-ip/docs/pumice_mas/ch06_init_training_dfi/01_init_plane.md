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
`pumice_core` instantiates. It brings the DRAM up after reset and on a
software restart. It lists what pumice gives the plane, every child the
plane builds, the init sequences as pumice runs them, the quiescing restart
that pumice can build and does not ship, and the CSR fields that drive it.
How the shared plane works inside is in the common MAS
([common MAS chapter 10, the init plane](../../../common-ip/docs/common_mas/ch10_init_plane/01_mc_init_plane.md)).

## Block diagram

### Figure 11.1: The pumice init plane: the DDR2 / LPDDR2 init sequencer and the mode-register shadow, with the edge it presents to the DFI plane, the scheduler and the core status

![The pumice init plane: the DDR2 / LPDDR2 init sequencer and the mode-register shadow, with the edge it presents to the DFI plane, the scheduler and the core status](../assets/graphviz/61_pumice_init_plane.png)

**Source:** [61_pumice_init_plane.dot](../assets/graphviz/61_pumice_init_plane.dot)

The figure draws the board build (Nexys A7, `ddr2_char_top`): `ROW_WIDTH` 13
and `RESTART_QUIESCE` 0. At the core defaults only `ROW_WIDTH` differs (14).
Inputs are at the top: the restart request, the static CSR values (the five
waits, the mode-register values and the memory type) and, dashed at the top
right, the quiesce condition that `pumice_core` forms for a quiescing restart.
That block is built only with `RESTART_QUIESCE` 1, which no board build sets.
The init sequencer `u_init` sits in the centre and is the only block with
state that matters. It has three exits to the plane edge at the bottom. On the
left, the PHY init handshake to and from the DFI plane. In the centre, heavy,
the init command (PREA, MRS or MRW, REF) to the scheduler plane's external
init port. On the right, the status (`init_done`, `init_state`) to the core
and the Ocelus plane.

The init command is a combinational decode of the sequencer state, one cycle
per command, with no ready back from the scheduler (open question 1). The
status and `dfi_init_start` are registered. The mode-register shadow
`u_mode_reg` is drawn solid because it is built; its lane to the edge is
dashed and ends at "mode decode (open)" because nothing in pumice reads its
decode.

## About the citations

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`, read in the documented tree: commit
ae51a748f with the fixes of 2026-12-27 applied
([Document information](../ch00_front_matter/00_document_info.md)).
Line numbers of `mc_cmd_arb_bank.sv` are those of the committed file; the fixes do not touch it.
Paths that start `projects/` are repository-root paths.

Short path names used in this chapter:

- PC = `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv`
- PT = `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top.sv`
- PG = `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top_geared.sv`
- RDL = `research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl`
- IP = `common-ip/rtl/macro/mc_init_plane.sv`
- IS = `common-ip/rtl/fub/mc_xddr2_init_sequencer.sv`
- MR = `common-ip/rtl/fub/mc_xddr2_mode_register.sv`
- SP = `common-ip/rtl/macro/mc_scheduler_plane.sv`
- AB = `common-ip/rtl/fub/mc_cmd_arb_bank.sv`
- DC = `common-ip/rtl/fub/mc_dfi_cdc.sv`
- DT = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/ddr2_char_top.sv`
- DH = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/ddr2_char_harness.sv`
- DM = `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/rtl/ddr2_char_macro.sv`

The board builds `pumice_top_geared` (DM:545), which instantiates `pumice_top`
(PG:396), which instantiates `pumice_core` (PT:435). The CSR block and its
wiring to the core are in `pumice_top`.

## Purpose in pumice

The init plane runs the JEDEC power-up sequence for DDR2, or the MRW chain
for LPDDR2, once after reset and again whenever software raises
`CTRL.init_force_restart`. It issues real commands to the DRAM (precharge-all,
mode-register sets, refreshes), not just shadow writes (IS:22-29).

pumice builds the scheduler plane in external-init mode: the scheduler's own
init sequencer and mode register are not built (`HAS_INIT_SEQUENCER` 0 and
`HAS_MODE_REGISTER` 0, PC:1140-1141). The init plane is therefore the only
source of init commands and of `init_done`. `init_done_o` from the plane is
the core's `init_done_o` (PC:1116), and the scheduler, the training plane and
the Ocelus plane all take it from there (PC:1250, PC:1395, PC:1626).

The plane runs entirely in the controller clock: `mc_clk` is the core's `aclk`
(PC:1091-1092).

## Instance and parameters

The instance is `pumice_core.u_init_plane` (PC:1085-1121). The module file is
IP.

| Parameter | Value in pumice | Board value | Core default | Source |
|---|---|---|---|---|
| `NUM_RANKS` | `NUM_RANKS` | 1 | 1 | PC:1086, PC:48; DM:100, DM:567 |
| `NUM_BANKS` | `NUM_BANKS` | 8 | 8 | PC:1087, PC:49; DM:101, DM:568 |
| `ROW_WIDTH` | `ROW_WIDTH` | 13 | 14 | PC:1088, PC:50; DT:37, DT:361, DH:764, DM:569, PG:429, PT:440 |
| `RESTART_QUIESCE` | `RESTART_QUIESCE` | 0 | 0 | PC:1089, PC:312; PT:57, PT:464; PG:77, PG:405; not passed at DM:545-583 |
| `BKW` | derived, `$clog2(NUM_BANKS)` | 3 | 3 | IP:42 |

: Table 11.1: Parameters of `u_init_plane`

pumice passes `RESTART_QUIESCE` to the plane and connects the two quiesce
ports, `quiesce_done_i` to the core's `w_quiesce_done` and
`restart_quiesce_en_i` to `CTRL.restart_quiesce_en` (PC:1107-1108, PT:578).
granite does neither. The value, though, is 0 in every build that ships: the
core, `pumice_top` and `pumice_top_geared` all default it to 0, and the board
macro does not pass it (DM:545-583). The one build that sets it to 1 is the
DV test
`research-ip/pumice-ddr2-lpddr2/dv/tests/top/test_pumice_restart_quiesce.py`
(line 185).

With `RESTART_QUIESCE` 0 a restart goes straight back to the start of the
sequence; it does not first wait for the banks to close (IS:63-72,
IS:257-263). The sequencer does not read either quiesce port (IS:231,
IS:448), and the core ties `w_quiesce_done` to 1 (PC:1079-1083).

## Hierarchy

| Instance path | Module | File | Built in pumice |
|---|---|---|---|
| `u_init_plane` | `mc_init_plane` | IP | Yes, always (PC:1085) |
| `u_init_plane.u_init` | `mc_xddr2_init_sequencer` | IS | Yes, always (IP:98-135) |
| `u_init_plane.u_mode_reg` | `mc_xddr2_mode_register` | MR | Yes, but its outputs are unconnected at the top, so nothing reads it (IP:137-158; PT:591-593) |

: Table 11.2: Every instance in pumice's init plane

Neither child has sub-instances. Both are leaf modules.

### `u_init_plane.u_init`, the init sequencer

#### Figure 11.2: Inside the init sequencer (mc_xddr2_init_sequencer): one state register, one wait counter, and a per-state decode that produces the init commands and the shadow writes

![Inside the init sequencer (mc_xddr2_init_sequencer): one state register, one wait counter, and a per-state decode that produces the init commands and the shadow writes](../assets/graphviz/62_pumice_init_sequencer.png)

**Source:** [62_pumice_init_sequencer.dot](../assets/graphviz/62_pumice_init_sequencer.dot)

Inputs are across the top. The restart level goes through an edge detector
(`r_restart_d`, IS:234-239) and its pulse sends the state register back to
`S_RESET`. The dashed input beside it is the pair of quiesce ports. They go
to the state register, where they select the quiescing branch of a restart
(IS:251-256, IS:298); the board build does not build that branch and does not
read the ports. The wait CSRs load the 16-bit wait
counter `r_wait`; each command state loads it and names the state to resume
in `r_next`, and `S_WAIT` counts it to 0 (IS:274-296). The state register
`r_state` is in the centre.

Below the state register the outputs split by timing class, and the plane
edge at the bottom says which is which. On the left, the status registers:
`dfi_init_start`, `init_done`, `init_busy` and `init_state` are flops
(IS:431-446). On the right, the command and shadow decode: `init_cmd_valid`,
op, bank and row, and the shadow write `mr_seq_we`, index and data, are an
`always_comb` on `r_state` (IS:308-424), so they are valid in the command
state's own cycle and are not registered in this module.

#### Figure 11.3: State chart of the init sequencer, DDR2 chain and LPDDR2 chain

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
        Not reachable on the board:
        RESTART_QUIESCE is 0. With 1 and
        CTRL.restart_quiesce_en set, the
        restart edge waits 9 cycles and
        enters S_QUIESCE instead of S_RESET
    end note
    note right of S_DFI_INIT
        Every "wait" on an arrow is a pass
        through S_WAIT: r_wait loaded with the
        named CSR, r_next with the target
    end note
```

The chart is drawn from the next-state case of `mc_xddr2_init_sequencer` (IS:196-219, IS:246-301); every arrow that names a wait passes through `S_WAIT`.

The enum has 21 states (IS:196-219). The chart shows 20 of them as boxes; the
21st, `S_WAIT`, is the "wait" on each arrow: a command state always moves to
`S_WAIT` with `r_wait` loaded from the named CSR and `r_next` set to the
arrow's target, and `S_WAIT` moves to `r_next` when the count reaches 0
(IS:274-296). The label on an arrow is the command issued in the state the
arrow leaves, then the wait. The restart edge is drawn from `S_DONE` only; it
acts from every state (IS:251-263). `S_QUIESCE` is entered only when
`RESTART_QUIESCE` is 1 and `restart_quiesce_en_i` is high (IS:231,
IS:251-256), so in the board build it has no entry arrow.

This is the FSM that walks the DDR2 or LPDDR2 sequence. Each command state
lasts one cycle and drives a one-cycle `init_cmd_valid_o` pulse. The FSM then
waits in `S_WAIT` for the CSR-programmed delay (IS:242-296). The memory type is
read live from `memtype_i`, so one build carries both chains; `pumice_top`
decodes it from `PHY_TIMING.memtype` (PT:372-373, PT:489). The sequencer gets
`ROW_WIDTH`, `NUM_BANKS` and `RESTART_QUIESCE` from the plane (IP:98-102).
Its ZQCL request port is tied off: the ZQCL request output is open and the
grant is tied 0 (IP:130-131).

### `u_init_plane.u_mode_reg`, the mode-register shadow

#### Figure 11.4: The mode-register shadow (mc_xddr2_mode_register): a 17 x 16-bit shadow array, a JEDEC decode and output registers, none of which pumice reads

![The mode-register shadow (mc_xddr2_mode_register): a 17 x 16-bit shadow array, a JEDEC decode and output registers, none of which pumice reads](../assets/graphviz/63_pumice_mode_register.png)

**Source:** [63_pumice_mode_register.dot](../assets/graphviz/63_pumice_mode_register.dot)

The shadow write from the sequencer enters at the top left, combinational
from the sequencer state, and lands in the shadow array `r_mr_shadow`. The
JEDEC decode below it reads MR0, MR1 and MR2 of rank 0 and uses `memtype_i`
(top right) to pick the DDR2 or the LPDDR2 field layout. The decoded values
are registered once and leave at the bottom. The plane edge names where each
output ends: `cl_o`, `cwl_o` and `bl_o` are open at `pumice_top`, and the rest
are open inside `mc_init_plane`.

This block keeps a shadow of each mode register, written by the sequencer as
it issues each MRS or MRW (`mr_seq_we`, IP:143-145). From the shadow it decodes
CL, CWL, BL, AL, drive strength and ODT (MR:106-161). The decode is
registered, and `bl_o` resets to 4 (MR:166-182). Its hot-update request
channel `mr_req_o` is tied to 0 inside the module (MR:187-199) and left open
by the plane (IP:147-151). `mr_rank_i` is tied to 0 (IP:146).

In pumice the `cl_o`, `cwl_o` and `bl_o` outputs leave the core (PC:1118-1120,
PC:499) and are left unconnected by `pumice_top` (PT:591-593). Nothing in
pumice reads the decode. The burst length the DFI plane uses comes from the
CSR `DFI_PHASE.bl` (PT:590) instead.

## The quiesce condition in `pumice_core`

This section is about logic outside the plane: the generate block
`pumice_core.g_rq` (PC:1057-1083), which forms the plane's `quiesce_done_i`. It
is the dashed box at the top right of Figure 11.1 and has no figure of its own
because no shipped build contains it.

With `RESTART_QUIESCE` 1 the core builds two in-flight counters and one
sampled enable (PC:1059-1076):

- `r_rd_infl` counts reads issued to the DRAM and not yet returned: up on
  `w_rd_issue_v && w_rd_issue_rdy`, down on the last word of a read return
  (PC:1069-1070);
- `r_wr_infl` counts writes committed and not yet handed to the DFI plane: up
  on `w_wr_commit_v && w_wr_commit_rdy`, down on the last write-data word
  (PC:1071-1072);
- `r_rq_en` samples `restart_quiesce_en_i` on the rising edge of
  `init_restart_i` (PC:1073-1074) and is the scheduler plane's
  `restart_quiesce_en_i` (PC:1188).

`w_quiesce_done` is high when no bank of rank 0 is open in the timers' image
and both counters are 0 (PC:1077-1078). Each counter is `INFLW` bits,
`$clog2(max(RD_RET_DEPTH, CAM_N) + 1) + 1` (PC:1057).

With `RESTART_QUIESCE` 0, which is every shipped build, the branch `g_no_rq`
ties `w_quiesce_done` to 1 and `r_rq_en` to 0 and names the CSR input unused
(PC:1079-1083). The scheduler plane takes the same parameter (PC:1176) and
refuses to elaborate with it unless it is in external-init mode with one rank
(SP:513-516).

## The DDR2 sequence as pumice runs it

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
| 11 | `S_OCD_EXIT` | MRS | bank 1, `MR1.VAL` | MR1 | `t_mrd_wait` | IS:286, IS:415-423 |
| 12 | `S_DONE` | none; `init_done_o` = 1 | - | - | - | IS:286, IS:431-446 |

: Table 11.3: The DDR2 init sequence

The mode-register values are the CSR values, truncated to `ROW_WIDTH` when
they go on the row field (IS:331, IS:340). With the RDL reset values the
sequence loads `MR0` = `0x0433` (BL8, CL3, tWR3; the DLL-reset load is
`0x0533`) and `MR1`, `MR2` and `MR3` = 0 (RDL:335, RDL:344, RDL:353,
RDL:362). The shipped board build is a BL4 build (`DRAM_BL` 4, DT:257-261),
and the board top's comment says the host programs `MR0` to `0x0432` to match
(DT:251-252); the reset value is not what the board runs.

A wait of N in `S_WAIT` holds the FSM for N+1 cycles: it counts down to 0 and
leaves on the cycle after (IS:295-296). The waits come from `INIT_TIMING0`
and `INIT_TIMING1`, zero-extended to 16 bits (IS:186-191).

## The LPDDR2 sequence as pumice runs it

The LPDDR2 chain runs when `PHY_TIMING.memtype` is 1. It is built in every
pumice build: `HAS_LPDDR2` gates the training plane and the DFI calibration
capture, not this chain. It is a chain of MRW commands. The scheduler carries
the MR address and data in the row field packed as `{MA[5:0], OP[7:0]}`
(IS:175-177), and the DDR2/LPDDR2 formatter unpacks it from row bits 13:8 and
7:0 into the CA word (`common-ip/rtl/fub/mc_xddr2_cmd_formatter.sv:264`,
`:317-322`).

| Step | State | Command issued | MA / OP | Shadowed | Wait after | Source |
|---|---|---|---|---|---|---|
| 1 | `S_L_RESET` | MRW | MR63, OP `0x00` (reset) | No | `t_init_wait` | IS:290, IS:364-368, IS:167 |
| 2 | `S_L_ZQ` | MRW | MR10, OP `0xFF` (ZQ init calibration) | No | `t_dll_wait` | IS:291, IS:369-373, IS:168 |
| 3 | `S_L_MR1` | MRW | MR1, `LP_MR1_OP.VAL` | MR1 | `t_mrd_wait` | IS:292, IS:374-381 |
| 4 | `S_L_MR2` | MRW | MR2, `LP_MR2_OP.VAL` | MR2 | `t_mrd_wait` | IS:293, IS:382-389 |
| 5 | `S_L_MR3` | MRW | MR3, `LP_MR3_OP.VAL` | MR3 | `t_mrd_wait` | IS:294, IS:390-397 |
| 6 | `S_DONE` | none; `init_done_o` = 1 | - | - | - | IS:294 |

: Table 11.4: The LPDDR2 init sequence

The LPDDR2 chain reuses the DDR2 wait CSRs: `t_init_wait` stands for tINIT4,
`t_dll_wait` for tZQINIT and `t_mrd_wait` for tMRW (IS:287-289). The OP
resets are `0x23` (BL8, nWR3), `0x01` (RL3, WL1) and `0x02` (40 ohm drive)
(RDL:1212, RDL:1220, RDL:1228).

The MA field needs row bit 13. On a `ROW_WIDTH` 13 build, which the Nexys A7
board build is (DT:37), `ROW_WIDTH'(...)` drops MA bit 5 (IS:176), so
MRW(MR63) would reach the DRAM as MRW(MR31). The board fits a DDR2 part and
leaves `memtype` at DDR2, so the LPDDR2 chain is not exercised there. An
LPDDR2 build needs `ROW_WIDTH` of 14 or more; the board top's `CHAR_LPDDR2`
switch (DT:348-352) does not change `ROW_WIDTH` (open question 4).

LPDDR2 is simulated only on pumice. The chain above is what the RTL builds;
it has not run on a board, and board work on it waits for an LPDDR board.

## The mode-register shadow

The sequencer writes the shadow at the same cycle it issues each shadowed
command: `mr_seq_we_o` with index and data (IS:332-334 for MR3, and likewise
for each row of Tables 11.3 and 11.4). MR63 and MR10 are issued but not
shadowed, because the shadow index is 5 bits (IS:169). The OCD-default
MRS is not shadowed, so the shadow ends at the final `MR1.VAL` written by
`S_OCD_EXIT` (IS:415-423).

The decode follows JEDEC: DDR2 BL from MR0[2:0] (`010` = 4, `011` = 8), CL from
MR0[6:4], CWL = CL - 1, AL from MR1[5:3]; LPDDR2 BL from MR1[2:0] with BL16
clipped to 8, RL/WL from the MR2[3:0] enum (MR:106-157). In pumice the
decoded outputs go nowhere (the mode-register shadow section above).

## The DFI init handshake

`dfi_init_start_o` of the sequencer (IP:121) leaves the plane as
`w_init_start` (PC:1109) and enters the DFI plane as `init_start_i`
(PC:1477). The DFI plane's CDC turns it into `dfi_init_start_o` on the PHY
side, and returns `dfi_init_complete_i` as `init_complete_o` to the init
plane (PC:1478, PC:1110).

Both directions are sticky in the CDC. In the same-clock form
(`DFI_CDC_EN` 0), which the board builds, the start and complete levels are
set once and never cleared (DC:397-405). In the crossing form a rising edge
pushes a token and the far side sets a sticky latch (DC:20-22, DC:250-310).
So once the PHY has reported init complete, every later pass through
`S_DFI_INIT` sees it already high and moves on at once (IS:258-260,
IS:266-271).

## `init_restart`: re-running the sequence

`CTRL.init_force_restart` drives the core's `init_restart_i` directly
(PT:577). The sequencer reacts to a rising edge only (IS:233-239), and the RDL
field is a read-write level that holds whatever was written (RDL:39-42).
Software must therefore write 1 and then 0 for each restart; a second write of
1 with no 0 in between does nothing. The board host does this pair
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/host/pumice_device.py:455-456`).

On the edge, with `RESTART_QUIESCE` 0 (every shipped build), the FSM returns
to `S_RESET` (IS:257-263) and replays the whole chain with the current CSR
values. This is the only way to apply a new `MRx.VAL`: a write to `MR0` to
`MR3` or `LP_MR*_OP` has no effect until a restart (IS:110-114).

`init_done_o` is registered and falls one cycle after the FSM leaves `S_DONE`
(IS:431-446). The scheduler does not close open banks first. It does stop
issuing demand commands: demand may fire only while `init_done_i` is high
(AB:1969-1976). A command already in the scheduler's release FIFO or the DFI
command FIFO when the restart lands still goes out, and a bank that was open
stays open while the init chain re-runs. The contract is therefore that
software restarts only an idle controller with every row closed; the RDL says
so for `restart_quiesce_en` = 0 (RDL:78-79), and the host's restart routine
states the same rule and how to reach that state (after the last response,
wait two refresh intervals;
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/host/pumice_device.py:450-454`,
memory-controllers BUG-018). The DV test
`research-ip/pumice-ddr2-lpddr2/dv/tests/top/test_pumice_init_demand_gate.py`
checks the demand gate on this build.

With `RESTART_QUIESCE` 1 and `CTRL.restart_quiesce_en` set, which only the DV
build has, the same edge takes the other path. `init_done_o` drops in the
cycle after the edge (IS:443). The FSM loads the wait counter with `QSETTLE`
= 8, which holds it 9 cycles in `S_WAIT` (IS:254-256, IS:295-296), and then
sits in `S_QUIESCE` until `quiesce_done_i` is high (IS:229,
IS:251-256, IS:298). Meanwhile the pick core, with `init_done_i` low, issues
a PRE to each open bank as an override (AB:1770-1777). When every bank is
closed and nothing is in flight the FSM goes to `S_RESET` and the chain
re-runs. Queued transactions are kept and complete after the re-init
(RDL:70-79).

## `init_done` and the command-bus hand-off

pumice's scheduler plane is built with `HAS_INIT_SEQUENCER` 0 and
`HAS_MODE_REGISTER` 0 (PC:1140-1141). In that mode the scheduler plane's own
`dfi_init_start_o` is 0 (SP:761-774); pumice leaves it open, ties its
`dfi_init_complete_i` to 0 and leaves its `init_done_o`, `cl_o`, `cwl_o` and
`bl_o` open (PC:1243-1248). The init plane's commands enter through the
scheduler's external port `init_cmd_valid_i`, `init_cmd_op_i`,
`init_cmd_bank_i`, `init_cmd_row_i` (PC:1251-1254), and its `init_done`
enters as `init_done_i` (PC:1250).

Inside the pick core the init command is an override. While `init_done_i` is
low, an `init_cmd_valid_i` pulse becomes the override command (AB:1764-1769),
and the fire stage sends an override when `cmd_ready_i` is high and the
override passes its safety check (AB:2076). pumice builds the pick core with
the record lock (`REC_LOCK` 1, PC:1173), which registers every other override
one cycle ahead of the fire; the init command is the exception and stays
combinational (AB:1833-1835, AB:1855, AB:1881, AB:1892). Demand is enabled
only by `init_done_i` (AB:1976). When the sequencer reaches `S_DONE`,
`init_done` rises and demand, refresh and maintenance arbitration take over
the command bus with no further handshake.

The init command has no grant. The pulse is one cycle long (IS:242-245), so
it is issued only if the fire stage takes it that cycle. See open question 1.

## Interfaces

| Group | Signals | Neighbour | Source |
|---|---|---|---|
| Clock, reset | `mc_clk` = `aclk`, `mc_rst_n` = `aresetn` | core | PC:1091-1092 |
| Memory type | `memtype_i` | top, from `PHY_TIMING.memtype` | PC:1093, PT:372-373, PT:489 |
| Waits | `t_init_wait_i`, `t_dll_wait_i`, `t_mrd_wait_i`, `t_rp_wait_i`, `t_rfc_wait_i` | top CSRs | PC:1094-1098, PT:565-569 |
| MR values | `mr0_i` to `mr3_i`, `lp_mr1_op_i` to `lp_mr3_op_i` | top CSRs | PC:1099-1105, PT:570-576 |
| Restart | `init_restart_i` | top, `CTRL.init_force_restart` | PC:1106, PT:577 |
| Quiesce | `quiesce_done_i` <- `w_quiesce_done`; `restart_quiesce_en_i` | core `g_rq` / `g_no_rq`; top, `CTRL.restart_quiesce_en` | PC:1107-1108, PC:1077-1081, PT:578 |
| PHY init | `dfi_init_start_o` -> `w_init_start`; `dfi_init_complete_i` <- `w_init_complete` | DFI plane | PC:1109-1110, PC:1477-1478 |
| Init commands | `init_cmd_valid_o`, `_op_o`, `_bank_o`, `_row_o` | scheduler plane external init port | PC:1111-1114, PC:1251-1254 |
| Status | `init_busy_o` (open), `init_done_o`, `init_state_o` -> `w_ev_init_state` | core output; Ocelus plane | PC:1115-1117, PC:1626-1627 |
| MR decode | `cl_o`, `cwl_o`, `bl_o` | core outputs, open at the top | PC:1118-1120, PT:591-593 |

: Table 11.5: Init plane interfaces

`init_state_o` is the raw FSM enum (IS:196-219). It reaches the Ocelus plane
as the `INIT_STATE` and `INIT_DONE` debug events when `HAS_MON` is 1
(PC:1626-1627; chapter 15). It reaches no CSR: `STATUS.init_step_dbg`
is not driven (the next section).

## CSR fields that drive the plane

| Register | Offset | Field | Bits | Reset | Drives | Source |
|---|---|---|---|---|---|---|
| `CTRL` | 0x000 | `init_force_restart` | 1 | 0 | `init_restart_i` (edge) | RDL:39-42, PT:577 |
| `CTRL` | 0x000 | `restart_quiesce_en` | 8 | 0 | `restart_quiesce_en_i`; inert at `RESTART_QUIESCE` 0 | RDL:69-81, PT:578 |
| `STATUS` | 0x004 | `init_done` | 0 | hw | from `init_done_o` | RDL:99-102, PT:340 |
| `MR0` | 0x020 | `VAL` | 15:0 | `0x0433` | `mr0_i` | RDL:335, PT:570 |
| `MR1` | 0x024 | `VAL` | 15:0 | 0 | `mr1_i` | RDL:344, PT:571 |
| `MR2` | 0x028 | `VAL` | 15:0 | 0 | `mr2_i` | RDL:353, PT:572 |
| `MR3` | 0x02C | `VAL` | 15:0 | 0 | `mr3_i` | RDL:362, PT:573 |
| `INIT_TIMING0` | 0x058 | `t_init_wait` | 15:0 | 512 | `t_init_wait_i` | RDL:509, PT:565 |
| `INIT_TIMING0` | 0x058 | `t_dll_wait` | 31:16 | 256 | `t_dll_wait_i` | RDL:510, PT:566 |
| `INIT_TIMING1` | 0x05C | `t_mrd_wait` | 7:0 | 8 | `t_mrd_wait_i` | RDL:519, PT:567 |
| `INIT_TIMING1` | 0x05C | `t_rp_wait` | 15:8 | 8 | `t_rp_wait_i` | RDL:520, PT:568 |
| `INIT_TIMING1` | 0x05C | `t_rfc_wait` | 23:16 | 16 | `t_rfc_wait_i` | RDL:521, PT:569 |
| `PHY_TIMING` | 0x064 | `memtype` | 16 | 0 (DDR2) | `memtype_i` | RDL:313, PT:372-373 |
| `LP_MR1_OP` | 0x180 | `VAL` | 7:0 | `0x23` | `lp_mr1_op_i` | RDL:1212, PT:574 |
| `LP_MR2_OP` | 0x184 | `VAL` | 7:0 | `0x01` | `lp_mr2_op_i` | RDL:1220, PT:575 |
| `LP_MR3_OP` | 0x188 | `VAL` | 7:0 | `0x02` | `lp_mr3_op_i` | RDL:1228, PT:576 |

: Table 11.6: CSR fields of the init plane

Four init-related RDL fields are not wired in `pumice_top`: `CTRL.init_start`
(RDL:34-37), `CTRL.soft_reset` (RDL:88-91), `STATUS.init_error` (RDL:104-107)
and `STATUS.init_step_dbg` (RDL:129-132). The top assigns `hwif_in` to all
zeros and sets only `STATUS.init_done` of these (PT:233, PT:340), so
`init_error` and `init_step_dbg` read 0. A write to `init_start` or
`soft_reset` does nothing; the RDL descriptions of those two fields say so
(RDL:35, RDL:89). Init always starts at reset.

## Stale comments and open questions

Stale or contradicting comments (the RTL wins):

- IS:23-30 says the scheduler "stays in S_IDLE" during init and that the
  formatter "is always cmd_ready", so no grant is needed. In pumice the init
  command is an override in `mc_cmd_arb_bank` that fires only when
  `cmd_ready_i` is high and the override is safe (AB:1764-1769, AB:2076).
- IS:398 says "LPDDR2 jumps to DONE after S_MR0_DLL". LPDDR2 never enters
  `S_MR0_DLL`; it runs the `S_L_*` chain (IS:290-294).
- IS:305-306 says of the init command pulse that "the scheduler registers
  it". Nothing registers it: the pulse is combinational from `r_state`
  (IS:308-424), lasts one cycle, and `mc_cmd_arb_bank` either issues it in
  that cycle or does not (AB:1855, AB:2076). See open question 1.
- IS:125 says the MR-shadow port is "mux'd with CSR by
  command_scheduler_macro". It goes only to `mc_xddr2_mode_register`
  (IP:143-145).
- IS:12 lists step 3 as "EMR2=0, EMR3=0, EMR/MR1=0". The values are the
  CSR values `MR2.VAL`, `MR3.VAL`, `MR1.VAL`; 0 is only their reset value
  (IS:331-349).
- MR:15 says `bl_o` can be 16 for LPDDR2. The decode clips BL16 to 8
  (MR:116-120), as MR:22-23 itself says.
- IP:26-27 says granite and pumice "instantiate this plane identically". The
  instances differ: pumice passes `RESTART_QUIESCE` and connects the two
  quiesce ports (PC:1089, PC:1107-1108); granite does neither. The resolved
  values are the same in every shipped build.
- `pumice_core`'s header names its documentation as
  `docs/uarch/PUMICE_DFI_PLANE_UARCH.md` (PC:28); this book is the current
  description.
- The `CTRL.init_force_restart` description reads "Write 1 to force re-init
  even mid-sequence" (RDL:40). It does not say that the field is a level and
  must be written back to 0 before the next restart (IS:233-239).

Open questions:

1. The init command has no handshake. If `cmd_ready_i` is low or the
   override fails its safety check in the one cycle `init_cmd_valid_o` is
   high, the command is not issued and the sequencer still moves on
   (IS:242-245, AB:2076). During power-up nothing else competes, so this
   should not happen. On a restart of a controller that is not idle, a full
   release FIFO could make `cmd_ready_i` low. The idle-only restart contract
   (RDL:78-79) avoids it; nothing in the RTL enforces that contract when
   `RESTART_QUIESCE` is 0. Should the shipped builds set `RESTART_QUIESCE` 1,
   or should the sequencer hold a command until it fires?
2. `CTRL.init_start`, `CTRL.soft_reset`, `STATUS.init_error` and
   `STATUS.init_step_dbg` exist in the RDL but do nothing in pumice. Should
   they be wired, or removed from the RDL?
3. Nothing reads the mode-register shadow. `u_mode_reg` is built
   (IP:137-158), its `cl_o`, `cwl_o` and `bl_o` leave the core
   (PC:1118-1120) and are open at the top (PT:591-593), and its other outputs
   are open inside the plane. Should the instance be dropped from pumice
   (`HAS_MODE_REGISTER` style parameter on `mc_init_plane`), or should the
   top expose the decode as read-only CSR fields?
4. The LPDDR2 MRW row is `(MA << 8) | OP`, 14 bits, truncated to
   `ROW_WIDTH` (IS:175-177). With `ROW_WIDTH` 13, the board value (DT:37),
   bit 5 of MA is lost, so MR63 (reset) would be sent as MR31. The board is
   DDR2 and never runs the `S_L_*` chain, and the core default is 14, so
   nothing fails today; LPDDR2 is simulated only and board work on it waits
   for an LPDDR board. Nothing checks `ROW_WIDTH >= 14` at elaboration for
   an LPDDR2 build, and the board top's `CHAR_LPDDR2` switch leaves
   `ROW_WIDTH` at 13 (the same question as training plane open question 2).
5. `RESTART_QUIESCE` is built by no shipped pumice build, so the quiescing
   restart, the core's `g_rq` counters and `CTRL.restart_quiesce_en` are
   exercised only by `test_pumice_restart_quiesce.py`. Is 0 the intended
   board value, with the idle-only restart contract left to the host?
