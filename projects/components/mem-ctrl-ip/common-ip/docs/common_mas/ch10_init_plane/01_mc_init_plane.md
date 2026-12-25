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

# `mc_init_plane` — DRAM Initialization Plane

> Filed as MAS chapter 10 (appended) to keep chapters 2–9's paths stable for
> the ~50 inbound doc links; in command-flow order the init plane sits
> between the storage plane and the scheduler plane — see the family HAS
> [plane stack](../../common_has/ch02_architecture/01_plane_stack.md), which
> is the binding statement of the architecture.

Extracted from `mc_scheduler_plane` on 2026-10-15 (spec:
`docs/superpowers/specs/2026-10-15-mc-init-plane-design.md`). Both xDDR2
rocks — granite (product) and pumice (research) — instantiate this plane
identically (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:866`,
`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:999`), so init work on
one translates directly to the other. The DDR3 cores, gabbro (product) and
scoria (research), do not build this plane: each instantiates
`mc_xddr3_init_sequencer` and `mc_xddr3_mode_register` directly and injects
through the same scheduler-plane external-init port (section "DDR3 cores:
init, mode register and refresh outside the plane" below). Andesite is
untouched.

## Responsibility

Own the DRAM bring-up concern end to end:

1. **JEDEC initialization sequencing** (`mc_xddr2_init_sequencer`) — the full
   DDR2 chain and the LPDDR2 MRW chain, issued to the DRAM (not shadowed),
   with CSR-backed inter-command waits.
2. **Mode-register shadow + live decode** (`mc_xddr2_mode_register`) — the
   per-rank MR image, written by the sequencer during bring-up, decoded to
   CL/CWL/BL for the rest of the controller.
3. **DFI PHY init handshake** — `dfi_init_start_o` / `dfi_init_complete_i`
   crossed to the DFI plane; the FSM parks in `S_DFI_INIT` until the PHY
   reports done.
4. **Init command injection** — the plane's `init_cmd_*` outputs feed the
   scheduler plane's external-init port; the pick core forwards them to the
   command formatter while `!init_done`, so init commands reach the DRAM
   unarbitrated.
5. **Bring-up telemetry** — `init_busy_o` and `init_state_o[4:0]`.

Explicitly not owned: scheduling, refresh, the CSR/APB hot-update path for
mode registers (future; `mr_seq_we` remains the only writer), and any
training/search logic (the training plane's job).

## Parameters and ports

| Parameter | Default | Meaning |
|---|---|---|
| `NUM_RANKS` | 1 | rank count (mode-register shadow banks) |
| `NUM_BANKS` | 8 | bank count (MR-index width on the MRS bank port) |
| `ROW_WIDTH` | 14 | row/MR-data width |
| `RESTART_QUIESCE` | 0 | `mc_xddr2_init_sequencer` `RESTART_QUIESCE` (memory-controllers MC-041): a runtime restart waits for `quiesce_done_i` before re-running the chain. 0 = the restart edge goes straight to `S_RESET`, bit-identical to the plane before the parameter |
| `BKW` | `$clog2(NUM_BANKS)` | bank field width of `init_cmd_bank_o` |

: Table 10.1: mc_init_plane parameters (`macro/mc_init_plane.sv:35-42`)

| Port | Dir | Width | Meaning |
|---|---|---|---|
| `mc_clk`, `mc_rst_n` | in | 1 | controller clock / active-low reset |
| `memtype_i` | in | `memtype_e` | DDR2 vs LPDDR2 chain select (sampled at the S_DFI_INIT exit and on restart) |
| `t_init_wait_i`, `t_dll_wait_i` | in | 16 | CKE/tINIT settle; DLL lock (tZQINIT on the LPDDR2 chain) |
| `t_mrd_wait_i`, `t_rp_wait_i`, `t_rfc_wait_i` | in | 8 | tMRD / tRP / tRFC post-command waits |
| `mr0_i` … `mr3_i` | in | 16 | DDR2 MR base values (CSR `MR0..MR3.VAL`) |
| `lp_mr1_op_i`, `lp_mr2_op_i`, `lp_mr3_op_i` | in | 8 | LPDDR2 MRW OP data (CSR `LP_MR1/2/3_OP`, JEDEC-default resets 0x23/0x01/0x02) |
| `init_restart_i` | in | 1 | rising-edge re-runs the chain with current CSR values (`CTRL.init_force_restart`) |
| `quiesce_done_i` | in | 1 | `RESTART_QUIESCE` only: the core has stopped (every bank closed, nothing in flight); defaults to 1 when unconnected |
| `restart_quiesce_en_i` | in | 1 | `RESTART_QUIESCE` only: runtime enable of the quiescing restart, sampled on the restart edge; defaults to 1 when unconnected |
| `dfi_init_start_o` / `dfi_init_complete_i` | out/in | 1 | PHY init handshake (plane drives the DFI directly) |
| `init_cmd_valid_o`, `init_cmd_op_o`, `init_cmd_bank_o`, `init_cmd_row_o` | out | 1 / 5 / BKW / ROW_WIDTH | command injection into the scheduler plane external-init port |
| `init_busy_o`, `init_done_o` | out | 1 | FSM status |
| `init_state_o` | out | 5 | raw FSM state mirror — telemetry, not a stable ABI |
| `cl_o`, `cwl_o`, `bl_o` | out | 4 | live decode of the MR shadow (CL/CWL/BL) |

: Table 10.2: mc_init_plane ports (`macro/mc_init_plane.sv:43-92`)

## The two JEDEC sequences

**DDR2** (waits in MC cycles; mirrors LiteDRAM's `get_ddr2_phy_init_sequence`,
proven on the Nexys A7): PREA → EMR2 → EMR3 → EMR1 → MR0+DLL_RESET → PREA →
REF → REF → MR0 (DLL reset cleared) → EMR+OCD-default → EMR+OCD-exit → done.
The MR shadow is written on EMR2/3/1, both MR0 loads, and the OCD-exit EMR;
the transient OCD-default load writes no shadow. MR0 is the CSR base
`mr0_i`; the first load ORs in the DLL-reset bit (0x100), the OCD-default
load ORs A[9:7]=111 (0x380).

**LPDDR2** (JESD209-2F §3.4/§3.5): MRW(MR63) Reset → MRW(MR10) ZQ Init →
MRW(MR1) BL/nWR → MRW(MR2) RL/WL → MRW(MR3) DS → done. The MR index (MA) and
data (OP) pack into the row request as `{MA[5:0], OP[7:0]}` (a 3-bit bank
port cannot reach MR10/63); the command formatter unpacks it for the CA MRW
word. Only MR1/2/3 update the shadow (as `{8'd0, OP}`); MR63/MR10 issue but
are not shadowed. The OP data is CSR-backed (`lp_mr*_op_i`) so software can
retune at bring-up — and sweep the values to defeat a scrambled CA/A-lane
board mapping, the same escape hatch the DDR2 `MRx.VAL` registers provide.

`init_state_o` encoding (raw FSM enum): S_RESET=0, S_DFI_INIT=1, S_PREA1=2,
S_EMR3=3, S_EMR2=4, S_EMR1=5, S_MR0_DLL=6, S_PREA2=7, S_REF1=8, S_REF2=9,
S_MR0=10, S_OCD_DEF=11, S_OCD_EXIT=12, S_WAIT=13, S_DONE=14, S_L_RESET=15,
S_L_ZQ=16, S_L_MR1=17, S_L_MR2=18, S_L_MR3=19, S_QUIESCE=20
(`fub/mc_xddr2_init_sequencer.sv:195-217`).

## Runtime restart and `RESTART_QUIESCE`

A rising edge on `init_restart_i` restarts the chain. With
`RESTART_QUIESCE = 0`, or with it built and `restart_quiesce_en_i` low, the
FSM returns to `S_RESET` in that cycle and replays the whole chain with the
current CSR values; `S_DFI_INIT` re-checks `dfi_init_complete_i`, which stays
high after the PHY's first init. Whatever the controller has in flight is cut
off, so this is safe only from an idle, precharged controller. The pick
core holds demand while `init_done` is low on every build (memory-controllers
BUG-016, 2026-12-17), but on this immediate form nothing closes the open
banks first, and the chain's PRE-all closes the DRAM rows without clearing
the core's bank image, so a restart with a row open loses
writes (memory-controllers BUG-018). The contract (Micro Architect,
2026-12-21) is therefore to restart only when idle: no transaction in flight
and every row closed.

With `RESTART_QUIESCE = 1` and the runtime enable high (memory-controllers
MC-041, pumice parity with scoria TASK-012), the edge drops `init_done_o` the
next cycle, which stops demand (the BANK_PICK core gates every demand fire
on `init_done` on every build since memory-controllers BUG-016); a pick core
built with its own `RESTART_QUIESCE` then closes every open bank through its
normal PRE path. The FSM waits `QSETTLE` (8) cycles so the last demand command fired
before `init_done` fell reaches the bank image, then waits in `S_QUIESCE` for
`quiesce_done_i` before re-running `S_RESET` and the MRS chain
(`fub/mc_xddr2_init_sequencer.sv:62-71`, `224-262`, `297`). Power-up is
unchanged in both modes.

Pumice exposes the mode as a core parameter `RESTART_QUIESCE` (default 0)
and a runtime bit `CTRL.restart_quiesce_en` (bit 8, reset 0), and builds the
quiesce condition only when the parameter is set
(`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:304-312`, `973-997`).
Granite does not set the parameter, so its restart is the immediate form.

## Configuration surface

The plane consumes no parameters beyond geometry and `RESTART_QUIESCE`;
every timing and MR value is a CSR port. Both DDR2 cores expose:

| CSR | Offset | Reset | Notes |
|---|---|---|---|
| `INIT_TIMING0` | 0x058 | t_init 512 / t_dll 256 | MC cycles — **these values are MC-frequency-dependent; re-derive them when the controller clock changes** |
| `INIT_TIMING1` | 0x05C | t_mrd 8 / t_rp 8 / t_rfc 16 | same frequency caution |
| `MR0..MR3.VAL` | 0x020–0x02C | MR0 = 0x433 | DDR2 base values |
| `LP_MR1_OP` | 0x180 | 0x23 | LPDDR2 MR1 OP (nWR/WC/BT/BL) |
| `LP_MR2_OP` | 0x184 | 0x01 | LPDDR2 MR2 OP (RL/WL) |
| `LP_MR3_OP` | 0x188 | 0x02 | LPDDR2 MR3 OP (drive strength) |
| `CTRL.init_force_restart` | 0x000 | 0 | rising edge re-runs the chain |
| `CTRL.restart_quiesce_en` | 0x000 bit 8 | 0 | pumice only: a restart quiesces first (`RESTART_QUIESCE` builds) |

: Table 10.3: init CSRs on granite and pumice (`granite_csr.rdl`, `pumice_csr.rdl`)

## DDR3 cores: init, mode register and refresh outside the plane

Gabbro and scoria build no `mc_init_plane`. Each core instantiates three
common DDR3 FUBs directly, and sets the scheduler plane's
`HAS_INIT_SEQUENCER = 0`, `HAS_MODE_REGISTER = 0` and `HAS_REFRESH_CTRL = 0`
so the plane's internal DDR2 sequencer, shadow and refresh controller are not
built (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:1006-1123`, `1149-1151`;
`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:947`, `1077-1079`).
The DDR2 cores keep the scheduler plane's internal `mc_xddr2_refresh_ctrl`
(chapter 4).

| FUB | Role | Built by |
|---|---|---|
| `mc_xddr3_init_sequencer` | JESD79-3F power-up in the specification's order: RESET# low, then a timed wait with CKE low, CKE high and tXPR, MRS to MR2, MR3, MR1 (DLL enable), MR0 (DLL reset, self-clearing), ZQCL, then a wait for both tDLLK and tZQinit. No precharge-all, no refreshes, no OCD pair and no second MR0, which DDR2 needs and DDR3 does not. Also carries the LPDDR2-style MRW chain for LPDDR3. It drives the `dram_reset_n_o` and `cke_o` pins as well as issuing commands, and writes the MR shadow in lockstep (`fub/mc_xddr3_init_sequencer.sv:7-98`) | gabbro (`RESTART_QUIESCE = 1`), scoria (`RESTART_QUIESCE` core parameter, default 1) |
| `mc_xddr3_mode_register` | Per-rank MR shadow and live decode: CL from MR0[6:4] with MR0[2] as the +8 extension, BL from MR0[1:0] (BL8 / BC4), CWL from MR2[5:3], AL from MR1[4:3], write recovery `wr_o` from MR0[11:9], and `wrlvl_en_o` from MR1[7]. It follows JESD79-3F Figure 9 where the prose of section 3.4.2.2 contradicts it (`fub/mc_xddr3_mode_register.sv:110-135`) | gabbro, scoria |
| `mc_xddr3_refresh_ctrl` | tREFI accumulator with the JEDEC limit of 8 postponed refreshes, drain bursts, REFab / REFpb (REFpb for LPDDR3 only), postpone and pull-in credits, Mode A elastic refresh (idle and demand streaks) and Mode B temperature-compensated derate of 1x, 2x or 4x; `enable_i` is `init_done` (`fub/mc_xddr3_refresh_ctrl.sv:7-60`) | gabbro, scoria |

: Table 10.4: DDR3 init and maintenance FUBs

The DDR3 sequencer's states differ from the DDR2 one's after `S_DFI_INIT`:
`S_D3_RSTN`=2, `S_D3_CKE`=3, `S_D3_XPR`=4, `S_D3_MR2`=5, `S_D3_MR3`=6,
`S_D3_MR1`=7, `S_D3_MR0`=8, `S_D3_ZQCL`=9, `S_D3_LOCK`=10, `S_QUIESCE`=11,
`S_WAIT`=13, `S_DONE`=14, and the LPDDR states 15-19 as on DDR2
(`fub/mc_xddr3_init_sequencer.sv:235-255`). Its quiescing restart differs in
one respect: RESET# and CKE stay high through `S_QUIESCE` and through the
`t_init_wait` that follows, so the command and write-data path can drain to
the wire, and drop at `S_D3_RSTN`
(`fub/mc_xddr3_init_sequencer.sv:10-31`). Gabbro exports no init state (its
`mc_ocelus_plane` `INIT_STATE` tap is tied 0). Gabbro's `INIT_TIMING0` resets to
`t_init_wait` 50000 and `t_dll_wait` 128, `INIT_TIMING1` carries only
`t_mrd_wait` (4), and `INIT_TIMING2` at 0x0C0 holds `t_xpr_wait` (28) and
`t_zqinit_wait` (128) (`gabbro_csr.rdl`).

## Verification

- `common-ip/dv/tests/fub/test_mc_xddr2_init_sequencer.py` — directed: both
  chains (order/shadows/waits), LP OP sweep, restart level/memtype behavior,
  `dfi_init_complete` never/glitch negatives, state telemetry.
- `common-ip/dv/tests/macro/test_mc_init_plane.py` — both chains at the
  plane boundary + CL/BL decode.
- Integration: granite `test_granite_core` / `test_granite_top_geared`,
  pumice `test_pumice_top.py` (incl. `lp_mr_op_csr_sweep_lpddr2`, which
  sweeps the LP CSRs and verifies the values in the decoded CA MRW stream
  via `init_force_restart`).
