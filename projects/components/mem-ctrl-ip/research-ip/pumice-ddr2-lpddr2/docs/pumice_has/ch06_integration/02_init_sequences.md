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

# Init Sequences

The cold-boot init sequences for DDR2 and LPDDR2 are implemented as a single
FSM in `common-ip/rtl/fub/mc_xddr2_init_sequencer.sv` (not separate step-package files), inside
`mc_init_plane`. The FSM issues real MRS / precharge / refresh commands to the
DRAM through the scheduler plane's init command port (the highest-priority
command in the pick core) while `init_done` is low, and updates the mode-register shadow in
lockstep so the live CL / CWL / BL decode tracks what was programmed. The
`memtype_i` input selects the DDR2 or the LPDDR2 branch.

The DDR2 branch mirrors LiteDRAM's `get_ddr2_phy_init_sequence` and is proven on
the Nexys A7 board.

## DDR2 Cold Init

Per JESD79-2F. FSM states from `mc_xddr2_init_sequencer.sv`; MR data rides the ROW
request field (`init_cmd_row_o`), and the MR / EMR number is carried in the bank
index (`init_cmd_bank_o`).

| Step | State        | Command                | MR data  | Post-wait |
|------|--------------|------------------------|----------|-----------|
| 1    | `S_DFI_INIT` | assert `dfi_init_start`, wait `dfi_init_complete`, then tINIT | —        | `t_init_wait` |
| 2    | `S_PREA1`    | PRECHARGE all          | —        | `t_rp_wait` (tRP)  |
| 3    | `S_EMR2`     | MRS EMR(2)             | `MR2.VAL` (reset `0x0000`) | `t_mrd_wait` (tMRD) |
| 4    | `S_EMR3`     | MRS EMR(3)             | `MR3.VAL` (reset `0x0000`) | `t_mrd_wait` |
| 5    | `S_EMR1`     | MRS EMR(1)             | `MR1.VAL` (reset `0x0000`) | `t_mrd_wait` |
| 6    | `S_MR0_DLL`  | MRS MR0 + DLL reset    | `MR0.VAL \| 0x100` (reset default `0x0533` = BL8 / CL3 / tWR3 / DLL_RESET) | `t_dll_wait` (tDLLK) |
| 7    | `S_PREA2`    | PRECHARGE all          | —        | `t_rp_wait` |
| 8    | `S_REF1`     | AUTO REFRESH           | —        | `t_rfc_wait` (tRFC) |
| 9    | `S_REF2`     | AUTO REFRESH           | —        | `t_rfc_wait` |
| 10   | `S_MR0`      | MRS MR0 (DLL reset cleared) | `MR0.VAL` (reset default `0x0433`) | `t_mrd_wait` |
| 11   | `S_OCD_DEF`  | MRS EMR(1) + OCD default | `MR1.VAL \| 0x0380` | `t_mrd_wait` |
| 12   | `S_OCD_EXIT` | MRS EMR(1) + OCD exit  | `MR1.VAL` | `t_mrd_wait` |
| 13   | `S_DONE`     | assert `init_done`     | —        | —          |

Note the JEDEC extended-mode-register order: EMR(2), then EMR(3), then EMR(1),
before MR0. The OCD-default state (`S_OCD_DEF`) leaves the MR1 shadow unchanged;
`S_OCD_EXIT` restores it to `MR1.VAL` so the live decode is stable.

## LPDDR2 Cold Init

Per JESD209-2F. LPDDR2 uses the Mode Register Write (MRW) chain. Because the MR
address (MA) can reach MR63 / MR10 — beyond a 3-bit bank port — the sequencer
packs `{MA[5:0], OP[7:0]}` into the ROW request field, and `mc_xddr2_cmd_formatter.sv`
unpacks it (row[13:8] = MA, row[7:0] = OP) to build the bit-exact LPDDR2 CA-bus
MRW word. Only MR1 / MR2 / MR3 update the CL / CWL / BL decode shadow; MR63 and
MR10 are issued to the DRAM but not shadowed.

| Step | State       | Command                    | OP data | Post-wait               |
|------|-------------|----------------------------|---------|-------------------------|
| 1    | `S_DFI_INIT`| assert `dfi_init_start`, wait `dfi_init_complete`, then tINIT | —       | `t_init_wait`           |
| 2    | `S_L_RESET` | MRW(MR63) Reset            | `0x00`  | `t_init_wait` (tINIT4)  |
| 3    | `S_L_ZQ`    | MRW(MR10) ZQ Init Calibration | `0xFF`  | `t_dll_wait` (tZQINIT)  |
| 4    | `S_L_MR1`   | MRW(MR1) BL8 / nWR3        | `LP_MR1_OP` (reset `0x23`) | `t_mrd_wait` (tMRW)     |
| 5    | `S_L_MR2`   | MRW(MR2) RL3 / WL1         | `LP_MR2_OP` (reset `0x01`) | `t_mrd_wait`            |
| 6    | `S_L_MR3`   | MRW(MR3) DS 40 ohm         | `LP_MR3_OP` (reset `0x02`) | `t_mrd_wait`            |
| 7    | `S_DONE`    | assert `init_done`         | —       | —                       |

The LPDDR2 branch reuses the same CSR waits as DDR2: `t_init_wait` covers both
tINIT and tINIT4, `t_dll_wait` covers tZQINIT, and `t_mrd_wait` covers the
post-MRW tMRW delay.

The MR1/2/3 OP data is CSR-backed (`LP_MR1_OP` 0x180, `LP_MR2_OP` 0x184,
`LP_MR3_OP` 0x188; resets 0x23 / 0x01 / 0x02) — the values above are the JEDEC
defaults. Software can retune BL/nWR/RL/WL/drive strength at bring-up, and
sweep the values to defeat a scrambled CA/A-lane board mapping (the same
escape hatch as the DDR2 `MRx.VAL` registers). A change takes effect on the
next init: `CTRL.init_force_restart` re-runs the MRW chain with the current
CSR values, or re-reset the controller. Verified end-to-end by the
`lp_mr_op_csr_sweep_lpddr2` top test, which sweeps the CSRs and checks the
swept values in the DFI slave's decoded CA MRW stream.

Since 2026-10-15 the sequencer and the mode-register shadow compose the
common `mc_init_plane` (family MAS ch10); the sequencing documented here is
unchanged. A runtime restart can quiesce first (`RESTART_QUIESCE`,
`CTRL.restart_quiesce_en`; §3.5), in which case the FSM waits in `S_QUIESCE`
until every bank is closed and nothing is in flight.

LPDDR2 is functional in simulation (reads and writes, bit-exact JESD209-2F CA
encoding, and the full MR init chain above). It has not been run on a board.

## Inter-Command Waits (CSR-Backed)

The JEDEC inter-command delays were previously hardcoded; they are now driven by
CSR fields (zero-extended to the 16-bit internal countdown). All counts are in
MC (`aclk`) cycles — **and are therefore MC-frequency-dependent: when the
controller clock frequency changes (including the 75 MHz ↔ 100 MHz build
switch), re-derive every `INIT_TIMING*` value from the JEDEC minimums for the
new period.** The same caution applies to every timing CSR in this book.

| CSR field                  | Purpose                | Reset value |
|----------------------------|------------------------|-------------|
| `INIT_TIMING0.t_init_wait` | CKE / tINIT settle     | 512         |
| `INIT_TIMING0.t_dll_wait`  | DLL lock (tDLLK)       | 256         |
| `INIT_TIMING1.t_mrd_wait`  | post mode-register (tMRD) | 8        |
| `INIT_TIMING1.t_rp_wait`   | post precharge (tRP)   | 8           |
| `INIT_TIMING1.t_rfc_wait`  | post auto-refresh (tRFC) | 16        |

Init is a one-time event, so generous margins are fine — the reset defaults
comfortably cover the JEDEC minimums at the on-board clock rate. Simulation
programs shorter `INIT_TIMING*` values to keep test runtimes practical; there is
no separate scaling parameter — the shorter waits are just smaller CSR values.

## Power-State Transitions

Self-refresh and deep-power-down transitions are not implemented in the current
build, and they are not the init sequencer's job. The optional
`powerdown_ctrl.sv` power-state FSM that once covered them was never wired into
`pumice_core` and was removed on 2026-10-11 (Ch 3.5). For reference, the two
entry modes it implemented were:

- Precharge Power Down (PDE) — CKE low, banks may stay active.
- Self Refresh (SR) — CKE low plus the SRE command; the DRAM self-refreshes
  internally and the controller stops issuing REFs.

Self-refresh entry would require all banks precharged first, and self-refresh
exit timing (tXSDLL for DDR2 / tXSR for LPDDR2) would have to be enforced by the
scheduler; no current block does either.

LPDDR2 Deep Power Down (DPD) is not implemented. If added, DPD exit loses DRAM
content, so the full LPDDR2 cold init sequence above must run again.
