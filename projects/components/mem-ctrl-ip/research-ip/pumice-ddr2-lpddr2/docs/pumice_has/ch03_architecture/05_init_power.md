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

# Init Sequencer and Power-Down

Cold-boot bring-up is handled by `mc_xddr2_init_sequencer` inside the common `mc_init_plane` (`u_init_plane`, `rtl/top/pumice_core.sv:999`), beside `mc_xddr2_mode_register`. The init plane was extracted from the scheduler plane on 2026-10-15; `pumice_core` builds the scheduler plane with `HAS_INIT_SEQUENCER = 0` and `HAS_MODE_REGISTER = 0` (Ch 3.2). The controller has no power-down block: the earlier optional `powerdown_ctrl` was removed on 2026-10-11 (see the last section).

## `init_sequencer`

### Purpose

Sequence post-reset DRAM bring-up: the DFI init handshake, JEDEC mode-register loads, precharge, and refresh. RTL: `common-ip/rtl/fub/mc_xddr2_init_sequencer.sv`. It is a compact hard-coded FSM (not a microprogram ROM). Its commands are **issued to the DRAM**, not merely shadowed — this was the fix for the on-board bring-up failure where an earlier shadow-only walk left the read DLL unlocked.

### Command Path

The init plane drives the scheduler plane's `init_done_i` and its init command port (`init_cmd_valid_i` / op / bank / row). Until `init_done` is high the pick core issues no demand, on every build (`w_dmd_en = init_done_i`; memory-controllers BUG-016, fixed 2026-12-17 — before it a build without `RESTART_QUIESCE` let a queued ACT, column or idle-timeout precharge fire in the waits between init commands; `test_pumice_init_demand_gate.py` checks every cycle); an init command has the highest priority in the core (Ch 3.2) and goes down the normal command path to `mc_xddr2_cmd_formatter`. Each command state is occupied for one cycle, then the FSM parks in `S_WAIT` for the JEDEC inter-command delay before advancing.

The `mc_xddr2_mode_register` shadow is updated in lockstep (`mr_seq_we_o` / `mr_seq_index_o` / `mr_seq_data_o`) so the live CL/CWL/BL decode tracks what was programmed.

### CSR-Backed Waits

The inter-command delays are CSR-backed (`INIT_TIMING0`, `INIT_TIMING1`; defaults are the CSR resets), zero-extended into a 16-bit countdown, rather than hardcoded:

| Input            | JEDEC          | Default |
|------------------|----------------|---------|
| `t_init_wait_i`  | CKE / tINIT    | 512     |
| `t_dll_wait_i`   | DLL lock tDLLK | 256     |
| `t_mrd_wait_i`   | tMRD           | 8       |
| `t_rp_wait_i`    | tRP            | 8       |
| `t_rfc_wait_i`   | tRFC           | 16      |

### DDR2 Sequence

Mirrors LiteDRAM's DDR2 PHY init (the reference proven on the Nexys A7 board):

1. Assert `dfi_init_start_o`; wait `dfi_init_complete_i` (the PHY runs its own DLL-lock / IO training), then wait tINIT.
2. Precharge All.
3. EMRS in JEDEC order EMRS(2) then EMRS(3) then EMRS(1) — all defaults 0.
4. MRS(0) + DLL reset (`MR0.VAL | 0x100`; reset default `0x533` = BL8/CL3/tWR3/DLL_RESET); wait tDLLK.
5. Precharge All.
6. Auto Refresh x2 (each followed by tRFC).
7. MRS(0) without DLL reset (`MR0.VAL`, reset default `0x433`) — clears the reset bit.
8. EMRS(1) + OCD default (`0x380`) then EMRS(1) + OCD exit (`0x000`).
9. `init_done_o = 1`.

The DDR2 MR values are CSR-backed (`MR0..MR3.VAL`; MR0 reset `0x433`, MR1 `0x0000`, MR2/MR3 `0x0000`) with the OCD default (`0x380`) ORed in by the sequencer; software may retune them before an `init_restart`.

### LPDDR2 Sequence (fully functional)

Per JESD209-2F power-up and mode-register configuration:

1. Assert `dfi_init_start_o`; wait `dfi_init_complete_i`; tINIT settle.
2. MRW(MR63) = Reset (OP don't-care).
3. MRW(MR10) = `0xFF` ZQ Init Calibration.
4. MRW(MR1) = `LP_MR1_OP` (reset `0x23`, BL8 / nWR3), MRW(MR2) = `LP_MR2_OP` (reset `0x01`, RL3 / WL1), MRW(MR3) = `LP_MR3_OP` (reset `0x02`, DS 40 ohm).
5. `init_done_o = 1`.

Only MR1/MR2/MR3 update the CL/CWL/BL decode shadow; MR63/MR10 are issued to the DRAM but not shadowed (they exceed the 5-bit shadow index). The MR index (MA, up to MR63) and data (OP) are carried packed as `{MA[5:0], OP[7:0]}` in the ROW request field, so `mc_xddr2_cmd_formatter` can build the full LPDDR2 CA MRW word — a 3-bit bank port alone could not reach MR10/MR63.

### Memtype Selection

`memtype_i` (from the PHY_TIMING CSR: 0 = DDR2, 1 = LPDDR2) chooses the sequence at runtime. After the shared DFI-init step, DDR2 branches to `S_PREA1` and LPDDR2 to `S_L_RESET`.

### Status Outputs

| Signal             | Purpose                                        |
|--------------------|------------------------------------------------|
| `dfi_init_start_o` | High after leaving reset                        |
| `init_busy_o`      | High until the FSM reaches `S_DONE`             |
| `init_done_o`      | Asserted at `S_DONE`                            |
| `zqcl_req_o`       | Tied off — DDR2 has no ZQCL                      |

### Runtime Restart

Writing `CTRL.init_force_restart` re-runs the init chain at runtime. With `CTRL.restart_quiesce_en = 0` (reset) the chain re-runs at once. Demand is held until `init_done` returns (BUG-016), but the chain's precharge-all closes the DRAM rows without clearing the controller's bank image, so a restart with a row open loses writes. The contract (Micro Architect, 2026-12-21, memory-controllers BUG-018): restart only an idle controller, where idle means no transaction in flight and every row closed. Stopping traffic is not enough, because the last rows stay open; a refresh closes every row before it issues, so with all-bank refresh enabled, stop traffic, wait for the outstanding responses, then wait two refresh intervals. No status bit reports it. A build with `RESTART_QUIESCE = 1` (default 0) honors `CTRL.restart_quiesce_en = 1`: `init_done` drops, demand stops, the pick core closes every open bank through its normal precharge path, and `pumice_core`'s in-flight counters wait until every issued read has returned and every committed write has drained to the DFI plane (`g_rq` in `pumice_core.sv`). Only then does the sequencer restart (`S_QUIESCE`). Queued transactions are kept and complete after the re-init (memory-controllers MC-041; `test_pumice_restart_quiesce.py`).

`CTRL.init_start` and `INIT_TUNING` are not read by the current RTL; init starts on its own after reset.

---

## Power-down (removed)

The optional `powerdown_ctrl` FUB (idle-detect into precharge power-down or self-refresh) was never wired into the default `pumice_core` build and was removed on 2026-10-11 with no replacement block. No module in the current hierarchy drives CKE low for power-down or issues SRE/SRX; low-power entry is a scheduler maintenance concern still to be designed.

### Scope / TODO

Precharge power-down, self-refresh, Deep Power Down (LPDDR2), per-rank power-down, and `dfi_dram_clk_disable` control are all open TODOs. The `CTRL.pwr_req_*` fields exist in the CSR map but are not read. When they land they belong in the scheduler plane's maintenance path, not in a standalone FUB.
