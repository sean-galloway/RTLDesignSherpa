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

# Core Signal Contracts

## What a contract is here

A signal contract in this repo is a machine-checkable statement of what a signal is allowed to do: a term list with its defining RTL citation, the invariants between terms, and a decision table whose forbidden rows are marked `ILLEGAL`. The canonical methodology is `vault/handbook/design/signal-contracts-and-kmaps.md`; the shared generator machinery is `bin/kmaps/`. A future scoria kmap book will build its contract sheets from the anchors this chapter names.

## Post-RTL citation posture

This MAS is written after the RTL, so every contract below cites the RTL file and a named fence, assertion, or state list rather than a pre-RTL MAS page. When the kmap generator lands, its citation gate will diff the workbook against these anchors; a drift fails the run. The anchor map gives the contract domain, the RTL anchor, the formal suite where one exists, and the current verdict.

| Contract domain | RTL anchor | Formal suite (`formal/mc_common/`) | Verdict |
|--------------|--------------------------------|----------------------|-------------|
| Address decode | `mc_addr_mapper.sv`, `{rank,bank,row,col}` decode | `mc_addr_mapper` | PROVEN |
| DDR3 command decode | `mc_xddr3_dfi_cmd_formatter.sv:143-247`, DDR3 truth table | none | RTL fence |
| LPDDR3 CA encoding | `mc_xddr3_dfi_cmd_formatter.sv`, JESD209-2F Table 60 CA block | none | RTL fence |
| Column burst length (A12) | `mc_xddr3_dfi_cmd_formatter.sv:155-189`, A12 never driven | none | RTL fence |
| Maintenance request/grant | family doctrine 2; `mc_cmd_arb_frfcfs.sv:2146-2160`, `mc_cmd_arb_bank.sv:1268` | `mc_cmd_arb_frfcfs`, `mc_cmd_arb_bank` | PROVEN |
| Refresh interval/credit | `mc_xddr3_refresh_ctrl.sv:136`, `:192-196` | `mc_xddr3_refresh_ctrl` | PROVEN |
| ZQ calibration window | the pick cores' tZQCS hold in the final gate | `mc_cmd_arb_frfcfs` | PROVEN |
| Bank-timer spacing gates | `mc_bank_timer.sv`, `safe_act/rd/wr/pre` | `mc_bank_timer` | PROVEN |
| Global-timers next-state alignment | `mc_global_timers.sv`, next-state derivation | `mc_global_timers` | PROVEN |
| Read-CAM issue contract | `mc_rd_cmd_cam.sv`, issue-of-invalid-slot assertion | `mc_rd_cmd_cam` | ASSERTED |
| Return-ring input contracts | `mc_rd_return_ring.sv`, return-without-ticket / issue-while-empty | `mc_rd_return_ring` | ASSERTED |
| Write-CAM fill/commit/snarf | `mc_wr_data_cam.sv`, fill / commit / drain queues | `mc_wr_data_cam` | PROVEN |
| CDC staged-token invariant | `mc_dfi_cdc.sv`, write-burst-staged token FIFO | `mc_dfi_cdc` | PROVEN |
| Command-path no-pacing | `mc_dfi_3p1_cmd_path.sv`, structural holds only | none | MEASURED |
| Final-gate drop-not-hold | the pick cores' `w_out_safe` (`mc_cmd_arb_frfcfs.sv:598-608`) | `mc_cmd_arb_frfcfs` | PROVEN |
| Init MR ordering | `mc_xddr3_init_sequencer.sv:231-251`, state list | none | RTL fence |
| Write-leveling four-state telemetry | `mc_xddr3_wrlvl_ifc.sv`, state encoding and status outputs | none | RTL fence |

: Table 6.1.1: Anchor map, RTL anchors and formal verdicts

Anchors are the common-ip files scoria builds on; line numbers are as of 2026-12-05 and the generator's citation gate will re-pin them when it runs. scoria has no formal suite of its own any more: `formal/scoria/` proved the pre-promotion copies of these blocks (`scoria_cmd_arbiter.sby` with its `BUG001` nofix task, `scoria_refresh_ctrl.sby`, and the others), and after TASK-010 it tracks only its `Makefile`. The `formal/mc_common/` suites above carry the contracts forward. scoria's own integration (`scoria_core` wiring, the two DFI-side stages, the tRTW and tCCD floors) is covered by simulation only: the top suite (9/9 func) and the Genesys2 sim gate (6/6 func, four mutants killed), per the TASK-010 progress note.

## Contract: address decode

**Terms.** `axi_addr_i`, `bank_lsb_i`, `hash_en_i`, `hash_seed_i`, `rank_o`, `bank_o`, `row_o`, `col_o`.

**Invariants.**

1. The decode is injective inside the mappable range: two distinct word addresses never decode to the same `{rank,bank,row,col}` tuple (`a_injective` in `formal/mc_common/mc_addr_mapper`).
2. Equal word addresses decode identically (`a_deterministic`).
3. `row_o` and `rank_o` are invariant across legal `bank_lsb` values; only the bank/column split moves (`a_row_invariant`, `a_rank_invariant`).
4. An out-of-range `bank_lsb` clamps to `COL_WIDTH` (ROW_MAJOR) rather than producing an illegal slice (`a_clamp_*`).

**Decision table.** Rows where two different addresses alias, or where row/rank move with `bank_lsb`, or where an out-of-range `bank_lsb` produces a non-ROW_MAJOR decode, are `ILLEGAL`.

## Contract: DDR3 command decode and LPDDR3 CA encoding

**Terms.** `dfi_cs_n_o`, `dfi_ras_n_o`, `dfi_cas_n_o`, `dfi_we_n_o`, `dfi_bank_o`, `dfi_address_o`; `memtype_i` selects the encoding family.

**Invariants.**

1. For DDR3, the anchored truth table in `mc_xddr3_dfi_cmd_formatter.sv` enumerates exactly `NOP/ACT/RD/RDA/WR/WRA/PRE/PREA/REF/MRS/ZQCS/ZQCL`; every command the formatter issues is one of these rows.
2. Auto-precharge variants (`RDA`, `WRA`, `PREA`) are distinguished by the `AP` bit carried on `dfi_address_o[10]`, not by a separate pin.
3. For LPDDR3, the CA-bus word is bit-exact JESD209-2F Table 60, packed as `{w_ca_f, w_ca_r}` into `dfi_address_o`; `dfi_ras_n_o/cas_n_o/we_n_o` are held idle.
4. `dfi_odt_o` from the formatter is constant 0 (`:136`). `scoria_core` ORs a static ODT level (`odt_static_i & init_done`) after the plane, as gabbro does (`scoria_core.sv:1302-1323`; `gabbro_core.sv:1463-1487`); DDR3 dynamic ODT (RTT_WR) is applied by the device during writes and needs no controller term at one rank.
5. A12 is 0 on every column command; with MR0 `BL = 01` that would select BC4, so `BL = 01` is an illegal programming until MC-037 drives A12.

**Decision table.** One row per (op, memtype) pair; rows that decode to a command outside the anchored set are `ILLEGAL`. The minimized qualifier SOPs for this table will be the kmap book's command table when the generator lands.

## Contract: maintenance request/grant

**Terms.** `refresh_req_o` / `refresh_grant_i` of `mc_xddr3_refresh_ctrl`, `zq_req_o` / `zq_grant_i` of `mc_xddr3_zq_ctrl` (via `mc_xddr3_training_plane`), the `maint_*` slot, and the pick core's maintenance gating.

**Invariants.**

1. Family doctrine 2 applies in full: "Refresh, ZQ calibration, and their relatives are guests on the command bus. They raise a request, the scheduler grants them a window, and they wait their turn — they never preempt an in-flight host transaction."
2. `gnt` is exclusive: at most one maintenance source holds the bus in any cycle.
3. A refresh or ZQ calibration occupies the banks it touches for the operation's duration; the bank timers and the core's `w_out_safe` quiet window own those banks.
4. The maintenance slot is granted only with every bank idle (`mc_cmd_arb_frfcfs.sv:2151`, `mc_cmd_arb_bank.sv:1268`). A client that opens a row through the slot cannot close it through the slot under this rule (MC-040, Chapter 3.5).

**Decision table.** One row per (source, state) pair; rows where two sources hold `gnt`, or a source issues without `gnt`, or any command fires inside the ZQCS window, are `ILLEGAL`.

## Contract: refresh interval/credit

**Terms.** `t_refi_i`, `postpone_limit_i`, `pullin_limit_i`, `pending_refreshes_o`, `obs_pullin_credit_o`, `refresh_req_o`.

**Invariants.**

1. JEDEC permits at most 8 postponed refreshes; the backlog saturates at that ceiling (`a_pending_ceiling` in `formal/mc_common/mc_xddr3_refresh_ctrl`).
2. `POSTPONE_MAX = MAX_PENDING - 2 = 6` gives two refreshes of headroom: the request asserts at a backlog of 7 before the accumulator saturates at 8 (`a_headroom`).
3. Pull-in credit stays inside the JEDEC +-8 window (`a_pullin_ceiling`).
4. The REFpb bank rotor advances by exactly one per accepted REFpb and only then, mirroring the device's internal counter (`a_rotor_advances_on_refpb`, `a_rotor_holds_without_refpb`).

**Decision table.** Rows where `pending_refreshes_o > 8`, or where the rotor steps without a REFpb grant, or where a backlog past `POSTPONE_MAX` does not raise `refresh_req_o`, are `ILLEGAL`.

## Contract: ZQ calibration window

**Terms.** `zq_req_i`, `zq_grant_o`, `t_zqcs_i`, `stall_zq_o`, the arbiter's `w_out_safe` final gate.

**Invariants.**

1. JESD79-3F 3.10 forbids every command during the `tZQCS` window.
2. The pick core owns this obligation alone; `mc_xddr3_zq_ctrl` does not hold the window.
3. Proven on the FR-FCFS core in `formal/mc_common/mc_cmd_arb_frfcfs`; the BANK_PICK core holds `w_zq_busy` in `w_rank_busy` (`mc_cmd_arb_bank.sv:510-518`).

**Decision table.** Any row with a command issued inside the ZQCS window is `ILLEGAL`.

## Contract: bank-timer spacing gates

**Terms.** `safe_act_o`, `safe_rd_o`, `safe_wr_o`, `safe_pre_o`, and the timing CSR inputs `t_rcd_i`, `t_rp_i`, `t_ras_i`, `t_rc_i`, `t_wr_i`, `t_rtp_i`.

**Invariants.**

1. The gate cannot open early: the JEDEC windows are proven in `formal/mc_common/mc_bank_timer`.
2. The per-bank bound is JEDEC-exact: the counter loads `N-1` and the gate opens exactly `N` cycles after the command (since b409f364e, 2026-10-17; the 0.3 edition still said `N+1`), pinned by the `c_t*_exact` covers. The global windows below are exact as well.
3. Structural implications used by the arbiter: `safe_act => !row_valid`; `safe_rd || safe_wr => row_valid`; `safe_pre => row_valid`; `ap_pending => row_valid`.
4. `safe_rd == safe_wr` in this RTL; a consumer that treats them differently is wrong.

**Decision table.** Rows where a command fires while the matching `safe_*` is low, or where the spacing is less than `N`, are `ILLEGAL`.

## Contract: global-timers next-state alignment

**Terms.** `tfaw_window_ok_o`, `trrd_window_ok_o`, `twtr_global_ok_o`, `trtw_window_ok_o`, `tccd_window_ok_o`, and their `obs_*` shadows.

**Invariants.**

1. The block derives its next state once and feeds both the counter flops and the readiness flops from it; there is no second derivation to fall out of step (the FIXED-FORM property that closed pumice ISSUE-018).
2. The environment contract is exactly the published flags plus one cycle of the consumer's own compensation; no extra hidden term is required.
3. `formal/mc_common/mc_global_timers` proves `a_trrd`, `a_tfaw`, `a_tccd`, `a_twtr`, `a_trtw`: no window opens before `N`. The `c_*_exact` covers show each one can open at `N` (memory-controllers BUG-004).
4. The debug view matches the scheduler view cycle-for-cycle (`a_obs_faw`, `a_obs_trrd`, `a_obs_twtr`, `a_obs_trtw`, `a_obs_tccd`).

**Decision table.** Rows where the consumer obeys the flags and a JEDEC window is still violated are `ILLEGAL`.

## Contract: read-CAM issue contract

**Terms.** `issue_valid_i`, `issue_slot_i`, `sch_valid_o`, `r_valid[issue_slot_i]`.

**Invariants.**

1. This is an input contract, not a property of the block: it constrains whoever issues, not the CAM.
2. `mc_rd_cmd_cam.sv` carries a simulation-only assertion at the issue-of-invalid-slot check (`w_issue_fire && !r_valid[issue_slot_i]`).
3. `formal/mc_common/mc_rd_cmd_cam` takes the same statement as an assumption (`assume (!issue_valid_i || sch_valid_o[issue_slot_i])`) and proves ticket integrity and slot lifecycle under it.

**Decision table.** A row where `issue_valid_i` is high and the targeted slot is not valid is `ILLEGAL`.

## Contract: return-ring input contracts

**Terms.** `dfi_ret_valid_i`, `w_iq_rd_valid`, `issue_valid_i`, `w_empty`.

**Invariants.**

1. `assert (!(dfi_ret_valid_i && !w_iq_rd_valid))` — a return beat never arrives without a ticket in flight.
2. `assert (!(issue_valid_i && w_empty))` — a ticket is never issued while the ring is empty.
3. Both are environment contracts on the driver; `formal/mc_common/mc_rd_return_ring` restates them as assumptions and proves accounting, no-fabrication, and data integrity under them.

**Decision table.** Rows violating either invariant are `ILLEGAL`.

## Contract: write-CAM fill/commit/snarf ordering

**Terms.** `ins_valid_i/ready_o`, `wd_valid_i/ready_o`, `commit_valid_i/ready_o`, `cm_rd_valid_o/ready_i`, `snarf_probe_valid_i`, `snarf_hit_o`, `snarf_accept_i`.

**Invariants.**

1. A slot is not schedulable until it is fully filled; the scheduler view excludes not-yet-filled entries.
2. Commit is rate-matched: at most `WR_DRAIN_AHEAD` bursts sit in the drain queue, so a WR command cannot fire far ahead of its data.
3. Snarf returns the youngest matching filled entry; the snarf and commit streams share one BRAM read port with commit priority and a starvation limit.
4. `formal/mc_common/mc_wr_data_cam` proves burst framing (`a_burst_len`) and slot lifecycle (`a_ins_ready_implies_free`).

**Decision table.** Rows where a commit fires before fill completion, where snarf returns a stale entry, or where burst framing is violated are `ILLEGAL`.

## Contract: CDC staged-token invariant

**Terms.** `wd_valid_i`, `wd_last_i`, `wd_ready_o`, `pwr_staged_valid_o`, `pwr_staged_pop_i`.

**Invariants.**

1. A write burst crosses as data words plus, on the last word, a one-bit "burst staged" token in a second FIFO.
2. The command path pops one token per WR it accepts, so a WR command can never reach the PHY ahead of its data.
3. `formal/mc_common/mc_dfi_cdc` proves `a_no_extra_staged`: the PHY never pops more staged bursts than the controller completed.

**Decision table.** Rows where a token crosses without its data, or data crosses without its token, are `ILLEGAL`.

## Contract: command-path no-pacing

**Terms.** `cmd_valid_i`, `cmd_ready_o`, `wr_op_ready_i`, `rd_op_ready_i`.

**Invariants.**

1. `mc_dfi_3p1_cmd_path.sv` does not pace commands; all timing lives in the scheduler.
2. The only remaining holds are structural: a read may not issue unless the read aligner has a free slot, and a write may not issue unless its data has crossed and is staged.
3. TASK-007 measured the structural-hold profile; intentional pacing in the command path was removed because it compressed JEDEC spacing behind the hold.

**Verdict.** MEASURED, not formally proven as a contract. The property is that no timing-dependent hold exists in this path.

## Contract: arbiter final-gate drop-not-hold

**Terms.** `w_out_safe`, `bank_act_ready_i`, `tfaw_ok_i`, `trrd_ok_i`, `bank_rdwr_ready_i`, `twtr_ok_i`, `trtw_ok_i`, `tccd_ok_i`.

**Invariants.**

1. The final gate re-validates both per-bank readiness and rank-global windows (`tfaw_ok`, `trrd_ok`) at the cycle the command fires.
2. BUG-001 was the failure mode: an earlier sampling of the rank-global terms let two cross-bank ACTs violate `tRRD`. The fix adds the rank-global terms to `w_out_safe`.
3. The fix lives in both common cores and is proven with the core suites in `formal/mc_common/`; scoria's `nofix` task (`formal/scoria/cmd_arbiter`, `BUG001 = 0`) showed the failure mode on the old copy and was deleted with it in TASK-010.
4. scoria BUG-002 is the same shape for ZQ: the final gate drops a command inside tZQCS rather than letting it fire.
5. Every DDR3 mode keeps `w_fire_out == cmd_valid_o && cmd_ready_i` (pumice BUG-003): mode terms go in the pick or class masks, never as a hold that lets a rejected pick reach the FIFO.

**Decision table.** Rows where a command fires while any relevant `*_ok` or per-bank ready is low are `ILLEGAL`.

## Contract: init MR ordering

**Terms.** `init_cmd_valid`, `init_cmd_op`, `init_cmd_bank`, `init_cmd_row`, the init FSM state list.

**Invariants.**

1. DDR3 order is fixed by the state list: `S_D3_RSTN` → `S_D3_CKE` → `S_D3_XPR` → `S_D3_MR2` → `S_D3_MR3` → `S_D3_MR1` → `S_D3_MR0` → `S_D3_ZQCL` → `S_D3_LOCK` → `S_DONE`.
2. LPDDR3 order is `S_L_RESET` → `S_L_ZQ` → `S_L_MR1` → `S_L_MR2` → `S_L_MR3` → `S_DONE`.
3. MR0 load ORs in `DDR3_DLL_RESET = 16'h0100`; the shadow is written with the unmodified `mr0_i`.

**Decision table.** Rows where the MR order is violated, or where `RESET#` is re-asserted without `init_force_restart`, are `ILLEGAL`. With `RESTART_QUIESCE = 1` a restart also passes `S_QUIESCE` with RESET# and CKE high before the device is reset; scoria builds `RESTART_QUIESCE = 0` (`scoria_core.sv:813`), so on scoria the precondition "idle and precharged before `init_force_restart`" is a software obligation, not a hardware guarantee.

## Contract: write-leveling four-state telemetry

**Terms.** `wrlvl_result`, `wrlvl_result_valid`, `wrlvl_timeout`, `wrlvl_ever_done`, `wrlvl_state`, `strobe_i`, `prime_dq_i`.

**Invariants.**

1. The four observable outcomes are {never attempted, converged, timed out, swept with no flip}; each has a distinct encoding in the status registers.
2. "Never attempted" is the reset state (`WL_OFF`); a detector that has never fired must be representable.
3. Timeout is distinguishable from no-result: `t_wlmrd_max` is a controller-defined timeout with its own status bit (`wrlvl_timeout`).
4. The state machine has no delay-walk states; firmware performs the search. `tWLOE` is inert because only the prime DQ bit is sampled.

**Decision table.** Rows where timeout and no-result share an encoding, or where a search state appears in the state list, are `ILLEGAL`.

## Regenerating the workbook

There is no scoria kmap generator run yet. This chapter is the citation-ready anchor map for when one lands. Do not hand-edit a future `scoria_signal_contracts.xlsx`; it must be a build artifact of the generator, and the citation gate must fail the run if any RTL anchor drifts from the anchors named above.
