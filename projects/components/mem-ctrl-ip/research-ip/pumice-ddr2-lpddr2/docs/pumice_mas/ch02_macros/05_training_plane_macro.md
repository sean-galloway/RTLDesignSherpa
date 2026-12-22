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

# Training plane macro — `mc_training_plane` instantiation

**Module:** `mc_training_plane` (common IP)  
**Location:** `projects/components/mem-ctrl-ip/common-ip/rtl/macro/mc_training_plane.sv`  
**Category:** Plane-4 macro in `pumice_core` (maintenance traffic for LPDDR2)  
**Instance:** `u_train_plane` (`rtl/top/pumice_core.sv:1296-1339`)  
**Child FUBs (pumice build):** `mc_lpddr2_zq_ctrl` (`u_zq`, slot 0) + `mc_lpddr2_dq_cal` (`u_lp_cal`, slot 1), around `mc_training_shell` (`u_shell`: one-active `trn_cmd` mux and the mc_clk/dfi_clk CDC)  
**Status:** implemented and FUB-tested (ZQ control, DQ calibration)

> The plane is documented in [common_mas chapter 5: `mc_training_plane`](../../../../../common-ip/docs/common_mas/ch05_training_plane/01_mc_training_plane.md). Until 2026-10-11 pumice reached the shell through its own `pumice_training_plane` wrapper around pumice-local `pumice_zq_ctrl` / `pumice_lp_cal`; those FUBs moved into common-ip as `mc_lpddr2_zq_ctrl` / `mc_lpddr2_dq_cal`, the plane now composes them itself, and the wrapper was removed. `pumice_core` builds the plane with `NUM_SLOTS = 2`, `BKW = BKW`, `ROW_WIDTH = ROW_WIDTH`, `EXTRA_WIDTH = 1`, `CAL_DATA_WIDTH = DFI_DATA_WIDTH`, and `HAS_LP_ZQ = HAS_LP_DQ_CAL = HAS_LPDDR2` (`pumice_core` parameter, default 1; a DDR2-only build sets 0 and the plane's `g_no_zq` / `g_no_dq_cal` branches tie both clients off).

## Purpose

LPDDR2 needs two kinds of calibration traffic that DDR2 simply doesn't have:
periodic ZQ calibration (ZQCS/ZQCL — LPDDR2 has no dedicated command, so both
are MRW writes to MR10) and DQ calibration (MRR reads of MR32/MR40 against
which firmware sweeps the PHY read-delay taps). Both are maintenance-class:
they need the bus to themselves, they can wait, and they must never invent
their own command encodings. This plane is where they live.

`mc_training_plane` holds the two FUBs, muxes both onto the single
`trn_cmd` maintenance channel into the scheduler plane's arbiter, and (in
`mc_training_shell`) owns all of the mc_clk/dfi_clk clock crossing for the
read-aligner calibration sideband. Run gating (`init_done && memtype ==
MEMTYPE_LPDDR2`) lives inside the two FUBs, not in the plane — the plane is
wiring and arbitration.
With `memtype_i = MEMTYPE_DDR2` both FUBs are inert at run time: no ZQ pin, no MRR. With `HAS_LPDDR2 = 0` they are not built at all.

The DQ-vs-tap sweep itself deliberately stays outside the core (the scoria/
andesite doctrine: cores are DFI-clean, no FPGA-primitive logic). The plane
exposes `cal_start`/`cal_abort` CSRs and the MRR engine; board firmware walks
the taps and compares each lane against patterns A/B.

## FUBs

| FUB             | Role |
|-----------------|------|
| `mc_lpddr2_zq_ctrl` | Periodic ZQ calibration. Counts down `zq_interval`, requests the arbiter on expiry, holds the post-grant bus-quiet window (`t_zqcs`/`t_zqcl`) that comes back as `cal_busy`. Mode-C deferral holds the request under sustained demand and escalates an overdue deferral to ZQCL. |
| `mc_lpddr2_dq_cal`  | One-shot DQ-calibration sequencer. On `cal_start`: MRR to MR32, capture the first return beat, wait `t_mrr`, MRR to MR40, capture, done. Sticky `cal_done`/`cal_err`; abort via `cal_abort`. |

## The One-Active Mux

Both FUBs want the same `trn_cmd` channel, so the plane arbitrates: ZQ wins,
because it is periodic maintenance with a real expiry behind it, while DQ
calibration is a firmware-initiated one-shot that can wait a few hundred cycles
without anything drifting. ZQ sits on shell slot 0 and DQ calibration on slot
1, and `mc_training_shell` selects the lowest-numbered requesting slot; the
channel payload is just the selected FUB's payload, with one wrinkle — the
command kind, carried as the slot's extra bit:

| `trn_cmd_*` output | ZQ selected (slot 0)  | DQ cal selected (slot 1) |
|--------------------|-----------------------|------------------------|
| `trn_cmd_op_o`     | `w_zq_op` (always `OP_MRS`) | `OP_MRS`         |
| `trn_cmd_row_o`    | `{4'd0, MR10, OP}` (`0x56` ZQCS / `0xAB` ZQCL) | `{4'd0, MA, 8'd0}` (MR32=32 / MR40=40, OP=0) |
| `trn_cmd_mrr_o`    | `0` (MRW)             | `1` (MRR)              |
| `trn_cmd_bank_o`   | `0`                   | `0`                    |

Grant is returned to the selected slot only: `slot_grant_o[g] =
slot_req_i[g] && trn_cmd_grant_i && (w_sel == g)`. The arbiter passes the granted op verbatim onto the command
output — neither the mux nor the arbiter re-encodes maintenance commands.

**Port ownership (memory-controllers BUG-015, 2026-12-17).** The slot
priority alone does not keep the two clients apart: once a ZQ MRW is granted
its tZQCS / tZQCL hold runs with the port free, and a DQ calibration runs
two MRRs with a `t_mrr` gap between them. Until BUG-015 the scheduler kept
them apart by refusing the maintenance grant while `maint_busy_i` was high,
which also starved the DQ calibration (below). The plane now does it at the
source with an owner register, `r_own_zq` / `r_own_lp` / `r_own_hold`
(`mc_training_plane.sv:204-248`):

- a ZQ request may take the port only outside a DQ calibration (`w_lp_busy`,
  `CAL_WAIT_GRANT32` through the MR40 readout);
- a DQ-calibration MRR may take the port only outside the ZQ hold
  (`zq_busy_o`);
- ZQ keeps its priority when both are free;
- only the owner's request reaches the shell (`w_zq_req_own`,
  `w_lp_req_own`), so the request and its payload cannot change under the
  scheduler's one-cycle-early override decision (MC-043 `REC_LOCK`);
- the owner is released by its grant, or when its request drops (a
  `cal_abort`), and no new owner is taken in the following cycle, the one
  cycle in which the ZQ FUB's registered request is still high and
  `zq_busy_o` is not yet up.

The owner register costs one cycle of request latency per maintenance
command.

## External Boundaries

- **Maintenance channel out (to `mc_scheduler_plane`'s `maint_*` slot):** `trn_cmd_req_o`,
  `trn_cmd_op_o`, `trn_cmd_bank_o[BKW-1:0]`, `trn_cmd_row_o[ROW_WIDTH-1:0]`,
  `trn_cmd_mrr_o`; `trn_cmd_grant_i` back. The FUBs build an 18-bit row
  `{4'd0, MA[5:0], OP[7:0]}`; the plane narrows it to `ROW_WIDTH`, which at
  14 drops only the four zero bits (`mc_training_plane.sv:259`). Wired in
  `pumice_core.sv:1265-1277` (`maint_col_i` tied `'0`, `cal_busy_o` onto
  `maint_busy_i`, the scheduler's own `zq_req_i` tied 0: LPDDR2 ZQ is an
  MRW on this maintenance slot). Pumice's pick core is `mc_cmd_arb_bank`
  (BANK_PICK); it serves maintenance as a registered override after refresh
  and ZQ, and grants it only while every bank is activate-ready and no tRFC
  or ZQ recovery is running (`w_maint_safe`,
  `common-ip/rtl/fub/mc_cmd_arb_bank.sv:1612-1619`, `:1672`, `:2123`).
  `maint_busy_i` blocks demand only; it is not a term of the grant
  (memory-controllers BUG-015) — see
  [ch02/26](../ch02_blocks/26_cmd_arb_bank.md) and
  [ch04/05](../ch04_apb_config/05_training_interface_contracts.md).
- **Demand in:** `demand_i`, driven by `pumice_core` as
  `(|w_wr_sch_v) || (|w_rd_sch_v)`: any schedulable record in either record CAM (a write record whose next burst's data has landed, or a live read record)
  (`pumice_core.sv:1309`; wired since 2026-10-29, pumice ISSUE-021). It
  feeds the ZQ block's Mode-C deferral.
- **CSR controls in (from `pumice_top` hwif):** `zq_en_i`, `zq_defer_en_i`,
  `zq_interval_i[31:0]`, `t_zqcs_i[15:0]`, `t_zqcl_i[15:0]`,
  `zq_overdue_max_i[12:0]`, `cal_start_i`, `cal_abort_i`,
  `t_mrr_i[15:0]`, `t_readout_i[15:0]` — the `CAL_*` register block
  (§4.2). Config-drive, like every other CSR field: no staging, no
  quiet point.
- **DFI-plane calibration sideband (dfi_clk domain):** `cal_expect_o` down
  to the read aligner, `cal_data_i`/`cal_valid_i` back with the captured
  beat. See [ch02/18](../ch02_blocks/18_rd_data_path.md).
- **Telemetry out (CAL_STATUS and MRR data registers):** `cal_busy_o` (`zq_busy_o ||` the DQ-cal
  FUB's busy, which is high in every state but `CAL_IDLE`; `mc_training_plane.sv:322`), `cal_done_o`/`cal_err_o` (sticky), `mrr32_data_o`/
  `mrr40_data_o` (full DFI read width each), `zq_busy_o`, `zq_overdue_o`,
  `zqcs_total_o[15:0]`.

## CDC Discipline

All mc_clk/dfi_clk crossing for the calibration sideband lives in
`mc_training_shell`, using the repo's standard cells:

- `cal_expect_o` crosses down through `sync_pulse` (`SYNC_STAGES = 3`, `mc_training_shell.sv:90`) — a single
  mc_clk assertion from `mc_lpddr2_dq_cal` becomes exactly one dfi_clk pulse,
  which arms the aligner sideband.
- Captured data crosses up through `cdc_synchronizer` (`WIDTH =
  CAL_DATA_WIDTH`, `FLOP_COUNT = 3`, `mc_training_shell.sv:99`). This is safe because the aligner holds the
  captured beat stable until the next arm — a multi-flop synchronizer is
  sufficient, no handshake required.
- `cal_valid_i` crosses up through `sync_pulse` so the mc_clk-side FSM sees
  a single-cycle "data landed" strobe.

## Parameters

| Parameter        | Pumice value | Meaning                              |
|------------------|--------------|--------------------------------------|
| `NUM_SLOTS`      | 2            | Shell slots: ZQ (0) and DQ cal (1). |
| `BKW` / `ROW_WIDTH` | core `BKW` / `ROW_WIDTH` | Maintenance bank/row field widths. |
| `EXTRA_WIDTH`    | 1            | Per-slot extra bit = MRR flag. |
| `CAL_DATA_WIDTH` | `DFI_DATA_WIDTH` (128 default) | Full DFI read-data width; sizes `cal_data_i`, `mrr32_data_o`, `mrr40_data_o`, and the up-synchronizer. |
| `HAS_LP_ZQ` / `HAS_LP_DQ_CAL` | `HAS_LPDDR2` / `HAS_LPDDR2` (default 1) | Build both LPDDR2 clients. |

: Table M5.1: `mc_training_plane` parameters bound by `pumice_core`

## Tests

The training plane and both clients are common-ip. `common-ip/dv/tests/macro/test_mc_training_plane.py`
drives the plane on its own: periodic ZQCS and its hold window, the Mode-C
deferral through `demand_i` with both ZQCL escalations, the run gating, and
one DQ-calibration shot (MRR32, expect pulse, captured beat, MRR40, done).
`common-ip/dv/tests/fub/test_mc_lpddr2_zq_ctrl.py` covers the ZQ FUB. Both
stand in for the scheduler with their own grant, so neither exercises the
grant rule of `mc_cmd_arb_bank`.

The pumice core-level testbench does not drive calibration:
`pumice_core_tb_top.sv` ties `zq_en_i`, `cal_start_i` and the other training
inputs to 0 (`dv/tb/pumice_core_tb_top.sv:279-281`). The directed tests that
used to sit in this area (`test_pumice_scheduler_plane.py`,
`test_pumice_zq_ctrl.py`, `test_pumice_lp_cal.py`) were removed from the
pumice area on 2026-10-13. Since 2026-12-17 the plane runs against the real
BANK_PICK grant at the top level: `dv/tests/top/test_pumice_lpddr2_dq_cal.py`
(and granite's `test_granite_lpddr2_dq_cal.py`, through the shared
`dv/tbclasses/lpddr2_cal_checks.py`) runs a calibration idle and under
traffic, periodic ZQ beside repeated calibrations with the maintenance-port
contract checked every cycle, and the `CAL_CTRL` single-pulse writes
(memory-controllers BUG-015, BUG-017).

## Open Questions / Future Work

- **DQ calibration against the BANK_PICK grant rule (history, fixed
  2026-12-17).** `mc_lpddr2_dq_cal` raises its busy in every state but
  `CAL_IDLE`, including `CAL_WAIT_GRANT32` / `CAL_WAIT_GRANT40`
  (`common-ip/rtl/fub/mc_lpddr2_dq_cal.sv:234`). The plane ORs it into
  `cal_busy_o` (`mc_training_plane.sv:322`) and `pumice_core` drives
  `maint_busy_i` from it (`pumice_core.sv:1272`). Until memory-controllers
  BUG-015, `mc_cmd_arb_bank` also required `maint_busy_i` low for the
  maintenance grant, so a DQ-calibration request on an LPDDR2 pumice was
  never granted and no closed row could be opened until `CAL_CTRL.cal_abort`
  returned the FUB to `CAL_IDLE`. The fix drops the term from `w_maint_safe`
  (`common-ip/rtl/fub/mc_cmd_arb_bank.sv:1612-1619`), as on the per-entry
  arbiter (`mc_cmd_arb_frfcfs.sv:2291-2294`), keeps the demand block while
  it is high (`:896`, `:1850`), and moves the separation of ZQ and DQ
  calibration into the port ownership above.
- **Maintenance drain (history, fixed 2026-12-21, memory-controllers
  ISSUE-023).** A maintenance request used to wait for a refresh or the page
  policy to close the rows, and a refresh could issue inside a ZQ hold. The
  arbiter now closes the rows itself and keeps the hold quiet.
- **Multi-rank ZQ overlap.** Pumice board targets are single-rank, so a
  shared-ZQ-resistor overlap policy is untested; `mc_lpddr2_zq_ctrl` has no
  per-rank loop yet.
- **Temperature-driven refresh.** The MRR engine makes MR4 reads possible,
  but tREFI derating on temperature class is not built.
- **Self-refresh-exit ZQCL.** Pumice has no power-down path (`powerdown_ctrl` was removed), so
  no ZQCL-on-self-refresh-exit trigger exists.
