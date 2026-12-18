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

# Refresh Controller

`mc_xddr2_refresh_ctrl` (`common-ip/rtl/fub/mc_xddr2_refresh_ctrl.sv`, a child of `mc_scheduler_plane`) owns tREFI timing and refresh request accounting. It does not issue commands itself — it raises a request to the command arbiter, which serializes the precharge-then-REF sequence and pulses a grant once `REF` reaches the DFI bus.

## `refresh_ctrl`

### Purpose

Track the interval between mandatory refreshes and tell the scheduler when refresh is owed. JEDEC permits up to 8 postponed refreshes; `refresh_ctrl` uses an 8-deep accumulator plus a drain-quota mechanism so a batch of owed refreshes can be granted back-to-back.

### Interface

| Signal                    | Direction | Purpose                                              |
|---------------------------|-----------|------------------------------------------------------|
| `t_refi_i[15:0]`          | input     | Refresh interval in MC cycles (`TIMINGS_RFC_REFI.tREFI`) |
| `trefi_pb_i[15:0]`        | input     | REFpb interval (`REF_TIMING_PB.trefi_pb`; 0 = tREFI/8) |
| `refresh_burst_i[3:0]`    | input     | 1..8 REFs to drain per request cycle (`PHY_TIMING.refresh_burst`) |
| `refpb_mode_i`            | input     | 0 = REFab, 1 = REFpb; driven 1 only when `REF_CTRL.mode = 2` and memtype is LPDDR2 |
| `postpone_limit_i`, `pullin_limit_i` | input | `REF_CTRL.postpone_limit` / `pullin_limit` (0 = strict) |
| `demand_i`                | input     | Any read or write waiting; keys the postpone and pull-in decisions |
| `enable_i`                | input     | Gates tREFI counting; driven by `init_done`          |
| `refresh_req_o`           | output    | High while pending refreshes remain                  |
| `refresh_grant_i`         | input     | Pulsed by the arbiter when REF issues on the bus     |
| `refresh_drain_active_o`  | output    | High during a back-to-back drain burst               |
| `refresh_kind_o`          | output    | Registered REFab/REFpb selector                      |
| `refresh_bank_o`          | output    | Bank rotor value (valid in REFpb mode)               |
| `pending_refreshes_o`     | output    | Current accumulator value                            |
| `obs_*`                   | output    | Internal state harvested for CSR readout             |

### tREFI Counter and Pending Accumulator

`r_refi_cnt` counts down from `t_refi_i`. It only ticks while `enable_i` is high (i.e. after init completes); before that it is held reloaded at `t_refi_i`. On expiry it reloads and the pending accumulator `r_pending` increments by 1 (saturating at the JEDEC maximum of 8). Each accepted grant decrements `r_pending`. A simultaneous expiry and grant is a net-zero change. `refresh_req_o` stays high whenever `r_pending > 0`.

Saturating at 8 is JEDEC-conformant: the controller is expected to keep at most 8 postponed refreshes outstanding before it must catch up. If the system stays bandwidth-starved past 8 x tREFI, the counter saturates (a DRAM retention violation looming) rather than growing unbounded.

### Drain Quota

`r_burst_remaining` implements back-to-back draining. When the previous burst is fully drained and pending work exists, it (re)loads `min(refresh_burst_i, r_pending)`. Each grant decrements it. While `r_burst_remaining > 0` and `r_pending > 0`, `refresh_drain_active_o` is asserted, which the arbiter reads as "keep granting REF back-to-back without yielding to reads/writes". Setting `refresh_burst_i = 1` disables batching (one REF per tREFI).

### Postpone and Pull-in Credits

With `REF_CTRL.postpone_limit` above 0, a due refresh is withheld while demand is waiting until the backlog exceeds the limit (clamped to 7 so the JEDEC ceiling of 8 can always force it). With `REF_CTRL.pullin_limit` above 0, refreshes run ahead of tREFI while the controller is idle, banking up to the limit (clamped to 8) as credit; each later tREFI tick then consumes a credit instead of adding a pending refresh. Both reset to 0 (strict).

### REFpb Bank Rotor

`mc_scheduler_plane` sets `refpb_mode_i` when `REF_CTRL.mode = 2` and `PHY_TIMING.memtype` is LPDDR2 (`mc_scheduler_plane.sv:575`). Then the interval is `REF_TIMING_PB.trefi_pb` (0 derives tREFI/8), `r_bank_rotor` advances 0..`NUM_BANKS-1` on each REFpb grant and is exposed on `refresh_bank_o`, and the recovery is `REF_TIMING_PB.trfc_pb`. The rotor advances on the op being granted (`grant_was_pb_i` from the push-side command, pumice BUG-029). `REF_CTRL.mode` 0 (reset) and 1 select REFab; `REF_CTRL.perbank_supported` reads 1 when memtype is LPDDR2.

## Arbiter-Side Refresh Sequence

`refresh_ctrl` only raises `refresh_req` / `refresh_drain`. The precharge-then-REF sequence is performed by the pick core, `mc_cmd_arb_bank`, at refresh priority (below an init command and the restart-quiesce precharge, above ZQ, maintenance and demand). Refresh also ends a record lock (Ch 3.2):

1. While an affected bank has an open row (every bank for REFab, the rotor's bank for REFpb), precharge it.
2. Once the affected banks are precharged and safe and the previous REF's tRFC recovery has elapsed, issue
   `OP_REF` (or `OP_REFPB`) and assert `refresh_grant_o` to `refresh_ctrl`, decrementing the
   accumulator / drain quota. On each fired REF the arbiter loads a **tRFC
   down-counter** from `TIMINGS_RFC_REFI.tRFC` (`t_rfc_i`); while non-zero,
   ACT picks and further REFs are blocked (mission-mode refresh recovery —
   init-time refreshes wait `INIT_TIMING1.t_rfc_wait` separately).
3. Repeat back-to-back while `refresh_drain_active` is high (each REF spaced
   by tRFC), until the accumulator is drained.

This "wait until the banks are precharged" behavior is implicit in the core's readiness gating rather than an explicit bank-grant handshake. The detailed safety terms are in the common MAS ([chapter 4](../../../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md)).

## Notes and Scope

- **Self-refresh / power-down** are not implemented; the earlier optional `powerdown_ctrl` block was removed (see `05_init_power.md`).
- **PASR, DARP idle-bank-first selection and temperature-compensated tREFI** are not implemented (the PASR and TEMP_DERATE registers are not read). REFpb selection is a round-robin bank rotor.
- **REFab vs REFpb** for LPDDR2 is a runtime choice (`REF_CTRL.mode`); the reset is REFab.
- LPDDR2 periodic ZQ calibration is a training-plane client (Ch 3.9), not part of refresh.
