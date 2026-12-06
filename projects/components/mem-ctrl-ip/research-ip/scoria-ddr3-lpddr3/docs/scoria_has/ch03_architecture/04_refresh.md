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

`mc_xddr3_refresh_ctrl` (`common-ip/rtl/fub/mc_xddr3_refresh_ctrl.sv`) owns
tREFI timing and refresh accounting for DDR3 and LPDDR3. It does not issue
commands: it raises a request, and the pick core closes open banks, issues REF
and pulses the grant. Built; scoria wrote it (TASK-001 Modes A and B) and
gabbro TASK-001 promoted it to common-ip. In scoria it sits at core level
and drives the scheduler plane's external refresh port with
`HAS_REFRESH_CTRL = 0` (`scoria_core.sv:888-921`, `:941`), as
`gabbro_core.sv:1070-1106`.

## Mechanism

| Element | Behaviour | RTL |
|---------------|--------------------------------------------------------------------|---------------------------|
| tREFI counter | counts `t_refi_i` aclk cycles while `enable_i` (= `init_done`); each expiry adds one owed refresh | `:70`, `:74` |
| pending accumulator | up to 8 owed refreshes (JEDEC); a grant retires one | `MAX_PENDING` `:136`; `pending_refreshes_o` `:108` |
| postpone credit | under demand, withhold the request until the backlog exceeds `postpone_limit` (clamped to 6, `POSTPONE_MAX = MAX_PENDING - 2`, so the request rises one full tREFI before the JEDEC ceiling; the module header still says 7) | `:86`, clamp `:192-195` |
| pull-in credit | when idle, refresh ahead of tREFI and bank up to `pullin_limit` (clamped to 8) credits; a later tick consumes a credit instead of adding work | `:87`, `:196`, `:198-205` |
| drain quota | a request releases up to `refresh_burst` REFs back to back (`refresh_drain_active_o`) | `:72`, `:111` |
| REFpb rotor | LPDDR3: mirrors the device's bank counter, advancing only when a REFpb is granted onto the wire (`grant_was_pb_i`); holds through REFab | `:338-357` |

: Refresh controller mechanism

The demand input is the scheduler-level "any read or write waiting" term.
`gabbro_core.sv:1063-1068` ORs the store's valid vectors and head records;
scoria ORs the CAM store's per-entry valid vectors, which both pick cores see
(`scoria_core.sv:880`). The grant's kind (`grant_was_pb_i`, which advances
the REFpb rotor) is taken from the op the core pushes in the grant cycle
(`scoria_core.sv:886`); the retired `scoria_scheduler_plane` read the
command-FIFO head op there, which advanced the rotor correctly only by luck
of the FIFO contents.

**Idle is a sustained gap, not a blink.** CAM occupancy drops for a few cycles
between bursts; treating those as idle would release postponed refreshes
mid-stream. The baseline confirms idle over 16 cycles; Mode A makes the streak
a CSR.

## Refresh by memtype

| Memtype | Refresh | Controller setting |
|--------------|-------------------------------------------------------------|-----------------------------------|
| DDR3 | all-bank REF only, postpone / pull-in within 8 / 8 | `REF_CTRL.mode` all-bank; `refpb_mode = 0` |
| LPDDR3 | all-bank REF, or REFpb in the device's fixed round-robin; banks other than the one refreshing stay accessible | `refpb_mode = 1`, `REF_TIMING_PB` (tREFIpb, tRFCpb) |

: Refresh by memtype

The REFpb command carries no bank address: the controller cannot choose the
bank, only track which one the device will refresh next so the bank timers
block it. The old question "sequential or occupancy-aware order?" was
malformed and is struck (Chapter 6.4).

## TASK-001 modes (built)

Both modes are CSR-selected, reset off, and bit-identical to the baseline when
off. JEDEC's 8 / 8 credit ceiling is the hard limit in every setting.

**Mode A, demand-aware elastic refresh.** `REF_CTRL.elastic_en`, with
`pullin_idle_streak` (reset 16, the old constant) and
`postpone_demand_streak` (reset 1). Pull-in fires only after that many idle
cycles; postpone engages only under that long a demand streak.
`REF_STATS_POSTPONE` / `REF_STATS_PULLIN` count the events
(`mc_xddr3_refresh_ctrl.sv:91-93`, `:121-122`).

**Mode B, temperature-compensated refresh (TCR).** `REF_CTRL.tcr_en` and
`trefi_derate` (0 = 1x, 1 = 2x, 2 = 4x; 3 clamps to 4x) scale the tREFI reload.
A mid-interval change applies at the next reload (`:96-97`).

Formal: retention and accounting properties with both modes present were
proved in scoria's own area at TASK-001 close (2026-10-03); since the block's
promotion the proof lives in `formal/mc_common/mc_xddr3_refresh_ctrl`. The
per-bank retention property is re-derived for REFpb, not carried forward: the
interval any one bank sees is the all-bank interval times the bank count.

## Arbiter-side sequence

On a refresh request the pick core precharges open banks (one per cycle,
lowest ready bank first), then, with no bank open, nothing row-affecting in
flight and the previous tRFC elapsed, issues REF and pulses the grant. A tRFC
down-counter (tRFCpb for REFpb) then blocks ACTs and further refreshes. While
`refresh_drain_active` is high the core keeps granting REF back to back.

## What the refresh controller does not yet expose

`mc_xddr3_refresh_ctrl` has no "refresh soon" output: the request rises only
when a refresh is owed and not postponed. MC-038 (Chapter 3.8) adds one,
`ref_soon`, so the scheduler can drain writes into the coming tRFC window.
Planned (MC-038).
