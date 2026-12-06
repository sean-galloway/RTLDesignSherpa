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

# Bank and Global Timers (`mc_bank_timers`, `mc_bank_timer`, `mc_global_timers`)

**Location:** `common-ip/rtl/fub/` / **Parent:** `mc_scheduler_plane` / **Status:** built

> **Owned by common-ip.** Signal-level description:
> `common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md`.
> Proofs: `formal/mc_common/mc_bank_timer`, `mc_bank_timers`, `mc_global_timers`.

## `mc_bank_timer` and `mc_bank_timers`

One FSM-free timer set per `(rank, bank)`, stamped by `mc_bank_timers`: tRCD,
tRAS, tRC, tRP and a precharge-block timer (tRTP after RD, tWR after WR), each
preset on its event strobe and counting down to zero; a row-open register and
one auto-precharge bit. The `safe_act/rd/wr/pre` outputs are a combinational
AND of the timers behind one register stage. Per-bank width is `BANK_TW`; a CSR
value above the width arms the out-of-range guard rather than being enforced
short (memory-controllers ISSUE-010).

**DDR3 notes.** At the board point (DDR3-800, `aclk` 100 MHz) every per-bank
timing is a small count of `aclk` cycles (the `scoria_csr` resets: tRCD 3,
tRP 3, tRAS 5, tRC 6, tWR 5, tRTP 2), and tWR / tWTR are
programmed command-to-command (WL + BL/2 + the JEDEC term), as gabbro's
`T_*` defaults document (`gabbro_core.sv:134-138`). The bank timers see the
REF only through the pick core's precharge-then-REF sequence; tRFC is the pick
core's own counter.

## `mc_global_timers`

Rank-global tFAW and tRRD, and the shared data-bus turnarounds tWTR, tRTW and
tCCD. All five readiness flags are registered from the next state of their
counters, not the current one (the fixed form that closed pumice ISSUE-018),
so a consumer may AND them into its pick directly.

**DDR3 notes.** tCCD is 4 nCK for both BL8 and on-the-fly BC4, which at 1:4 is
one DFI clock cycle. Under on-the-fly BC4 the turnaround terms keep their BL8
values (MC-037, Chapter 3.2), so this block needs no BC4 term.
`w_t_rtw_eff` is floored at integration so a write never lands inside the
controller's own read window, and tCCD is clamped to at least `BURST_WORDS`
(`scoria_top.sv:374-388`, `scoria_core.sv:423-427`; Chapter 1.3).

## History that travels with the common blocks

scoria found two real fire-stage bugs on its own copies, and both fixes live
in the common pick cores now: **scoria BUG-001** (two cross-bank ACTs
violating tRRD because the rank-global terms were sampled early; the final
safety gate re-validates `tfaw_ok` / `trrd_ok`) and **scoria BUG-002** (a
command inside the tZQCS window; the final gate holds every command for tZQCS
after a granted ZQCS).
