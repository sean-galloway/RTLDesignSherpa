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

# Build-Time vs Runtime

## The package: decision D3, superseded

Decision D3 (2026-09) gave scoria its own `scoria_pkg` with a one-bit
`{DDR3, LPDDR3}` memtype, rather than widening pumice's one-bit DDR2 / LPDDR2
enum. It said a shared family package would be worth the migration once a
third generation began. That happened: the family package is
`mc_common_pkg`, with a three-bit `memtype_e` covering DDR2 through LPDDR4
(`common-ip/rtl/includes/mc_common_pkg.sv:42-48`), the family `dram_op_e`
(`:60-76`) and the scheduler selectors `MC_SCHED_FRFCFS` /
`MC_SCHED_BANK_PICK` (`:136-137`). `scoria_pkg` re-exports it
(`scoria_pkg.sv:31-32`). D3 is superseded, by the outcome it predicted;
nothing in scoria carries a private type.

The only content `scoria_pkg` adds is the Genesys 2 board point, the
`SCORIA_G2_*` constants (`scoria_pkg.sv:34-50`), as gabbro has `GABBRO_*` in
`gabbro_pkg.sv`. The board harness and the simulation gate take their
defaults from them; `scoria_core` and the tops keep their own simulation
defaults.

## The rule: timings are runtime, geometry is build-time

Inherited from pumice and restated because it is the single most load-bearing
convention in the family:

**Every enforced timing is a runtime CSR.** Not a parameter. A timing compiled in
cannot be swept, and a controller whose timings cannot be swept cannot be
characterized — which is how a controller ends up with numbers nobody can
explain.

**Corollary — a runtime timing CSR is a count of `aclk` cycles, so its value
is bound to the MC clock frequency.** "Runtime" does not mean
"frequency-independent": the register holds cycles, not nanoseconds, and the
correct count changes when the clock does. A frequency change — retargeting
the build to a different `aclk` for timing margin, for example — invalidates
every cycle-counted CSR at once, and software must re-derive the whole set
from the JEDEC ns/nCK values before traffic resumes. Stale values violate
real DRAM timings and present as data corruption, not errors.

**Build-time is reserved for what cannot be runtime:** bus widths, the DFI gear
ratio, CAM depths, bank and rank counts. The test is whether changing it changes
the amount of hardware.

**These have values** fixed by the target design point in Chapter 2.4 and carried as `SCORIA_G2_*` in `scoria_pkg`: `DFI_RATE = 4` (the PHY's `nphases`), `NUM_BANKS = 8`, row width 15,
column width 10, DQ width 32, `NUM_RANKS = 1`. The DDR3-800 JEDEC timing set for
the part is tabulated there too, and those remain runtime CSRs initialized to
those values.

| Kind | Build-time or runtime | Examples |
|-------------|-----------------|--------------------------------------------------------------------------------|
| Bus and geometry | build | data width, address width, `NUM_BANKS`, `NUM_RANKS`, CAM depths |
| DFI gearing | build | `DFI_RATE`, which must equal the PHY's phase count |
| Memtype | **runtime** | `PHY_TIMING.memtype`: `MEMTYPE_DDR3` / `MEMTYPE_LPDDR3` |
| JEDEC timings | **runtime** | every command-spacing and recovery parameter |
| New DDR3 timings | **runtime** | `tZQinit`, `tZQoper`, `tZQCS`, `tWLMRD`, `tWLDQSEN`, `tWLO`, `tWLOE` |
| Pick core | build | `SCHED_CORE`: FR-FCFS or BANK_PICK |
| Policy selects | **runtime** | page policy, refresh mode (all-bank vs `REFpb`), ZQCS interval, and the TASK-001 mode selects — elastic refresh, TCR derate, ZQCS placement — with their thresholds (idle/demand streaks, `overdue_max`) |

: Build-time versus runtime

**Important — `DFI_RATE` must equal the PHY's phase count, set identically on
both sides.** This is inherited and it is not negotiable: a mismatch is not a
performance problem, it is a functional break, and it is the kind that presents
as data corruption rather than as an error.

## Where the values live

The build parameters are tabulated in Chapter 5.2, the runtime
mode CSRs in Chapter 5.3, and the full register map in Chapter 6.3.

**Note:** `tWLMRD`'s maximum is a scoria number, not a JEDEC one: JESD79-3F
declares it controller-dependent. It is a CSR timeout with
its own status bit (`WRLVL_TIMING1.t_wlmrd_max`, reset 4096;
`WRLVL_STATUS1.wrlvl_timeout`), so a leveling attempt that never reports is
distinguishable from one that reports no flip.
