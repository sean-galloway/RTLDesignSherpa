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

# Init Sequencer, Mode Registers, ZQ Calibration and Power-Down

Three common-ip blocks, all built and all written first for scoria:
`mc_xddr3_init_sequencer`, `mc_xddr3_mode_register` and `mc_xddr3_zq_ctrl`.
In scoria the first two sit at core level and drive the scheduler plane's
external init port (`HAS_INIT_SEQUENCER = 0`, `HAS_MODE_REGISTER = 0`;
`scoria_core.sv:810-871`, `:939-940`, the command injection at `:1038-1042`),
as `gabbro_core.sv:991-1060`. The ZQ controller is in
`mc_xddr3_training_plane` (`mc_xddr3_training_plane.sv:98`), wired at
`scoria_core.sv:1150`.

## The init sequence is JEDEC's, verbatim

JESD79-3F specifies DDR3 power-up as a numbered sequence; the sequencer
follows it in the spec's order (`mc_xddr3_init_sequencer.sv:34-55`):

| Step | Requirement | Sequencer |
|-----------|--------------------------------------------------------------------|----------------|
| 1 | Power ramp with the VDD / VDDQ / VTT / Vref ordering constraints | board, not controller |
| 2 | After `RESET#` de-asserts, wait 500 us before CKE goes high | `RESET#` window, CKE low |
| 3 | Clocks stable at least max(10 ns, 5 tCK) before CKE; a NOP or deselect registered before CKE high | |
| 4 | CKE continuously high from then until tDLLK and tZQinit have expired | CKE latch |
| 5 | Wait tXPR = max(tXS, 5 tCK) after CKE high before the first MRS | `INIT_TIMING*` |
| 6 | MRS to MR2 | |
| 7 | MRS to MR3 | |
| 8 | MRS to MR1, DLL enabled | |
| 9 | MRS to MR0, DLL reset | |
| 10 | ZQCL | |
| 11 | Wait for both tDLLK and tZQinit | |
| 12 | Ready; `init_done` rises and demand starts | |

: DDR3 initialization, from JESD79-3F

**What DDR3 does not need, and DDR2 did.** No precharge-all, no double
auto-refresh, no OCD default / exit pair, and no second MR0 load: the MR0
DLL-reset bit is self-clearing (JESD79-3F 3.4.2.4). The DDR3 FSM is shorter
than the DDR2 one.

**`RESET#` is a pin, not a command.** The sequencer drives `dram_reset_n` and
holds a timed window; the core presents it as `dfi_reset_n` on the DFI command
interface (`scoria_core.sv:818`). CKE is likewise a latched level (`cke_o`,
added for gabbro); scoria now presents it on every rank and phase of
`dfi_cke`, as gabbro does (`scoria_core.sv:517`, `:819`; `scoria_top.sv:152`).
The sequencer's own header still says scoria leaves `cke_o` open
(`mc_xddr3_init_sequencer.sv:8`); that comment predates TASK-010.

**The MR order is MR2, MR3, MR1, MR0** and it is not sorted: MR1 carries DLL
enable and MR0 DLL reset, so the order encodes a dependency. Pumice once
programmed EMRS3 before EMRS2; benign, but wrong, and fixed to JEDEC's order.

**ODT during init.** ODT is high-impedance while `RESET#` is asserted, then
held statically low (if RTT_NOM is enabled) until init completes. Scoria
raises static ODT only after `init_done` (`scoria_core.sv:1307`, Chapter 3.7).

## Runtime restart

A rising edge on `init_restart` re-runs init. The sequencer has two behaviours
(`mc_xddr3_init_sequencer.sv:8-29`):

| `RESTART_QUIESCE` | Behaviour | Who |
|------------------------|----------------------------------------------------------------------------|----------|
| 0 | `RESET#` and CKE drop on the edge; anything in flight is cut off and the bank image still shows rows open. Safe only from an idle, precharged controller | scoria, every build (`scoria_core.sv:813`, `quiesce_done_i` tied 1 at `:832`) |
| 1 | `init_done` drops, the scheduler closes every bank through its normal PRE path, the sequencer waits for all banks closed and no read outstanding, then drops `RESET#` | gabbro |

: Init restart behaviours

`mc_scheduler_plane` accepts `RESTART_QUIESCE` only with
`SCHED_CORE = BANK_PICK`, an external init sequencer and one rank
(`mc_scheduler_plane.sv:374-377`). So the FR-FCFS core cannot have a quiescing
restart: TASK-010 did not deliver one, and scoria keeps the plain restart, as
its header says (`scoria_core.sv:61-65`): restart only while the controller
is idle. Scoria does not wire the quiescing restart in its BANK_PICK build
either; the parameter is not passed to the sequencer or the plane in any
build.

## Mode register shadow

`mc_xddr3_mode_register` holds MR0 .. MR3 per rank, written by the sequencer
during init, and decodes the live values the rest of the controller uses:

| Output | DDR3 source | RTL |
|-------------|---------------------------------------------|------------|
| `bl_o` | MR0[1:0]: `00` BL8, `01` on the fly (decoded 8), `10` BC4 (4) | `mc_xddr3_mode_register.sv:135-150` |
| `cl_o` | MR0 CL field | |
| `cwl_o` | MR2[5:3] + 5; independent of CL | `mc_xddr3_mode_register.sv:197-202` |
| `al_o` | MR1[4:3]: 0, CL - 1, CL - 2 | `mc_xddr3_mode_register.sv:208` |

: Mode register decode

Scoria returns `cl_o`, `cwl_o` and `bl_o` to software as the read-only
`TIMINGS_CL_CWL_WR.CL`, `CWL` and `bl_dec` fields (`scoria_core.sv:863-865`,
`scoria_top.sv:280-282`), a cross-check of what the init sequence actually
wrote. `al_o` is not used (`scoria_core.sv:866`).

Its hot-update request (`mr_req_o`) is left open and its grant tied 0
(`scoria_core.sv:858-859`): there is **no runtime MRS path**. An MR change goes through an init re-run with new MR CSR values. This
is why MPR read leveling and a mid-traffic MR1 write-leveling toggle are not
available (Chapter 3.6).

## ZQ calibration

ZQCL closes init (step 10) and tZQinit gates readiness. Outside init the
controller issues ZQCS, the short calibration, periodically. ZQCS is
**maintenance traffic**: issued on an interval no host asked for, competing
with demand, which is the same shape as refresh.

`mc_xddr3_zq_ctrl`:

- holds the ZQCS interval as a runtime CSR (`ZQ_INTERVAL`);
- raises `zq_req` to the scheduler's ZQ port and waits; it never preempts;
- enforces tZQCS by starting the next interval late, not by blocking traffic,
  while the pick core blocks commands inside tZQCS after the grant;
- counts issued calibrations (`ZQ_STATUS`, `ZQ_OBS_INTERVAL`) so the interval
  is measured, not assumed;
- carries the **placement policy** `ZQ_CFG.placement` (TASK-001 Mode C):
  0 = request at interval expiry; 1 = defer under sustained demand, up to
  `ZQ_CFG.overdue_max` cycles (0 = uncapped), then request regardless; 2
  reserved (`mc_xddr3_zq_ctrl.sv:28-33`). **Placement 1 has no effect today:**
  `mc_xddr3_training_plane` ties the FUB's `demand_i` to 0 under a comment
  that says the FUB does not use it (`mc_xddr3_training_plane.sv:104`), so
  the defer branch never engages and placement 1 behaves as placement 0, in
  scoria and in gabbro. Earlier editions described it as working. The fix is
  a demand input on the training plane fed from the scheduler's demand term
  (scoria already computes one for refresh, `scoria_core.sv:880`); it is filed
  as memory-controllers BUG-008 (Chapter 6.5), not made here.

The never-preempt rule is settled from three controllers that agree (LiteDRAM
DDR2 refresh, LiteDRAM DDR3 ZQCS, pumice refresh); Chapter 6.4 keeps the
record.

## Power-down and self-refresh: not issued

DDR3 offers precharge and active power-down and self-refresh through CKE;
LPDDR3 adds deep power-down. Scoria issues none of them, by decision. The
reference controller that passes memtest on this board (LiteDRAM's generated
DDR3 core) has no power-down or self-refresh engine either: CKE is a CSR bit
raised during init. `s7ddrphy` implements no DFI low-power interface.

Before TASK-010 scoria kept `scoria_powerdown_ctrl` and
`scoria_dfi_signal_pack` uninstantiated as a starting point for LPDDR3
power-down (scoria TASK-003). TASK-010 deleted both, as pumice did with its
copies on 2026-10-11: if power management returns it is a scheduler
maintenance concern in common-ip, not a standalone FUB. That decision must be
re-made on LPDDR3's own terms the moment an LPDDR3 device is in scope, because
for a mobile part self-refresh is the normal idle state. The `CTRL.pwr_req_*`
bits remain in the RDL and drive nothing.

The DFI v3.1 low-power request ports (`dfi_lp_ctrl_req`, `dfi_lp_data_req`)
are not present on `mc_dfi_3p1_plane` or `scoria_top`; earlier editions
required them as exposed ports, and that requirement is withdrawn with the
power-down pair. If a future PHY needs them, the rule stands: an
unacknowledged request times out and reports, never blocks.
