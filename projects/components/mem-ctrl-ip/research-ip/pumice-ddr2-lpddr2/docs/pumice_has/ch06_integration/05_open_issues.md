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

# Open Issues and TODOs

Items where design choices are provisional or the design has a known gap, to
be reviewed before the HAS is promoted to formal status. Statuses were checked
against the RTL and the trackers on 2026-12-17. The work-item authority is
`vault/tracking/projects/components/mem-ctrl-ip/` (the pumice lanes and
`memory-controllers/`); this list is a reading aid, not a tracker.

## Open Issues

### 1. Narrow Transfers

The record store does not support narrow transfers (AxSIZE below the bus
width). There is no narrow packer on the pumice path (`mc_axi4_narrow_pack`
belongs to the retired `mc_axi4_plane`). **Decide** whether narrow support is
needed; until then a SoC must not issue narrow bursts to pumice.

### 2. Write Strobes

`wstrb` is carried with each write beat through the record plane's write data
pool to the DFI write mask, so partial writes are byte-masked, not
read-modify-written. **Confirm** the masking at the board geometry with a
directed partial-strobe test across a DRAM-burst boundary.

### 3. CSR Address Space Allocation

The config bus is a PeakRDL passthrough cpuif on `aclk` (no APB slave, no
separate `apb_pclk`). `CSR_ADDR_W = 12` provides a 4 KB register region.
**Confirm** the SoC's address map has 4 KB available for the cpuif window.

### 4. Inert CSR Fields

Several writable fields are not read by the RTL (§6.3): `SCHED_POLICY`
`order_mode` / `prio_sub` / `row_sel` / `col_sel` / `access_pref` / `qos_en` /
`age_thresh`, all of `SCHED_WR_WM`, `TIMINGS_CL_CWL_WR.CL` / `CWL` /
`tRFCpb`, the PASR registers, `INIT_TUNING`, and `CTRL.init_start` /
`soft_reset` / `pwr_req_*`. `STATUS_HISTORY` and `TEMP_DERATE_RANK0` are never
driven. The RDL descriptions now say which of these are not wired (the
2026-12-17 RDL cleanup also corrected the `PAGE_POLICY_CFG.policy_mode` text,
which had called mode 4 retired and the reset 0). **Decide** whether to retire
the inert fields in the RDL or wire them.

### 5. Self-Refresh and Power Down

Not implemented (the optional `powerdown_ctrl` was removed 2026-10-11). Any
block that adds self-refresh must precharge all banks first and enforce tXSNR
(DDR2, about 200 ns) / tXSR (LPDDR2) before the scheduler issues again.

### 6. Init Error Handling

`INIT_TUNING` (`zq_retries`, `init_timeout_ms`) is in the map but not read, and
`STATUS.init_error` is not driven. The init sequencer has no retry or timeout
path. **Decide** between fail-fast and retry, then wire or retire the fields.

### 7. CSR Write Atomicity

There is no `config_apply` strobe and no shadow. Software quiesces AXI traffic
before reprogramming timing or mode CSRs, and re-runs init
(`CTRL.init_force_restart`, optionally quiesced by `restart_quiesce_en`) to
apply MR changes. **Document** the software drain protocol in the driver
guide.

### 8. Multi-Rank

`NUM_RANKS` is a build parameter and the DFI `cs_n` / `odt` buses are sized
per rank, but the record plane discards the rank
(`mc_axi4_rec_plane.sv:480, 494, 702, 718`), so every command goes to rank 0.
A `NUM_RANKS > 1` build elaborates without an error. ODT is not driven
(`dfi_odt_o` is tied 0, `mc_xddr2_cmd_formatter.sv:140`). The Micro Architect
ruled on 2026-12-17 to keep the rank and carry it, not to guard it: "don't
drop rank; we will need it someday". The work is memory-controllers MC-050
(carry the rank through the records, per-(rank, bank) head records, and the
BANK_PICK core), into which ISSUE-022 was closed. Until MC-050 lands,
multi-rank is not supported.

### 9. ECC

Out of scope. ECC is expected at the SoC level or in a sideband wrapper.

### 10. DFI Training Sub-Interface

Pumice drives LPDDR2 ZQ calibration and MRR-based DQ calibration through the
training plane (§3.9). DFI 2.1 read / write leveling and gate training are not
driven; the board PHY (A7 DDR PHY) does not need them for DDR2-300.
**Confirm** with the PHY vendor before any silicon target.

### 11. AXI QoS

`AxQOS` is accepted and ignored. The record store and BANK_PICK have no QoS
term. **Decide** whether QoS is needed.

### 12. Multi-Master AXI

Single AXI port. Upstream arbitration is the SoC's job.

### 13. Counter Overflow

The `STALL_*`, `PAGE_STATS_*`, `SCHED_STATS_*`, `REF_STATS_*` and `OBS_ROW_HIT*`
counters are 32-bit, free-running and wrap modulo 2^32; read them as a delta
over a window shorter than the wrap. The PERF_* counters saturate and are
windowed by `PERF_CTRL.snap`.

### 14. Refresh-Collision Liveness at Tiny tREFI

Measured 2026-10-11 (pumice) and 2026-10-14 (granite), on the pre-record-store
controllers: the board refresh-pressure soak (`pumice_master.py --soak`, Nexys
A7, 75 MHz) wedged writes (`done=False`, no mismatches) in 5/5 rounds at
`tREFI = 0x40`, about 850 ns, far tighter than any real DDR2 tREFI. Default
and `0xFFFF` tREFI were clean. No tracker item exists and no re-run on the
record store has been recorded. **Re-run** the soak corner on the current
bitstream and file it if it reproduces.

### 15. Non-Quiescing Restart With Rows Open

A runtime restart on a build without `RESTART_QUIESCE` (the default) with a row
open loses writes: the init chain's precharge-all closes every DRAM row, but
the controller's bank image is not updated by it, so after init the pick core
issues columns to banks it believes open. The quiescing restart is the
supported path; no board flow restarts at runtime. Tracked as
memory-controllers BUG-018 (open, 2026-12-17). **Fix** by having init's
precharges clear the bank image, or force the quiesce whenever a row is open.

### 16. Maintenance Has No Drain; Refresh During Calibration

A maintenance request (LPDDR2 ZQ, DQ calibration) waits until every bank is
closed but does nothing to close them, so under steady row hits it waits on
the page policy or idle traffic. Refresh is not held off inside a ZQ hold or
a DQ-calibration sequence. LPDDR2 only; neither board build compiles it.
Tracked as memory-controllers ISSUE-023 (open, 2026-12-17). **Decide** whether
maintenance claims the bus as refresh does, and whether refresh defers to a
calibration in progress.

## Resolved or Retired

- **LPDDR2 DQ calibration never granted** (memory-controllers BUG-015). The
  BANK_PICK maintenance grant required the training plane's busy low, and the
  DQ calibration raises that busy while it waits for its grant. Fixed in RTL
  2026-12-17: the grant no longer reads it, and the training plane's
  port-ownership register keeps ZQ and DQ calibration apart (§3.9). The
  tracker item closes after the board pass.
- **Demand during init** (memory-controllers BUG-016). A build without
  `RESTART_QUIESCE` let a queued demand command fire between init commands.
  Fixed in RTL 2026-12-17: demand needs `init_done` on every build (§3.5).
- **`CAL_CTRL` command bits acting on any write** (memory-controllers
  BUG-017). `cal_start` / `cal_abort` were wired from the `swmod` strobe, so a
  write that changed only the ZQ enables started and aborted a calibration.
  Fixed in RTL 2026-12-17: both are `singlepulse` and act on the value
  written (§4.3).
- **`DFI_PHASE.gear_ratio` reset mismatch.** The field was writable, reset 2,
  and a `DFI_RATE` = 2 build had to write 1. Micro Architect CSR reset ruling,
  2026-12-17: it is read-only, driven by the build, and the DFI plane runs the
  same constant. The same ruling resets `SCHED_POLICY.dual_issue` to 1.

- **HAPPY predictor and adaptive page modes.** HAPPY retired 2026-08-25;
  `adapt_time` / `adapt_access` retired 2026-09-27 (TASK-014).
- **`OLD/` RTL trees.** Removed 2026-07-22.
- **Burst splitting at row boundaries.** The record store cuts every AR / AW
  into page-chunk records at the intake (`mc_rec_page_split`), each carrying
  skip / keep windows; same-id order is kept by the issue gate and the B
  release queue (§3.1).
- **Open-page read-fetches-zero under gapped reads** (the CAM `r_fdone`
  gating, `PUMICE_SEED=2`). This described the retired write-data / read
  CAM path. It has no tracker item; whether it was fixed before that path was
  retired is not recorded here.

## TODOs Before v0.2

- Bit-level pinout tables for the AXI, DFI and cpuif interfaces
- Timing diagrams for WR / RD issue, including CWL / CL alignment
- Sequence diagrams for `mc_xddr2_init_sequencer` (DDR2 and LPDDR2)
- Per-module area figures for the record-store build (synthesis pass needed)
- Waveform examples of the canonical init sequences

## Feature Roadmap

The runtime mode CSRs exist (`SCHED_POLICY`, `PAGE_POLICY_CFG`, `REF_CTRL`,
`SCHED_FAIR_CFG`, `SCHED_DIR_ADAPT`), but on the BANK_PICK core most of the
`SCHED_POLICY` scheduling modes (order mode, access preference, QoS, age
threshold) and the write watermarks are not implemented (issue 4). The family
catalog of planned modes is
`vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/ADVANCED_MODES_ROADMAP.md`.
The current work items are MC-046 (gabbro) and MC-047 (scoria) moving onto the
record store, and the aggregation CAM (MC-044, deferred).
