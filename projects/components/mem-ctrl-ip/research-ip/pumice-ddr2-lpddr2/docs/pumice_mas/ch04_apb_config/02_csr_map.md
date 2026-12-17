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

# Register Map

> This MAS chapter is the **authoritative field-level register map**, transcribed directly from `rtl/macro/pumice_csr.rdl` and mirrored by the generated `dv/tbclasses/pumice_regmap.py`. If this table and the RDL ever disagree, the RDL wins. Offsets are byte addresses in the 4 KB (12-bit) region.

---

## Source of Truth

The register map is a SystemRDL source, `rtl/macro/pumice_csr.rdl`. It is compiled by `bin/peakrdl_generate.py` into:

| Artifact                                | Consumer                                                        |
|-----------------------------------------|-----------------------------------------------------------------|
| `regs/generated/rtl/pumice_csr.sv` + `pumice_csr_pkg.sv` | The PeakRDL passthrough register block instantiated in `pumice_top` (`hwif_in`/`hwif_out` structs) |
| `dv/tbclasses/pumice_regmap.py`         | The DV `RegisterMap` by-name access model (offset/field/default) |

`pumice_top` drives `hwif_out.*` fields **by name** straight into `pumice_core` — there is no hand-written register file and no APB slave inside the controller (see §4.1). DV programs every register by name via `pumice_regmap.py`; hardcoded offsets are forbidden.

## Register Summary

| Offset | Register                  | Purpose                                                   |
|--------|---------------------------|-----------------------------------------------------------|
| 0x000  | `CTRL`                    | Init / power / soft-reset request bits                    |
| 0x004  | `STATUS`                  | Init / power / version status (RO, hw-written)            |
| 0x008  | `STATUS_HISTORY`          | Last 8 power-state transitions (RO)                       |
| 0x010  | `TIMINGS_RC_RCD_RP_RAS`   | tRC / tRCD / tRP / tRAS                                    |
| 0x014  | `TIMINGS_RFC_REFI`        | tRFC / tREFI                                              |
| 0x018  | `TIMINGS_RRD_FAW_WTR_CCD` | tRRD / tFAW / tWTR / tCCD                                  |
| 0x01C  | `TIMINGS_CL_CWL_WR`       | CL / CWL / tWR / tRFCpb                                    |
| 0x020  | `MR0`                     | Mode Register 0 value                                     |
| 0x024  | `MR1`                     | Mode Register 1 value                                     |
| 0x028  | `MR2`                     | Mode Register 2 value                                     |
| 0x02C  | `MR3`                     | Mode Register 3 value                                     |
| 0x030  | `PASR_BANK_MASK_RANK0`    | LPDDR2 PASR per-bank mask (rank 0)                        |
| 0x034  | `PASR_SEG_MASK_RANK0`     | LPDDR2 PASR segment mask (rank 0)                         |
| 0x038  | `TEMP_DERATE_RANK0`       | LPDDR2 MR4 temperature class (rank 0, RO)                 |
| 0x040  | `SCHED_TUNING`            | Retired — reserved in full (scheduling is `SCHED_POLICY`)  |
| 0x044  | (unmapped)                | was `PAGE_PRED_TUNING` — retired with the HAPPY predictor |
| 0x048  | `REFRESH_TUNING`          | Page-policy override (the refresh fields are retired)     |
| 0x04C  | `ADDR_MAP`                | Address-map: bank_lsb + XOR-hash (replaces ADDR_MAP_TUNING) |
| 0x068  | `SCHED_POLICY`            | Axis 1 scheduling: order_mode / prio_sub / row_sel / col_sel / access_pref / qos_en / age_thresh |
| 0x06C  | `SCHED_WR_WM`             | Write-batching drain watermarks                            |
| 0x070  | `PAGE_POLICY_CFG`         | Axis 2 paging mode select + adapt_access counter shape     |
| 0x074  | `PAGE_TIMEOUT_CFG`        | fixed_open / adapt_time timeout bounds                     |
| 0x078  | `PAGE_ADAPT_CFG`          | adapt_time mistake-counter thresholds                      |
| 0x07C  | *(retired)*               | was `PAGE_RBL_CFG`; left a HOLE, not reused -- an old host reading it gets nothing rather than another register's meaning |
| 0x140  | `REF_CTRL`                | Axis 3 refresh mode + JEDEC postpone/pull-in credits       |
| 0x144  | `REF_TIMING_PB`           | REFpb intervals                                            |
| 0x050  | `INIT_TUNING`             | ZQ retries + per-step init timeout                        |
| 0x054  | `TIMINGS_RTP_RTW`         | tRTP / tRTW                                               |
| 0x058  | `INIT_TIMING0`            | Init waits: tINIT / tDLLK                                 |
| 0x05C  | `INIT_TIMING1`            | Init waits: tMRD / tRP / tRFC                             |
| 0x060  | `DFI_PHASE`               | DFI READ/WRITE command sub-phase placement                |
| 0x064  | `PHY_TIMING`              | t_phy_wrlat / t_rddata_en / memtype / refresh_burst       |
| 0x080..0x09C | `OBS_ROW_HIT[8]`     | Per-bank row-hit count (RO, free-running)                 |
| 0x0A0        | `CAL_CTRL`           | ZQ + DQ calibration control strobes and enables           |
| 0x0A4        | `CAL_ZQ_INTERVAL`    | ZQCS interval in MC cycles, 0 = disabled                  |
| 0x0A8        | `CAL_ZQ_TIMING`      | ZQ post-grant hold windows (`t_zqcs` / `t_zqcl`)          |
| 0x0AC        | `CAL_TRAIN_TIMING`   | MRR spacing (`t_mrr`) and readout timeout (`t_readout`)   |
| 0x0B0..0x0BC | `CAL_MRR32_DATA[4]`  | Captured MRR-MR32 beat 0, 32-bit slices (RO)              |
| 0x0E0..0x0EC | `CAL_MRR40_DATA[4]`  | Captured MRR-MR40 beat 0, 32-bit slices (RO)              |
| 0x0F0        | `CAL_STATUS`         | Training-plane telemetry (busy / done / err / overdue / count) |
| 0x0C0..0x0DC, 0x100..0x13C | *(retired holes)* | `OBS_*` registers removed 2026-09-28 — see BUG-020 |
| 0x148..0x17C | `PAGE_STATS_*`, `SCHED_STATS_*`, `REF_STATS_*`, `STALL_*` | Free-running telemetry (RO) |
| 0x180..0x188 | `LP_MR1_OP`, `LP_MR2_OP`, `LP_MR3_OP` | LPDDR2 MR1/2/3 OP data for init |
| 0x18C..0x190 | `STORE_STATS_MERGE`, `STORE_STATS_RD_MERGE` | Write / read merge counts (RO) |
| 0x1B0..0x1CC | `SCHED_BANK_CNT_RD0..3`, `SCHED_BANK_CNT_WR0..3` | Per-bank allocated CAM entries (RO; `HEAD_REC_STORE` builds, TASK-063) |
| 0x1D0  | `SCHED_DIR_ADAPT`         | BANK_PICK adaptive read / write switch: en / close_excl / close / wr_hi / wr_lo / idle (TASK-063) |
| 0x1D4  | `SCHED_DIR_STARVE`        | BANK_PICK switch starvation bound (TASK-063) |
| 0x1D8..0x1E0 | *(retired holes)* | rest of the `OBS_WORDS` window |
| 0xFF0  | `ID`                      | Module ID (version / memtype / n_phases / 0xD2)           |
| 0xFF4  | `BUILD`                   | Build hash                                                |

## Field-Level Detail

All registers are 32-bit; unlisted bits are reserved (`RSVD`, `sw = r`). "Default" is the RDL reset value.

### CTRL @ 0x000 (rw)

| Bits | Field                   | Default | Notes                                       |
|------|-------------------------|---------|---------------------------------------------|
| 0    | `init_start`            | 0       | Write 1 to start init (swmod)               |
| 1    | `init_force_restart`    | 0       | Write 1 to force re-init mid-sequence (swmod) |
| 4    | `pwr_req_low_power`     | 0       | Request power-down                          |
| 5    | `pwr_req_dpd`           | 0       | Request DPD (LPDDR2 only)                    |
| 6    | `pwr_req_active`        | 0       | Request return to ACTIVE                     |
| 7    | `pwr_req_self_refresh`  | 0       | Request self-refresh                         |
| 31   | `soft_reset`            | 0       | Write 1 to assert internal soft reset (self-clearing, swmod) |

### STATUS @ 0x004 (RO, hw-written)

| Bits  | Field            | Notes                                     |
|-------|------------------|-------------------------------------------|
| 0     | `init_done`      | Init complete                             |
| 1     | `init_error`     | Init error                                |
| 7:4   | `power_state`    | Current power-state FSM state (encoded)   |
| 8     | `pasr_active`    | LPDDR2: PASR mask is non-zero             |
| 23:16 | `init_step_dbg`  | Current init step number (bring-up)       |
| 31    | `version_match`  | Build matches expected version            |

### STATUS_HISTORY @ 0x008 (RO)

| Bits | Field     | Notes                                            |
|------|-----------|--------------------------------------------------|
| 31:0 | `history` | 8 x 4-bit power-state history; most recent in [3:0] |

### TIMINGS_RC_RCD_RP_RAS @ 0x010 (rw)

| Bits  | Field  | Default (dec) | Notes |
|-------|--------|---------------|-------|
| 7:0   | `tRC`  | 60            | MC cycles |
| 15:8  | `tRCD` | 15            |       |
| 23:16 | `tRP`  | 15            |       |
| 31:24 | `tRAS` | 40            |       |

### TIMINGS_RFC_REFI @ 0x014 (rw)

| Bits  | Field   | Default (dec) | Notes            |
|-------|---------|---------------|------------------|
| 15:0  | `tRFC`  | 16            | or tRFCab; mission-mode REF recovery (arbiter down-counter) |
| 31:16 | `tREFI` | 1950          |                  |

### TIMINGS_RRD_FAW_WTR_CCD @ 0x018 (rw)

| Bits  | Field  | Default (dec) |
|-------|--------|---------------|
| 7:0   | `tRRD` | 6             |
| 15:8  | `tFAW` | 35            |
| 23:16 | `tWTR` | 4             |
| 31:24 | `tCCD` | 4             |

### TIMINGS_CL_CWL_WR @ 0x01C (rw)

| Bits  | Field    | Default (dec) | Notes               |
|-------|----------|---------------|---------------------|
| 7:0   | `CL`     | 6             | CAS latency         |
| 15:8  | `CWL`    | 4             | CAS write latency   |
| 23:16 | `tWR`    | 15            | Write recovery      |
| 31:24 | `tRFCpb` | 70            | LPDDR2 per-bank tRFC |

### MR0..MR3 @ 0x020 / 0x024 / 0x028 / 0x02C (rw)

| Bits | Field | Default | Notes                                    |
|------|-------|---------|------------------------------------------|
| 15:0 | `VAL` | 0       | Mode-register value loaded during init   |

### PASR_BANK_MASK_RANK0 @ 0x030 (rw)

| Bits | Field        | Default | Notes                              |
|------|--------------|---------|------------------------------------|
| 7:0  | `pasr_banks` | 0       | LPDDR2 MR16; bit N=1 masks bank N  |

### PASR_SEG_MASK_RANK0 @ 0x034 (rw)

| Bits | Field       | Default | Notes             |
|------|-------------|---------|-------------------|
| 7:0  | `pasr_segs` | 0       | LPDDR2 segment mask |

### TEMP_DERATE_RANK0 @ 0x038 (RO, hw-written)

| Bits | Field        | Notes                                             |
|------|--------------|---------------------------------------------------|
| 1:0  | `temp_class` | LPDDR2 MR4: 00 nominal, 01 2x refresh, 10 4x refresh |

### SCHED_TUNING @ 0x040 (retired — reserved in full)

| Bits  | Field  | Default | Access | Notes                                    |
|-------|--------|---------|--------|------------------------------------------|
| 31:0  | `RSVD` | 0       | r      | Reserved (retired scheduler knobs)        |

> **RETIRED 2026-09-09.** Every field of this register belonged to the
> pre-rearchitecture scheduler: `lookahead_active`, `force_inorder`,
> `age_max_runtime`, `txn_queue_high_water` and the `lookahead_max_obs` echo
> (plus `happy_enable`, retired earlier with the HAPPY predictor). The
> CAM + arbiter scheduler has never read any of them, so a write here was a
> silent no-op — the host's `inorder` characterization preset was programming
> this bit and getting FR-FCFS on silicon.
>
> Scheduling is [`SCHED_POLICY` @ 0x068](#sched_policy--0x068-rw):
> `order_mode` selects in_order / age_threshold, and FR-FCFS reorders across
> the whole CAM so there is no lookahead window to size. The address is kept
> reserved rather than reused so the map does not shift.

### PAGE_PRED_TUNING @ 0x044 (rw)

| Bits  | Field           | Default (dec) | Notes         |
|-------|-----------------|---------------|---------------|
| 15:0  | `warmup_cycles` | 1024          |               |
| 23:16 | `hysteresis`    | 2             |               |

### REFRESH_TUNING @ 0x048 (rw)

| Bits  | Field            | Default | Access | Notes                                          |
|-------|------------------|---------|--------|------------------------------------------------|
| 1:0   | `RSVD_1_0`       | 0       | r      | Reserved (was `refpb_policy_or`) |
| 3:2   | `page_policy_or` | 0       | rw     | 00 build-time, 01 OPEN, 10 CLOSE, 11 reserved (was HYBRID) |
| 15:4  | `RSVD_15_4`      | 0       | r      | Reserved (was `refresh_defer_active`) |
| 31:16 | `RSVD_31_16`     | 0       | r      | Reserved (was `zqcs_freq_hz`) |

> **PARTIALLY RETIRED 2026-09-09.** `page_policy_or` is live and is the static
> OPEN/CLOSE override. The three refresh fields are not: refresh mode and the
> JEDEC postpone/pull-in credits are [`REF_CTRL` @ 0x140](#ref_ctrl--0x140-rw),
> and no ZQCS engine ever consumed the interval.

### ADDR_MAP @ 0x04C (rw) — replaces the retired ADDR_MAP_TUNING

| Bits  | Field       | Default | Notes                                                        |
|-------|-------------|---------|--------------------------------------------------------------|
| 4:0   | `bank_lsb`  | 0x0A (=COL_WIDTH, ROW_MAJOR) | Bank-field LSB in the byte-offset-stripped word address; RTL clamps to [0, COL_WIDTH] |
| 8     | `hash_en`   | 0       | Enable bank XOR-hash: `bank ^= fold(row) ^ hash_seed`         |
| 23:16 | `hash_seed` | 0       | XOR-hash seed (`seed[BW-1:0]`)                                |

There is no scheme selector, `scheme_or`, or `synth_mask_obs`. ROW_MAJOR / BANK_INTERLEAVE / XOR_HASH are just settings of this one register (see §4.4 and `common-ip/rtl/fub/mc_addr_mapper.sv`).

### INIT_TUNING @ 0x050 (rw)

| Bits  | Field             | Default (dec) | Notes            |
|-------|-------------------|---------------|------------------|
| 3:0   | `zq_retries`      | 3             | ZQ retries (1..8) |
| 15:8  | `init_timeout_ms` | 10            | Init timeout ms   |

### TIMINGS_RTP_RTW @ 0x054 (rw)

| Bits | Field  | Default (dec) | Notes             |
|------|--------|---------------|-------------------|
| 7:0  | `tRTP` | 4             | Read to precharge |
| 15:8 | `tRTW` | 6             | Read to write     |

### INIT_TIMING0 @ 0x058 (rw)

| Bits  | Field         | Default (dec) | Notes             |
|-------|---------------|---------------|-------------------|
| 15:0  | `t_init_wait` | 512           | CKE/tINIT settle  |
| 31:16 | `t_dll_wait`  | 256           | DLL lock (tDLLK)  |

### INIT_TIMING1 @ 0x05C (rw)

| Bits  | Field        | Default (dec) | Notes               |
|-------|--------------|---------------|---------------------|
| 7:0   | `t_mrd_wait` | 8             | post mode-reg (tMRD) |
| 15:8  | `t_rp_wait`  | 8             | post precharge (tRP) |
| 23:16 | `t_rfc_wait` | 16            | post refresh (tRFC)  |

### DFI_PHASE @ 0x060 (rw)

| Bits | Field      | Default | Notes                             |
|------|------------|---------|-----------------------------------|
| 2:0  | `rd_phase` | 0       | READ command DFI sub-phase        |
| 6:4  | `wr_phase` | 0       | WRITE command DFI sub-phase       |
| 8:7  | `gear_ratio` | 2     | log2(active DFI rate); must equal the PHY's nphases |
| 12:9 | `bl`       | 8       | JEDEC burst length (MR0 device beats): 4/8/16 |
| 15:13 | `row_phase` | 0      | Sub-phase of every non-column command (ACT, PRE, REF, MRS). The `SCHED_POLICY.dual_issue` row lane needs it off `rd_phase` and `wr_phase` (TASK-047) |

Sliced to `clog2(DFI_RATE)` bits downstream; upper bits ignored when `DFI_RATE` is small. On the Nexys A7 a7ddrphy, rd_phase=0 (the PHY handles rdphase internally). With `row_phase` 1 and the columns on 0, an ACT -> column distance is one CK shorter than the MC-cycle count and a column -> PRE distance one CK longer; the host's timing derivation already carries a full phase margin on every ns-derived delay, so tRCD holds.

### PHY_TIMING @ 0x064 (rw)

| Bits  | Field           | Default (dec) | Notes                                    |
|-------|-----------------|---------------|------------------------------------------|
| 7:0   | `t_phy_wrlat`   | 0             | WR cmd -> dfi_wrdata_en (Nexys A7 bring-up tuple programs 1) |
| 15:8  | `t_rddata_en`   | 6             | RD cmd -> dfi_rddata_en window           |
| 16    | `memtype`       | 0             | 0 = DDR2, 1 = LPDDR2                      |
| 23:20 | `refresh_burst` | 1             | REFs drained per request (1..8)          |

### Advanced-mode registers (0x068-0x07C, 0x140-0x144)

> **Added to this chapter 2026-09-09.** These registers have existed in
> `pumice_csr.rdl` since the TASK-001 mode work and are cited by
> [ch02/07 Command Arbiter](../ch02_blocks/07_scheduler.md) and
> [ch02/08 Page Policy](../ch02_blocks/08_page_policy.md), but the register map
> never listed them. They are the three mode axes: scheduling (`SCHED_POLICY`,
> `SCHED_WR_WM`), paging (`PAGE_*_CFG`) and refresh (`REF_*`). Every field
> encodes 0 as "build default", so a zeroed register block is bit-identical to
> the pre-mode controller.

### SCHED_POLICY @ 0x068 (rw)

Axis 1 (Rixner FR-FCFS variants). All fields 0 = build default.

| Bits  | Field | Default | Access | Notes |
|-------|-------|---------|--------|-------|
| 1:0 | `order_mode` | 0x0 | rw | 0=build default, 1=in_order, 2=fr_fcfs, 3=age_threshold |
| 3:2 | `prio_sub` | 0x0 | rw | Priority sub-policy: 0=default, 1=none, 2=load_over_store, 3=age_boost |
| 5:4 | `row_sel` | 0x0 | rw | Row-arbiter select: 0=default(oldest), 1=most_pending, 2=fewest_pending |
| 7:6 | `col_sel` | 0x0 | rw | Column-arbiter select: 0=default(oldest), 1=most_pending, 2=fewest_pending |
| 9:8 | `access_pref` | 0x0 | rw | Address-arbiter class preference: 0=default (bank preparation: a ready row command follows a column, columns follow a row command -- TASK-045), 1=column_first (legacy), 2=row_first, 3=precharge_first |
| 10:10 | `RSVD_10` | 0x0 | r | Reserved (was auto_precharge_en, never consumed: auto-precharge is driven by PAGE_POLICY_CFG.policy_mode -- static_close and the modes 5..7 predictors) |
| 11:11 | `qos_en` | 0x0 | rw | 1 = factor AxQOS into the pick (highest ready first, age tie-break) |
| 12:12 | `dual_issue` | 0x0 | rw | TASK-047: a ready demand ACT or PRE rides the same DFI word as a column, on `DFI_PHASE.row_phase`; under the default `access_pref` a row command that can ride the lane no longer takes a column's slot (one whose bank a column candidate holds still does). Takes effect only on a `DUAL_ISSUE` build, on DDR2, with `row_phase` off both column phases and one column command per DFI word. FR-FCFS core only. Resets off; `DUAL_ISSUE` builds by default since 2026-11-27 and the board host sets this bit with `row_phase` 1 |
| 13:13 | `fast_rd_release` | 0x1 | rw | Fast read release: once re-armed (`fast_rearm_span`), commands skip the `CMD_DELAY` write-data lead until the next WRITE, which takes the full delay again. 0 = the uniform delay. Reset on since 2026-11-07 (the pumice BUG-033 cause, a lost release token, was fixed e91fb524e). Takes effect only on a `FAST_RD_RELEASE` build; safe to change at any time |
| 14:14 | `fast_rearm_span` | 0x1 | rw | Fast-release re-arm rule (memory-controllers BUG-009; `mc_cmd_release` `FAST_REARM_SPAN`). 0 = the idle-run rule: after a WRITE the release re-arms only once the line has been idle `CMD_DELAY` plus the largest programmed timing (tRFC-class), so single reads spaced closer than that stay on the full delay for the whole read phase. 1 = the span rule: it re-arms as soon as every spacing an earlier delayed command started has expired at the DFI and the line is empty. Both proved in `formal/mc_common/mc_cmd_release`. Reset on since 2026-12-09. Takes effect only on a `FAST_REARM_SPAN` build with `fast_rd_release` set; safe to change at any time |
| 15:15 | `RSVD_15` | 0x0 | r | Reserved |
| 23:16 | `age_thresh` | 0x0 | rw | age_threshold mode: age (MC cycles/16) above which a reference is boosted |
| 31:24 | `RSVD_31_24` | 0x0 | r | Reserved |

### SCHED_WR_WM @ 0x06C (rw)

Write-batching drain hysteresis. 0/0 = build default (no batching).

| Bits  | Field | Default | Access | Notes |
|-------|-------|---------|--------|-------|
| 7:0 | `wr_high_wm` | 0x0 | rw | Start back-to-back write drain when the write buffer crosses this |
| 15:8 | `wr_low_wm` | 0x0 | rw | Stop the drain when occupancy falls to this |
| 31:16 | `RSVD` | 0x0 | r | Reserved |

### PAGE_POLICY_CFG @ 0x070 (rw)

Axis 2 mode select + adapt_access counter shape. 0 = build default.

| Bits  | Field | Default | Access | Notes |
|-------|-------|---------|--------|-------|
| 2:0 | `policy_mode` | 0x0 | rw | 0=build default, 1=static_open, 2=static_close, 3=fixed_open, 4=adapt_time, 5=adapt_access, 6/7 RETIRED 2026-09-26 (were rbl_static/rbl_dyn) |
| 3:3 | `policy_scope` | 0x0 | rw | 0 = per-bank decision state, 1 = global |
| 5:4 | `RSVD_5_4` | 0x0 | r | Reserved (was ctr_width; the adapt_access counter is the 2-bit saturating counter of the paper, not selectable) |
| 9:6 | `ctr_open_max` | 0x0 | rw | adapt_access: counter value at/above which the row is CLOSED |
| 13:10 | `ctr_init` | 0x0 | rw | adapt_access: counter init value |
| 31:14 | `RSVD` | 0x0 | r | Reserved |

### PAGE_TIMEOUT_CFG @ 0x074 (rw)

fixed_open / adapt_time timeout register bounds (MC cycles).

| Bits  | Field | Default | Access | Notes |
|-------|-------|---------|--------|-------|
| 7:0 | `tr_init` | 0x0 | rw | TR init (fixed_open uses this alone; ~tRC) |
| 15:8 | `tr_min` | 0x0 | rw | adapt_time TR lower clamp |
| 23:16 | `tr_max` | 0x0 | rw | adapt_time TR upper clamp |
| 31:24 | `tr_step` | 0x0 | rw | adapt_time TR adjustment step |

### PAGE_ADAPT_CFG @ 0x078 (rw)

adapt_time (Happy adaptive-timeout) mistake-counter thresholds.

| Bits  | Field | Default | Access | Notes |
|-------|-------|---------|--------|-------|
| 3:0 | `mc_high_thr` | 0x0 | rw | MC high threshold (TR += step above) |
| 7:4 | `mc_low_thr` | 0x0 | rw | MC low threshold (TR -= step below) |
| 11:8 | `mc_init` | 0x0 | rw | MC init value |
| 15:12 | `RSVD` | 0x0 | r | Reserved |
| 31:16 | `check_interval` | 0x0 | rw | Cycles between MC evaluations |

### 0x07C — retired

Was `PAGE_RBL_CFG` (RBLA miss-counter table shape). Modes 6/7 (`rbl_static`/`rbl_dyn`) were **RETIRED 2026-09-26**: measured on silicon at txn_scale=1000 on a workload built specifically to suit them (TASK-011), mode 6 lost 26% of bandwidth (195.2 -> 144.2 MB/s) by paying +22,827 ACTs to save precharges that never materialised, and mode 7's hill-climb drove its threshold to "never close early", landing bit-identical to plain open page (pre-sdpram-fix 2026-10-02; off-datapath fix, reproduced 2026-10-03 — FINDINGS_litedram_ab_2026-10-03.md). A write of 6 or 7 now falls through to the build default.


### REF_CTRL @ 0x140 (rw)

Axis 3 mode + JEDEC +-8 credit limits. tREFI/tRFCab live in TIMINGS_RFC_REFI (not duplicated).

| Bits  | Field | Default | Access | Notes |
|-------|-------|---------|--------|-------|
| 1:0 | `mode` | 0x0 | rw | 0=build default (REFab), 1=REFab, 2=REFpb round-robin (LPDDR2) |
| 3:2 | `RSVD_3_2` | 0x0 | r | Reserved |
| 7:4 | `postpone_limit` | 0x0 | rw | Max refreshes postponed under demand (0..8; 0 = strict) |
| 11:8 | `pullin_limit` | 0x0 | rw | Max refreshes pulled in on idle (0..8; 0 = strict) |
| 12:12 | `perbank_supported` | 0 | r | Capability strap: 1 = the DRAM supports per-bank refresh |
| 31:13 | `RSVD_31_13` | 0x0 | r | Reserved |

### REF_TIMING_PB @ 0x144 (rw)

REFpb intervals (MC cycles). All-bank tREFI/tRFCab stay in TIMINGS_RFC_REFI.

| Bits  | Field | Default | Access | Notes |
|-------|-------|---------|--------|-------|
| 15:0 | `trefi_pb` | 0x0 | rw | tREFIpb (~tREFI/8; 0 = derive from tREFI) |
| 23:16 | `trfc_pb` | 0x0 | rw | tRFCpb recovery |
| 31:24 | `RSVD` | 0x0 | r | Reserved |


### LPDDR2 Calibration / Training registers (0x0A0–0x0F0)

> **Added to this chapter at rev 0.8** with the training plane
> (`mc_training_plane`: `mc_lpddr2_zq_ctrl` + `mc_lpddr2_dq_cal`). The window
> sits in the free range between `OBS_ROW_HIT` (0x080–0x09F) and the retired
> 0x0C0 hole; retired holes are never reused (pumice doctrine). Field names,
> widths, and reset values below are transcribed from `rtl/macro/pumice_csr.rdl`
> — the RDL wins on any drift. See
> [ch02/23](../ch02_blocks/23_zq_ctrl.md),
> [ch02/24](../ch02_blocks/24_lp_cal.md), and
> [ch04/05](05_training_interface_contracts.md).

### CAL_CTRL @ 0x0A0 (rw)

| Bits  | Field           | Default | Access | Notes                                                        |
|-------|-----------------|---------|--------|--------------------------------------------------------------|
| 0     | `zq_en`         | 0       | rw     | Enable periodic ZQCS/ZQCL                                     |
| 1     | `zq_defer_en`   | 0       | rw     | Mode-C deferral: hold ZQ under demand                         |
| 3:2   | `RSVD_3_2`      | 0       | r      | Reserved                                                      |
| 4     | `cal_start`     | 0       | rw     | Write 1 to start a DQ-cal sequence (self-clearing command, `swmod`) |
| 5     | `cal_abort`     | 0       | rw     | Write 1 to abort the current DQ-cal sequence (`swmod`)        |
| 15:6  | `RSVD_15_6`     | 0       | r      | Reserved                                                      |
| 28:16 | `zq_overdue_max`| 0       | rw     | Max ZQ deferral cycles before overdue (0 = no cap)            |
| 31:29 | `RSVD_31_29`    | 0       | r      | Reserved                                                      |

The `cal_start`/`cal_abort` bits are write-one strobes: they self-clear and
never read back set. Run gating lives in the FUBs (`zq_en` additionally
requires `init_done` + LPDDR2 + nonzero interval; `cal_start` requires
`init_done` + LPDDR2), so writing `cal_start` on a DDR2 build is a silent
no-op.

### CAL_ZQ_INTERVAL @ 0x0A4 (rw)

| Bits  | Field | Default | Access | Notes                                             |
|-------|-------|---------|--------|---------------------------------------------------|
| 31:0  | `VAL` | 0       | rw     | ZQCS interval in MC cycles, 0 = disabled          |

### CAL_ZQ_TIMING @ 0x0A8 (rw)

| Bits  | Field    | Default | Access | Notes                                        |
|-------|----------|---------|--------|----------------------------------------------|
| 15:0  | `t_zqcs` | 0       | rw     | ZQCS post-grant hold (bus-quiet window)      |
| 31:16 | `t_zqcl` | 0       | rw     | ZQCL post-grant hold                         |

Both holds count mc_clk cycles from the grant; the busy indication folds
into the arbiter's `w_out_safe` so demand-class traffic cannot fire inside
the window.

### CAL_TRAIN_TIMING @ 0x0AC (rw)

| Bits  | Field       | Default (dec) | Access | Notes                              |
|-------|-------------|---------------|--------|------------------------------------|
| 15:0  | `t_mrr`     | 2             | rw     | MRR-to-MRR spacing (MC cycles)     |
| 31:16 | `t_readout` | 0             | rw     | MRR issue → data timeout           |

`t_mrr = 2` matches JEDEC tMRR. A `t_readout` of 0 makes the lp_cal
wait-data states time out on the first cycle without data — program a real
window (covering `RL·tCK + tDQSCK + tDQSQ`) before starting a calibration.

### CAL_MRR32_DATA[4] @ 0x0B0 += 0x4 (RO)

| Bits  | Field | Default | Access | Notes                                                  |
|-------|-------|---------|--------|--------------------------------------------------------|
| 31:0  | `VAL` | 0       | r      | 32-bit slice of captured MRR32 data (pattern A)        |

First captured DFI read-data beat for MRR MR32, as four 32-bit slices
(`CAL_MRR32_DATA0..3` at 0x0B0/0x0B4/0x0B8/0x0BC). Hardware-written; reset
value 0.

### CAL_MRR40_DATA[4] @ 0x0E0 += 0x4 (RO)

| Bits  | Field | Default | Access | Notes                                                  |
|-------|-------|---------|--------|--------------------------------------------------------|
| 31:0  | `VAL` | 0       | r      | 32-bit slice of captured MRR40 data (pattern B)        |

First captured DFI read-data beat for MRR MR40, as four 32-bit slices
(`CAL_MRR40_DATA0..3` at 0x0E0/0x0E4/0x0E8/0x0EC).

### CAL_STATUS @ 0x0F0 (RO, hw-written)

| Bits  | Field        | Default | Notes                                                        |
|-------|--------------|---------|--------------------------------------------------------------|
| 0     | `zq_busy`    | 0       | ZQ calibration busy (post-grant hold window)                 |
| 1     | `cal_busy`   | 0       | DQ calibration busy (lp_cal FSM not idle)                    |
| 2     | `cal_done`   | 0       | DQ calibration done (sticky)                                 |
| 3     | `cal_err`    | 0       | DQ calibration error (sticky)                                |
| 4     | `zq_overdue` | 0       | ZQ interval expired without grant                            |
| 15:5  | `RSVD_15_5`  | 0       | Reserved                                                     |
| 31:16 | `zqcs_total` | 0       | ZQCS/ZQCL commands issued since reset                        |

Sticky means what it says: `cal_done`/`cal_err` survive `cal_abort` and are
cleared by soft reset (a fresh `cal_start` also re-arms them). The full
DFI-width captured beats land in `CAL_MRR32_DATA` / `CAL_MRR40_DATA`; the
x16 DQ[8] pattern-A mirror is in the captured data, not in this register.

### Observation registers (RO)

| Offset       | Register / array       | Field       | Notes                              |
|--------------|------------------------|-------------|------------------------------------|
| 0x080..0x09C | `OBS_ROW_HIT[8]`       | `VAL[31:0]` | Per-bank ROW HITS: column ops issued to a bank whose row was already open. Free-running; subtract two reads for a window |
| 0x0C0..0x0DC | *(retired)* | — | was `OBS_REF_LATENCY[8]` — never driven, no consumer; removed 2026-09-28 (BUG-020) |
| 0x100..0x118 | *(retired)* | — | was `OBS_TXN_QUEUE_DEPTH_*` / `OBS_REFRESH_PENDING_MAX` / `OBS_REFRESH_DEFER_HIST_0..3` — never driven (BUG-020) |
| 0x120        | *(retired)* | — | was `OBS_PAGE_PRED_ACCURACY` — retired with the HAPPY predictor; see `PAGE_STATS_*` |
| 0x130..0x138 | *(retired)* | — | was `OBS_AXI_{R,W}_LATENCY_*` — AXI latency belongs to an external meter (`axi_bus_meter`, `axi_perf_latency_hist`), not the controller (BUG-020) |
| 0x1C0..0x1E0 | *(retired)* | — | was `OBS_WORDS[9]` — its aggregator was deleted in e8908eebf (2026-07-21); the window outlived its source (BUG-020). 0x1C0..0x1D4 were re-allocated in TASK-063 (`SCHED_BANK_CNT_WR*`, `SCHED_DIR_*`); 0x1D8..0x1E0 remain holes |

| 0x148        | `PAGE_STATS_HIT`         | `VAL`    | EVERY column op issued — **not** a hit count despite the name. For row hits read `OBS_ROW_HIT[8]`. Do **not** derive them as `PAGE_STATS_HIT - SCHED_STATS_ACT`: that goes negative under a background-close mode, because a row can be opened, timed out and reopened before its column command issues (ISSUE-014) |
| 0x14C        | `PAGE_STATS_MISS`        | `VAL`    | ACT after a conflict PRE (row thrash) |
| 0x150        | `PAGE_STATS_EMPTY`       | `VAL`    | ACT to an idle bank (cold open)    |
| 0x154        | `SCHED_STATS_ACT`        | `VAL`    | ACT commands issued                |
| 0x158        | `SCHED_STATS_PRE`        | `VAL`    | PRE + PREA commands issued         |
| 0x15C        | `REF_STATS_REF`          | `VAL`    | REF commands issued — **FREE-RUNNING**, see the note below |
| 0x160        | `STALL_BP`               | `VAL`    | picked, DFI said no                |
| 0x164        | `STALL_REFRESH`          | `VAL`    | blocked by a refresh request/drain |
| 0x168        | `STALL_TURNAROUND`       | `VAL`    | blocked by tWTR / tRTW             |
| 0x16C        | `STALL_TCCD`             | `VAL`    | blocked by tCCD                    |
| 0x170        | `STALL_ACTLIMIT`         | `VAL`    | blocked by tFAW / tRRD             |
| 0x174        | `STALL_BANKTIMER`        | `VAL`    | blocked by per-bank tRCD/tRP/tRAS, incl. final-stage rejects |
| 0x178        | `STALL_NOREQ`            | `VAL`    | nothing to issue — **contaminated by host idle**, see below |
| 0x17C        | `REF_STATS_REF_BUSY`     | `VAL`    | REF commands issued **with work pending** |
| 0x18C        | `STORE_STATS_MERGE`      | `VAL`    | Write merges performed (TASK-060; 0 on the FPGA SKU, `WR_MERGE_EN = 0`) |
| 0x190        | `STORE_STATS_RD_MERGE`   | `VAL`    | Read merges performed (TASK-060; 0 with `RD_MERGE_EN = 0`) |
| 0x1B0..0x1BC | `SCHED_BANK_CNT_RD0..3`  | `b0..b3` | Allocated read-CAM entries per bank, four 8-bit lanes per register (bank 4k+i in bits [8i+7:8i] of register k); 0 without `HEAD_REC_STORE` (TASK-063) |
| 0x1C0..0x1CC | `SCHED_BANK_CNT_WR0..3`  | `b0..b3` | Allocated write-CAM entries per bank, same layout; a write counts from AW admission to eviction |

#### Reading the stall counters

The seven `STALL_*` registers are a **priority classification** of every cycle
the arbiter did not fire: each stalled cycle is charged to exactly one cause,
tested in the order listed. Two consequences that have both produced wrong
conclusions:

- **`STALL_NOREQ` advances during host idle.** It ticks whenever the arbiter
  has nothing to do, which includes all the UART round-trip time between two
  host reads. A host-bracketed delta therefore reads ~99% idle regardless of
  what the workload did. The other six sit after the `!w_any_pending` branch
  and can only tick with work pending, so they are clean and comparable;
  **rank those six and leave noreq out.**
- **A high share proves a term was UNSATISFIED, never that relieving it would
  help.** `static_close` reads `actlimit` at 70% of stalls, yet relaxing
  tFAW/tRRD from 6/2 to 1/1 leaves both throughput and the counter
  bit-identical. The classifier has no category for pipeline serialisation, so
  those cycles fall through to whichever timing term happens to be unsatisfied.
  **Confirm every stall verdict by moving the knob.**

#### `REF_STATS_REF` vs `REF_STATS_REF_BUSY`

Refresh is autonomous, so `REF_STATS_REF` free-runs and a host-bracketed delta
times the UART round trips rather than the workload — measured on the board, a
186 us window carried a delta implying 479 ms, a **2584x** overstatement, and
the number was near-identical across every config precisely because it was
timing the HOST.

`REF_STATS_REF_BUSY` @ 0x17C counts only refreshes that issued **with at least
one CAM entry schedulable**. That is contamination-free by construction — the
CAMs are empty while the host is idle — and it is also the number worth having:
a refresh during idle costs the workload nothing, one during traffic costs
bandwidth. On silicon the two read **8,814 vs 2,570,069**, a 292x ratio. Use
BUSY to attribute refresh cost; use the free-running one for absolute
accounting only.

### SCHED_DIR_ADAPT @ 0x1D0 (rw), SCHED_DIR_STARVE @ 0x1D4 (rw)

The BANK_PICK adaptive read / write switch (`mc_cmd_arb_bank` `DIR_ADAPT`, built with `HEAD_REC_STORE = 1`; unread on the default build). Resets are the measured recommended values. Mechanism: [ch02/26](../ch02_blocks/26_cmd_arb_bank.md).

| Register | Bits | Field | Reset | Meaning |
|---|---|---|---|---|
| `SCHED_DIR_ADAPT` | 0 | `en` | 1 | 1 = the adaptive switch; 0 = BANK_PICK's direction register as before |
| | 1 | `close_excl` | 0 | a blocked owner closes the other side's open row only while it has no column request in any bank |
| | 7:4 | `close` | 0 | own-column drought (cycles) before a blocked owner may close a row the other direction holds open; 0 = at once |
| | 13:8 | `wr_hi` | 0 | write depth (schedulable `head` + `head2` records, 0..2 x `NUM_BANKS`) that forces the writes; 0 = off |
| | 21:16 | `wr_lo` | 4 | write depth that releases a watermark drain |
| | 31:24 | `idle` | 32 | own-column drought before the bus may turn (at least tRTW leaving reads, tWTR leaving writes) |
| `SCHED_DIR_STARVE` | 11:0 | `starve` | 512 | cycles the waiting direction may hold live work with no column before it takes the bus; 0 = no bound |

: SCHED_DIR_ADAPT and SCHED_DIR_STARVE fields

### ID @ 0xFF0 (RO) — reset 0xD2020001

| Bits  | Field       | Value | Notes               |
|-------|-------------|-------|---------------------|
| 7:0   | `version`   | 0x01  | Build version       |
| 15:8  | `memtype`   | 0x00  | 0 = DDR2, 1 = LPDDR2 |
| 23:16 | `n_phases`  | 0x02  | Gear ratio (1/2/4)  |
| 31:24 | `module_id` | 0xD2  | Fixed 0xD2          |

### BUILD @ 0xFF4 (RO)

| Bits | Field | Default | Notes           |
|------|-------|---------|-----------------|
| 31:0 | `VAL` | 0       | Build hash word |

## Multi-Rank / Multi-Bank Registers

The RDL declares per-bank observation arrays with `NUM_BANKS = 8` for rank 0 (`OBS_ROW_HIT[8]` at 0x080, `OBS_REF_LATENCY[8]` at 0x0C0). PASR / temperature registers are declared per rank as `*_RANK0` for the default single-rank build. The generated `pumice_regmap.py` flattens arrays into indexed register names (e.g., `OBS_ROW_HIT0_ROW_HIT`, `OBS_REF_LATENCY7_REF_LAT`, `OBS_WORDS8_WORD`). Multi-rank builds add the corresponding `*_RANK{N}` registers; there is no separate capability vector register in this RDL — software reads memtype/n_phases from `ID` (0xFF0).

## Reset Values

Reset defaults come straight from the RDL `= <value>` initializers (echoed in the `default`/`offset` entries of `pumice_regmap.py`). They are chosen so a "do nothing" bring-up sees a sane DDR2 baseline; DV programs the workload-specific values by name before triggering init.

## Open Questions / Future Work

- **Observation readback wiring.** The RO/telemetry registers are declared and generated, but `pumice_top` currently ties `hwif_in` to 0 (see §4.1). Connecting the live counters is a follow-up.
- **Multi-rank register generation.** The single-rank build declares only `*_RANK0`. A `NUM_RANKS`-driven RDL loop for the PASR/temp/observation windows is the natural extension.
- **RDL <-> regmap drift check.** `pumice_regmap.py` is generated from the RDL; a CI diff would catch manual edits.
