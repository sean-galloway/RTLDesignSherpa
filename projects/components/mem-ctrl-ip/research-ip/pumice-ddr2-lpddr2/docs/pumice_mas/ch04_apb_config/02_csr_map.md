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

# Register Map

> This chapter is the **authoritative field-level register map** of pumice. It
> is transcribed from `rtl/macro/pumice_csr.rdl` and matches the generated
> `regs/generated/pumice_csr_regmap.py` (mirrored for DV as
> `dv/tbclasses/pumice_regmap.py`). If this table and the RDL disagree, the RDL
> wins. Offsets are byte addresses in the 4 KB (12-bit) region. Every other
> chapter of this book links here for a field's width, access or reset value
> rather than restating it.

---

## Source of Truth

The register map is a SystemRDL source, `rtl/macro/pumice_csr.rdl`, compiled by
`bin/peakrdl_generate.py` into:

| Artifact | Consumer |
|---|---|
| `regs/generated/rtl/pumice_csr.sv` + `pumice_csr_pkg.sv` | The PeakRDL passthrough register block instantiated in `pumice_top` (`hwif_in` / `hwif_out` structs) |
| `regs/generated/pumice_csr_regmap.py` (DV copy `dv/tbclasses/pumice_regmap.py`) | The by-name `RegisterMap` access model (offset, field, default) used by every testbench and by the board host |

: Table 4.2.1: Generated artifacts of the register map

`pumice_top` drives `hwif_out.*` fields **by name** into `pumice_core` and
drives the read-only telemetry through `hwif_in.*`. There is no hand-written
register file and no APB slave inside the controller (see
[the register access interface](01_apb_interface_spec.md)). Software and DV
program every register by name; hard-coded offsets are not used.

## Status Legend

Each register below carries one of these labels, measured against
`rtl/top/pumice_top.sv` and `rtl/top/pumice_core.sv`:

| Label | Meaning |
|---|---|
| live | The field drives the datapath or is driven from it |
| inert | Declared in the RDL and writable or readable, but nothing in pumice consumes or drives it; a write has no effect, a read returns the stored value (rw) or 0 (r) |
| build | Live only on a build with the named parameter; otherwise inert |

: Table 4.2.2: Status labels used in this chapter

## Register Summary

| Offset | Register | Status | Purpose |
|---|---|---|---|
| 0x000 | `CTRL` | partly live | Init restart, restart quiesce; the other bits are inert |
| 0x004 | `STATUS` | partly live | `init_done` only; the other fields read 0 |
| 0x008 | `STATUS_HISTORY` | inert | Reads 0 |
| 0x010 | `TIMINGS_RC_RCD_RP_RAS` | live | tRC, tRCD, tRP, tRAS |
| 0x014 | `TIMINGS_RFC_REFI` | live | tRFC, tREFI |
| 0x018 | `TIMINGS_RRD_FAW_WTR_CCD` | live | tRRD, tFAW, tWTR, tCCD |
| 0x01C | `TIMINGS_CL_CWL_WR` | partly live | tWR only; CL, CWL and tRFCpb are inert |
| 0x020..0x02C | `MR0`..`MR3` | live | DDR2 mode-register words issued by the init chain |
| 0x030 | `PASR_BANK_MASK_RANK0` | inert | LPDDR2 PASR bank mask |
| 0x034 | `PASR_SEG_MASK_RANK0` | inert | LPDDR2 PASR segment mask |
| 0x038 | `TEMP_DERATE_RANK0` | inert | Reads 0 |
| 0x040 | `SCHED_TUNING` | retired | Reserved in full |
| 0x044 | (hole) | retired | Was `PAGE_PRED_TUNING` |
| 0x048 | `REFRESH_TUNING` | live | `page_policy_or` (static OPEN / CLOSE override) |
| 0x04C | `ADDR_MAP` | live | `bank_lsb`, XOR hash |
| 0x050 | `INIT_TUNING` | inert | ZQ retries, init timeout |
| 0x054 | `TIMINGS_RTP_RTW` | live | tRTP, tRTW (tRTW floored in hardware) |
| 0x058 | `INIT_TIMING0` | live | Init waits tINIT, tDLLK |
| 0x05C | `INIT_TIMING1` | live | Init waits tMRD, tRP, tRFC |
| 0x060 | `DFI_PHASE` | live | Command phases, gear ratio, burst length |
| 0x064 | `PHY_TIMING` | live | t_phy_wrlat, t_rddata_en, memtype, refresh_burst |
| 0x068 | `SCHED_POLICY` | partly live | `dual_issue`, `fast_rd_release`, `fast_rearm_span` live; the rest inert on BANK_PICK |
| 0x06C | `SCHED_WR_WM` | inert | Write watermarks; unread on pumice |
| 0x070 | `PAGE_POLICY_CFG` | live | Page-policy mode |
| 0x074 | `PAGE_TIMEOUT_CFG` | live | Idle-close timer |
| 0x078 | `TIMINGS_RP_AP` | live | tRP after an auto-precharge self-close, per column path |
| 0x07C | `AGG` | build (`AGG_DEPTH` > 0) | Aggregation CAM control |
| 0x080..0x09C | `OBS_ROW_HIT[8]` | live | Per-bank row-hit counts |
| 0x0A0..0x0F0 | `CAL_*` | build (`HAS_LPDDR2`) | LPDDR2 ZQ and DQ calibration |
| 0x0C0..0x0DC, 0x100..0x13C | (holes) | retired | Old `OBS_*` registers (pumice BUG-020) |
| 0x140 | `REF_CTRL` | live | Refresh mode, postpone and pull-in credits |
| 0x144 | `REF_TIMING_PB` | live | REFpb intervals (LPDDR2) |
| 0x148..0x17C | `PAGE_STATS_*`, `SCHED_STATS_*`, `REF_STATS_*`, `STALL_*` | live | Free-running telemetry |
| 0x180..0x188 | `LP_MR1_OP`..`LP_MR3_OP` | live | LPDDR2 MRW OP data for init |
| 0x18C, 0x190 | `STORE_STATS_MERGE`, `STORE_STATS_RD_MERGE` | build (`AGG_DEPTH` > 0) | Aggregation joins |
| 0x1AC | `SCHED_FAIR_CFG` | live | Row-hit streak cap (MC-037) |
| 0x1B0..0x1CC | `SCHED_BANK_CNT_RD0..3`, `SCHED_BANK_CNT_WR0..3` | live | Records per bank |
| 0x1D0 | `SCHED_DIR_ADAPT` | live | Adaptive read / write switch |
| 0x1D4 | `SCHED_DIR_STARVE` | live | Switch starvation bound |
| 0x1D8..0x1E0 | (holes) | retired | Rest of the old `OBS_WORDS` window |
| 0x200..0x230 | `MON_*` | build (`HAS_MON`) | Ocelus observability |
| 0x300..0x34C | `PERF_*` | build (`PUMICE_PERF_CNT`) | Snapshot performance counters (MC-042) |
| 0xFF0 | `ID` | constant | 0xD2020001 |
| 0xFF4 | `BUILD` | constant | Reads 0 |

: Table 4.2.3: Register summary

## Field-Level Detail

All registers are 32 bits. Unlisted bits are reserved (`sw = r`, read 0).
"Reset" is the RDL reset value.

### CTRL @ 0x000 (rw)

| Bits | Field | Reset | Status | Notes |
|---|---|---|---|---|
| 0 | `init_start` | 0 | inert | Not connected; init starts by itself at reset release ([§5.1](../ch05_programming/01_initialization.md)) |
| 1 | `init_force_restart` | 0 | live | A rising edge restarts the init chain with the current CSR values. A plain stored bit: software writes 1, then 0 |
| 4 | `pwr_req_low_power` | 0 | inert | No power-state machine in pumice |
| 5 | `pwr_req_dpd` | 0 | inert | |
| 6 | `pwr_req_active` | 0 | inert | |
| 7 | `pwr_req_self_refresh` | 0 | inert | |
| 8 | `restart_quiesce_en` | 0 | build (`RESTART_QUIESCE`) | 1 = a restart first closes every bank and waits for the controller to go quiet |
| 31 | `soft_reset` | 0 | inert | Not connected |

: Table 4.2.4: CTRL fields

### STATUS @ 0x004 (r)

| Bits | Field | Status | Notes |
|---|---|---|---|
| 0 | `init_done` | live | 1 once the init chain is in its done state; drops on a restart. Same signal as the `init_done_o` port |
| 1 | `init_error` | inert | Reads 0 |
| 7:4 | `power_state` | inert | Reads 0 |
| 8 | `pasr_active` | inert | Reads 0 |
| 23:16 | `init_step_dbg` | inert | Reads 0 |
| 31 | `version_match` | inert | Reads 0 |

: Table 4.2.5: STATUS fields

### STATUS_HISTORY @ 0x008 (r)

| Bits | Field | Status | Notes |
|---|---|---|---|
| 31:0 | `history` | inert | Reads 0 |

: Table 4.2.6: STATUS_HISTORY fields

### JEDEC timing registers (rw)

Every timing field counts MC (`aclk`) cycles of command spacing, enforced as
exactly N ([§4.3](03_runtime_overrides.md)).

| Register | Bits | Field | Reset (dec) | Status |
|---|---|---|---|---|
| `TIMINGS_RC_RCD_RP_RAS` @ 0x010 | 7:0 | `tRC` | 60 | live |
| | 15:8 | `tRCD` | 15 | live |
| | 23:16 | `tRP` | 15 | live |
| | 31:24 | `tRAS` | 40 | live |
| `TIMINGS_RFC_REFI` @ 0x014 | 15:0 | `tRFC` | 16 | live |
| | 31:16 | `tREFI` | 1950 | live |
| `TIMINGS_RRD_FAW_WTR_CCD` @ 0x018 | 7:0 | `tRRD` | 6 | live |
| | 15:8 | `tFAW` | 35 | live |
| | 23:16 | `tWTR` | 4 | live |
| | 31:24 | `tCCD` | 4 | live; clamped up to `BURST_WORDS` |
| `TIMINGS_CL_CWL_WR` @ 0x01C | 7:0 | `CL` | 6 | inert (CL comes from the MR shadow) |
| | 15:8 | `CWL` | 4 | inert (CWL comes from the MR shadow) |
| | 23:16 | `tWR` | 15 | live |
| | 31:24 | `tRFCpb` | 70 | inert (REFpb recovery is `REF_TIMING_PB.trfc_pb`) |
| `TIMINGS_RTP_RTW` @ 0x054 | 7:0 | `tRTP` | 4 | live |
| | 15:8 | `tRTW` | 6 | live; floored in hardware (below) |
| `TIMINGS_RP_AP` @ 0x078 | 7:0 | `tRP_AP_RD` | 15 | live |
| | 15:8 | `tRP_AP_WR` | 15 | live |

: Table 4.2.7: JEDEC timing fields

`TIMINGS_RP_AP` is the tRP the bank timer reloads after an auto-precharge
self-close (RDA, WRA), per column path. The self-close fires when the bank's
later counter (tRAS from the ACT, or the column's tRTP / tWR) expires, and the
DRAM starts its internal precharge at that point, so the distance to the next
ACT is not the explicit PRE's tRP. It moved from granite to pumice under
memory-controllers MC-031. Its reset equals tRP's reset.

The tRTW floor (`pumice_top`, pumice BUG-014): the value used is
`max(tRTW, t_rddata_en + ceil(DRAM_BL / DFI_RATE) - t_phy_wrlat)`, so a write
can never land inside pumice's own read-capture window. The floor cannot see
read-path delay added outside the controller; tRTW must still cover the PHY's
read-return latency.

### MR0..MR3 @ 0x020 / 0x024 / 0x028 / 0x02C (rw)

| Register | Bits | Field | Reset | Status | Notes |
|---|---|---|---|---|---|
| `MR0` | 15:0 | `VAL` | 0x0433 | live | DDR2 MRS word: BL8, CL3, WR (0x400). The init chain issues `VAL \| 0x100` (DLL reset) first, then `VAL` |
| `MR1` | 15:0 | `VAL` | 0x0000 | live | DDR2 EMRS(1). The chain issues `VAL`, `VAL \| 0x380` (OCD default), then `VAL` (OCD exit) |
| `MR2` | 15:0 | `VAL` | 0x0000 | live | DDR2 EMRS(2) |
| `MR3` | 15:0 | `VAL` | 0x0000 | live | DDR2 EMRS(3) |

: Table 4.2.8: MR0..MR3 fields

The values take effect on the next init run (reset release or a restart). The
mode-register shadow decodes CL, CWL and BL from what the chain issues.

### PASR_BANK_MASK_RANK0 @ 0x030, PASR_SEG_MASK_RANK0 @ 0x034 (rw), TEMP_DERATE_RANK0 @ 0x038 (r)

| Register | Bits | Field | Reset | Status |
|---|---|---|---|---|
| `PASR_BANK_MASK_RANK0` | 7:0 | `pasr_banks` | 0 | inert |
| `PASR_SEG_MASK_RANK0` | 7:0 | `pasr_segs` | 0 | inert |
| `TEMP_DERATE_RANK0` | 1:0 | `temp_class` | 0 | inert (reads 0) |

: Table 4.2.9: LPDDR2 PASR and temperature fields

pumice has no self-refresh path, so nothing reads the PASR masks, and nothing
reads MR4 into `temp_class`.

### SCHED_TUNING @ 0x040 (retired, reserved in full)

Every field belonged to the pre-rearchitecture scheduler and was retired on
2026-09-09. The address stays reserved so the map does not shift. 0x044 (was
`PAGE_PRED_TUNING`) is an unmapped hole.

### REFRESH_TUNING @ 0x048 (rw)

| Bits | Field | Reset | Status | Notes |
|---|---|---|---|---|
| 3:2 | `page_policy_or` | 0 | live | Static page-policy override: 0 build default (OPEN), 1 OPEN, 2 CLOSE, 3 build default (was HYBRID) |

: Table 4.2.10: REFRESH_TUNING fields

The other bits are reserved (were `refpb_policy_or`, `refresh_defer_active`,
`zqcs_freq_hz`, retired 2026-09-09). Refresh mode and credits are `REF_CTRL`.
The page-policy engine is `PAGE_POLICY_CFG.policy_mode`; this field is the
older static override.

### ADDR_MAP @ 0x04C (rw)

| Bits | Field | Reset | Status | Notes |
|---|---|---|---|---|
| 4:0 | `bank_lsb` | 0x0A | live | Bank-field LSB in the byte-offset-stripped word address; the mapper clamps it to [0, `COL_WIDTH`]. 0x0A = `COL_WIDTH` at the default geometry = row-major |
| 8 | `hash_en` | 0 | live | Bank XOR hash: `bank ^= fold(row) ^ hash_seed` |
| 23:16 | `hash_seed` | 0 | live | Hash seed (`seed[BKW-1:0]`) |

: Table 4.2.11: ADDR_MAP fields

There is no scheme selector. Row-major, bank interleave and XOR hash are
settings of this one register (`common-ip/rtl/fub/mc_addr_mapper.sv`). The
record intakes split each transfer at the page chunk this register defines, so
keep `log2(DRAM burst words) <= bank_lsb` (`mc_rec_page_split`).

### INIT_TUNING @ 0x050 (rw)

| Bits | Field | Reset (dec) | Status |
|---|---|---|---|
| 3:0 | `zq_retries` | 3 | inert |
| 15:8 | `init_timeout_ms` | 10 | inert |

: Table 4.2.12: INIT_TUNING fields

The init chain has no timeout and no retry; nothing reads this register.

### INIT_TIMING0 @ 0x058, INIT_TIMING1 @ 0x05C (rw)

| Register | Bits | Field | Reset (dec) | Used by the init chain for |
|---|---|---|---|---|
| `INIT_TIMING0` | 15:0 | `t_init_wait` | 512 | DDR2: after `dfi_init_complete`. LPDDR2: after `dfi_init_complete` and after MRW(MR63) (tINIT4) |
| | 31:16 | `t_dll_wait` | 256 | DDR2: after MRS(0) + DLL reset (tDLLK). LPDDR2: after MRW(MR10) (tZQINIT) |
| `INIT_TIMING1` | 7:0 | `t_mrd_wait` | 8 | After every MRS / EMRS / MRW (tMRD, tMRW) |
| | 15:8 | `t_rp_wait` | 8 | DDR2: after each PREA |
| | 23:16 | `t_rfc_wait` | 16 | DDR2: after each of the two REFs |

: Table 4.2.13: Init wait fields

### DFI_PHASE @ 0x060 (rw)

| Bits | Field | Reset | Status | Notes |
|---|---|---|---|---|
| 2:0 | `rd_phase` | 0 | live | DFI phase of READ commands |
| 6:4 | `wr_phase` | 0 | live | DFI phase of WRITE commands |
| 8:7 | `gear_ratio` | build | read-only | log2(`DFI_RATE`), driven by `pumice_top` from its `DFI_RATE` parameter (`GEAR_RATIO`, `pumice_top.sv:172-174`, `:247`); writes are ignored. The DFI plane's `gear_i` takes the same build constant (`:578-580`), so the reported gear and the gear the plane runs cannot disagree. Reads 1 on the default `DFI_RATE` = 2 build and 2 on the Nexys A7 board build (`DFI_RATE` 4, the a7ddrphy's nphases). Micro Architect CSR reset ruling, 2026-12-17; before it the field was rw, reset 2, and a `DFI_RATE` = 2 build had to write 1 |
| 12:9 | `bl` | 8 | live | JEDEC burst length in device beats (4 / 8 / 16); with `gear_ratio` it sets the sub-word framing |
| 15:13 | `row_phase` | 0 | live | DFI phase of every non-column command (ACT, PRE, REF, MRS). The dual-issue row lane needs it different from `rd_phase` and `wr_phase` |

: Table 4.2.14: DFI_PHASE fields

The phase fields are sliced to `clog2(DFI_RATE)` bits. On the Nexys A7
a7ddrphy `rd_phase` is 0. With `row_phase` 1 and the columns on 0, an
ACT-to-column distance is one CK shorter than the MC-cycle count and a
column-to-PRE distance one CK longer; the board host's timing derivation
carries a full phase margin on every ns-derived delay.

### PHY_TIMING @ 0x064 (rw)

| Bits | Field | Reset (dec) | Status | Notes |
|---|---|---|---|---|
| 7:0 | `t_phy_wrlat` | 1 | live | WR command to `dfi_wrdata_en` |
| 15:8 | `t_rddata_en` | 6 | live | RD command to `dfi_rddata_en` |
| 16 | `memtype` | 0 | live | 0 = DDR2, 1 = LPDDR2 |
| 23:20 | `refresh_burst` | 1 | live | REFs drained per refresh request (1..8) |

: Table 4.2.15: PHY_TIMING fields

### SCHED_POLICY @ 0x068 (rw)

pumice builds only the BANK_PICK pick core (`mc_cmd_arb_bank`). The fields that
belonged to the per-entry FR-FCFS core are still wired from `pumice_top` into
the scheduler plane, but BANK_PICK does not read them.

| Bits | Field | Reset | Status | Notes |
|---|---|---|---|---|
| 1:0 | `order_mode` | 0 | inert | FR-FCFS core only |
| 3:2 | `prio_sub` | 0 | inert | FR-FCFS core only |
| 5:4 | `row_sel` | 0 | inert | FR-FCFS core only |
| 7:6 | `col_sel` | 0 | inert | FR-FCFS core only |
| 9:8 | `access_pref` | 0 | inert | FR-FCFS core only |
| 11 | `qos_en` | 0 | inert | FR-FCFS core only; AxQOS is not used |
| 12 | `dual_issue` | 1 | build (`DUAL_ISSUE`) | Resets 1 since the CSR reset ruling of 2026-12-17 (was 0). Row lane: a ready ACT or PRE rides the same DFI word as a column, on `DFI_PHASE.row_phase`. Effective only on DDR2, with `row_phase` different from both column phases and one column command per DFI word, so at the `row_phase` reset (0, equal to the column phases) the lane stays inert until `row_phase` is moved; the board host sets `row_phase` 1 |
| 13 | `fast_rd_release` | 1 | build (`FAST_RD_RELEASE`) | Once re-armed, commands skip the write-data lead (`CMD_DELAY`) until the next WRITE. 0 = the uniform delay. Safe to change at any time |
| 14 | `fast_rearm_span` | 1 | build (`FAST_REARM_SPAN`) | Re-arm rule (memory-controllers BUG-009). 1 = re-arm once every spacing an earlier delayed command started has expired at the DFI and the release line is empty. 0 = re-arm only after an idle run of `CMD_DELAY` plus the largest programmed timing. Needs `fast_rd_release` |
| 23:16 | `age_thresh` | 0 | inert | Feeds the record store's age flag, which BANK_PICK does not read |

: Table 4.2.16: SCHED_POLICY fields

Bit 10 is reserved (was `auto_precharge_en`, never consumed).

### SCHED_WR_WM @ 0x06C (rw)

| Bits | Field | Reset (dec) | Status |
|---|---|---|---|
| 7:0 | `wr_high_wm` | 2 | inert |
| 15:8 | `wr_low_wm` | 1 | inert |
| 23:16 | `wr_batch_max` | 16 | inert |

: Table 4.2.17: SCHED_WR_WM fields

BANK_PICK ignores the two watermarks. `wr_batch_max` reaches the pick core,
but pumice builds read priority on, and under read priority the batch cap is
the fixed constant 128 (`BANK_WR_BURST` in `pumice_core`). The write-depth
watermark pumice does use is `SCHED_DIR_ADAPT.wr_hi` / `wr_lo`.

### PAGE_POLICY_CFG @ 0x070, PAGE_TIMEOUT_CFG @ 0x074 (rw)

| Register | Bits | Field | Reset | Status | Notes |
|---|---|---|---|---|---|
| `PAGE_POLICY_CFG` | 2:0 | `policy_mode` | 3 | live | 0 build default (OPEN), 1 static_open, 2 static_close, 3 fixed_open, 4 drain_timeout; 5..7 retired codes fall to the build default |
| `PAGE_TIMEOUT_CFG` | 7:0 | `tr_init` | 0 | live | Idle MC cycles a row is held open before the background precharge in modes 3 and 4; 0 = no idle timer |

: Table 4.2.18: Page-policy fields

The modes (`common-ip/rtl/fub/mc_page_policy.sv`):

- **fixed_open (3, the reset).** Rows stay open; with `tr_init` nonzero an idle
  row is closed by a background precharge. The predictor arms close-on-drain
  per bank. With `tr_init` 0 this is open page plus the armed drain close.
- **drain_timeout (4).** Auto-precharge on a known conflict plus a
  history-gated drain close.
- **static_open (1)**, **static_close (2)**: as named.

The other fields of these two registers (`policy_scope`, `ctr_*`, `tr_min`,
`tr_max`, `tr_step`) are retired with the adaptive modes and reserved.

### AGG @ 0x07C (rw)

| Bits | Field | Reset (dec) | Status | Notes |
|---|---|---|---|---|
| 0 | `enable` | 1 | build (`AGG_DEPTH` > 0) | 1 = gather consecutive same-id sub-burst transactions to one DRAM burst into one record |
| 6:1 | `age` | 16 | build | Cycles an entry may wait for members, from its allocation; 0 = never wait |
| 11:7 | `bypass_thresh` | 0 | build | An entry waits only while more than this many records of its direction are queued |
| 15:12 | `idle` | 2 | build | Idle evict: an entry leaves once its host channel has carried no request for this many cycles; 0 = off |

: Table 4.2.19: AGG fields

The aggregation CAM (memory-controllers MC-044, deferred) is not built at
`AGG_DEPTH` = 0, the default and the BL4 SKU. Each AW still gets its own B and
each AR its own RLAST.

### OBS_ROW_HIT[8] @ 0x080 + 4n (r)

| Bits | Field | Status | Notes |
|---|---|---|---|
| 31:0 | `VAL` | live | Per-bank row hits: column commands issued to a bank whose row was already open. Free-running; read twice and subtract for a window |

: Table 4.2.20: OBS_ROW_HIT fields

The regmap names them `OBS_ROW_HIT0_ROW_HIT` .. `OBS_ROW_HIT7_ROW_HIT`.

### LPDDR2 calibration registers (0x0A0..0x0F0)

Live only on a `HAS_LPDDR2` build with `PHY_TIMING.memtype` = 1; the board SKU
builds `HAS_LPDDR2` = 0. Behaviour: [ch02/23](../ch02_blocks/23_zq_ctrl.md),
[ch02/24](../ch02_blocks/24_lp_cal.md),
[§4.5](05_training_interface_contracts.md).

| Register | Bits | Field | Reset | Access | Notes |
|---|---|---|---|---|---|
| `CAL_CTRL` @ 0x0A0 | 0 | `zq_en` | 0 | rw | Enable periodic ZQCS / ZQCL |
| | 1 | `zq_defer_en` | 0 | rw | Hold ZQ under demand |
| | 4 | `cal_start` | 0 | rw, `singlepulse` | Write 1 to start one DQ-cal sequence; writing 0 does nothing; reads 0 |
| | 5 | `cal_abort` | 0 | rw, `singlepulse` | Write 1 to abort the running sequence; writing 0 does nothing; reads 0 |
| | 28:16 | `zq_overdue_max` | 0 | rw | Max ZQ deferral cycles before overdue; 0 = no cap |
| `CAL_ZQ_INTERVAL` @ 0x0A4 | 31:0 | `VAL` | 0 | rw | ZQCS interval in MC cycles; 0 = disabled |
| `CAL_ZQ_TIMING` @ 0x0A8 | 15:0 | `t_zqcs` | 0 | rw | ZQCS post-grant hold |
| | 31:16 | `t_zqcl` | 0 | rw | ZQCL post-grant hold |
| `CAL_TRAIN_TIMING` @ 0x0AC | 15:0 | `t_mrr` | 2 | rw | MRR-to-MRR spacing |
| | 31:16 | `t_readout` | 0 | rw | MRR issue to data timeout |
| `CAL_MRR32_DATA[4]` @ 0x0B0 + 4n | 31:0 | `VAL` | 0 | r | First captured DFI beat of MRR MR32 (pattern A), 32-bit slices |
| `CAL_MRR40_DATA[4]` @ 0x0E0 + 4n | 31:0 | `VAL` | 0 | r | First captured DFI beat of MRR MR40 (pattern B) |
| `CAL_STATUS` @ 0x0F0 | 0 | `zq_busy` | 0 | r | ZQ post-grant hold active |
| | 1 | `cal_busy` | 0 | r | DQ calibration busy |
| | 2 | `cal_done` | 0 | r | DQ calibration done (sticky) |
| | 3 | `cal_err` | 0 | r | DQ calibration error (sticky) |
| | 4 | `zq_overdue` | 0 | r | ZQ interval expired without a grant |
| | 31:16 | `zqcs_total` | 0 | r | ZQ commands issued since reset |

: Table 4.2.21: LPDDR2 calibration fields

`cal_start` and `cal_abort` are `singlepulse` command fields
(memory-controllers BUG-017, 2026-12-17): a write of 1 makes the field's value
high for the one cycle after the write, `pumice_top` wires that value
(`hwif_out.CAL_CTRL.cal_start.value`, `pumice_top.sv:592-596`) to the
calibrator, and the field reads back 0. Writing 0 does nothing, so a write of
`CAL_CTRL` that changes only the ZQ enables starts and aborts nothing. Before
the fix both tops wired the `swmod` strobe, which pulsed on every write
covering byte 0 whatever was written: a ZQ-enable write started and aborted
a calibration in the same cycle. A `cal_start` while a sequence runs is
ignored. The FUBs gate the run: `cal_start` needs `init_done` and LPDDR2;
`zq_en` additionally needs a nonzero interval. A `t_readout` of 0 makes the
calibration wait states time out on the first cycle without data, so program a
real window first. The sticky `cal_done` / `cal_err` survive `cal_abort` and
are re-armed by the next `cal_start`.

### REF_CTRL @ 0x140, REF_TIMING_PB @ 0x144

| Register | Bits | Field | Reset | Access | Notes |
|---|---|---|---|---|---|
| `REF_CTRL` | 1:0 | `mode` | 0 | rw | 0 build default (REFab), 1 REFab, 2 REFpb round-robin (taken only when `memtype` = LPDDR2), 3 = REFab |
| | 7:4 | `postpone_limit` | 0 | rw | Refreshes postponed under demand; 0 = strict. Clamped to 6 so the 8-deep pending count can always force one |
| | 11:8 | `pullin_limit` | 0 | rw | Refreshes pulled in on idle; 0 = strict. Clamped to 8 |
| | 12 | `perbank_supported` | 0 | r | 1 when `PHY_TIMING.memtype` = LPDDR2 (DDR2 has no REFpb) |
| `REF_TIMING_PB` | 15:0 | `trefi_pb` | 0 | rw | REFpb interval; 0 = tREFI / 8 |
| | 23:16 | `trfc_pb` | 0 | rw | REFpb recovery |

: Table 4.2.22: Refresh mode fields

### Telemetry @ 0x148..0x17C (r, live, free-running)

| Offset | Register | Counts |
|---|---|---|
| 0x148 | `PAGE_STATS_HIT` | Every column command issued; not a hit count despite the name. For row hits read `OBS_ROW_HIT`. Do not derive hits as `PAGE_STATS_HIT - SCHED_STATS_ACT`: that goes negative under a background-close mode (pumice ISSUE-014) |
| 0x14C | `PAGE_STATS_MISS` | ACT after a conflict PRE |
| 0x150 | `PAGE_STATS_EMPTY` | ACT to an idle bank |
| 0x154 | `SCHED_STATS_ACT` | ACT commands |
| 0x158 | `SCHED_STATS_PRE` | PRE and PREA commands |
| 0x15C | `REF_STATS_REF` | REF commands (free-running, see below) |
| 0x160 | `STALL_BP` | Picked, DFI not ready |
| 0x164 | `STALL_REFRESH` | Blocked by a refresh request or drain |
| 0x168 | `STALL_TURNAROUND` | Blocked by tWTR / tRTW |
| 0x16C | `STALL_TCCD` | Blocked by tCCD |
| 0x170 | `STALL_ACTLIMIT` | Blocked by tFAW / tRRD |
| 0x174 | `STALL_BANKTIMER` | Blocked by a per-bank timer |
| 0x178 | `STALL_NOREQ` | Nothing to issue (includes host idle, see below) |
| 0x17C | `REF_STATS_REF_BUSY` | REF commands issued with work pending |

: Table 4.2.23: Free-running telemetry

**Reading the stall counters.** The seven `STALL_*` counters classify each
cycle the pick core did not fire, charged to one cause in priority order.
`STALL_NOREQ` also ticks during host idle, so a host-bracketed delta reads
mostly idle whatever the workload; rank the other six. A high share proves a
term was unsatisfied, not that relaxing it would help: confirm a stall verdict
by moving the knob.

**`REF_STATS_REF` vs `REF_STATS_REF_BUSY`.** Refresh is autonomous, so
`REF_STATS_REF` counts during host round trips too; a host-bracketed delta of it
times the host, not the workload. `REF_STATS_REF_BUSY` counts only refreshes
issued with schedulable work, which is the number that costs bandwidth.

### LP_MR1_OP @ 0x180, LP_MR2_OP @ 0x184, LP_MR3_OP @ 0x188 (rw)

| Register | Bits | Field | Reset | Notes |
|---|---|---|---|---|
| `LP_MR1_OP` | 7:0 | `VAL` | 0x23 | LPDDR2 MR1 OP: BL8, nWR3 |
| `LP_MR2_OP` | 7:0 | `VAL` | 0x01 | LPDDR2 MR2 OP: RL3 / WL1 |
| `LP_MR3_OP` | 7:0 | `VAL` | 0x02 | LPDDR2 MR3 OP: drive strength 40 ohm |

: Table 4.2.24: LPDDR2 MRW OP fields

Issued by the LPDDR2 init chain only.

### STORE_STATS_MERGE @ 0x18C, STORE_STATS_RD_MERGE @ 0x190 (r)

| Register | Bits | Field | Status | Counts |
|---|---|---|---|---|
| `STORE_STATS_MERGE` | 31:0 | `VAL` | build (`AGG_DEPTH` > 0) | Write aggregation joins |
| `STORE_STATS_RD_MERGE` | 31:0 | `VAL` | build (`AGG_DEPTH` > 0) | Read aggregation joins |

: Table 4.2.25: Store statistics

The record store has no write or read combining; at `AGG_DEPTH` = 0 both read 0.

### SCHED_FAIR_CFG @ 0x1AC (rw)

| Bits | Field | Reset (dec) | Status | Notes |
|---|---|---|---|---|
| 0 | `streak_en` | 1 | live | Row-hit streak cap enable |
| 15:8 | `streak_cap` | 32 | live | Once one (bank, row) has taken this many consecutive column commands while records of other AXI ids wait, the waiting records are served as a batch before the stream's next column; the batch also ends the record lock. 0 = off |

: Table 4.2.26: SCHED_FAIR_CFG fields

Always built on the record store (memory-controllers MC-037, MC-043): with no
burst cap a record streams to the end of its page chunk, and this cap is the
only bound inside a page. Takes effect immediately.

### SCHED_BANK_CNT_RD0..3 @ 0x1B0, SCHED_BANK_CNT_WR0..3 @ 0x1C0 (r)

| Bits | Field | Notes |
|---|---|---|
| 7:0 | `b0` | Records allocated to bank 4k in register k |
| 15:8 | `b1` | Bank 4k+1 |
| 23:16 | `b2` | Bank 4k+2 |
| 31:24 | `b3` | Bank 4k+3 |

: Table 4.2.27: Per-bank record counts

Live counts from the record store's head records (`BANK_CNT` = 1 in
`pumice_core`). With `NUM_BANKS` = 8 only registers 0 and 1 of each direction
carry banks; 2 and 3 read 0. A write record counts from its push to its
eviction.

### SCHED_DIR_ADAPT @ 0x1D0, SCHED_DIR_STARVE @ 0x1D4 (rw)

The adaptive read / write switch of `mc_cmd_arb_bank` (`DIR_ADAPT`, always
built in pumice). Resets are the measured recommended values. Mechanism:
[ch02/26](../ch02_blocks/26_cmd_arb_bank.md).

| Register | Bits | Field | Reset (dec) | Meaning |
|---|---|---|---|---|
| `SCHED_DIR_ADAPT` | 0 | `en` | 1 | 1 = the adaptive switch; 0 = BANK_PICK's plain direction register |
| | 1 | `close_excl` | 0 | A blocked owner closes the other side's open row only while it has no column request in any bank |
| | 7:4 | `close` | 0 | Own-column drought (cycles) before a blocked owner may close a row the other direction holds open; 0 = at once |
| | 13:8 | `wr_hi` | 0 | Write depth (schedulable `head` + `head2` records) that forces a write drain; 0 = off |
| | 21:16 | `wr_lo` | 4 | Write depth that releases the drain |
| | 31:24 | `idle` | 32 | Own-column drought before the bus may turn (at least tRTW leaving reads, tWTR leaving writes) |
| `SCHED_DIR_STARVE` | 11:0 | `starve` | 128 | Cycles the waiting direction may hold live work with no column before it takes the bus; 0 = no bound |

: Table 4.2.28: SCHED_DIR_ADAPT and SCHED_DIR_STARVE fields

Two fixes shape how these terms interact (both cycle-identical at the resets):

- A turn clears the hold counters, and the stall and starvation flags now load
  their compares on the cleared counters, so a turn cannot be undone the next
  cycle by a stale flag (ISSUE-018, closed 2026-12-16).
- With a write drain armed (`wr_hi` nonzero) a read turn taken by starvation
  stands until a read column fires or the direction flips: starvation outranks
  the drain (ISSUE-020, Micro Architect ruling 2026-12-16, commit bf0cfbf27).
  Writes are held out at most the stall threshold, `max(idle, tRTW) + 1`.

### MON_* @ 0x200..0x230 (Ocelus observability)

Live only on a `HAS_MON` build (`pumice_top` default 0; the board SKU does not
build it). With `HAS_MON` = 0 the writes have no effect and the status
registers read 0.

| Offset | Register | Fields (bits, reset) |
|---|---|---|
| 0x200 | `MON_CTRL` | `RD_EN`[0]=0, `WR_EN`[1]=0, `CORE_EN`[2]=0, `ERROR_EN`[3]=1, `COMPL_EN`[4]=0, `TIMEOUT_EN`[5]=1, `THRESH_EN`[6]=0, `FREQ_SEL`[11:8]=0, `TIMEOUT_US`[31:16]=1000 |
| 0x204 | `MON_LATENCY_THRESH` | `VAL`[31:0]=4096 |
| 0x208 | `MON_ROUTE` | `PKT_MASK`[15:0]=0, `ERR_SELECT`[31:16]=0x0009 |
| 0x20C | `MON_CORE_EV` | `EV_EN`[15:0]=0x007F, `ACTIVE_THRESH`[31:16]=8 |
| 0x210 | `MON_BASE_ADDR` | `VAL`[31:0]=0 |
| 0x214 | `MON_LIMIT_ADDR` | `VAL`[31:0]=0 |
| 0x218 | `MON_ERR_BASE_ADDR` | `VAL`[31:0]=0 |
| 0x21C | `MON_ERR_LIMIT_ADDR` | `VAL`[31:0]=0 |
| 0x220 | `MON_WATERMARK` | `FLUSH`[15:0]=8, `ERR_FLUSH`[31:16]=3 |
| 0x224 | `MON_ERR_STATUS` (r) | `REC_COUNT`[15:0], `DROPPED`[31:16] |
| 0x228 | `MON_RD_STATS` (r) | `ERRORS`[15:0], `COMPLETIONS`[31:16] |
| 0x22C | `MON_WR_STATS` (r) | `ERRORS`[15:0], `COMPLETIONS`[31:16] |
| 0x230 | `MON_CORE_STATS` (r) | `ERRORS`[15:0] |

: Table 4.2.29: Ocelus observability registers

`RD_EN` / `WR_EN` enable the read and write port monitors (0 also clears their
tables); `CORE_EN` enables the internal-event monitor. The packet writer
leaves on the `m_axil_mon_*` port and `mon_irq_o` pulses once per error record
landed ([§3.1](../ch03_interfaces/01_axi4_interface_spec.md)). Field-level
descriptions are in the RDL.

### PERF_* @ 0x300..0x34C (memory-controllers MC-042)

Built only with `PUMICE_PERF_CNT` = 1 (`mc_perf_counters`, the same block at
the same addresses in gabbro, granite and pumice). Without it every `PERF_*`
register reads 0 and `PERF_INFO.built` reads 0.

| Offset | Register | Access | Contents |
|---|---|---|---|
| 0x300 | `PERF_CTRL` | w, single pulse | `snap`[0]: copy every live counter into its shadow and restart the live counters from zero in the same cycle |
| 0x304 | `PERF_INFO` | r | `built`[0] = `PUMICE_PERF_CNT` |
| 0x308 / 0x30C | `PERF_CYCLES_LO` / `_HI` | r | Cycles between the last two snaps, 48 bits (HI is bits 47:32 in [15:0]) |
| 0x310 | `PERF_CMD_RD` | r | Read columns (RD + RDA) |
| 0x314 | `PERF_CMD_RDA` | r | Read columns with auto-precharge |
| 0x318 | `PERF_CMD_WR` | r | Write columns (WR + WRA) |
| 0x31C | `PERF_CMD_WRA` | r | Write columns with auto-precharge |
| 0x320 | `PERF_CMD_ACT` | r | ACTs, both command lanes |
| 0x324 | `PERF_CMD_PRE` | r | PRE + PREA + every auto-precharge, both lanes |
| 0x328 | `PERF_ROW_HIT` | r | Read columns whose first command at the pick was the column itself |
| 0x32C | `PERF_ROW_EMPTY` | r | Read columns whose first command was an ACT of their row |
| 0x330 | `PERF_ROW_CONFLICT` | r | Read columns whose first command was a PRE of another row |
| 0x334 | `PERF_AR_STALL` | r | Cycles with `arvalid` high and `arready` low at the core port |
| 0x338 / 0x33C | `PERF_RDQ_OCC_SUM_LO` / `_HI` | r | Sum over cycles of read bursts outstanding (AR to RLAST), 48 bits |
| 0x340 | `PERF_RDQ_OCC_MAX` | r | Most read bursts outstanding in any cycle, [15:0] |
| 0x344 / 0x348 | `PERF_RD_LAT_SUM_LO` / `_HI` | r | Sum over cycles of reads with an AR handshake and no R beat yet, 48 bits |
| 0x34C | `PERF_RD_LAT_CNT` | r | AR handshakes |

: Table 4.2.30: Performance counter registers

Every counter saturates. Snap once to start a window (discard what it
returns), snap again to end it; the shadows then hold one coherent window, so a
LO / HI pair cannot tear. Mean AR-to-first-R latency is
`PERF_RD_LAT_SUM / PERF_RD_LAT_CNT` (Little's law).

### ID @ 0xFF0, BUILD @ 0xFF4 (r, constant)

| Register | Bits | Field | Value |
|---|---|---|---|
| `ID` | 7:0 | `version` | 0x01 |
| | 15:8 | `memtype` | 0x00 |
| | 23:16 | `n_phases` | 0x02 |
| | 31:24 | `module_id` | 0xD2 |
| `BUILD` | 31:0 | `VAL` | 0 |

: Table 4.2.31: ID and BUILD

Both are RDL constants. `ID.memtype` and `ID.n_phases` do not follow the build
or the `PHY_TIMING.memtype` setting, and `BUILD` is not a build hash. Software
learns the build from the build itself (`DFI_RATE`, `HAS_LPDDR2`) and selects
the family with `PHY_TIMING.memtype`.

## Arrays and Rank Scope

The RDL declares one rank: `PASR_*_RANK0` and `TEMP_DERATE_RANK0`, all inert.
The arrays `OBS_ROW_HIT[8]`, `CAL_MRR32_DATA[4]` and `CAL_MRR40_DATA[4]` are
flattened in the regmap to indexed names (`OBS_ROW_HIT0_ROW_HIT`,
`CAL_MRR32_DATA0_VAL`). There is no capability register.

## Reset Values

Reset values are the RDL initializers, echoed in the regmap's `default`
entries. They are the recommended settings for the controller's own policy
fields (page mode, direction switch, fairness, fast release). The JEDEC timing
and mode-register resets are a placeholder DDR2 set, not the board's; the board
host derives and writes its own before restarting init
([§5.1](../ch05_programming/01_initialization.md)).

## Open Questions

- The RDL descriptions that disagreed with the RTL (the `policy_mode` reset
  and mode 4, the 0x078 / 0x07C hole comments, "FR-FCFS core only" wording on
  a BANK_PICK-only controller, self-clearing `cal_start`, and the unwired
  `CTRL.init_start` / `CTRL.soft_reset`) were corrected in the 2026-12-17 RDL
  cleanup, with the `CAL_CTRL` fields made `singlepulse` (BUG-017) and
  `gear_ratio` made read-only. This chapter follows the RTL where any
  description still differs.
- `ID` and `BUILD` are constants; a build-reflecting identification register
  would need `hwif_in` drive.
