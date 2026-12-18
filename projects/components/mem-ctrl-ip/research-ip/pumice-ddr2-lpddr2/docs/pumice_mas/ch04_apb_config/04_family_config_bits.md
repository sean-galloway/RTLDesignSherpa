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

# Family Config Knobs (DDR2 / LPDDR2)

> Per HAS §5.4 for the family-wide config philosophy. This MAS chapter is the **implementation-level** detail for **this controller** specifically: which CSR fields select DDR2-vs-LPDDR2 behavior and which fields are present-but-inert on this generation.
>
> The controller is a two-family design (DDR2 + LPDDR2). The single most important family selector is `PHY_TIMING.memtype` (0 = DDR2, 1 = LPDDR2), which `pumice_top` maps to the core's `memtype_i` and which the init sequencer and DFI command formatter branch on. There is **no** family capability register, and `ID` @ 0xFF0 is a constant: it does not report the build's memtype or phase count.

---

## The Family Selector: `PHY_TIMING.memtype`

| memtype | Family | What it changes |
|---|---|---|
| 0 | DDR2 | `mc_xddr2_init_sequencer` runs the DDR2 PREA / EMRS / MRS / REF chain; `mc_xddr2_cmd_formatter` drives the RAS / CAS / WE command bus; the dual-issue row lane may run |
| 1 | LPDDR2 | The init chain runs the MRW chain (MR63, MR10, MR1, MR2, MR3); the formatter packs the JESD209-2F CA word onto `dfi_address`; REFpb becomes available (`REF_CTRL.mode` = 2) and `REF_CTRL.perbank_supported` reads 1; the training plane may run on a `HAS_LPDDR2` build |

: Table 4.4.1: The family selector

`memtype` is set before init and left fixed ([§4.3](03_runtime_overrides.md)).
DDR2 is the board target; the board SKU builds `HAS_LPDDR2` = 0, which removes
the LPDDR2 training plane (ZQ and DQ calibration).

## Field-by-Field Applicability

Fields below are the CSR fields of `rtl/macro/pumice_csr.rdl`. The full map,
with the live / inert status of every field, is [§4.2](02_csr_map.md).

### SCHED_TUNING (0x040), retired

Reserved in full since 2026-09-09.

### SCHED_POLICY (0x068)

| Field | DDR2 | LPDDR2 |
|---|---|---|
| `dual_issue` | Live on a `DUAL_ISSUE` build with `row_phase` off both column phases and one column per DFI word | Ignored (an LPDDR2 command fills the CA word) |
| `fast_rd_release`, `fast_rearm_span` | Live | Live |
| `order_mode`, `prio_sub`, `row_sel`, `col_sel`, `access_pref`, `qos_en`, `age_thresh` | Inert (BANK_PICK does not read them) | Inert |

: Table 4.4.2: SCHED_POLICY applicability

### REFRESH_TUNING (0x048)

| Field | Applicability |
|---|---|
| `page_policy_or` | Both: 0 build default (OPEN), 1 OPEN, 2 CLOSE, 3 build default |

: Table 4.4.3: REFRESH_TUNING applicability

The refresh fields of this register were retired on 2026-09-09; refresh mode
and credits are `REF_CTRL` (both families; REFpb on LPDDR2 only).

### ADDR_MAP (0x04C), family-agnostic

| Field | Applicability |
|---|---|
| `bank_lsb` | Both; the single address-map knob. `COL_WIDTH` = row-major; smaller = bank interleave |
| `hash_en`, `hash_seed` | Both; bank XOR hash |

: Table 4.4.4: ADDR_MAP applicability

DDR2 and LPDDR2 have no bank groups, so there is no bank-group field.

### INIT_TUNING (0x050), INIT_TIMING0/1 (0x058 / 0x05C)

| Field | DDR2 | LPDDR2 |
|---|---|---|
| `zq_retries`, `init_timeout_ms` | Inert | Inert |
| `t_init_wait` | After `dfi_init_complete` | After `dfi_init_complete`, and after MRW(MR63) (tINIT4) |
| `t_dll_wait` | After MRS(0) + DLL reset (tDLLK) | After MRW(MR10) (tZQINIT) |
| `t_mrd_wait` | After each MRS / EMRS | After MRW(MR1), MR2, MR3 (tMRW) |
| `t_rp_wait`, `t_rfc_wait` | After each PREA, each REF | Unused |

: Table 4.4.5: Init field applicability

### Mode-register words

| Register | Applicability |
|---|---|
| `MR0`..`MR3` | DDR2 only: the words the DDR2 chain issues |
| `LP_MR1_OP`..`LP_MR3_OP` | LPDDR2 only: the OP bytes of MRW(MR1..MR3) |

: Table 4.4.6: Mode-register applicability

### PHY_TIMING (0x064)

| Field | Applicability |
|---|---|
| `memtype` | The family selector (above) |
| `t_phy_wrlat` | Both; WR command to `dfi_wrdata_en` (reset 1) |
| `t_rddata_en` | Both; RD command to `dfi_rddata_en` (reset 6) |
| `refresh_burst` | Both; REFs drained per request |

: Table 4.4.7: PHY_TIMING applicability

### LPDDR2-specific registers that pumice does not use

| Register / field | Status |
|---|---|
| `PASR_BANK_MASK_RANK0` (0x030), `PASR_SEG_MASK_RANK0` (0x034) | Inert on both families: pumice has no self-refresh path |
| `TEMP_DERATE_RANK0` (0x038) | Inert; reads 0 (nothing reads MR4) |
| `TIMINGS_CL_CWL_WR.tRFCpb` | Inert; REFpb recovery is `REF_TIMING_PB.trfc_pb` |
| `CTRL.pwr_req_dpd` and the other `pwr_req_*` bits | Inert; there is no power-state machine |

: Table 4.4.8: Declared but unused LPDDR2 fields

## Feature Discovery

There is no capability register. `ID` @ 0xFF0 reads the constant 0xD2020001
(`module_id` 0xD2, `n_phases` 0x02, `memtype` 0x00, `version` 0x01) on every
build, and `BUILD` @ 0xFF4 reads 0. The two discoverable facts at run time are
`REF_CTRL.perbank_supported` (follows `PHY_TIMING.memtype`) and
`PERF_INFO.built` (`PUMICE_PERF_CNT`). Everything else (`DFI_RATE`,
`HAS_LPDDR2`, `DUAL_ISSUE`, `HAS_MON`) is known from the build.

## Not Present in This Generation

Fine-granularity refresh, write levelling, MPR, CA training, command-bus
training, bank groups and inline ECC have no field in this controller's map.

## Open Questions / Future Work

- **Multi-rank family fields.** PASR and temperature registers exist for rank 0
  only, and are inert.
- **Capability register.** A build-reflecting `ID` would need `hwif_in` drive.
- **Power states.** `CTRL.pwr_req_*` (including DPD) have no datapath.
