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

# Family-Wide Config Bits

This section was written as a **family-wide config-bit registry**: a catalog of runtime configuration bits meant to be shared by the DDR2 / LPDDR2, DDR3 / LPDDR3 and DDR4 / LPDDR4 controllers, with the same names and encodings so one driver template and one test helper set could serve the family. The intent stands. This revision (synced to the RTL on 2026-12-17) separates what pumice implements from what was only proposed.

The intent behind a shared registry:

- **Software portability**: one driver template, per-flavor capability checks.
- **Bring-up portability**: bring-up software written for one generation mostly works on another.
- **Verification portability**: the cocotb CSR helpers are reused; registers are always accessed by name through the generated regmap.
- **Debug consistency**: one config-dump script for every flavor.

A field that a flavor does not implement reads its reset value and ignores the hardware; a write to it is accepted without error.

## What Pumice Implements

The live runtime configuration of the pumice RTL, by register. Field detail and offsets are in §6.3; the RDL (`rtl/macro/pumice_csr.rdl`) is authoritative.

| Register | Live fields | Notes |
|---|---|---|
| `CTRL` | `init_force_restart`, `restart_quiesce_en` | `init_start`, `pwr_req_*` and `soft_reset` are not read. |
| `TIMINGS_*` | tRC, tRCD, tRP, tRAS, tRFC, tREFI, tRRD, tFAW, tWTR, tCCD, tWR, tRTP, tRTW, tRP_AP_RD, tRP_AP_WR | `TIMINGS_CL_CWL_WR.CL`, `CWL` and `tRFCpb` are not read (CL / CWL come from the mode-register decode; the per-bank recovery is `REF_TIMING_PB.trfc_pb`). |
| `MR0..MR3`, `LP_MR1..3_OP` | all | DDR2 and LPDDR2 init values. |
| `INIT_TIMING0`, `INIT_TIMING1` | all | Init waits. `INIT_TUNING` is not read. |
| `DFI_PHASE`, `PHY_TIMING` | all | `PHY_TIMING.memtype` selects DDR2 / LPDDR2. |
| `ADDR_MAP` | `bank_lsb`, `hash_en`, `hash_seed` | |
| `REFRESH_TUNING` | `page_policy_or` | 0/3 build default (OPEN), 1 OPEN, 2 CLOSE. `refpb_policy_or`, `refresh_defer_active` and `zqcs_freq_hz` were retired 2026-09-09. |
| `PAGE_POLICY_CFG`, `PAGE_TIMEOUT_CFG` | `policy_mode`, `tr_init` | See below. |
| `REF_CTRL`, `REF_TIMING_PB` | `mode`, `postpone_limit`, `pullin_limit`; `trefi_pb`, `trfc_pb` | Replaced the retired `REFRESH_TUNING` refresh fields. |
| `SCHED_POLICY` | `dual_issue`, `fast_rd_release`, `fast_rearm_span` | `order_mode`, `prio_sub`, `row_sel`, `col_sel`, `access_pref`, `qos_en`, `age_thresh` are not read by the BANK_PICK core. |
| `SCHED_WR_WM` | none | Not read by the BANK_PICK core. |
| `SCHED_FAIR_CFG` | `streak_en`, `streak_cap` | MC-037 streak cap. |
| `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE` | all | Direction policy (§3.2). |
| `AGG` | all | Read only when `AGG_DEPTH > 0`. |
| `CAL_*` | all (LPDDR2) | Training plane (§3.9). |
| `PERF_CTRL` | `snap` | With `PUMICE_PERF_CNT = 1`. |
| `MON_*` | all | With `HAS_MON = 1`. |

The retired `SCHED_TUNING` register (0x040, retired 2026-09-09) is all reserved: `lookahead_active`, `force_inorder`, `happy_enable`, `age_max_runtime`, `txn_queue_high_water` and `lookahead_max_obs` no longer exist. PASR (`PASR_BANK_MASK_RANK0`, `PASR_SEG_MASK_RANK0`) and `TEMP_DERATE_RANK0` exist in the map but are not read.

## PAGE_POLICY_CFG / PAGE_TIMEOUT_CFG

The runtime page-policy engine (`mc_page_policy`).

| Field | Width | Reset | Notes |
|-------|-------|-------|-------|
| `PAGE_POLICY_CFG.policy_mode` | 3 | **3** | 0 = build default, 1 = static_open, 2 = static_close, 3 = fixed_open (the background idle-timeout precharge, plus the predictor-armed close-on-drain). See the note on mode 4 below. 5 to 7 are retired (5 on 2026-09-27, TASK-014; 6/7 on 2026-09-26, TASK-011) and fall through to the build default. |
| `PAGE_TIMEOUT_CFG.tr_init` | 8 | **0** | Idle MC cycles before the background precharge fires. **0 disables the idle timer**; it is not a build-default sentinel. The reset moved from 2 to 0 on 2026-10-23 (pumice TASK-048): under fixed_open the armed close-on-drain now closes the row walk, and at two or more threads the 2-cycle timer closed banks whose generator had nothing queued yet. Mode 3 with `tr_init = 0` is therefore not plain open page. |
| other fields | — | 0 | Reserved; the retired adaptive-mode fields hold their bit positions so the live fields do not move. |

**Mode 4.** The RDL field description calls 4 retired, but `mc_page_policy` implements 4 as `MODE_DRAIN_TIMEOUT` (added 2026-10-30): auto-precharge on a known conflict, a drained-queue close gated by the bank's history (`drain_close_ok_o`), and otherwise the idle timeout (`common-ip/rtl/fub/mc_page_policy.sv:225-236`, `:272-297`). Mode 4 has not been characterized on the record store.

**History.** The 2026-09-27 board measurement that made fixed_open the reset (75 MHz, BL4 x16, 24 cells, every cell clean: +9.1% `col_major`, +35.1% `col_major_interleaved`, flat on `incremental` and `row_major`) was taken with `tr_init = 2`, before close-on-drain and before the record store. The adaptive modes 4 (`adapt_time`, measured equal to fixed_open at its floor) and 5 (`adapt_access`, auto-precharge at 4.9x the activations of a background precharge) were removed on 2026-09-27 with `PAGE_ADAPT_CFG`.

Address 0x078 (the deleted `PAGE_ADAPT_CFG`) was a hole after 2026-09-27; it now holds `TIMINGS_RP_AP`, and 0x07C (once `PAGE_RBL_CFG`) holds `AGG`.

## ADDR_MAP

| Bit Field   | Width | Reset | Description |
|-------------|-------|-------|-------------|
| `bank_lsb`  | 5     | `0x0A` | Bank-field LSB in the word address. `= COL_WIDTH` -> ROW_MAJOR; lower -> interleave. RTL clamps to `[0, COL_WIDTH]`. |
| `hash_en`   | 1     | 0     | Bank XOR-hash fold (`bank ^= fold(row) ^ hash_seed`), the old XOR_HASH scheme. |
| `hash_seed` | 8     | 0     | XOR-hash seed. |

## Proposed Family Bits Not Implemented in Pumice

The registry proposed the bits below for later generations or for features pumice does not have. None exists in the pumice RDL; they are listed so the family allocation stays visible:

- Scheduling: `bank_group_balance` (DDR4+), `qos_high_priority`.
- Refresh: `fgr_mode` (DDR3+), `refresh_per_rank`.
- Init: `wl_retries`, `mpr_enable` (DDR3+), `ca_train_enable` (LPDDR3+), `cbt_enable` (LPDDR4).
- Power: `apd_idle_threshold`, `srf_idle_threshold`, `dpd_enable`, `pasr_active`, `ckedis_after_sr`, `low_freq_mode`.
- ECC: `ecc_enable`, `ecc_correct_mode`.
- Rank: `rank_enable_mask`, `odt_rule_or`, `num_ranks_obs`, `cs_assert_cycles`.
- A packed capability vector (`cap_*`).

## Quiet-Point Behavior

Configuration fields are read directly by the core; there is no `config_apply` strobe or `config_settled` status bit. Software changes configuration only while the controller is idle (§5.1).

## Build Discovery via the ID Register

`ID` at `0xFF0` reads the constant `0xD2020001` (`module_id = 0xD2`, `n_phases = 2`, `memtype = 0`, `version = 1`). The fields are RDL reset values with no hardware connection, so they do not reflect the build's `DFI_RATE` or the programmed memtype. `PERF_INFO.built` reports whether the PERF_* block was built. There is no capability vector.
