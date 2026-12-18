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

# Refresh and Power-State Programming

> Per HAS §3.4 / §3.5 for architecture and §2.11 for FUB detail. This chapter is the **software-side** view of refresh and power configuration. Register writes are the PeakRDL cpuif (`csr_write`/`csr_read`); there is no apply/commit handshake — fields drive the core live (see §4.3).

---

## Tuning Refresh Behavior

Refresh is autonomous after `init_done`: `mc_xddr2_refresh_ctrl` (in the
scheduler plane) counts tREFI and asks the pick core for a refresh, which the
override path serves ahead of demand. Software sets the interval, the
recovery, the drain count and the JEDEC credits.

```c
void configure_refresh(uint16_t trefi, uint16_t trfc,
                       uint8_t postpone, uint8_t pullin, int refpb) {
    csr_write(TIMINGS_RFC_REFI, TREFI(trefi) | TRFC(trfc));   // MC cycles
    csr_write_field(PHY_TIMING, refresh_burst, 1);           // REFs per request, 1..8
    // JEDEC credits: refreshes postponed under demand / pulled in when idle.
    // 0 = strict tREFI. postpone is clamped to 6, pull-in to 8.
    csr_write(REF_CTRL, POSTPONE_LIMIT(postpone) | PULLIN_LIMIT(pullin)
                      | MODE(refpb ? 2 : 1));                // 2 = REFpb, LPDDR2 only
}
```

| Field | Effect |
|---|---|
| `TIMINGS_RFC_REFI.tREFI` | A refresh request every `tREFI` cycles (exactly N) |
| `TIMINGS_RFC_REFI.tRFC` | Recovery after a REFab; blocks ACT and the next REF |
| `PHY_TIMING.refresh_burst` | Pending refreshes drained per request (1..8) |
| `REF_CTRL.postpone_limit` | While demand is waiting, a due refresh is withheld until the pending count exceeds the limit (0 = strict). The limit is clamped to 6 and the pending count saturates at 8, so a refresh is always forced before the JEDEC limit |
| `REF_CTRL.pullin_limit` | While idle (no demand, no backlog) refreshes run ahead of tREFI, banking up to this many as credit (clamped to 8); each later tREFI tick spends a credit instead of adding a pending refresh (0 = never) |
| `REF_CTRL.mode` | 0 / 1 / 3 = REFab; 2 = REFpb round-robin, taken only when `PHY_TIMING.memtype` = LPDDR2 (`REF_CTRL.perbank_supported` = 1) |
| `REF_TIMING_PB.trefi_pb`, `.trfc_pb` | REFpb interval (0 = tREFI / 8) and recovery |

: Table 5.2.1: Refresh controls

Changes take effect at the next counter reload. The refresh fields of
`REFRESH_TUNING` (`refresh_defer_active`, `refpb_policy_or`, `zqcs_freq_hz`)
were retired on 2026-09-09 and are reserved.

### When to Tune

| Workload | Starting point |
|---|---|
| Streaming | Credits on (`postpone_limit` 6, `pullin_limit` 8), `refresh_burst` 1: refreshes move out of busy windows and run during idle |
| Latency-sensitive | Strict (`postpone_limit` 0, `pullin_limit` 0): each refresh at its interval, a bounded tRFC stall |
| Reset value | Strict, `refresh_burst` 1 |

: Table 5.2.2: Refresh tuning starting points

Measure the cost with `REF_STATS_REF_BUSY` (refreshes issued with work
pending) and `STALL_REFRESH`, not with `REF_STATS_REF`, which also counts
during host idle ([§4.2](../ch04_apb_config/02_csr_map.md)).

## ZQ Calibration (LPDDR2)

On a `HAS_LPDDR2` build with LPDDR2 selected, periodic ZQCS is
`CAL_CTRL.zq_en` with a nonzero `CAL_ZQ_INTERVAL`, and `CAL_ZQ_TIMING` holds the
bus quiet after each grant. It runs through the training plane's maintenance
channel ([§4.5](../ch04_apb_config/05_training_interface_contracts.md)).
DDR2 has no ZQ; its OCD default / exit steps are part of init.

## Power States

pumice has **no power-state machine**. There is no self-refresh, power-down or
deep power-down path, and nothing drives CKE low after init. The declared
fields are inert:

| Field | Status |
|---|---|
| `CTRL.pwr_req_low_power`, `pwr_req_self_refresh`, `pwr_req_active`, `pwr_req_dpd` | Not connected; a write has no effect |
| `STATUS.power_state`, `STATUS.pasr_active`, `STATUS_HISTORY` | Read 0 |
| `PASR_BANK_MASK_RANK0`, `PASR_SEG_MASK_RANK0` | Stored, never issued (no MR16 / MR17 write) |
| `TEMP_DERATE_RANK0.temp_class` | Reads 0 (nothing reads MR4) |

: Table 5.2.3: Inert power-state fields

Temperature derating, if a platform needs it, is software's job: read the
device temperature by other means and scale `TIMINGS_RFC_REFI.tREFI` (2x
refresh = half the interval). The new interval takes effect at the next
reload.

## Open Questions / Future Work

- **Power states.** Self-refresh, power-down and LPDDR2 DPD would need a
  power-state machine, CKE control and the `pwr_req_*` / `power_state` wiring.
- **PASR.** The masks would be issued as MR16 / MR17 at self-refresh entry,
  once self-refresh exists.
- **Auto low power.** An idle-threshold CSR for automatic power-down is a
  candidate once the state machine exists.
