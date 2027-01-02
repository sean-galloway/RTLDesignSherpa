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

# Runtime CSR Fields (Config-Drive Model)

> Per HAS §5.1 for the build-time-vs-runtime principle and §4.2 for the field-level register map. This MAS chapter is the **implementation protocol** for how runtime CSR fields reach the live datapath.
>
> In the rearchitected controller, `pumice_top` wires the register block's `hwif_out.*` fields **by name** directly into `pumice_core` (see `rtl/top/pumice_top.sv`). There is **no** staging/commit two-cell architecture, **no** `CTRL.config_apply`, **no** `STATUS.config_settled`, and **no** quiet-point drain FSM. A CSR write updates the field's storage and the corresponding core input tracks it combinationally.

---

## What "Runtime" Means Here

Most of the controller's behavior is programmed at runtime by CSR fields, not fixed by parameters. The following are all live CSR-driven core inputs (see the `u_core` port map in `rtl/top/pumice_top.sv`):

| Domain | CSR field(s) | Core input |
|---|---|---|
| Memory type | `PHY_TIMING.memtype` | `memtype_i` (0 = DDR2, 1 = LPDDR2) |
| Static page override | `REFRESH_TUNING.page_policy_or` | `page_policy_i` |
| Page-policy mode | `PAGE_POLICY_CFG.policy_mode`, `PAGE_TIMEOUT_CFG.tr_init` | `page_mode_i`, `page_tr_init_i` |
| Address mapping | `ADDR_MAP.bank_lsb` / `.hash_en` / `.hash_seed` | `bank_lsb_i` / `hash_en_i` / `hash_seed_i` |
| JEDEC timing | `TIMINGS_RC_RCD_RP_RAS`, `TIMINGS_RP_AP`, `TIMINGS_CL_CWL_WR.tWR`, `TIMINGS_RTP_RTW`, `TIMINGS_RRD_FAW_WTR_CCD`, `TIMINGS_RFC_REFI` | `t_rcd_i`, `t_rp_i`, `t_rp_ap_rd_i`, `t_rp_ap_wr_i`, `t_ras_i`, `t_rc_i`, `t_wr_i`, `t_rtp_i`, `t_rtw_i` (floored), `t_faw_i`, `t_rrd_i`, `t_wtr_i`, `t_ccd_i`, `t_refi_i`, `t_rfc_i` |
| Refresh | `PHY_TIMING.refresh_burst`, `REF_CTRL.mode` / `.postpone_limit` / `.pullin_limit`, `REF_TIMING_PB` | `refresh_burst_i`, `ref_mode_i`, `ref_postpone_i`, `ref_pullin_i`, `ref_trefi_pb_i`, `ref_trfc_pb_i` |
| Init | `INIT_TIMING0` / `INIT_TIMING1`, `MR0`..`MR3`, `LP_MR1_OP`..`LP_MR3_OP`, `CTRL.init_force_restart`, `CTRL.restart_quiesce_en` | the init plane's wait, MR and restart inputs |
| DFI framing | `DFI_PHASE.rd_phase` / `.wr_phase` / `.row_phase` / `.bl` | `rd_phase_i`, `wr_phase_i`, `row_phase_i` (sliced to `clog2(DFI_RATE)`), `bl_i`. `gear_i` is not a CSR: `pumice_top` ties it to the build's log2(`DFI_RATE`), and `DFI_PHASE.gear_ratio` reports that constant read-only (Micro Architect CSR reset ruling, 2026-12-17) |
| PHY data timing | `PHY_TIMING.t_phy_wrlat` / `.t_rddata_en` | `t_phy_wrlat_i`, `t_rddata_en_i` |
| Pick core | `SCHED_POLICY.dual_issue` / `.fast_rd_release` / `.fast_rearm_span`, `SCHED_FAIR_CFG`, `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE` | `dual_issue_en_i`, `fast_rd_en_i`, `fast_rearm_span_i`, `fair_en_i`, `fair_cap_i`, `dir_*_i` |
| Aggregation | `AGG` | `agg_*_i` (read only when `AGG_DEPTH` > 0) |
| LPDDR2 calibration | `CAL_CTRL`, `CAL_ZQ_INTERVAL`, `CAL_ZQ_TIMING`, `CAL_TRAIN_TIMING` | the training plane's inputs (`HAS_LPDDR2` builds) |
| Observability | `MON_*`, `PERF_CTRL.snap` | the Ocelus plane (`HAS_MON`), `perf_snap_i` (`PUMICE_PERF_CNT`) |

: Table 4.3.1: CSR fields that drive the core

`SCHED_POLICY.order_mode` / `prio_sub` / `row_sel` / `col_sel` /
`access_pref` / `qos_en` / `age_thresh` and all of `SCHED_WR_WM` are also wired
into the core, but the BANK_PICK pick core does not read them; see
[§4.2](02_csr_map.md) for every inert field.

### What a JEDEC timing value MEANS: exactly N, in both blocks

Every JEDEC timing field is a count of **MC (controller) cycles of command
spacing**: a window programmed to `N` lets the second command issue exactly `N`
cycles after the first. Both timing blocks now treat the count the same way:

| Block | Windows | A window programmed to `N` spaces commands by |
|---|---|---|
| `mc_bank_timer` (per bank) | tRC, tRP, tRCD, tRAS, tRTP, tWR | exactly `N` (since b409f364e, MC-003, 2026-10-17) |
| `mc_global_timers` (per rank / global) | tRRD, tFAW, tCCD, tWTR, tRTW | exactly `N` (since memory-controllers BUG-004, 2026-11-18) |

: Table 4.3.2: Exact-N timing convention

The bank timers load `N-1` (saturating) on the event, so the gate opens exactly
`N` cycles after the commanding command. The global timers load `N` and open
the cycle the count reaches zero (`ok_nxt = event ? reload <= 1 : count <= 2`,
registered). Until BUG-004 they opened one cycle later, `N+1`; pumice TASK-034
had measured that, documented it as the contract and kept it, judging the cost
small. It was not small where it bound: the board host programs the JEDEC
distance with its DFI phase margin (tRRD = 2 at 100 MHz against the part's
10 ns), and under `N+1` that became 3 MC cycles, 30 ns, so every close-page
stream whose column needs its own ACT ran at one ACT per 3 cycles and the
DUAL_ISSUE row lane never fired (its column lands at ACT + tRCD = 2, inside the
exclusion). The granite SKU's bank-interleave preset sat at 238 MB/s on the
board with 400 the two-cycle floor.

Both conventions are pinned by proof, not stated: `formal/mc_common/mc_bank_timer`
and `formal/mc_common/mc_global_timers` forbid a command before `N` and carry
`c_*_exact` covers that are unreachable if a window is lengthened back to `N+1`.

If you are programming a part from its datasheet, write the JEDEC minimum
between the two commands (the host's `ddr2_timings_mc_cycles` adds the DFI phase
margin). tWTR and tWR count from the WRITE command, so they carry the write
latency and the burst: CWL + BL/2 + the JEDEC value, in CK, rounded up to MC
cycles. Do not add or subtract a cycle for either block. The one empirical field, the host's
`rtw_guard` inside tRTW, went from 6 to 7 with BUG-004 so the PHY turnaround the
board was measured clean at (21 cycles on DQ) did not move.

CL, CWL and BL are **not** taken from the timing CSRs: they are decoded from the mode-register shadow (`mc_xddr2_mode_register.sv`) as the init chain issues the MR words ([§5.1](../ch05_programming/01_initialization.md)). `TIMINGS_CL_CWL_WR.CL` / `.CWL` are not connected.

Two values are adjusted in hardware before they reach the timers. tCCD is clamped up to `BURST_WORDS` (one column's DQ occupancy), and tRTW is floored at the read-capture window, `t_rddata_en + ceil(DRAM_BL / DFI_RATE) - t_phy_wrlat` ([§4.2](02_csr_map.md)).

## Commit Semantics

Because the fields drive the core directly, a write takes effect as soon as it lands in the register storage. There is no explicit apply step. Four practical timing classes:

| Class                         | Fields                                                       | When it takes effect                          |
|-------------------------------|--------------------------------------------------------------|-----------------------------------------------|
| Sampled at an event boundary  | JEDEC timings, refresh interval / burst / credits, page policy | On the next counter reload or pick decision that consumes the value |
| Sampled at the next init run  | `MR0`..`MR3`, `LP_MR*_OP`, `INIT_TIMING0/1` | On the next init run: reset release or a `CTRL.init_force_restart` edge |
| Immediate                     | `SCHED_POLICY.fast_rd_release` / `.fast_rearm_span`, `SCHED_FAIR_CFG`, `SCHED_DIR_*` | From the next cycle; safe to change under traffic |
| Sampled continuously          | `memtype`, `bank_lsb` / `hash_*`, DFI phase and framing, PHY data timing | Combinationally; affects the next command that uses the mapper or formatter |

: Table 4.3.3: When a written field takes effect

## Safe-Change Guidance

The controller does not enforce a quiet point, so **software** is responsible for not changing a field mid-transaction when that would corrupt in-flight state:

- **Timings, page policy, scheduler knobs, refresh interval**: safe to change during light traffic; the new value is picked up at the next event boundary. For a clean swap, quiesce AXI traffic first (stop issuing, let outstanding responses drain) then write.
- **`memtype`, address-map (`bank_lsb`/`hash_*`)**: these define how addresses decode and how commands are encoded. Change them **only before init** (or with the datapath fully idle). Changing address mapping under traffic re-decodes in-flight addresses inconsistently.
- **DFI phase / PHY data timing**: board bring-up knobs; set once during bring-up and leave fixed. `rd_phase`/`t_rddata_en`/`t_phy_wrlat` are matched to the attached PHY (the Nexys A7 a7ddrphy bring-up tuple, board-validated 2026-07-21: `rd_phase=0`, `t_rddata_en=6`, `t_phy_wrlat=1`, plus harness `DFI_TUNING.rddata_delay=7`).

## Recommended Programming Order

The init chain starts by itself when `aresetn` is released and runs on the
reset values of the CSRs. Software therefore programs the part and then
restarts init ([§5.1](../ch05_programming/01_initialization.md)); this is what
the board host does (`pumice_device.init_restart`).

```c
// 1. Family, address map, PHY data timing (before any traffic)
csr_write(PHY_TIMING, MEMTYPE(DDR2) | T_RDDATA_EN(6) | T_PHY_WRLAT(1) | REFRESH_BURST(1));
csr_write(ADDR_MAP,   BANK_LSB(COL_WIDTH));
csr_write(DFI_PHASE,  RD_PHASE(0) | WR_PHASE(0) | ROW_PHASE(1) | GEAR(1) | BL(4));

// 2. JEDEC timings for the attached part, in MC cycles
csr_write(TIMINGS_RC_RCD_RP_RAS, ...);   csr_write(TIMINGS_RP_AP, ...);
csr_write(TIMINGS_RFC_REFI, ...);        csr_write(TIMINGS_RRD_FAW_WTR_CCD, ...);
csr_write(TIMINGS_CL_CWL_WR, ...);       csr_write(TIMINGS_RTP_RTW, ...);
csr_write(INIT_TIMING0, ...);            csr_write(INIT_TIMING1, ...);

// 3. The MR words the init chain will issue
csr_write(MR0, ...); csr_write(MR1, ...); csr_write(MR2, ...); csr_write(MR3, ...);

// 4. Re-run init on the programmed values: the restart is the rising edge
csr_write_field(CTRL, init_force_restart, 1);
csr_write_field(CTRL, init_force_restart, 0);
while (!csr_read_field(STATUS, init_done)) ;
```

The policy fields (page mode, direction switch, fairness, fast release) reset
to the recommended values and need no write.

## Open Questions / Future Work

- **Mid-traffic re-tuning guard.** An optional per-field commit gate for fields
  software wants to change under load. Not present.
- **CL / CWL CSR coupling.** `TIMINGS_CL_CWL_WR.CL` / `.CWL` are unconnected;
  the live decode comes from the MR shadow. Deciding which is authoritative is
  a cleanup item.
