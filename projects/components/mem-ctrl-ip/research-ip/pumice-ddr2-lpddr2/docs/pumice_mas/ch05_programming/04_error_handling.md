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

# Error Handling

> The controller's error-reporting paths and the recommended software response model. Register accesses are the PeakRDL cpuif (`csr_write`/`csr_read`); config fields drive the core live with no apply/commit step (see §4.3).

---

## Error Categories

| Category | Detection | Reporting |
|---|---|---|
| FIXED or WRAP burst | Write and read intakes | SLVERR on B, or `len+1` SLVERR beats on R ([§3.1](../ch03_interfaces/01_axi4_interface_spec.md)) |
| Read data that never returns | None in hardware | The read hangs: no R. Check the DFI read tuple |
| Read beat with no tracked read | `mc_dfi_2p1_plane` `rd_beat_lost` | Ocelus core event (`HAS_MON` builds); otherwise not visible |
| Init failure | None: the chain has no timeout or retry | `STATUS.init_done` stays 0 only while the chain runs; a wrong MR word or PHY tuple shows up as bad data, not as an error |
| Port protocol errors (orphan beats, bad burst length), transaction timeouts | Ocelus port monitors (`HAS_MON`) | `MON_*_STATS`, error records, `mon_irq_o` |
| Multi-bit DRAM error | Out of scope (no ECC) | |

: Table 5.4.1: Error categories

`STATUS.init_error`, `STATUS.init_step_dbg` and `STATUS_HISTORY` are declared
but not driven and read 0 ([§4.2](../ch04_apb_config/02_csr_map.md)). An INCR
transfer always completes OKAY: there is no burst-boundary error (any `AxLEN`
is legal) and the DFI read path has no error input.

## Software Response Patterns

### Reads Fail or Hang (board bring-up)

A read that returns wrong data or never returns almost always means the DFI
read window is misaligned for the PHY. The knobs are `DFI_PHASE.rd_phase`,
`PHY_TIMING.t_rddata_en`, `PHY_TIMING.t_phy_wrlat` and, on the board, the
harness's own read-data delay:

```c
// Nexys A7 a7ddrphy known-good: rd_phase 0, t_rddata_en 6, t_phy_wrlat 1
// (plus harness DFI_TUNING.rddata_delay 7)
csr_write(DFI_PHASE,  RD_PHASE(0) | WR_PHASE(0) | ROW_PHASE(1) | GEAR(1) | BL(4));
csr_write(PHY_TIMING, MEMTYPE(DDR2) | T_RDDATA_EN(6) | T_PHY_WRLAT(1) | REFRESH_BURST(1));
// then restart init so the MR words are re-issued
csr_write_field(CTRL, init_force_restart, 1);
csr_write_field(CTRL, init_force_restart, 0);
```

tRTW must also cover the PHY's read-return latency; the hardware floor covers
only pumice's own capture window ([§4.2](../ch04_apb_config/02_csr_map.md)).

### Refresh Pressure

Compare `REF_STATS_REF_BUSY` with `STALL_REFRESH` over a window. If refresh
costs too much bandwidth under load, raise the JEDEC credits
(`REF_CTRL.postpone_limit`, `.pullin_limit`) so refreshes move into idle
time ([§5.2](02_refresh_power.md)). The old `REFRESH_TUNING.refresh_defer_active`
recipe is retired; that field is reserved.

## Diagnostic Sequence for a Suspected Bug

```
1. STATUS.init_done (or the init_done_o port) -- must be 1
2. STALL_* -- stall-cause attribution; rank the six that exclude STALL_NOREQ
3. OBS_ROW_HIT[bank] -- per-bank row hits (free-running: read twice, subtract)
4. PAGE_STATS_{HIT,MISS,EMPTY}, SCHED_STATS_{ACT,PRE} -- page behaviour
5. REF_STATS_REF_BUSY -- refresh cost against demand
6. SCHED_BANK_CNT_RD*/WR* -- records waiting per bank right now
7. PERF_* (PUMICE_PERF_CNT builds) -- snap, run, snap: command mix,
   row outcome, AR stall, read occupancy and latency
8. MON_* (HAS_MON builds) -- port errors, completions, timeouts
```

## Soft Reset vs. Re-Init

`CTRL.soft_reset` is **not connected**; writing it does nothing. The two real
recovery actions are:

- **Re-init:** a `CTRL.init_force_restart` edge re-runs the init chain with the
  current CSRs ([§5.1](01_initialization.md)). Allowed only when
  the controller is idle, with no transaction in flight and every row closed
  ([§5.1](01_initialization.md) has the steps), unless the build has
  `RESTART_QUIESCE` and `CTRL.restart_quiesce_en` is set. It does not clear the
  record store.
- **Full reset:** the SoC drives `aresetn` (and `dfi_rstn`). All state,
  including the CSRs, returns to reset; software re-programs and restarts init.

## Open Questions / Future Work

- **Init and read timeouts.** Neither exists; a read that never returns hangs
  the return FIFO. A timeout with an error status would make bring-up failures
  visible.
- **IRQ.** Only `mon_irq_o` (`HAS_MON`) exists. A controller-level error
  interrupt is a candidate.
- **Soft reset.** `CTRL.soft_reset` would need a datapath reset that keeps the
  CSRs.
