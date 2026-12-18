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

# Verification Strategy

Verification is layered. The DFI BFM slave and its memory model are the primary
reference, and the char harness ties simulation to the board. Method (levels,
clean-all, the board gate) lives in `vault/handbook/dv/running-regressions.md`;
this chapter names what is tested and where.

## Layered Approach

### Layer 1: Module-Level Unit Tests (common-ip)

Every FUB pumice instantiates is a common-ip `mc_*` module
(`projects/components/mem-ctrl-ip/common-ip/rtl/`). Their unit tests live with
that RTL, not in the pumice area: a pumice test points only at a pumice DUT
(Micro Architect ruling, 2026-10-13). The common-ip suites in
`common-ip/dv/tests/fub/` and `common-ip/dv/tests/macro/` as of 2026-12-17:

| Area | Tests |
|------|-------|
| Record store (MC-043) | `test_mc_rec_wr_intake`, `test_mc_rec_rd_intake`, `test_mc_rec_wr_cam`, `test_mc_rec_rd_cam`, `test_mc_rec_head_records`, `test_mc_rec_pick_lock`, `test_mc_bank_head_records`, `test_mc_agg_cam` |
| Scheduler | `test_mc_bank_timers`, `test_mc_cmd_history_checker`, `test_mc_head_rec_store`, `test_mc_store_arbiter_contract` |
| Init / training | `test_mc_xddr2_init_sequencer`, `test_mc_lpddr2_zq_ctrl`, `test_mc_init_plane`, `test_mc_training_plane` |
| Observability | `test_mc_perf_counters`, `test_mc_monlite` |
| Other generations / retired-path blocks | `test_mc_xddr3_*`, `test_mc_dfi_3p1_cmd_path`, `test_mc_axi4_narrow_pack`, `test_mc_rd_return_ring` |

Blocks without a direct common-ip unit test (`mc_cmd_arb_bank`, `mc_row_lane`,
`mc_page_policy`, `mc_global_timers`, `mc_xddr2_refresh_ctrl`,
`mc_xddr2_mode_register`, `mc_xddr2_cmd_formatter`, the DFI 2.1 plane
leaves) are exercised through `pumice_core` and `pumice_top` (Layer 2) and,
for several, by formal harnesses under `formal/mc_common/`.

### Layer 2: Core and Top Tests (pumice area)

The pumice area verifies what pumice owns: `pumice_core` and `pumice_top`
(with the PeakRDL `pumice_csr` block), at the default and the board geometry
(`TEST_DRAM_BEAT=32 TEST_DRAM_BL=4 TEST_DRAM_DEVICE_W=16`), plus the
pure-Python oracles the top tests rely on. `dv/tests/top/`:

| Test | What it covers |
|------|----------------|
| `test_pumice_core`, `test_pumice_core_dfi`, `test_pumice_top`, `test_pumice_top_csr` | End-to-end traffic, the DFI stream and the CSR map |
| `test_pumice_core_elab_guards` | The retired-configuration `$error` guards |
| `test_pumice_core_rec_cap` | `REC_MAX_BURSTS` record cut |
| `test_pumice_core_rec_gate` | The read same-id issue gate against the streak batch and the row lane |
| `test_pumice_core_sid_chain` | Same-id read chains on an interleaved map |
| `test_pumice_core_streak_lane` | The MC-037 streak block reaching the lookup lanes |
| `test_pumice_core_b_order` | B in AW order per id, under JEDEC timings |
| `test_pumice_core_bankprep`, `test_pumice_core_fast_rearm` | Cycles per row; the fast-read release re-arm |
| `test_pumice_close_drain`, `test_pumice_dir_drain` | Close-on-drain; DIR_ADAPT write drain against a starvation turn (ISSUE-020) |
| `test_pumice_top_unaligned`, `test_pumice_top_geared` | Burst-unaligned transfers; the geared AXI wrapper |
| `test_pumice_top_agg` | The aggregation CAM (`AGG_DEPTH > 0`) |
| `test_pumice_restart_quiesce` | `RESTART_QUIESCE` runtime restart |
| `test_pumice_init_demand_gate` | No demand command fires while `init_done` is low, on the default `RESTART_QUIESCE` = 0 build: traffic before init, and a restart under traffic (memory-controllers BUG-016, 2026-12-17) |
| `test_pumice_lpddr2_dq_cal` | LPDDR2 DQ calibration on BANK_PICK (`HAS_LPDDR2` 1): idle, under traffic, beside periodic ZQ with the maintenance-port contract checked every cycle, and the single-pulse `CAL_CTRL` writes (memory-controllers BUG-015, BUG-017, 2026-12-17; granite runs the same checks in `test_granite_lpddr2_dq_cal`) |
| `test_pumice_top_perf`, `test_pumice_ocelus` | PERF_* counters; the Ocelus plane |
| `test_pumice_config_sweep` | Configuration sweep |

`dv/tests/fub/` holds pumice-specific config and telemetry checks;
`dv/tests/macro/` keeps the JEDEC command-stream oracle's own unit test
(`test_pumice_cmd_stream_checker.py`); `dv/tests/phy/` tests the board PHY
read window; `dv/tests/perf/` is the perf proxy (`make perf`).

### Layer 3: End-to-End with the DFI BFM Slave

The full controller drives the DFI BFM slave. AXI4 stimulus comes from the
framework BFMs; the DFI slave captures the command stream; the JEDEC
command-stream checker validates timing; data integrity round-trips through
the slave's memory model with an id-matched reader (R interleaves across ids).

### Layer 4: Board and External Reference

The char-framework simulation (`ddr2_char` harness) runs the same host program
as the Nexys A7 board, and is the board gate before any pumice RTL commit.
A LiteDRAM DDR2 memtest on the same board confirmed board, PHY, pin-out and
DRAM; LiteDRAM is also the throughput reference on the identical harness.
The record-store controller is board-proven at 75 MHz: MC-043 c31 (2026-12-13,
193 cells, 0 mismatches) and MC-049 (2026-12-15, 289 rows, 0 mismatches).

LPDDR2 has no LiteDRAM analog and no board; it is verified in simulation only
(reads and writes, bit-exact JESD209-2F CA encoding, full MR init, and since
2026-12-17 the ZQ and DQ calibration against the BANK_PICK grant).

## Characterization

Characterization method, knobs and dated results are in §5.3. The sweep is
one knob at a time over the char workloads, on the board build and on the perf
proxy at board geometry. The earlier sweep matrix in this chapter
(`LOOKAHEAD_DEPTH`, `HAPPY_HYBRID`, `REFPB_POLICY`, `REFRESH_DEFER_MAX`,
`TXN_QUEUE_DEPTH`) named parameters that no longer exist and is withdrawn.

## Scheduler Verification Concerns

The out-of-order pick (BANK_PICK on the record store) carries concerns a
per-bank FIFO controller would not:

- **Ordering.** Commands issue out of AXI order. Checks are protocol-level:
  per-id read order (R may interleave across ids), B in AW order per id, and
  data integrity, scored by the BFMs and the memory model rather than by
  per-cycle expectations.
- **Timing.** The pick's select depth grows with the store. Pool growth has
  been timed against 75 MHz every time it changed (MC-031, MC-049).
- **Fairness tail.** Starvation is bounded by the record lock, the streak cap
  (`SCHED_FAIR_CFG`) and the direction starvation threshold
  (`SCHED_DIR_STARVE`); the multi-generator char workloads exercise the tail.

## Verification Hooks

Observation is through the CSR statistics, the PERF_* block
(`PUMICE_PERF_CNT = 1`) and the Ocelus plane (`HAS_MON = 1`), all in §6.3. The
curated GTKWave views under each test directory's `GTKW/` cover the live
record-store hierarchy.

## Coverage Targets

Functional coverage (collected during regression):

- Every FSM state in the modules that have one (the init sequencer, refresh
  control, training)
- Every live page-policy mode (0 to 4) and `tr_init` zero and nonzero
- REFab and REFpb refresh, with postpone and pull-in credits
- Both directions of the DIR_ADAPT switch, including the starvation turn
- INCR bursts, burst-unaligned starts, and FIXED / WRAP rejection
- `ADDR_MAP.bank_lsb` from ROW_MAJOR to interleave, with hash on and off

Code coverage target: 100% line and branch coverage of pumice-owned RTL.
Assertion coverage: every design assertion hit during regression.
